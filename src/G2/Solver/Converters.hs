{-# LANGUAGE CPP, DeriveGeneric #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE FunctionalDependencies #-}
{-# LANGUAGE LambdaCase, MultiParamTypeClasses #-}
{-# LANGUAGE OverloadedStrings, RankNTypes, UndecidableInstances #-}

-- | This contains functions to switch from
-- (1) A State/Exprs/Types to SMTHeaders/SMTASTs/Sorts
-- (2) SMTHeaders/SMTASTs/Sorts to some SMT solver interface
-- (3) SMTASTs/Sorts to Exprs/Types
module G2.Solver.Converters
    ( PrintSMT
    , toSMTHeaders
    , toSolverText
    , toSolverASTString
    , toSolverASTSeqZ3
    , toSolverASTSeqCVC5

    , addSetLogic

    , exprToSMT --WOULD BE NICE NOT TO EXPORT THIS
    , typeToSMT --WOULD BE NICE NOT TO EXPORT THIS
    , toSolverAST --WOULD BE NICE NOT TO EXPORT THIS
    , sortName
    , smtastToExpr
    , modelAsExpr

    , addHeaders
    , checkConstraintsPC
    , GenSeqFunc (..)
    , checkModelPC
    , checkConstraints
    , solveConstraints
    , constraintsToModelOrUnsatCore
    , constraintsToModelOrUnsatCoreNoReset

    , convertFloating
    , castFloatToWord32
    , SMTConverter (..) ) where

import GHC.Generics (Generic)

import qualified Data.Bits as Bits
import Data.Char
import Data.Hashable
import qualified Data.HashMap.Lazy as HM
import qualified Data.HashSet as HS
import qualified Data.Map as M
import Data.Maybe
import Data.Monoid hiding (Alt)
import Data.Ratio
import qualified Data.Text as T
import GHC.Float
import Numeric

import qualified System.IO as IO
import System.Process

import G2.Language hiding (Assert, vars)
import qualified G2.Language.ExprEnv as E
import qualified G2.Language.KnownValues as KV
import qualified G2.Language.PathConds as PC
import G2.Solver.Language
import G2.Solver.Solver
import qualified G2.Language.TyVarEnv as TV
import G2.Translation

#if MIN_VERSION_text_builder(0,6,8)
import qualified TextBuilder as TB
type Builder = TB.TextBuilder
tbToText :: Builder -> T.Text
tbToText = TB.toText
#else
import qualified Text.Builder as TB
type Builder = TB.Builder
tbToText :: Builder -> T.Text
tbToText = TB.run
#endif

type PrintSMT = Bool

-- | Used to describe the specific output format required by various solvers
-- By defining these functions, we can automatically convert from the SMTHeader and SMTAST
-- datatypes, to a form understandable by the solver.
class Solver con => SMTConverter con where
    getIO :: con -> (IO.Handle, IO.Handle, ProcessHandle)
    getPrintSMT :: con -> PrintSMT

    closeIO :: con -> IO ()

    reset :: con -> IO ()

    setLogic :: con -> [GenSeqFunc] -> [SMTHeader] -> [SMTHeader]
    setLogic _ _ = addSetLogic

    checkSatInstr :: con -> IO ()
    maybeCheckSatResult :: con -> IO (Maybe (Result () () ()))

    getModelInstrResult :: con -> [(SMTName, Sort)] -> IO SMTModel
    getUnsatCoreInstrResult :: con -> IO UnsatCore

    setProduceUnsatCores :: con -> IO ()

    addFormula :: con -> [SMTHeader] -> IO ()

    checkSatNoReset :: con -> [SMTHeader] -> IO (Result () () ())
    checkSatGetModelOrUnsatCoreNoReset :: con -> [SMTHeader] -> [(SMTName, Sort)] -> IO (Result SMTModel UnsatCore ())

    checkSat :: con -> [SMTHeader] -> IO (Result () () ())
    checkSat con headers = do
        reset con
        checkSatNoReset con headers
    checkSatGetModel :: con -> [SMTHeader] -> [(SMTName, Sort)] -> IO (Result SMTModel () ())
    checkSatGetModelOrUnsatCore :: con -> [SMTHeader] -> [(SMTName, Sort)] -> IO (Result SMTModel UnsatCore ())
    checkSatGetModelOrUnsatCore con out get = do
        reset con
        setProduceUnsatCores con
        checkSatGetModelOrUnsatCoreNoReset con out get

    -- Incremental
    push :: con -> IO ()
    pop :: con -> IO ()

addHeaders :: SMTConverter con => con -> [SMTHeader] -> IO ()
addHeaders = addFormula

-- | Generate higher order functions for handling sequences?
data GenSeqFunc = GenMap
                        Type -- ^ Input type
                        Type -- ^ Output type
                | GenFold
                        Type -- ^ Accum type
                        Type -- ^ List element type
                  deriving (Eq, Generic)

instance Hashable GenSeqFunc

checkConstraintsPC :: SMTConverter con => KnownValues -> TV.TyVarEnv -> TypeEnv -> con -> [GenSeqFunc] -> PathConds -> IO (Result () () ())
checkConstraintsPC kv tv tenv con gen_seq_fun pc = do
    let headers = toSMTHeaders con kv tv tenv gen_seq_fun pc
    case any isFalse headers of
        False -> checkConstraints con headers
        True -> return $ UNSAT ()
    where
        isFalse (Assert (VBool False)) = True
        isFalse _ = False

checkConstraints :: SMTConverter con => con -> [SMTHeader] -> IO (Result () () ())
checkConstraints = checkSat

-- | Checks if the constraints are satisfiable, and returns a model if they are
checkModelPC :: SMTConverter con => ArbValueFunc -> con -> State t -> Bindings -> [Id] -> [GenSeqFunc] -> PathConds -> IO (Result SatRes () ())
checkModelPC avf con s b is gen_seq_fun pc = return . liftCasts (tyvar_env s) =<< checkModel' avf con s b is gen_seq_fun pc

-- | We split based on whether we are evaluating a ADT or a literal.
-- ADTs can be solved using our efficient addADTs, while literals require
-- calling an SMT solver.
checkModel' :: SMTConverter con => ArbValueFunc -> con -> State t -> Bindings -> [Id] -> [GenSeqFunc] -> PathConds -> IO (Result SatRes () ())
checkModel' _ _ s b [] _ _ = do
    return . SAT $ SatRes (model s) (tyvar_env s) (name_gen b)
checkModel' avf con s b (i:is) gen_seq_fun pc
    | (idName i) `HM.member` (model s) = checkModel' avf con s b is gen_seq_fun pc
    | otherwise =  do
        (m, av) <- getModelVal avf con s b i gen_seq_fun pc
        case m of
            SAT (SatRes m' tv_env ng) ->
                checkModel' avf con 
                            (s {tyvar_env = tv_env, model = HM.union m' (model s)}) 
                            (b {name_gen = ng, arb_value_gen = av})
                            is gen_seq_fun pc
            r -> return r

getModelVal :: SMTConverter con => ArbValueFunc -> con -> State t -> Bindings -> Id -> [GenSeqFunc] -> PathConds -> IO (Result SatRes () (), ArbValueGen)
getModelVal avf con s@(State { expr_env = eenv, type_env = tenv, known_values = kv, tyvar_env = tvnv }) b (Id n _) gen_seq_fun pc = do
    let (n', t) = case E.lookup n eenv of
                     Just (Var (Id n_ t_)) -> (n_, t_)
                     _ -> error $ "getModelVal: expected to find a Var, found " ++ show (E.lookup n eenv)
    case PC.null pc of
                True ->
                    let
                        (e, tv_env', av, ng') = avf s (name_gen b) t (arb_value_gen b)
                    in
                    return (SAT $ SatRes (HM.singleton n' e) tv_env' ng', av)
                False -> do
                    m <- solveNumericConstraintsPC tvnv con kv tenv gen_seq_fun pc (name_gen b)
                    return (m, arb_value_gen b)

solveNumericConstraintsPC :: SMTConverter con => TV.TyVarEnv -> con -> KnownValues -> TypeEnv -> [GenSeqFunc] -> PathConds -> NameGen -> IO (Result SatRes () ())
solveNumericConstraintsPC tv con kv tenv gen_seq_fun pc ng = do
    let headers = toSMTHeaders con kv tv tenv gen_seq_fun pc
    let vs = map (\(n', srt) -> (nameToStr n', srt)) . HS.toList . pcVars tv $ pc
    let ty_map = HM.fromList . map (\(Id n t) -> (nameToStr n, t)) . HS.toList $ PC.allIds pc

    m <- solveConstraints con headers vs
    case m of
        SAT m' -> return . SAT $ SatRes (modelAsExpr kv tenv tv ty_map m') tv ng
        UNSAT () -> return $ UNSAT ()
        Unknown s () -> return $ Unknown s ()

solveConstraints :: SMTConverter con => con -> [SMTHeader] -> [(SMTName, Sort)] -> IO (Result SMTModel () ())
solveConstraints con headers vs = checkSatGetModel con headers vs

constraintsToModelOrUnsatCore :: SMTConverter con => con -> [SMTHeader] -> [(SMTName, Sort)] -> IO (Result SMTModel UnsatCore ())
constraintsToModelOrUnsatCore = checkSatGetModelOrUnsatCore

constraintsToModelOrUnsatCoreNoReset :: SMTConverter con => con -> [SMTHeader] -> [(SMTName, Sort)] -> IO (Result SMTModel UnsatCore ())
constraintsToModelOrUnsatCoreNoReset = checkSatGetModelOrUnsatCoreNoReset

-- | Here we convert from a State, to an SMTHeader.  This SMTHeader can later
-- be given to an SMT solver by using toSolver.
-- To determine the input that can be fed to a state to get the curr_expr,
-- we need only consider the types and path constraints of that state.
-- We can also pass in some other Expr Container to instantiate names from, which is
-- important if you wish to later be able to scrape variables from those Expr's
toSMTHeaders :: SMTConverter con => con -> KnownValues -> TV.TyVarEnv -> TypeEnv -> [GenSeqFunc] -> PathConds -> [SMTHeader]
toSMTHeaders con kv tv tenv gen_seq_fun pc = setLogic con gen_seq_fun (toSMTHeaders' kv tv tenv gen_seq_fun pc)

toSMTHeaders' :: KnownValues -> TV.TyVarEnv -> TypeEnv -> [GenSeqFunc] -> PathConds -> [SMTHeader]
toSMTHeaders' kv tv tenv gen_seq_fun pc =
    let
        dc_types = fixTypes $ evalASTs getADTTypes pc
        tenv' = HM.toList $ HM.filterWithKey (\n adt-> n `elem` dc_types && to_smt adt) tenv        
        pc' = PC.toList pc

        smt_dcs = mapMaybe (uncurry (datatypeDecls kv tv)) tenv'
        declare_decls = if null smt_dcs then [] else [DeclareDatatypes smt_dcs]

        seq_func = map (\case
                            GenMap t1 t2 -> defineFunMap tv t1 t2
                            GenFold t1 t2 -> defineFunFoldLeft tv t1 t2) gen_seq_fun
    in
    declare_decls
    ++
    seq_func
    ++
    pcVarDecls tv pc
    ++
    pathConsToSMTHeaders tv pc'
    where
        getADTTypes (TyCon n _) = HS.singleton n
        getADTTypes (TyVar (Id n _)) | Just (TV.TyConc t) <- TV.lookupConcOrSym n tv = getADTTypes t
        getADTTypes (TyApp t1 t2) = getADTTypes t1 `HS.union` getADTTypes t2
        getADTTypes _ = HS.empty

        fixTypes hs =
            let hs' = mconcat . map fixTypes' $ HS.toList hs in 
            if hs == hs' then hs else fixTypes hs'
        fixTypes' n = evalASTs getADTTypes $ HM.lookup n tenv

-- |  Determines an appropriate SetLogic command, and adds it to the headers
addSetLogic :: [SMTHeader] -> [SMTHeader]
addSetLogic xs =
    let
        lia = isLIA xs
        lra = isLRA xs
        lira = isLIRA xs
        nia = isNIA xs
        nra = isNRA xs
        nira = isNIRA xs
        uflia = isUFLIA xs
        str = isStr xs

        sl = if lia then SetLogic QF_LIA else
             if lra then SetLogic QF_LRA else
             if lira then SetLogic QF_LIRA else
             if nia then SetLogic QF_NIA else
             if nra then SetLogic QF_NRA else 
             if nira then SetLogic QF_NIRA else
             if uflia then SetLogic QF_UFLIA else
             if str then SetLogic QF_SLIA else SetLogic ALL
    in
    sl:xs

-- NIA

isNIA :: (ASTContainer m SMTAST) => m -> Bool
isNIA = getAll . evalASTs isNIA'

isNIA' :: SMTAST -> All
isNIA' (_ :* _) = All True
isNIA' (_ :/ _) = All True
isNIA' (_ `Modulo` _) = All True
isNIA' (_ `QuotSMT` _) = All True
isNIA' s = isLIA' s

-- LIA

isLIA :: (ASTContainer m SMTAST) => m -> Bool
isLIA = getAll . evalASTs isLIA'

isLIA' :: SMTAST -> All
isLIA' (_ :>= _) = All True
isLIA' (_ :> _) = All True
isLIA' (_ := _) = All True
isLIA' (_ :/= _) = All True
isLIA' (_ :< _) = All True
isLIA' (_ :<= _) = All True
isLIA' (_ :+ _) = All True
isLIA' (_ :- _) = All True
isLIA' (x :* y) = All $ isIntegerCoeff x || isIntegerCoeff y
isLIA' (Neg _) = All True
isLIA' (VInt _) = All True
isLIA' (V _ s) = All $ isIASort s
isLIA' s = isCore' s

isIASort :: Sort -> Bool
isIASort SortInt = True
isIASort s = isCoreSort s

isIntegerCoeff :: SMTAST -> Bool
isIntegerCoeff (Neg s) = isIntegerCoeff s
isIntegerCoeff (VInt _) = True
isIntegerCoeff _ = False

-- NRA

isNRA :: (ASTContainer m SMTAST) => m -> Bool
isNRA = getAll . evalASTs isNRA'

isNRA' :: SMTAST -> All
isNRA' (_ :* _) = All True
isNRA' (_ :/ _) = All True
isNRA' s = isLRA' s

-- LRA

isLRA :: (ASTContainer m SMTAST) => m -> Bool
isLRA = getAll . evalASTs isLRA'

isLRA' :: SMTAST -> All
isLRA' (_ :>= _) = All True
isLRA' (_ :> _) = All True
isLRA' (_ := _) = All True
isLRA' (_ :/= _) = All True
isLRA' (_ :< _) = All True
isLRA' (_ :<= _) = All True
isLRA' (_ :+ _) = All True
isLRA' (_ :- _) = All True
isLRA' (x :* y) = All $ isRationalCoeff x || isRationalCoeff y
isLRA' (Neg _) = All True
isLRA' (VReal _) = All True
isLRA' (V _ s) = All $ isRASort s
isLRA' s = isCore' s

isRASort :: Sort -> Bool
isRASort SortReal = True
isRASort s = isCoreSort s

isRationalCoeff :: SMTAST -> Bool
isRationalCoeff (Neg s) = isRationalCoeff s
isRationalCoeff (VFloat _) = True
isRationalCoeff (VDouble _) = True
isRationalCoeff _ = False

-- LIRA

isLIRA :: (ASTContainer m SMTAST) => m -> Bool
isLIRA = getAll . evalASTs isLIRA'

isLIRA' :: SMTAST -> All
isLIRA' (IntToRealSMT _) = All True
isLIRA' s = All $ getAll (isLIA' s) || getAll (isLRA' s)

-- NIRA

isNIRA :: (ASTContainer m SMTAST) => m -> Bool
isNIRA = getAll . evalASTs isNIRA'

isNIRA' :: SMTAST -> All
isNIRA' s = All $ getAll (isNIA' s) || getAll (isNRA' s)

-- UFLIA

isUFLIA :: (ASTContainer m SMTAST) => m -> Bool
isUFLIA = getAll . evalASTs isUFLIA'

isUFLIA' :: SMTAST -> All
isUFLIA' (Func _ xs) = mconcat $ map isUFLIA' xs
isUFLIA' s = isLIA' s

-- Str

isStr :: (ASTContainer m SMTAST) => m -> Bool
isStr = getAll . evalASTs isStr'

isStr' :: SMTAST -> All
isStr' (StrAppendSMT _) = All True
isStr' (FromInt _) = All True
isStr' (_ `StrLtSMT` _) = All True
isStr' (_ `StrLeSMT` _) = All True
isStr' (_ `StrGtSMT` _) = All True
isStr' (_ `StrGeSMT` _) = All True
isStr' (StrLenSMT _) = All True
isStr' (_ :!! _) = All True
isStr' (StrSubstrSMT _ _ _) = All True
isStr' (StrIndexOfSMT _ _ _) = All True
isStr' (StrContainsSMT _ _) = All True
isStr' (StrReplaceSMT _ _ _) = All True
isStr' (StrReplaceAllSMT _ _ _) = All True
isStr' (StrReplaceReSMT _ _ _) = All True
isStr' (StrReplaceReAllSMT _ _ _) = All True
isStr' (StrPrefixOfSMT _ _) = All True
isStr' (StrSuffixOfSMT _ _) = All True
isStr' (StrReverseSMT _) = All True
isStr' (StrUpdateSMT _ _ _) = All True
isStr' (FromCode _) = All True
isStr' (ToCode _) = All True

isStr' (InReSMT _ _) = All True
isStr' (ToReSMT _) = All True
isStr' ReNoneSMT = All True
isStr' ReAllSMT = All True
isStr' ReAllCharSMT = All True
isStr' (ReConcatSMT _ _) = All True
isStr' (ReUnionSMT _ _) = All True
isStr' (ReInterSMT _ _) = All True
isStr' (ReStarSMT _) = All True
isStr' (ReRangeSMT _ _) = All True
isStr' (ReCompSMT _) = All True

isStr' (VString _) = All True
isStr' (VChar _) = All True
isStr' (V _ s) = All $ isStringSort s
isStr' s = isLIA' s

isStringSort :: Sort -> Bool
isStringSort SortString = True
isStringSort SortChar = True
isStringSort s = isIASort s

-- Core

isCore' :: SMTAST -> All
isCore' (_ := _) = All True
isCore' (SmtAnd _) = All True
isCore' (SmtOr _) = All True
isCore' (SmtXor _) = All True
isCore' ((:!) _) = All True
isCore' (_ :=> _) = All True
isCore' (_ :<=> _) = All True
isCore' (Func _ _) = All False
isCore' (VBool _) = All True
isCore' (V _ s) = All $ isCoreSort s
isCore' _ = All False

isCoreSort :: Sort -> Bool
isCoreSort SortBool = True
isCoreSort _ = False

-------------------------------------------------------------------------------
-- Create Higher Order Sequence Functions
-------------------------------------------------------------------------------

defineFunMap :: TyVarEnv -> Type -> Type -> SMTHeader
defineFunMap tv_env t1 t2 =
    let
        ret_elem_srt = typeToSMT tv_env t2
        f_srt = SortFunc [typeToSMT tv_env t1] ret_elem_srt
        x_srt = typeToSMT tv_env t1
        xs_srt = SortSeq x_srt
        ret_sort = SortSeq ret_elem_srt

        f = V "f" f_srt
        xs = V "xs" xs_srt

        seq_map = seqMapName x_srt ret_elem_srt
    in
    DefineFunRec seq_map [ ("f", f_srt), ("xs", xs_srt)] ret_sort $
        IteSMT 
            (StrLenSMT xs := VInt 0)
            (SeqEmptySMT ret_elem_srt)
            (StrAppendSMT [ SeqUnitSMT (Func "f" [SeqNthSMT xs (VInt 0)])
                          , Func seq_map [f, StrSubstrSMT xs (VInt 1) (StrLenSMT xs :- VInt 1)]])

seqMapName :: Sort -> Sort -> SMTName
seqMapName s1 s2 = "|seq.map " <> (T.unpack . tbToText $ sortName s1) <> " -> " <> (T.unpack . tbToText $ sortName s2) <> "|"

defineFunFoldLeft :: TyVarEnv -> Type -> Type -> SMTHeader
defineFunFoldLeft tv_env t1 t2 =
    let
        accum_srt = typeToSMT tv_env t1
        elem_srt = typeToSMT tv_env t2
        xs_srt = SortSeq elem_srt
        f_srt = SortFunc [accum_srt, elem_srt] accum_srt 

        f = V "f" f_srt
        acc = V "acc" accum_srt
        xs = V "xs" xs_srt


        fold_left = seqFoldLeftName accum_srt elem_srt
    in
    DefineFunRec fold_left [("f", f_srt), ("acc", accum_srt), ("xs", xs_srt)] accum_srt $
        IteSMT
            (StrLenSMT xs := VInt 0)
            acc
            (Func fold_left [ f
                            , Func "f" [acc, SeqNthSMT xs (VInt 0)]
                            , StrSubstrSMT xs (VInt 1) (StrLenSMT xs :- VInt 1)
                            ])


seqFoldLeftName :: Sort -> Sort -> SMTName
seqFoldLeftName s1 s2 = "|seq.fold_left " <> (T.unpack . tbToText $ sortName s1) <> " -> " <> (T.unpack . tbToText $ sortName s2) <> "|"

-------------------------------------------------------------------------------
-- Path Constraints to Asserts
-------------------------------------------------------------------------------

pathConsToSMTHeaders :: TV.TyVarEnv -> [PathCond] -> [SMTHeader]
pathConsToSMTHeaders tv = map (pathConsToSMT tv)

pathConsToSMT :: TV.TyVarEnv -> PathCond -> SMTHeader
pathConsToSMT tv (MinimizePC e) = Minimize $ exprToSMT tv e
pathConsToSMT tv (SoftPC pc) = AssertSoft (pathConsToSMT' tv pc) Nothing
pathConsToSMT tv pc = Assert (pathConsToSMT' tv pc) 

pathConsToSMT' :: TV.TyVarEnv -> PathCond -> SMTAST
pathConsToSMT' tv (ExtCond e b) =
    let
        exprSMT = exprToSMT tv e
    in
    if b then exprSMT else (:!) exprSMT
pathConsToSMT' tv (AssumePC (Id n t) num pc) =
    let
        idSMT = V (nameToStr n) (typeToSMT tv t) -- exprToSMT (Var i)
        intSMT = VInt $ toInteger num -- exprToSMT (Lit (LitInt $ toInteger num))
        pcSMT = map ( pathConsToSMT' tv . PC.unhashedPC) $ HS.toList pc
    in
    (idSMT := intSMT) :=> SmtAnd pcSMT
pathConsToSMT' _ (MinimizePC _) = error "pathConsToSMT': unsupported nesting of MinimizePC."
pathConsToSMT' _ (SoftPC _) = error "pathConsToSMT': unsupported nesting of SoftPC."

exprToSMT :: TV.TyVarEnv -> Expr -> SMTAST
exprToSMT tv (Var (Id n t)) = V (nameToStr n) (typeToSMT tv t)
exprToSMT _ (Lit c) =
    case c of
        LitInt i -> VInt i
        LitWord i -> VWord i
        LitFloat f -> VFloat f
        LitDouble d -> VDouble d
        LitRational r -> VReal r
        LitBV bv -> VBitVec bv
        LitChar ch -> VChar ch
        LitString s -> VString s
        err -> error $ "exprToSMT: invalid Expr: " ++ show err
exprToSMT _ (Data (DataCon n (TyCon (Name "Bool" _ _ _) _ ) _ _)) =
    case nameOcc n of
        "True" -> VBool True
        "False" -> VBool False
        _ -> error "Invalid bool in exprToSMT"
exprToSMT _ (Data (DataCon n _ _ _)) = DataSMT (nameToStr n) [] Nothing
exprToSMT tv (App (Data (DataCon (Name "[]" _ _ _) _ _ _)) type_t@(Type t))
    | Just (TyCon (Name "Char" _ _ _) _) <- TV.deepLookup tv type_t = VString ""
    | Just (TyApp (TyCon (Name "Any" md _ _) _) _) <- TV.deepLookup tv type_t
    , md == ghcTypesModule = VString ""
    | SortSeq seq_cont <- adtTypeToSMTSeq tv t = SeqEmptySMT seq_cont
    | otherwise = VString ""
exprToSMT tv e | [ Data (DataCon (Name ":" _ _ _) _ _ _)
                 , type_t
                 , e1
                 , e2] <- unApp e
               , Just t <- TV.deepLookup tv type_t =
                let
                    unwrap (App (Data (DataCon { dc_name = dc_n })) e1_)
                        | nameOcc dc_n == "I#"
                        || nameOcc dc_n == "Z#"
                        || nameOcc dc_n == "W#"
                        || nameOcc dc_n == "F#"
                        || nameOcc dc_n == "D#"
                        || nameOcc dc_n == "C#" = e1_
                    unwrap e_ = e_
                    
                    unwrapped_e1 = unwrap e1
                in
                case t of
                    (TyCon (Name "Char" _ _ _) _) ->
                        case e2 of
                            App (Data (DataCon (Name "[]" _ _ _) _ _ _)) type_t'
                                | Just (TyCon (Name "Char" _ _ _) _) <- TV.deepLookup tv type_t' -> exprToSMT tv unwrapped_e1
                            _ -> StrAppendSMT [exprToSMT tv unwrapped_e1, exprToSMT tv e2]
                    _ -> strAppendSMT (SeqUnitSMT (exprToSMT tv unwrapped_e1)) (exprToSMT tv e2)
exprToSMT tv e | [ Data (DataCon (Name ":" _ _ _) _ _ _)
                 , type_t
                 , e1
                 , e2] <- unApp e =
        error $ "bad list " ++ show (TV.deepLookup tv type_t)
            ++ "\ntype_t = " ++ show type_t ++ "\ne1 = " ++ show e1 ++ "\ne2 = " ++ show e2
exprToSMT _ (Prim p _) = lonePrim p
exprToSMT tv (App (Data (DataCon { dc_name = dc_n })) e)
    | nameOcc dc_n == "I#"
    || nameOcc dc_n == "Z#"
    || nameOcc dc_n == "W#"
    || nameOcc dc_n == "F#"
    || nameOcc dc_n == "D#"
    || nameOcc dc_n == "C#" = exprToSMT tv e
exprToSMT tv a@(App _ _) =
    let
        f = getFunc a
        ars = getArgs a
    in
    funcToSMT tv f ars
    where
        getFunc :: Expr -> Expr
        getFunc v@(Var _) = v
        getFunc p@(Prim _ _) = p
        getFunc (App a' _) = getFunc a'
        getFunc d@(Data _) = d 
        getFunc l@(Lam _ _ _) = l 
        getFunc err = error $ "getFunc: invalid Expr: " ++ show err

        getArgs :: Expr -> [Expr]
        getArgs (App a1 a2) = getArgs a1 ++ [a2]
        getArgs _ = []
exprToSMT tv (Case bindee _ _ as)
    | m_ls <- map fromLitAlt as
    , all isJust m_ls
    , ((_, init_e):ls) <- catMaybes m_ls =
        let
            bindee' = exprToSMT tv bindee
        in
        foldr (\(i, e) -> IteSMT (bindee' := VInt i) (exprToSMT tv e)) (exprToSMT tv init_e) ls
    where
        fromLitAlt (Alt (LitAlt (LitInt i)) e) = Just (i, e)
        fromLitAlt _ = Nothing
exprToSMT tv (Tick _ e) = exprToSMT tv e

exprToSMT _ e = error $ "exprToSMT: unhandled Expr: " ++ show e

strAppendSMT :: SMTAST -> SMTAST -> SMTAST
strAppendSMT (SeqEmptySMT _) smt2 = smt2
strAppendSMT smt1 (SeqEmptySMT _) = smt1
strAppendSMT (StrAppendSMT xs) (StrAppendSMT ys) = StrAppendSMT (xs ++ ys)
strAppendSMT (StrAppendSMT xs) smt2 = StrAppendSMT (xs ++ [smt2])
strAppendSMT smt1 (StrAppendSMT xs) = StrAppendSMT (smt1:xs)
strAppendSMT smt1 smt2 = StrAppendSMT [smt1, smt2]

lonePrim :: Primitive -> SMTAST
lonePrim ReNone = ReNoneSMT
lonePrim ReAll = ReAllSMT
lonePrim ReAllChar = ReAllCharSMT
lonePrim p = error $ "unhandled Prim in lonePrim: " ++ show p

-- | We split based on whether the passed Expr is a function or known data constructor, or an unknown data constructor
funcToSMT :: TV.TyVarEnv -> Expr -> [Expr] -> SMTAST
funcToSMT tv (Prim (UninterpFunc n) _) es = Func (nameToStr n) $ map (exprToSMT tv) es
funcToSMT tv (Prim p _) [a] = funcToSMT1Prim tv p a
funcToSMT tv (Prim p _) [a1, a2] = funcToSMT2Prim tv p a1 a2
funcToSMT tv (Prim p _) [a1, a2, a3] = funcToSMT3Prim tv p a1 a2 a3
funcToSMT tv (Prim p _) [a1, a2, a3, a4] = funcToSMT4Prim tv p a1 a2 a3 a4
funcToSMT tv (Data dc) es =
    let
        isType (Type _) = True
        isType _ = False

        -- We need to use an `as` to specify the sort if all sort parameters do not appear in arguments
        univ_ts = map idName $ dc_univ_tyvars dc
        used_ty_vars = tyVarNames . anonArgumentTypes $ dc_type dc
        all_used = all (`elem` used_ty_vars) univ_ts

        srt = typeToSMT tv (returnType . typeOf tv . mkApp $ Data dc:es)

        data_smt = DataSMT (nameToStr $ dc_name dc) . map (exprToSMT tv) $ filter (not . isType) es
    in
    case all_used of
        True -> data_smt Nothing
        False -> data_smt (Just srt)
funcToSMT tv (Var (Id n _)) es = -- Uninterpreted function
    Func (nameToStr n) $ map (exprToSMT tv) es
funcToSMT tv (Lam _ (Id n t) e) [e'] =
    AppLam (LambdaSMT [(nameToStr n, typeToSMT tv t)] (exprToSMT tv e)) (exprToSMT tv e')
funcToSMT _ e l = error ("Unrecognized " ++ show e ++ " with args " ++ show l ++ " in funcToSMT")

funcToSMT1Prim :: TV.TyVarEnv -> Primitive -> Expr -> SMTAST
funcToSMT1Prim tv Negate a = Neg (exprToSMT tv a)
funcToSMT1Prim tv FpNeg a = FpNegSMT (exprToSMT tv a)
funcToSMT1Prim tv FpSqrt e = FpSqrtSMT (exprToSMT tv e)
funcToSMT1Prim tv TruncZero e | typeOf tv e == TyLitFloat = FloatToIntSMT (TruncZeroSMT (exprToSMT tv e))
                           | typeOf tv e == TyLitDouble = DoubleToIntSMT (TruncZeroSMT (exprToSMT tv e))
funcToSMT1Prim tv DecimalPart e | typeOf tv e == TyLitFloat = exprToSMT tv e `FpSubSMT` TruncZeroSMT (exprToSMT tv e)
                             | typeOf tv e == TyLitDouble = exprToSMT tv e `FpSubSMT` TruncZeroSMT (exprToSMT tv e)
funcToSMT1Prim tv FpIsNegativeZero e =
    let
        nz = "INTERNAL_!!_IsNegZero"
        smt_srt = typeToSMT tv (typeOf tv e)
    in
    SLet (nz, exprToSMT tv e) $ SmtAnd [FpIsNegative (V nz smt_srt), FpIsZero (V nz smt_srt)]
funcToSMT1Prim tv IsDenormalized e =
    let
        zero = case typeOf tv e of
                    TyLitFloat -> VFloat 0
                    TyLitDouble -> VDouble 0
                    _ -> error "funcToSMT1Prim: bad type passed to IsDenormalized"
    in
    SmtAnd [(:!) (IsNormalSMT (exprToSMT tv e)), (:!) (exprToSMT tv e `FpEqSMT` zero)]
funcToSMT1Prim tv IsNaN e = IsNaNSMT (exprToSMT tv e)
funcToSMT1Prim tv IsInfinite e = IsInfiniteSMT (exprToSMT tv e)
funcToSMT1Prim tv Abs e = AbsSMT (exprToSMT tv e)
funcToSMT1Prim tv Sqrt e = SqrtSMT (exprToSMT tv e)
funcToSMT1Prim tv Not e = (:!) (exprToSMT tv e)
funcToSMT1Prim tv (IntToFP ex s) e = IntToFPSMT ex s (exprToSMT tv e)
funcToSMT1Prim tv (FPToFP ex s) e = FPToFPSMT ex s (exprToSMT tv e)
funcToSMT1Prim tv IntToRational e = IntToRealSMT (exprToSMT tv e)
funcToSMT1Prim tv IntToString e = FromInt (exprToSMT tv e)
funcToSMT1Prim tv (BVToInt w) e = (BVToIntSMT w) (exprToSMT tv e)
funcToSMT1Prim tv (IntToBV w) e = (IntToBVSMT w) (exprToSMT tv e)
funcToSMT1Prim tv RationalToFloat e = RealToFloat (exprToSMT tv e)
funcToSMT1Prim tv RationalToDouble e = RealToDouble (exprToSMT tv e)
funcToSMT1Prim tv BVToNat e = BVToNatSMT (exprToSMT tv e)
funcToSMT1Prim tv Chr e = FromCode (exprToSMT tv e)
funcToSMT1Prim tv OrdChar e = ToCode (exprToSMT tv e)
funcToSMT1Prim tv StrLen e = StrLenSMT (exprToSMT tv e)
funcToSMT1Prim tv StrReverse e = StrReverseSMT (exprToSMT tv e)
funcToSMT1Prim tv SeqUnit e = SeqUnitSMT (exprToSMT tv e)

funcToSMT1Prim tv ToRe e = ToReSMT (exprToSMT tv e)
funcToSMT1Prim tv ReStar e = ReStarSMT (exprToSMT tv e)
funcToSMT1Prim tv ReComp e = ReCompSMT (exprToSMT tv e)

funcToSMT1Prim tv (IsConstructor dc) e
    | nameOcc (dc_name dc) == ":" = StrLenSMT (exprToSMT tv e) :> VInt 0
    | nameOcc (dc_name dc) == "[]" = StrLenSMT (exprToSMT tv e) := VInt 0
    | otherwise = IsConstructorSMT (nameToStr $ dc_name dc) (exprToSMT tv e)
funcToSMT1Prim tv (Selector dc i) e
    | nameOcc (dc_name dc) == ":" =
        let smt_e = exprToSMT tv e in
        case i of
            1 -> SeqNthSMT smt_e (VInt 0)
            2 -> StrSubstrSMT smt_e (VInt 1) (StrLenSMT smt_e :- VInt 1)
            _ -> error "funcToSMT1Prim: invalid list selector"
    | otherwise = SelectorSMT (nameToStr $ dc_name dc) i (exprToSMT tv e)

funcToSMT1Prim _ err _ = error $ "funcToSMT1Prim: invalid Primitive " ++ show err


funcToSMT2Prim :: TV.TyVarEnv -> Primitive -> Expr -> Expr -> SMTAST
funcToSMT2Prim tv And a1 a2 = SmtAnd [exprToSMT tv a1, exprToSMT tv a2]
funcToSMT2Prim tv Or a1 a2 = SmtOr [exprToSMT tv a1, exprToSMT tv a2]
funcToSMT2Prim tv Xor a1 a2 = SmtXor [exprToSMT tv a1, exprToSMT tv a2]
funcToSMT2Prim tv Implies a1 a2 = exprToSMT tv a1 :=> exprToSMT tv a2
funcToSMT2Prim tv Iff a1 a2 = exprToSMT tv a1 :<=> exprToSMT tv a2
funcToSMT2Prim tv Ge a1 a2 = exprToSMT tv a1 :>= exprToSMT tv a2
funcToSMT2Prim tv Gt a1 a2 = exprToSMT tv a1 :> exprToSMT tv a2
funcToSMT2Prim tv Eq a1 a2 = exprToSMT tv a1 := exprToSMT tv a2
funcToSMT2Prim tv Neq a1 a2 = exprToSMT tv a1 :/= exprToSMT tv a2
funcToSMT2Prim tv Lt a1 a2 = exprToSMT tv a1 :< exprToSMT tv a2
funcToSMT2Prim tv Le a1 a2 = exprToSMT tv a1 :<= exprToSMT tv a2
funcToSMT2Prim tv Plus a1 a2 = exprToSMT tv a1 :+ exprToSMT tv a2
funcToSMT2Prim tv Minus a1 a2
    | typeOf tv a1 == TyLitWord =
        let
            bind1 = "INTERNAL_!!_Minus_1"
            bind2 = "INTERNAL_!!_Minus_2"

            v1 = V bind1 SortWord
            v2 = V bind2 SortWord

            mws = VWord maxBound
        in
          SLet (bind1, exprToSMT tv a1)
        . SLet (bind2, exprToSMT tv a2)
        $ IteSMT (v1 :>= v2) (v1 :- v2) (mws :- ((v2 `Modulo` mws) :- v1 :- VWord 1))
    | otherwise = exprToSMT tv a1 :- exprToSMT tv a2
funcToSMT2Prim tv Mult a1 a2 = exprToSMT tv a1 :* exprToSMT tv a2
funcToSMT2Prim tv Div a1 a2 = exprToSMT tv a1 :/ exprToSMT tv a2
funcToSMT2Prim tv Exp a1 a2 = exprToSMT tv a1 :^ exprToSMT tv a2

funcToSMT2Prim tv AddBV a1 a2 = exprToSMT tv a1 `BVAdd` exprToSMT tv a2
funcToSMT2Prim tv MinusBV a1 a2 = exprToSMT tv a1 `BVAdd` BVNeg (exprToSMT tv a2)
funcToSMT2Prim tv MultBV a1 a2 = exprToSMT tv a1 `BVMult` exprToSMT tv a2
funcToSMT2Prim tv ConcatBV a1 a2 = exprToSMT tv a1 `Concat` exprToSMT tv a2
funcToSMT2Prim tv ShiftLBV a1 a2 = exprToSMT tv a1 `ShiftL` exprToSMT tv a2
funcToSMT2Prim tv ShiftRBV a1 a2 = exprToSMT tv a1 `ShiftR` exprToSMT tv a2

funcToSMT2Prim tv FpAdd a1 a2 = exprToSMT tv a1 `FpAddSMT` exprToSMT tv a2
funcToSMT2Prim tv FpSub a1 a2 = exprToSMT tv a1 `FpSubSMT` exprToSMT tv a2
funcToSMT2Prim tv FpMul a1 a2 = exprToSMT tv a1 `FpMulSMT` exprToSMT tv a2
funcToSMT2Prim tv FpDiv a1 a2 = exprToSMT tv a1 `FpDivSMT` exprToSMT tv a2

funcToSMT2Prim tv FpLeq a1 a2 = exprToSMT tv a1 `FpLeqSMT` exprToSMT tv a2
funcToSMT2Prim tv FpLt a1 a2 = exprToSMT tv a1 `FpLtSMT` exprToSMT tv a2
funcToSMT2Prim tv FpGeq a1 a2 = exprToSMT tv a1 `FpGeqSMT` exprToSMT tv a2
funcToSMT2Prim tv FpGt a1 a2 = exprToSMT tv a1 `FpGtSMT` exprToSMT tv a2
funcToSMT2Prim tv FpEq a1 a2 = exprToSMT tv a1 `FpEqSMT` exprToSMT tv a2
funcToSMT2Prim tv FpNeq a1 a2 = (:!) (exprToSMT tv a1 `FpEqSMT` exprToSMT tv a2)

funcToSMT2Prim tv Quot a1 a2 = exprToSMT tv a1 `QuotSMT` exprToSMT tv a2
funcToSMT2Prim tv Mod a1 a2 = exprToSMT tv a1 `Modulo` exprToSMT tv a2
funcToSMT2Prim tv Rem a1 a2 = exprToSMT tv a1 :- ((exprToSMT tv a1 `QuotSMT` exprToSMT tv a2) :* exprToSMT tv a2) -- TODO: more efficient encoding?
funcToSMT2Prim tv RationalToFloat a1 a2  = exprToSMT tv a1 :/ exprToSMT tv a2
funcToSMT2Prim tv RationalToDouble a1 a2  = exprToSMT tv a1 :/ exprToSMT tv a2

funcToSMT2Prim tv StrGe a1 a2 = exprToSMT tv a1 `StrGeSMT` exprToSMT tv a2
funcToSMT2Prim tv StrGt a1 a2 = exprToSMT tv a1 `StrGtSMT` exprToSMT tv a2
funcToSMT2Prim tv StrLt a1 a2 = exprToSMT tv a1 `StrLtSMT` exprToSMT tv a2
funcToSMT2Prim tv StrLe a1 a2 = exprToSMT tv a1 `StrLeSMT` exprToSMT tv a2
funcToSMT2Prim tv StrAppend a1 a2  = StrAppendSMT [exprToSMT tv a1, exprToSMT tv a2]
funcToSMT2Prim tv StrAt a1 a2 = exprToSMT tv a1 :!! exprToSMT tv a2
funcToSMT2Prim tv StrContains a1 a2  = StrContainsSMT (exprToSMT tv a1) (exprToSMT tv a2)
funcToSMT2Prim tv StrPrefixOf a1 a2  = StrPrefixOfSMT (exprToSMT tv a1) (exprToSMT tv a2)
funcToSMT2Prim tv StrSuffixOf a1 a2  = StrSuffixOfSMT (exprToSMT tv a1) (exprToSMT tv a2)
funcToSMT2Prim tv SeqNth a1 a2 = SeqNthSMT (exprToSMT tv a1) (exprToSMT tv a2)

funcToSMT2Prim tv InRe a1 a2  = InReSMT (exprToSMT tv a1) (exprToSMT tv a2)
funcToSMT2Prim tv ReConcat a1 a2  = ReConcatSMT (exprToSMT tv a1) (exprToSMT tv a2)
funcToSMT2Prim tv ReUnion a1 a2  = ReUnionSMT (exprToSMT tv a1) (exprToSMT tv a2)
funcToSMT2Prim tv ReInter a1 a2  = ReInterSMT (exprToSMT tv a1) (exprToSMT tv a2)
funcToSMT2Prim tv ReRange a1 a2  = ReRangeSMT (exprToSMT tv a1) (exprToSMT tv a2)
funcToSMT2Prim tv Map (Lam _ (Id n1 t1) e) xs =
    let
        n1' = nameToStr n1
    in
    MapSMT n1' (typeToSMT tv t1) (typeToSMT tv . returnType $ typeOf tv e) (wrapChar n1' (exprToSMT tv e)) (exprToSMT tv xs)
funcToSMT2Prim tv MapConcat (Lam _ (Id n1 t1) e) xs =
    let
        n1' = nameToStr n1
    in
    MapConcatSMT n1' (typeToSMT tv t1) (typeToSMT tv (typeOf tv e))
        (wrapChar n1' (exprToSMT tv e))
        (exprToSMT tv xs)
funcToSMT2Prim tv MapConcatI (Lam _ (Id n1 t1) (Lam _ (Id n2 t2) e)) xs =
    let
        n1' = nameToStr n1
        n2' = nameToStr n2
    in
    MapConcatISMT n1' (typeToSMT tv t1) n2' (typeToSMT tv t2) (typeToSMT tv (typeOf tv e))
       (wrapChar n1' $ wrapChar n2' (exprToSMT tv e))
       (exprToSMT tv xs)

funcToSMT2Prim tv op lhs rhs =
    error $ "funcToSMT2Prim: invalid case with:\ntv_env = " ++ show tv ++ "\n(op, lhs, rhs) = " ++ show (op, lhs, rhs)

funcToSMT3Prim :: TV.TyVarEnv -> Primitive -> Expr -> Expr -> Expr -> SMTAST
funcToSMT3Prim tv Fp x y z = FpSMT  (exprToSMT tv x) (exprToSMT tv y) (exprToSMT tv z)
funcToSMT3Prim tv Ite x y z = IteSMT (exprToSMT tv x) (exprToSMT tv y) (exprToSMT tv z)
funcToSMT3Prim tv StrSubstr x y z = StrSubstrSMT (exprToSMT tv x) (exprToSMT tv y) (exprToSMT tv z)
funcToSMT3Prim tv StrIndexOf x y z = StrIndexOfSMT (exprToSMT tv x) (exprToSMT tv y) (exprToSMT tv z)
funcToSMT3Prim tv StrReplace x y z = StrReplaceSMT (exprToSMT tv x) (exprToSMT tv y) (exprToSMT tv z)
funcToSMT3Prim tv StrReplaceAll x y z = StrReplaceAllSMT (exprToSMT tv x) (exprToSMT tv y) (exprToSMT tv z)
funcToSMT3Prim tv StrReplaceRe x y z = StrReplaceReSMT (exprToSMT tv x) (exprToSMT tv y) (exprToSMT tv z)
funcToSMT3Prim tv StrReplaceReAll x y z = StrReplaceReAllSMT (exprToSMT tv x) (exprToSMT tv y) (exprToSMT tv z)
funcToSMT3Prim tv StrUpdate x y z = StrUpdateSMT (exprToSMT tv x) (exprToSMT tv y) (exprToSMT tv z)

funcToSMT3Prim tv ForAllBoundPr lower upper e_body | (Lam _ (Id n t) e) <- stripAllTicks e_body =
    let
        lower_smt = exprToSMT tv lower
        upper_smt = exprToSMT tv upper
        e_smt = exprToSMT tv e

        n_smt = nameToStr n
        n_sort = typeToSMT tv t
        n_var = V n_smt n_sort

        cond = SmtAnd [lower_smt :<= n_var, n_var :< upper_smt]
    in
    ForAll n_smt n_sort (cond :=> e_smt)

funcToSMT3Prim tv FoldLeft (Lam _ (Id n1 t1) (Lam _ (Id n2 t2) e)) initial xs =
    let
        n1' = nameToStr n1
        n2' = nameToStr n2
    in
    FoldLeftSMT n1' (typeToSMT tv t1) n2' (typeToSMT tv t2)
                               (wrapChar n1' $ wrapChar n2' (exprToSMT tv e))
                               (exprToSMT tv initial)
                               (exprToSMT tv xs)

funcToSMT3Prim _ op _ _ _ = error $ "funcToSMT3Prim: invalid case with " ++ show op

funcToSMT4Prim :: TV.TyVarEnv -> Primitive -> Expr -> Expr -> Expr -> Expr -> SMTAST
funcToSMT4Prim tv FoldLeftI (Lam _ (Id idx idx_t) (Lam _ (Id n1 t1) (Lam _ (Id n2 t2) e))) offset initial xs =
    let
        idx' = nameToStr idx
        n1' = nameToStr n1
        n2' = nameToStr n2
    in
    FoldLeftISMT idx' (typeToSMT tv idx_t) n1' (typeToSMT tv t1) n2' (typeToSMT tv t2)
                               (wrapChar n1' $ wrapChar n2' (exprToSMT tv e))
                               (exprToSMT tv offset)
                               (exprToSMT tv initial)
                               (exprToSMT tv xs)

funcToSMT4Prim _ op _ _ _ _ = error $ "funcToSMT4Prim: invalid case with " ++ show op

wrapChar :: SMTName -> SMTAST -> SMTAST
wrapChar n v@(V vn SortChar) | n == vn = SeqUnitSMT v
wrapChar n smt = modifyChildren (wrapChar n) smt

createUniqVarDecls :: [(Name, Sort)] -> [SMTHeader]
createUniqVarDecls [] = []
createUniqVarDecls ((n,SortWord):xs) =
    let
        posAssert = Assert $ (V (nameToStr n) SortChar) :> VWord 0
    in
    VarDecl (nameToBuilder n) SortWord:posAssert:createUniqVarDecls xs
createUniqVarDecls ((n,SortChar):xs) =
    let
        lenAssert = Assert $ StrLenSMT (V (nameToStr n) SortChar) := VInt 1
    in
    VarDecl (nameToBuilder n) SortChar:lenAssert:createUniqVarDecls xs
createUniqVarDecls ((n,SortFunc srt_args sort_ret):xs) = DeclareFun (nameToStr n) srt_args sort_ret:createUniqVarDecls xs
createUniqVarDecls ((n,s):xs) = VarDecl (nameToBuilder n) s:createUniqVarDecls xs

datatypeDecls :: KnownValues -> TV.TyVarEnv -> Name -> AlgDataTy -> Maybe SMTDataType
datatypeDecls kv tv_env n (DataTyCon { bound_ids = is, data_cons = dcs })
    | n /= KV.tyInt kv
    , n /= KV.tyInteger kv
    , n /= KV.tyFloat kv
    , n /= KV.tyDouble kv
    , n /= KV.tyChar kv =
    let
        dts = map (\dc ->
                        let
                            dc_n = nameToStr $ dc_name dc
                            dc_a = zipWith (\i d -> (selectorName dc_n i, d)) [1 :: Int ..] . map (typeToSMT tv_env) . anonArgumentTypes $ dc_type dc
                        in
                        (dc_n, dc_a)
                  ) dcs
        smt_dt = SmtDT { dt_name = nameToStr n, dt_tyvars = map (nameToStr . idName) is, dt_constructors = dts}
    in
    Just smt_dt
datatypeDecls _ _ _ _ = Nothing

selectorName :: String -> Int -> String
selectorName n i 
    | '|':ns <- n = "|select_" ++ show i ++ "_" ++ ns
    | otherwise = n ++ "_select_" ++ show i

pcVarDecls :: TV.TyVarEnv -> PathConds -> [SMTHeader]
pcVarDecls tv = createUniqVarDecls . HS.toList . pcVars tv

-- Get's all variable required for a list of `PathCond` 
pcVars :: TV.TyVarEnv -> PathConds -> HS.HashSet (Name, Sort)
pcVars tv pc =
    HS.map (idToNameSort tv) $ PC.allIds pc `HS.difference` lamIds pc

idToNameSort :: TV.TyVarEnv -> Id -> (Name, Sort)
idToNameSort tv (Id n t) = (n, typeToSMT tv t)

typeToSMT :: TV.TyVarEnv -> Type -> Sort
typeToSMT tv t@(TyFun _ _) =
    let
        arg_sort = map (typeToSMT tv . tyVarSubst tv) $ anonArgumentTypes t
        ret_sort = typeToSMT tv . tyVarSubst tv $ returnType t
    in
    SortFunc arg_sort ret_sort
typeToSMT _ TyLitInt = SortInt
typeToSMT _ TyLitWord = SortWord
typeToSMT _ (TyLitFP e s) = SortFP e s
typeToSMT _ TyLitRational = SortReal
typeToSMT _ (TyLitBV w) = SortBV w
typeToSMT _ TyLitChar = SortChar
typeToSMT _ (TyCon (Name "Bool" _ _ _) _) = SortBool
#if MIN_VERSION_GLASGOW_HASKELL(9,6,0,0)
typeToSMT _ (TyApp (TyCon (Name "List" _ _ _) _) (TyCon (Name "Char" _ _ _) _)) = SortString
typeToSMT tv (TyApp (TyCon (Name "List" _ _ _) _) (TyVar (Id n _)))
    | Just (TyCon (Name "Char" _ _ _) _) <- TV.deepLookupName tv n = SortString
typeToSMT tv (TyApp (TyCon (Name "List" _ _ _) _) t) = adtTypeToSMTSeq tv t
#else
typeToSMT _ (TyApp (TyCon (Name "[]" _ _ _) _) (TyApp (TyCon (Name "Any" md _ _) _) _)) | md == ghcTypesModule = SortString
typeToSMT _ (TyApp (TyCon (Name "[]" _ _ _) _) (TyCon (Name "Char" _ _ _) _)) = SortString
typeToSMT tv (TyApp (TyCon (Name "[]" _ _ _) _) (TyVar (Id n _)))
    | Just (TyCon (Name "Char" _ _ _) _) <- TV.deepLookupName tv n = SortString
typeToSMT tv (TyApp (TyCon (Name "[]" _ _ _) _) t) = adtTypeToSMTSeq tv t
#endif
typeToSMT tv t@(TyApp t1 (TyVar (Id n _))) = case TV.deepLookupName tv n of 
                                                Just t2 -> typeToSMT tv (TyApp t1 t2)
                                                Nothing -> error $ "typeToSMT: TyVarEnv can't find the type: " ++ show t 
typeToSMT tv t | (TyVar (Id n _ ):ts) <- unTyApp t = case TV.deepLookupName tv n of 
                                        Just t1 -> typeToSMT tv . mkTyApp $ t1:ts
                                        Nothing -> ParSort (nameToStr n)
typeToSMT _ (TyCon (Name "Char" _ _ _) _) = SortChar
typeToSMT _ (TyCon (Name "Int" _ _ _) _) = SortInt
typeToSMT _ (TyCon (Name "Integer" _ _ _) _) = SortInt
typeToSMT _ (TyCon (Name "Float" _ _ _) _) = SortFloat
typeToSMT _ (TyCon (Name "Double" _ _ _) _) = SortDouble
typeToSMT tv t | (TyCon n _:ts) <- unTyApp t = ADTSort (nameToStr n) $ map (typeToSMT tv) ts
typeToSMT _ t = error $ "Unsupported type in typeToSMT: " ++ show t

adtTypeToSMTSeq :: TyVarEnv -> Type -> Sort
adtTypeToSMTSeq _ (TyApp (TyCon (Name "Any" md _ _) _) _) | md == ghcTypesModule = SortString
adtTypeToSMTSeq _ (TyApp (TyApp (TyCon (Name "ZonkAny" md _ _) _) _) _) | md == ghcTypesModule = SortString
adtTypeToSMTSeq _ (TyCon (Name "Int" _ _ _) _) = SortSeq SortInt
adtTypeToSMTSeq _ (TyCon (Name "Integer" _ _ _) _) = SortSeq SortInt
adtTypeToSMTSeq _ (TyCon (Name "Float" _ _ _) _) = SortSeq SortFloat
adtTypeToSMTSeq _ (TyCon (Name "Double" _ _ _) _) = SortSeq SortDouble
adtTypeToSMTSeq _ (TyCon (Name "Bool" _ _ _) _) = SortSeq SortBool
adtTypeToSMTSeq tv t | TyCon _ _:_ <- unTyApp t = SortSeq (typeToSMT tv t)
adtTypeToSMTSeq tv (TyVar (Id n _)) | Just t <- TV.deepLookupName tv n = adtTypeToSMTSeq tv t
adtTypeToSMTSeq _ t = error $ "Unsupported type in adtTypeToSMTSeq: " ++ show t

comment :: String -> Builder
comment s = "; " <> TB.string s

assertSoftSolver :: Builder -> Maybe T.Text -> Builder
assertSoftSolver ast Nothing = function1 "assert-soft" ast
assertSoftSolver ast (Just lab) = "(assert-soft " <> ast <> " :id " <> TB.text lab <> ")"

defineFun :: (SMTAST -> Builder) -> String -> [(String, Sort)] -> Sort -> SMTAST -> Builder
defineFun str_seq fn ars ret body =
    "(define-fun " <> (TB.string fn) <> " ("
        <> TB.intercalate " " (map (\(n, s) -> "(" <> TB.string n <> " " <> sortName s <> ")") ars) <> ")"
        <> " " <> sortName ret <> " " <> toSolverAST str_seq body <> ")"

defineFunRec :: (SMTAST -> Builder) -> String -> [(String, Sort)] -> Sort -> SMTAST -> Builder
defineFunRec str_seq fn ars ret body =
    "(define-fun-rec " <> (TB.string fn) <> " ("
        <> TB.intercalate " " (map (\(n, s) -> "(" <> TB.string n <> " " <> sortName s <> ")") ars) <> ")"
        <> " " <> sortName ret <> " " <> toSolverAST str_seq body <> ")"

declareFun :: String -> [Sort] -> Sort -> Builder
declareFun fn ars ret =
    "(declare-fun " <> TB.string fn <> " ("
        <> TB.intercalate " " (map sortName ars) <> ")"
        <> " " <> sortName ret <> ")"

declareDataTypes :: [SMTDataType] -> Builder
declareDataTypes dts =
    let
        to_arg (n, s) = "(" <> TB.string n <> " " <> sortName s <> ")"
        handle_cons (n, cons) = "(" <> TB.string n <> " " <> TB.intercalate " " (map to_arg cons) <> ")"
        handle_datatype dt =
            let
                par = TB.intercalate " " . map TB.string $ dt_tyvars dt
                cons = map handle_cons . dt_constructors $ dt

                (par_str, end_str) = case dt_tyvars dt of
                                        [] -> ("", "")
                                        _ -> ("par (" <> par <> ") (", ")")
            in
            "(" <> par_str <> TB.intercalate " " cons <> ")" <> end_str

        dt_list = TB.intercalate " "
                $ map (\dt -> "(" <> TB.string (dt_name dt) <> " " <> (TB.string . show . length . dt_tyvars $ dt) <> ")") dts
        cons_lists = TB.intercalate " "
                   $  map handle_datatype dts
    in
    "(declare-datatypes (" <> dt_list <> ") (" <> cons_lists <> ")" <> ")"

toSolverText :: (SMTAST -> Builder) -> [SMTHeader] -> Builder
toSolverText str_seq = TB.intercalate "\n" . map go
    where
        go (Assert ast) = function1 "assert" $ toSolverAST str_seq ast
        go (AssertSoft ast lab) = assertSoftSolver (toSolverAST str_seq ast) lab
        go (Minimize ast) = function1 "minimize" $ toSolverAST str_seq ast
        go (DefineFun f ars ret body) = defineFun str_seq f ars ret body
        go (DefineFunRec f ars ret body) = defineFunRec str_seq f ars ret body
        go (DeclareFun f ars ret) = declareFun f ars ret
        go (DeclareDatatypes dts) = declareDataTypes dts
        go (VarDecl n s) = toSolverVarDecl n s
        go (SetLogic lgc) = toSolverSetLogic lgc
        go (Comment c) = comment c

toSolverAST :: (SMTAST -> Builder) -- ^ Handling of String/Seq primitives
            -> SMTAST
            -> Builder
toSolverAST str_seq = go
    where
        go (x :>= y) = function2 ">=" (go x) (go y)
        go (x :> y) = function2 ">" (go x) (go y)
        go (x := y) = function2 "=" (go x) (go y)
        go (x :/= y) = function1 "not" $ function2 "=" (go x) (go y)
        go (x :< y) = function2 "<" (go x) (go y)
        go (x :<= y) = function2 "<=" (go x) (go y)

        go (SmtAnd []) = "true"
        go (SmtAnd [x]) = go x
        go (SmtAnd xs) = functionList "and" $ map (go) xs
        go (SmtOr []) = "false"
        go (SmtOr [x]) = go x
        go (SmtOr xs) =  functionList "or" $ map (go) xs
        go (SmtXor []) = "false"
        go (SmtXor [x]) = go x
        go (SmtXor xs) =  functionList "xor" $ map (go) xs

        go ((:!) x) = function1 "not" $ go x
        go (x :=> y) = function2 "=>" (go x) (go y)
        go (x :<=> y) = function2 "=" (go x) (go y)

        go (x :+ y) = function2 "+" (go x) (go y)
        go (x :- y) = function2 "-" (go x) (go y)
        go (x :* y) = function2 "*" (go x) (go y)
        go (x :/ y) = function2 "/" (go x) (go y)
        go (x :^ y) = function2 "^" (go x) (go y)
        go (x `QuotSMT` y) = function2 "div" (go x) (go y)
        go (x `Modulo` y) = function2 "mod" (go x) (go y)
        go (AbsSMT x) = "(abs " <> go x <> ")"
        go (SqrtSMT x) = "(^ " <> go x <> " 0.5)"
        go (Neg x) = function1 "-" $ go x

        go (x `BVAdd` y) = function2 "bvadd" (go x) (go y)
        go (BVNeg x) = function1 "bvneg" (go x)
        go (x `BVMult` y) = function2 "bvmul" (go x) (go y)
        go (x `Concat` y) = function2 "concat" (go x) (go y)
        go (x `ShiftL` y) = function2 "bvshl" (go x) (go y)
        go (x `ShiftR` y) = function2 "bvlshr" (go x) (go y)

        go (FpSMT x y z) = function3 "fp" (go x) (go y) (go z)
        go (FpNegSMT x) = function1 "fp.neg" (go x)
        go (FpAddSMT x y) = function3 "fp.add" "RNE" (go x) (go y)
        go (FpSubSMT x y) = function3 "fp.sub" "RNE" (go x) (go y)
        go (FpMulSMT x y) = function3 "fp.mul" "RNE" (go x) (go y)
        go (FpDivSMT x y) = function3 "fp.div" "RNE" (go x) (go y)

        go (FpLeqSMT x y) = function2 "fp.leq" (go x) (go y)
        go (FpLtSMT x y) = function2 "fp.lt" (go x) (go y)
        go (FpGeqSMT x y) = function2 "fp.geq" (go x) (go y)
        go (FpGtSMT x y) = function2 "fp.gt" (go x) (go y)
        go (FpEqSMT x y) = function2 "fp.eq" (go x) (go y)

        go (FpIsZero x) = function1 "fp.isZero" (go x)
        go (FpIsNegative x) = function1 "fp.isNegative" (go x)

        go (FpSqrtSMT x) = function2 "fp.sqrt" "RNE" (go x)
        go (TruncZeroSMT x) = function2 "fp.roundToIntegral" "RTZ" (go x)

        go (IsNormalSMT x) = function1 "fp.isNormal" (go x)
        go (IsNaNSMT x) = function1 "fp.isNaN" (go x)
        go (IsInfiniteSMT x) = function1 "fp.isInfinite" (go x)

        go (ArrayConst v indS valS) =
            let
                sort_arr = "(Array " <> TB.intercalate " " (map sortName indS) <> " " <> sortName valS <> ")"
            in
            "((as const " <> sort_arr <> ") " <> (go v) <> ")"

        go (ArraySelect arr ind) =
            function2 "select" (go arr) (go ind)

        go (ArrayStore arr ind val) =
            "(store " <> go arr <> " " <> TB.intercalate " " (map go ind) <> " " <> go val <> ")"

        go (Func n xs) = smtFunc n $ map (go) xs


        go (IntToRealSMT x) = function1 "to_real" $ go x
        go (IntToFPSMT e s x) =
            function2 ("(_ to_fp " <> showText e <> " " <> showText s <> ")") "RNE" . function1 ("(_ int2bv " <> showText (e + s) <> ")") $ go x
        go (FPToFPSMT e s x) = function2 ("(_ to_fp " <> showText e <> " " <> showText s <> ")") "RNE" $ go x

        go (RealToFloat x) = function2 "(_ to_fp 8 24)" "RNE" (function1 "(_ int2bv 32)" $ go x)
        go (RealToDouble x) = function2 "(_ to_fp 11 53)" "RNE" (function1 "(_ int2bv 64)" $ go x)

        go (FloatToIntSMT x) = bvToSignedInt 32 (function2 "(_ fp.to_sbv 32)" "RNE" $ go x)
        go (DoubleToIntSMT x) = bvToSignedInt 64 (function2 "(_ fp.to_sbv 64)" "RNE" $ go x)
        go (BVToNatSMT x) = function1 "bv2nat" (go x)
        go (BVToIntSMT w x) = bvToSignedInt w (go x)
        go (IntToBVSMT w x) = function1 ("(_ int2bv " <> showText w <> ")") (go x)

        go (IteSMT x y z) =
            function3 "ite" (go x) (go y) (go z)

        go (SLet (n, e) body_e) =
            "(let ((" <> TB.string n <> " " <> go e <> "))" <> go body_e <> ")"

        -- Note: arguments flipped because SMTLIB does not have str.>= or str.>
        go (StrGeSMT x y) = function2 "str.<=" (go y) (go x)
        go (StrGtSMT x y) = function2 "str.<" (go y) (go x)

        go (StrLtSMT x y) = function2 "str.<" (go x) (go y)
        go (StrLeSMT x y) = function2 "str.<=" (go x) (go y)

        go (FromInt x) = function1 "str.from_int" $ go x
        go (FromCode chr_) = function1 "str.from_code" (go chr_)
        go (ToCode chr_) = function1 "str.to_code" (go chr_)

        go (VInt i) = if i >= 0 then showText i else "(- " <> showText (abs i) <> ")"
        go (VWord w) = showText w
        go (VFloat f) = convertFloating castFloatToWord32 8 f
        go (VDouble d) = convertFloating castDoubleToWord64 11 d
        go (VReal r) = "(/ " <> showText (numerator r) <> " " <> showText (denominator r) <> ")"
        go (VBitVec b) = "#b" <> foldr (<>) "" (map showText b)
        go (VString s) = "\"" <> TB.string s <> "\""
        go (VChar '"') = "\"\"\"\""
        go (VChar c) | isPrint c = "\"" <> TB.string [c] <> "\""
                            | otherwise = "\"\\u{" <> TB.string (showHex (fromEnum c) "") <> "}\""
        go (VBool b) = if b then "true" else "false"
        go (V n _) = TB.string n
        go (DataSMT n [] Nothing) = TB.string n
        go (DataSMT n [] (Just srt)) = "(as " <> TB.string n <> " " <> sortName srt <> ")"
        go (DataSMT n as Nothing) = "(" <> TB.string n <> " " <> TB.intercalate " " (map go as) <> ")"
        go (DataSMT n as (Just srt)) = "((as " <> TB.string n <> " " <> sortName srt <> ") " <> TB.intercalate " " (map go as) <> ")"
        go (IsConstructorSMT n e) | '|':ns <- n = "(|is-" <> TB.string ns <> " " <> go e <> ")"
                                  | otherwise = "(is-" <> TB.string n <> " " <> go e <> ")"
        go (SelectorSMT n i e) = "(" <> TB.string (selectorName n i) <> " " <> go e <> ")"

        go (Named x n) = "(! " <> go x <> " :named " <> TB.string n <> ")"

        go (ForAll n srt smt) = "(forall ((" <> TB.string n <> " " <> sortName srt <> "))" <> go smt <> ")"

        go (SeqUnitSMT e) = "(seq.unit " <> go e <> ")"

        go pr = str_seq pr

toSolverASTString :: SMTAST -> Builder
toSolverASTString = go
    where
        go (StrAppendSMT xs) = functionList "str.++" (map goBack xs)
        go (StrLenSMT x) = function1 "str.len" $ goBack x
        go (x :!! y) = function2 "str.at" (goBack x) (goBack y)
        go (StrSubstrSMT x y z) = function3 "str.substr" (goBack x) (goBack y) (goBack z)
        go (StrIndexOfSMT x y z) = function3 "str.indexof" (goBack x) (goBack y) (goBack z)
        go (StrContainsSMT x y) = function2 "str.contains" (goBack x) (goBack y)
        go (StrReplaceSMT x y z) = function3 "str.replace" (goBack x) (goBack y) (goBack z)
        go (StrReplaceAllSMT x y z) = function3 "str.replace_all" (goBack x) (goBack y) (goBack z)
        go (StrReplaceReSMT x y z) = function3 "str.replace_re" (goBack x) (goBack y) (goBack z)
        go (StrReplaceReAllSMT x y z) = function3 "str.replace_re_all" (goBack x) (goBack y) (goBack z)
        go (StrPrefixOfSMT x y) = function2 "str.prefixof" (goBack x) (goBack y)
        go (StrSuffixOfSMT x y) = function2 "str.suffixof" (goBack x) (goBack y)
        go (StrReverseSMT x) = function1 "str.rev" (goBack x)
        go (StrUpdateSMT x y z) = function3 "str.update" (goBack x) (goBack y) (goBack z)
        go (SeqNthSMT x y) = function2 "seq.nth" (goBack x) (goBack y)
        go (LambdaSMT [(n, s)] e) =
            "(lambda ((" <> TB.string n <> " " <> sortNameLam s <>  "))" <> go e <> ")"
        go (AppLam e1 e2) = "(" <> go e1 <> " " <> go e2 <> ")"
        go c = toSolverASTRe goBack c

        goBack = toSolverAST toSolverASTString

data UseAtForLam = UseAt | NoAt deriving Eq

toSolverASTSeqZ3 :: SMTAST -> Builder
toSolverASTSeqZ3 = toSolverASTSeq NoAt

toSolverASTSeqCVC5 :: SMTAST -> Builder
toSolverASTSeqCVC5 = toSolverASTSeq UseAt

toSolverASTSeq :: UseAtForLam -> SMTAST -> Builder
toSolverASTSeq use_at = go
    where
        go (StrAppendSMT xs) = functionList "seq.++" (map goBack xs)
        go (StrLenSMT x) = function1 "seq.len" $ goBack x
        go (x :!! y) = function2 "seq.at" (goBack x) (goBack y)
        go (StrSubstrSMT x y z) = function3 "seq.extract" (goBack x) (goBack y) (goBack z)
        go (StrIndexOfSMT x y z) = function3 "seq.indexof" (goBack x) (goBack y) (goBack z)
        go (StrContainsSMT x y) = function2 "seq.contains" (goBack x) (goBack y)
        go (StrReplaceSMT x y z) = function3 "seq.replace" (goBack x) (goBack y) (goBack z)
        go (StrReplaceAllSMT x y z) |  use_at == UseAt = function3 "seq.replace_all" (goBack x) (goBack y) (goBack z)
                                    | otherwise = function3 "str.replace_all" (goBack x) (goBack y) (goBack z)
        -- CVC5 does not support Seq Regexes, so must use str.replace_re/str.replace_re_all
        go (StrReplaceReSMT x y z) = function3 "str.replace_re" (goBack x) (goBack y) (goBack z)
        go (StrReplaceReAllSMT x y z) = function3 "str.replace_re_all" (goBack x) (goBack y) (goBack z)
        go (StrPrefixOfSMT x y) = function2 "seq.prefixof" (goBack x) (goBack y)
        go (StrSuffixOfSMT x y) = function2 "seq.suffixof" (goBack x) (goBack y)
        go (StrReverseSMT x) = function1 "seq.rev" (goBack x)
        go (StrUpdateSMT x y z) = function3 "seq.update" (goBack x) (goBack y) (goBack z)
        go (SeqNthSMT x y) = function2 "seq.nth" (goBack x) (goBack y)
        go (SeqEmptySMT s) = "(as seq.empty (Seq " <> sortName s <> "))"
        go (MapSMT n1 s1 s2 x y) =
            let
                n = case use_at of
                        UseAt -> TB.string $ seqMapName s1 s2
                        NoAt -> "seq.map"
            in
            "(" <> n <> " (lambda ((" <> TB.string n1 <> " " <> sortNameLam s1 <> ")) "
                    <> goBack x <> ") " <> goBack y <> ")"
        go (MapConcatSMT n1 s1 accum_s x y) =
            "(seq.fold_left (lambda ((G2_INTERNAL_acc " <> sortNameLam accum_s <> ") ("
                    <> TB.string n1 <> " " <> sortNameLam s1 <> ")) (seq.++ G2_INTERNAL_acc "
                    <> goBack x <> ")) (as seq.empty " <> sortNameLam accum_s <> ") " <> goBack y <> ")"
        go (MapConcatISMT n1 s1 n2 s2 accum_s x y) =
            "(seq.fold_lefti (lambda ((" <> TB.string n1 <> " " <> sortNameLam s1
                    <> ") (G2_INTERNAL_acc " <> sortNameLam accum_s <> ") ("
                    <> TB.string n2 <> " " <> sortNameLam s2 <> ")) "
                    <> "(seq.++ G2_INTERNAL_acc "<> goBack x <> ")) 0 (as seq.empty " <> sortNameLam accum_s <> ") " <> goBack y <> ")"
        go (FoldLeftSMT n1 s1 n2 s2 x y z) =
            let
                n = case use_at of
                        UseAt -> TB.string $ seqFoldLeftName s1 s2
                        NoAt -> "seq.fold_left"
            in
            "(" <> n <> "(lambda ((" <> TB.string n1 <> " " <> sortNameLam s1 <> ")"
                    <> " (" <> TB.string n2 <> " " <> sortNameLam s2 <> ")) "
                    <> goBack x <> ") " <> goBack y <> " " <> goBack z <> ")"
        go (FoldLeftISMT idx idx_t n1 s1 n2 s2 w x y z) =
            "(seq.fold_lefti (lambda ((" <> TB.string idx <> " " <> sortNameLam idx_t <> ")"
                    <> " (" <> TB.string n1 <> " " <> sortNameLam s1 <> ")"
                    <> " (" <> TB.string n2 <> " " <> sortNameLam s2 <> ")) "
                    <> goBack w <> ") " <> goBack x <> " " <> goBack y <> " " <> goBack z <> ")"
        go (LambdaSMT [(n, s)] e) =
            "(lambda ((" <> TB.string n <> " " <> sortNameLam s <>  "))" <> go e <> ")"
        go (AppLam e1 e2) | use_at == UseAt = "(@ " <> go e1 <> " " <> go e2 <> ")"
                          | otherwise = "(" <> go e1 <> " " <> go e2 <> ")"
        go c = toSolverASTRe goBack c

        goBack = toSolverAST (toSolverASTSeq use_at)

toSolverASTRe :: (SMTAST -> Builder) -> SMTAST -> Builder
toSolverASTRe goBack = go
    where
        go (InReSMT s r) = function2 "str.in_re" (goBack s) (goBack r) 
        go (ToReSMT s) = function1 "str.to_re" $ goBack s
        go ReNoneSMT = "re.none"
        go ReAllSMT = "re.all"
        go ReAllCharSMT = "re.allchar"
        go (ReConcatSMT r1 r2) = function2 "re.++" (goBack r1) (goBack r2)
        go (ReUnionSMT r1 r2) = function2 "re.union" (goBack r1) (goBack r2)
        go (ReInterSMT r1 r2) = function2 "re.inter" (goBack r1) (goBack r2)
        go (ReStarSMT r) = function1 "re.*" $ goBack r
        go (ReRangeSMT s1 s2) = function2 "re.range" (goBack s1) (goBack s2)
        go (ReCompSMT r) = function1 "re.comp" $ goBack r
        go pr = goBack pr

-- | Converts a bit vector to a signed Int.
-- Z3 has a bv2int function, but uses unsigned integers.
-- The bit vector theory:
--      https://smt-lib.org/theories-FixedSizeBitVectors.shtml
-- has a note about converting bit vectors to signed ints:
--   "bv2int, which takes a bitvector b: [0, m) → {0, 1}
--    with 0 < m, and returns an integer in the range [- 2^(m - 1), 2^(m - 1)),
--    and is defined as follows:
--        bv2int(b) := if b(m-1) = 0 then bv2nat(b) else bv2nat(b) - 2^m"
bvToSignedInt :: Int -- ^ Bitvector width
              -> Builder -- ^ Bitvector SMT expression
              -> Builder
bvToSignedInt w smt =
    let
        ext = showText (w - 1)
    in
    function3 "ite" (function2 "=" (function1 ("(_ extract " <> ext <> " " <> ext <> ")") smt) "#b0")
                    (function1 "bv2nat" smt)
                    (function2 "-" (function1 "bv2nat" smt) (showText (2^w :: Integer)))

convertFloating :: (Num b, Bits.FiniteBits b) => (a -> b) -> Int -> a -> Builder
convertFloating conv eb_width f =
    let
        w32 = convertBits $ conv f
        h = case w32 of
                (x:_) -> x
                _ -> error "convertFloating: expected w32 to be non-empty"
        eb = take eb_width $ drop 1 w32
        sb = drop (eb_width + 1) w32
    in
    "(fp #b" <> TB.char h <> " #b" <> TB.string eb <> " #b" <> TB.string sb <> ")"

-- | Convert to a little endian list of bits
convertBits :: (Num b, Bits.FiniteBits b) => b -> String
convertBits b = map (\x -> if x then '1' else '0') . reverse $ map (Bits.testBit b) [0..Bits.finiteBitSize b - 1]

smtFunc :: String -> [Builder] -> Builder
smtFunc n [] = TB.string n
smtFunc n xs = "(" <> TB.string n <> " " <> TB.intercalate " " xs <>  ")"

{-# INLINE showText #-}
showText :: Show a => a -> Builder
showText = TB.string . show

functionList :: Builder -> [Builder] -> Builder
functionList f xs = "(" <> f <> " " <> (TB.intercalate " " xs) <> ")" 

function1 :: Builder -> Builder -> Builder
function1 f a = "(" <> f <> " " <> a <> ")"

{-# INLINE function2 #-}
function2 :: Builder -> Builder -> Builder -> Builder
function2 f a b = "(" <> f <> " " <> a <> " " <> b <> ")"

function3 :: Builder -> Builder -> Builder -> Builder -> Builder
function3 f a b c = "(" <> f <> " " <> a <> " " <> b <> " " <> c <> ")"

toSolverVarDecl :: SMTNameBldr -> Sort -> Builder
toSolverVarDecl n s = "(declare-const " <> n <> " " <> sortName s <> ")"

sortName :: Sort -> Builder
sortName SortInt = "Int"
sortName SortWord = "Int"
sortName SortFloat = "Float32"
sortName SortDouble = "Float64"
sortName (SortFP e s) = "(_ FloatingPoint " <> showText e <> " " <> showText s <> ")"
sortName SortReal = "Real"
sortName (SortBV w) = "(_ BitVec " <> showText w <> ")"
sortName SortString = "String"
sortName (SortSeq s) = "(Seq " <> sortName s <> ")"
sortName SortChar = "String"
sortName SortBool = "Bool"
sortName (SortArray ind val) = "(Array " <> TB.intercalate " " (map sortName ind) <> " " <> sortName val <> ")"
sortName (ADTSort n []) = TB.string n
sortName (ADTSort n xs) = "(" <> TB.string n <> " " <> TB.intercalate " " (map sortName xs) <> ")"
sortName (ParSort n) = TB.string n
sortName (SortFunc xs r) = "(-> " <> TB.intercalate " " (map sortName xs) <> " " <> sortName r <> ")"

sortNameLam :: Sort -> Builder
sortNameLam SortChar = "Unicode"
sortNameLam s = sortName s

toSolverSetLogic :: Logic -> Builder
toSolverSetLogic lgc =
    let
        s = case lgc of
            QF_LIA -> "QF_LIA"
            QF_LRA -> "QF_LRA"
            QF_LIRA -> "QF_LIRA"
            QF_NIA -> "QF_NIA"
            QF_NRA -> "QF_NRA"
            QF_NIRA -> "QF_NIRA"
            QF_UFLIA -> "QF_UFLIA"
            QF_SLIA -> "QF_SLIA"
            HO_ALL -> "HO_ALL"
            _ -> "ALL"
    in
    "(set-logic " <> s <> ")"

-- | Converts an `SMTAST` to an `Expr`.
smtastToExpr :: KnownValues -> TypeEnv -> TyVarEnv -> HM.HashMap Name Type -> Type -> SMTAST -> Expr
smtastToExpr kv tenv _ _ t (VInt i)
    | TyLitInt <- t = Lit $ LitInt i
    | TyLitWord <- t = Lit . LitWord $ fromIntegral i
    | t == tyWord kv = App (mkDCWord kv tenv) (Lit . LitWord $ fromIntegral i)
    | t == tyInteger kv = App (mkDCInteger kv tenv) (Lit $ LitInt i)
    | t == tyInt kv = App (mkDCInt kv tenv) (Lit $ LitInt i)
    | otherwise = Lit $ LitInt i
smtastToExpr _ _ _ _ _ (VWord i) = Lit $ LitWord i
smtastToExpr kv tenv _ _ t (VFloat f)
    | TyLitFloat <- t = Lit $ LitFloat f
    | otherwise = App (mkDCFloat kv tenv) (Lit $ LitFloat f)
smtastToExpr kv tenv _ _ t (VDouble d)
    | TyLitDouble <- t = Lit $ LitDouble d
    | otherwise = App (mkDCDouble kv tenv) (Lit $ LitDouble d)

smtastToExpr _ _ _ _ _ (VReal r) = Lit $ LitRational r
smtastToExpr _ _ _ _ _ (VBitVec bv) = Lit $ LitBV bv
smtastToExpr kv _ _ _ _ (VBool True) = mkTrue kv
smtastToExpr kv _ _ _ _ (VBool False) = mkFalse kv
smtastToExpr _ _ _ _ TyLitChar (VString cs)
    | [c] <- cs = Lit $ LitChar c
    | otherwise = error "smtastToExpr: bad string for char"
smtastToExpr kv tenv _ _ _ (VString cs) = mkG2List kv tenv (tyChar kv) $ map (App (mkDCChar kv tenv) . Lit . LitChar) cs
smtastToExpr _ _ _ _ _ (VChar c) = Lit $ LitChar c
smtastToExpr kv _ _ _ _ (V n s) = Var $ Id (certainStrToName n) (sortToType kv s)
smtastToExpr kv tenv tv_env _ t (SeqEmptySMT _) = App (mkEmpty kv tenv) (Type $ getTypeForList tv_env t)
smtastToExpr kv tenv tv_env arg_tys t (SeqUnitSMT s) = mkApp [ mkCons kv tenv
                                                             , Type $ getTypeForList tv_env t
                                                             , smtastToExpr kv tenv tv_env arg_tys (getTypeForList tv_env t) s
                                                             , App (mkEmpty kv tenv) (Type $ getTypeForList tv_env t) ]
smtastToExpr kv tenv tv_env arg_tys t (StrAppendSMT xs) =
    mkG2List kv tenv (getTypeForList tv_env t) $ map (smtastToExpr kv tenv tv_env arg_tys (getTypeForList tv_env t) . fromUnit) xs
    where
        fromUnit (SeqUnitSMT s) = s
        fromUnit _ = error "fromUnit: unsupported case"
smtastToExpr kv tenv tv_env arg_tys t (DataSMT dc_smt_n as _)
    | let dc_n = certainStrToName dc_smt_n
    
    , TyCon tycon_n _:ts <- unTyApp $ tyVarSubst tv_env t
    , Just dc <- getDataCon tenv tycon_n dc_n =
    let
        named_ty = map idName . leadingTyForAllBindings $ dc_type dc
        named_ty_to_inst = HM.fromList $ zip named_ty ts
        anon_t = anonArgumentTypes $ dc_type dc
        anon_t_inst = replaceTyVars named_ty_to_inst anon_t

        es = zipWith (smtastToExpr kv tenv tv_env arg_tys) anon_t_inst as
    in
    mkApp $ Data dc:map Type ts ++ es
smtastToExpr kv tenv tv_env arg_tys _ (DataSMT dc_smt_n as _)
    | let dc_n = certainStrToName dc_smt_n =
    let
        es = map (smtastToExpr kv tenv tv_env arg_tys TyUnknown) as
    in
    mkApp $ Data (DataCon { dc_name = dc_n, dc_type = TyUnknown, dc_univ_tyvars = [], dc_exist_tyvars = [] }):es

smtastToExpr kv tenv tv_env arg_tys t (LambdaSMT bound body) =
    let
        ts = anonArgumentTypes t
        bound_i = zipWith (\(n, _) at -> Id (certainStrToName n) at) bound ts

        arg_tys' = foldr (\(Id n at) -> HM.insert n at) arg_tys bound_i
    in
    mkLams (zip (repeat TermL) bound_i) $ smtastToExpr kv tenv tv_env arg_tys' t body
smtastToExpr kv tenv tv_env arg_tys t (IteSMT cond br1 br2) =
    let
        ty_bool = tyBool kv
        true_dc = mkDCTrue kv tenv
        false_dc = mkDCFalse kv tenv

        ret_ty = returnType t

        bindee = Id (Name "g2____bindee_smt_ite__" Nothing 0 Nothing) ty_bool

        cond_e = smtastToExpr kv tenv tv_env arg_tys ty_bool cond
        br1_e = smtastToExpr kv tenv tv_env arg_tys ret_ty br1
        br2_e = smtastToExpr kv tenv tv_env arg_tys ret_ty br2

        alts = [ Alt (DataAlt true_dc []) br1_e
               , Alt (DataAlt false_dc []) br2_e ]
    in
    Case cond_e bindee ret_ty alts
smtastToExpr kv tenv tv_env arg_tys t (SLet (bn, ast1) ast2) =
    let bound_e = smtastToExpr kv tenv tv_env arg_tys t ast1 in
    Let
        [(Id (certainStrToName bn) (typeOf tv_env bound_e), bound_e)]
        $ smtastToExpr kv tenv tv_env arg_tys t ast2
smtastToExpr kv tenv tv_env arg_tys _ (smt1 := smt2) =
    let
        e1 = smtastToExpr kv tenv tv_env arg_tys TyUnknown smt1
        e2 = smtastToExpr kv tenv tv_env arg_tys TyUnknown smt2

        e1' = case e2 of
                (Var (Id n _)) | Just TyLitChar <- HM.lookup n arg_tys -> smtastToExpr kv tenv tv_env arg_tys TyLitChar smt1
                _ -> e1
        e2' = case e1 of
                (Var (Id n _)) | Just TyLitChar <- HM.lookup n arg_tys -> smtastToExpr kv tenv tv_env arg_tys TyLitChar smt2
                _ -> e2
    in
    mkApp $ [ Prim Eq TyUnknown, e1', e2']
smtastToExpr kv tenv tv_env arg_tys _ (SmtAnd xs) =
    let ys = map (smtastToExpr kv tenv tv_env arg_tys (tyBool kv)) xs in
    case ys of
        [] -> mkTrue kv
        z:zs -> foldr (\e1 e2 -> mkApp [Prim And TyUnknown, e1, e2]) z zs
smtastToExpr kv tenv tv_env arg_tys _ (SmtOr xs) =
      foldr (\e1 e2 -> mkApp [Prim Or TyUnknown, e1, e2]) (mkFalse kv)
    $ map (smtastToExpr kv tenv tv_env arg_tys (tyBool kv)) xs
smtastToExpr kv tenv tv_env arg_tys t@(TyFun _ _) (ArrayStore arr ind val) =
    let
        arr_e = smtastToExpr kv tenv tv_env arg_tys t arr

        arg_ty = anonArgumentTypes t
        ret_ty = returnType t

        ind_e = zipWith (smtastToExpr kv tenv tv_env arg_tys) arg_ty ind
        val_e = smtastToExpr kv tenv tv_env arg_tys ret_ty val

        bound_i = zipWith (\i -> Id (Name "lam__bound_G2_arr_store" Nothing i Nothing)) [1..] arg_ty

        ite = foldl (\e e' -> mkApp [Prim And TyUnknown, e, e']) (mkTrue kv)
             $ zipWith (\i e -> mkApp [Prim Eq TyUnknown, Var i, e]) bound_i ind_e

        ty_bool = tyBool kv
        true_dc = mkDCTrue kv tenv
        false_dc = mkDCFalse kv tenv
        bindee = Id (Name "g2____bindee_smt_ite__" Nothing 0 Nothing) ty_bool
        body = Case ite 
                    bindee
                    ty_bool    
                    [ Alt (DataAlt true_dc []) val_e
                    , Alt (DataAlt false_dc []) . mkApp $ arr_e:map Var bound_i]
    in
    mkLams (zip (repeat TermL) bound_i) body
smtastToExpr kv tenv tv_env arg_tys t@(TyFun _ _) (ArrayConst v _ _) =
    let
        arg_ty = anonArgumentTypes t
        bound_i = zipWith (\i -> Id (Name "lam__G2_arr_store" Nothing i Nothing)) [1..] arg_ty
    in
    mkLams (zip (repeat TermL) bound_i) $ smtastToExpr kv tenv tv_env arg_tys (returnType t) v

smtastToExpr _ _ tv_env _ t smt =
    error $ "smtastToExpr: Conversion of this SMTAST to an Expr not supported." ++ "\n" ++ show smt ++ "\n" ++ show t ++ "\n" ++ show (tyVarSubst tv_env t)

getTypeForList :: TyVarEnv -> Type -> Type
getTypeForList tv_env (TyApp _ t) = tyVarSubst tv_env t
getTypeForList tv_env t@(TyVar _) = getTypeForList tv_env $ tyVarSubst tv_env t
getTypeForList _ _ = TyUnknown

-- | Converts a `Sort` to an `Type`.
sortToType :: KnownValues -> Sort -> Type
sortToType _ SortInt = TyLitInt
sortToType _ SortWord = TyLitWord
sortToType _ SortFloat = TyLitFloat
sortToType _ SortDouble = TyLitDouble
sortToType _ SortReal = TyLitRational
sortToType _ SortChar = TyLitChar
sortToType _ SortBool = TyCon (Name "Bool" Nothing 0 Nothing) TYPE
sortToType kv SortString = tyString kv
sortToType _ (ParSort "UNKNOWN") = TyUnknown
sortToType _ t = error $ "Conversion of this Sort to a Type not supported." ++ show t

-- | Coverts an `SMTModel` to a `Model`.
modelAsExpr :: KnownValues -> TypeEnv -> TyVarEnv -> HM.HashMap SMTName Type -> SMTModel -> Model
modelAsExpr kv tenv tv_env ty_map = HM.fromList . M.toList . M.mapKeys strToName
                           . M.mapWithKey (\n -> smtastToExpr kv tenv tv_env HM.empty (fromMaybe TyUnknown $ HM.lookup n ty_map))

certainStrToName :: String -> Name
certainStrToName s =
    case maybe_StrToName s of
        Just n -> n
        Nothing -> Name (T.pack $ repExclamation s) Nothing 0 Nothing

repExclamation :: String -> String
repExclamation = map (\c -> if c == '!' then '_' else c)
