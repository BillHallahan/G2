{-# LANGUAGE FlexibleContexts, MultiWayIf, OverloadedStrings, TupleSections #-}

module G2.Lib.Printers ( PrettyGuide
                       , mkPrettyGuide
                       , updatePrettyGuide
                       , updatePGValAndTypeNames
                       , updatePGValNames
                       , updatePGTypeNames

                       , printName

                       , printHaskell
                       , printHaskellDirty
                       , printHaskellDirtyPG
                       , printHaskellPG
                       , mkUnsugaredExprHaskell
                       , mkDirtyExprHaskell
                       , mkTypeHaskell
                       , mkTypeHaskellPG
                       , mkTypeHaskellDictArrows
                       , pprExecStateStr
                       , printFuncCall

                       , PrettyTrack
                       , defPrettyTrack
                       , prettyState
                       , prettyEEnv
                       , prettyTypeEnv
                       , prettyPathConds
                       , prettyNonRedPaths
                       , prettyFuncConstraints

                       , prettyGuideStr
                       , prettyGuideNumsStr

                       , TypePrinting(..)
                       , EnvOrdering(..)
                       , TyLamPrinting(..)
                       , setTypePrinting
                       , setPrintUnique
                       , updateQualMods
                       , setStrictCase
                       , setEnvOrdering
                       , setTyLamPrinting

                       , setLogTypeClasses
                       , setLogInternalName

                       , inlinePretty) where

import G2.Language.Expr
import qualified G2.Language.ExprEnv as E
import G2.Language.Families
import G2.Language.KnownValues
import G2.Language.MutVarEnv
import G2.Language.Naming
import qualified G2.Language.PathConds as PC
import G2.Language.TypeClasses
import G2.Language.Typing
import G2.Language.Stack
import G2.Language.Syntax
import G2.Language.Support
import Data.Char
import Data.List as L
import qualified Data.Foldable as F
import qualified Data.HashMap.Strict as HM
import qualified Data.HashSet as HS
import qualified Data.Text as T
import Text.Read
import qualified G2.Language.TyVarEnv as TV
import qualified G2.Language.PolyArgMap as PM

data Clean = Cleaned | Dirty deriving Eq

mkIdHaskell :: PrettyGuide -> Id -> T.Text
mkIdHaskell pg (Id n t) | t == TYPE || type_printing pg == LaxTypes = mkNameHaskell pg n
                        | otherwise = "(" <> mkNameHaskell pg n <> " :: " <> mkTypeHaskellPG pg t <> ")"

printName :: PrettyGuide -> Name -> T.Text
printName = mkNameHaskell

mkNameHaskell :: PrettyGuide -> Name -> T.Text
mkNameHaskell pg n
    | Just s <- lookupPG n pg = s
    | print_unq pg = nameOcc n <> "''" <> T.pack (show $ nameUnique n)
    | otherwise = nameOcc n

mkUnsugaredExprHaskell :: State t -> Expr -> T.Text
mkUnsugaredExprHaskell (State {known_values = kv, type_classes = tc, tyvar_env = tvnv }) =
    mkExprHaskell Cleaned (mkPrettyGuide ()) . modifyMaybe (mkCleanExprHaskell' tvnv kv tc)

printHaskell :: State t -> Expr -> T.Text
printHaskell = mkCleanExprHaskell (mkPrettyGuide ())

printHaskellDirty :: Expr -> T.Text
printHaskellDirty = mkExprHaskell Dirty (mkPrettyGuide ())

printHaskellDirtyPG :: PrettyGuide -> Expr -> T.Text
printHaskellDirtyPG = mkExprHaskell Dirty

printHaskellPG :: PrettyGuide -> State t -> Expr -> T.Text
printHaskellPG = mkCleanExprHaskell

mkCleanExprHaskell :: PrettyGuide -> State t -> Expr -> T.Text
mkCleanExprHaskell pg (State {known_values = kv,type_classes = tc, tyvar_env = tvnv }) = 
    mkExprHaskell Cleaned pg . modifyMaybe (mkCleanExprHaskell' tvnv kv tc)

mkCleanExprHaskell' :: TV.TyVarEnv -> KnownValues -> TypeClasses -> Expr -> Maybe Expr
mkCleanExprHaskell' tv kv tc e
    | m_e@(Just _) <- pushWrapperInCase e = m_e

    -- If we have a case branching on literals, it needs to be branching on wrapped literals
    -- Some messiness here: mkCleanExprHaskell' is repeatedly run until it hits a fix point.
    -- We change the return type of the case to ensure that we do not loop on doing this modification forever.
    | Case scrut i t as@(Alt (LitAlt _) _:_) <- e
    , not (isTyUnknown t) = Just $ Case (elimPrimLits scrut) i TyUnknown as

    | Case scrut i t [a] <- e = Case scrut i t . (:[]) <$> elimPrimDC a
    
    | (App e' e'') <- e
    , t <- typeOf tv e'
    , isTypeClass tc t = Just e''

    | (App e' e'') <- e
    , t <- typeOf tv e''
    , isTypeClass tc t = Just e'

    | (App e' e'') <- e
    , isTypeClass tc (returnType (typeOf tv e'') ) = Just e'

    | (App e' e'') <- e
    , TyCon n _:_ <- unTyApp $ typeOf tv e''
    , n == tyIP kv = Just e'

    | (App e' e'') <- e
    , Coercion _ <- e'' = Just e'

    | App e' (Type _) <- e = Just e'

    | otherwise = Nothing
    where
        isTyUnknown TyUnknown = True
        isTyUnknown _ = False

-- | Avoid printing unwrapping of literal wrappers
elimPrimDC :: Alt -> Maybe Alt
elimPrimDC (Alt (DataAlt dc@(DataCon (Name n _ _ _) t utyvar etyvar) is) e)
    | n == "I#" || n == "W#" || n == "F#" || n == "D#" || n == "Z#" || n == "C#" =
                        Just $ Alt (DataAlt (DataCon (Name "" Nothing 0 Nothing) t utyvar etyvar) is) (insertLitDC dc e)
elimPrimDC _ = Nothing

insertLitDC :: DataCon -> Expr -> Expr 
insertLitDC dc (App (App (Prim p t) (Var i)) (Lit l)) = App (App (Prim p t) (Var i)) (App (Data dc) (Lit l)) 
insertLitDC dc e = modifyChildren (insertLitDC dc) e

elimPrimLits :: Expr -> Expr
elimPrimLits e@(App (Data _) (Lit _)) = e
elimPrimLits l@(Lit _) = App (Data (DataCon (Name "I#" Nothing 0 Nothing) TyUnknown [] [])) l
elimPrimLits e = modifyChildren elimPrimLits e

pushWrapperInCase :: Expr -> Maybe Expr
pushWrapperInCase (App dc@(Data (DataCon (Name n _ _ _) _ _ _)) (Case e i t as))
    | n == "I#" || n == "W#" || n == "F#" || n == "D#" || n == "Z#" || n == "C#" =
        Just . Case e i t $ map (\(Alt am am_e) -> Alt am (App dc am_e)) as
pushWrapperInCase _ = Nothing

mkDirtyExprHaskell :: PrettyGuide -> Expr -> T.Text
mkDirtyExprHaskell = mkExprHaskell Dirty

mkExprHaskell :: Clean -> PrettyGuide -> Expr -> T.Text
mkExprHaskell = mkExprHaskell' 0

mkExprHaskell' :: Int -> Clean -> PrettyGuide -> Expr -> T.Text
mkExprHaskell' off_init cleaned pg ex = mkExprHaskell'' off_init ex
    where
        isCleaned = cleaned == Cleaned

        mkExprHaskell'' :: Int -- ^ How much should a new line be indented?
                       -> Expr
                       -> T.Text
        mkExprHaskell'' _ (Var ids) = mkIdHaskell pg ids
        mkExprHaskell'' _ (Lit c) = mkLitHaskell UseHash c
        mkExprHaskell'' _ (Prim p _) = if isCleaned then mkPrimHaskellNoDistFloat pg p else mkPrimHaskell pg p
        mkExprHaskell'' off (Lam u ids e) | u == TypeL, ty_lam_printing pg == OmitTyLam = mkExprHaskell'' off e
            | otherwise = "(\\" <> mkIdHaskell pg ids <> " -> " <> mkExprHaskell'' off e <> ")"
        mkExprHaskell'' off a@(App ea@(App e1 e2) e3)
            | Data (DataCon n _ _ _) <- appCenter a
            , isTuple n
            , isCleaned = printTuple pg a
            | Data (DataCon n _ _ _) <- appCenter a
            , isPrimTuple n
            , isCleaned = printPrimTuple pg a

            | Data (DataCon n1 _ _ _) <- e1
            , nameOcc n1 == ":"
            , isCleaned =
                if isChar e2 then printString pg a else printList off pg a

            | isInfixable pg e1
            , isCleaned =
                let
                    e2P = if isApp e2 then "(" <> mkExprHaskell'' off e2 <> ")" else mkExprHaskell'' off e2
                    e3P = if isApp e3 then "(" <> mkExprHaskell'' off e3 <> ")" else mkExprHaskell'' off e3
                in
                e2P <> " " <> mkExprHaskell'' off e1 <> " " <> e3P

            | App _ _ <- e3 = mkExprHaskell'' off ea <> " (" <> mkExprHaskell'' off e3 <> ")"
            | otherwise = mkExprHaskell'' off ea <> " " <> parenWrap e3 (mkExprHaskell'' off e3)

        mkExprHaskell'' off (App e1 ea@(App _ _)) = parenWrap e1 (mkExprHaskell'' off e1) <> " (" <> mkExprHaskell'' off ea <> ")"
        mkExprHaskell'' _ (App (Data (DataCon (Name n _ _ _) _ _ _)) (Lit l)) 
            | n == "I#" || n == "W#" || n == "F#" || n == "D#" || n == "Z#" || n == "C#" = mkLitHaskell NoHash l
        mkExprHaskell'' off (App e1 e2) =
            parenWrap e1 (mkExprHaskell'' off e1) <> " " <> parenWrap e2 (mkExprHaskell'' off e2)
        mkExprHaskell'' _ (Data d) = mkDataConHaskell pg d
        mkExprHaskell'' off (Case e bndr t ae) =
            let case_ty = if type_printing pg == LaxTypes
                                then ""
                                else " ret = (" <> mkTypeHaskellPG pg t <> ")" in
               "case " <> parenWrap e (mkExprHaskell'' off e) <> " of" <> case_ty <> "\n" 
            <> T.intercalate "\n" (map (mkAltHaskell (off + 2) cleaned pg bndr) ae)
        mkExprHaskell'' _ (Type t) =
            let
                wrap (TyFun _ _) s = "(" <> s <> ")"
                wrap (TyApp _ _) s = "(" <> s <> ")"
                wrap _ s = s
            in
            "@" <> wrap t (mkTypeHaskellPG pg t)
        mkExprHaskell'' off (Cast e (t1 :~ t2)) =
            let
                e_str = mkExprHaskell'' off e
                t1_str = mkTypeHaskellPG pg t1
                t2_str = mkTypeHaskellPG pg t2
            in
            "((coerce (" <> e_str <> " :: " <> t1_str <> ")) :: " <> t2_str <> ")"
        mkExprHaskell'' _ (Coercion (t1 :~ t2)) =
            let
                t1_str = mkTypeHaskellPG pg t1
                t2_str = mkTypeHaskellPG pg t2
            in
            "(" <> t1_str <> " :~ " <> t2_str <> ")"
        mkExprHaskell'' off (Let binds e) =
            let
                binds' = T.intercalate ("\n" <> offset (off + 2))
                       $ map (\(i, be) -> mkIdHaskell pg i <> " = " <> mkExprHaskell'' (off + 2) be) binds 
            in
            "let\n" <> offset (off + 2) <> binds' <> " in " <> mkExprHaskell'' off e
        mkExprHaskell'' off (Tick nl e) = "TICK[" <> printTickish pg nl <> "]{" <> mkExprHaskell'' off e <> "}"
        mkExprHaskell'' off (Assume m_fc e1 e2) =
            let
                print_fc = maybe "" (\fc -> "(" <> printFuncCallPG pg fc <> ") ") m_fc
            in
            "assume " <> print_fc
                <> "(" <> mkExprHaskell'' off e1
                <> ") (" <> mkExprHaskell'' off e2 <> ")"
        mkExprHaskell'' off (Assert m_fc e1 e2) =
            let
                print_fc = maybe "" (\fc -> "(" <> printFuncCallPG pg fc <> ") ") m_fc
            in
            "assert " <> print_fc
                <> "(" <> mkExprHaskell'' off e1
                <> ") (" <> mkExprHaskell'' off e2 <> ")"
        mkExprHaskell'' off (NonDet es) =
            let
                print_es = map (mkExprHaskell'' off) es
            in
            T.intercalate ("\n" <> offset off <> "[NonDet]\n") print_es 
        mkExprHaskell'' _ (SymGen SLog t) = "(symgen log " <> mkTypeHaskellPG pg t <> ")"
        mkExprHaskell'' _ (SymGen SNoLog t) = "(symgen no_log " <> mkTypeHaskellPG pg t <> ")"

        parenWrap :: Expr -> T.Text -> T.Text
        parenWrap (Case _ _ _ _) s = "(" <> s <> ")"
        parenWrap (Let _ _) s = "(" <> s <> ")"
        parenWrap (Tick _ e) s = parenWrap e s
        parenWrap _ s = s

mkAltHaskell :: Int -> Clean -> PrettyGuide -> Id -> Alt -> T.Text
mkAltHaskell off cleaned pg i_bndr@(Id bndr_name _) (Alt am e) =
    let
        needs_bndr = bndr_name `elem` names e
    in
    offset off <> mkAltMatchHaskell (if needs_bndr then Just i_bndr else Nothing) am <> " -> " <> mkExprHaskell' off cleaned pg e
    where
        mkAltMatchHaskell :: Maybe Id -> AltMatch -> T.Text
        mkAltMatchHaskell m_bndr (DataAlt dc@(DataCon n _ _ _) ids) | isTuple n =
            let
                pr_am = printTuple pg $ mkApp (Data dc:map Var ids)
            in
            case m_bndr of
                Just bndr | not (L.null ids) -> mkIdHaskell pg bndr <> "@" <> pr_am <> ""
                          | otherwise -> mkIdHaskell pg bndr
                Nothing -> pr_am
        mkAltMatchHaskell m_bndr (DataAlt dc@(DataCon n _ _ _) [id1, id2]) | isInfixableName n =
            let
                pr_am = mkIdHaskell pg id1 <> " " <> mkDataConHaskell pg dc <> " " <> mkIdHaskell pg id2
            in
            case m_bndr of
                Just bndr -> mkIdHaskell pg bndr <> "@(" <> pr_am <> ")" 
                Nothing -> pr_am
        mkAltMatchHaskell m_bndr (DataAlt dc ids)
            | strict_case pg
            , nameOcc (dcName dc) == ""
            , [i] <- ids =
                case m_bndr of
                    Just bndr -> "!" <> mkIdHaskell pg bndr <> "@(" <> mkIdHaskell pg i <> ")"
                    Nothing -> "!" <> mkIdHaskell pg i
            | otherwise =
            let
                pr_am = mkDataConHaskell pg dc <> " " <> T.intercalate " "  (map (mkIdHaskell pg) ids)
            in
            case m_bndr of
                Just bndr -> mkIdHaskell pg bndr <> "@(" <> pr_am <> ")"
                Nothing -> pr_am
        mkAltMatchHaskell m_bndr (LitAlt l) =
            case m_bndr of
                Just bndr -> mkIdHaskell pg bndr <> "@" <> mkLitHaskell NoHash l
                Nothing -> mkLitHaskell NoHash l
        mkAltMatchHaskell (Just bndr) Default | strict_case pg = "!" <> mkIdHaskell pg bndr
                                              | otherwise = mkIdHaskell pg bndr
        mkAltMatchHaskell _ Default | strict_case pg = "!_"
                                    | otherwise = "_"

mkDataConHaskell :: PrettyGuide -> DataCon -> T.Text
-- Special casing for Data.Map in the modified base
mkDataConHaskell _ (DataCon (Name "Assocs" _ _ _) _ _ _) = "fromList"
mkDataConHaskell _ (DataCon (Name ":%" _ _ _) _ _ _) = "%"
mkDataConHaskell pg (DataCon n _ _ _) = mkNameHaskell pg n

offset :: Int -> T.Text
offset i = duplicate "   " i

printList :: Int -> PrettyGuide -> Expr -> T.Text
printList off pg a =
    let (strs, b) = printList' off pg a
    in case b of
        False -> "(" <> T.intercalate ":" strs <> ")"
        _ -> "[" <> T.intercalate ", " strs <> "]"

printList' :: Int -> PrettyGuide -> Expr -> ([T.Text], Bool)
printList' off pg (App (App e1 e) e') | Data (DataCon n1 _ _ _) <- e1
                                      , nameOcc n1 == ":" =
    let (strs, b) = printList' off pg e'
    in (wrapParen e (mkExprHaskell' off Cleaned pg e):strs, b)
printList' off pg e | Data (DataCon n _ _ _) <- appCenter e
                    , nameOcc n == "[]" = ([], True)
                    | otherwise = ([wrapParen e (mkExprHaskell' off Cleaned pg e)], False)

wrapParen :: Expr -> T.Text -> T.Text
wrapParen (Case _ _ _ _) s = "(" <> s <> ")"
wrapParen _ s = s

printString :: PrettyGuide -> Expr -> T.Text
printString pg a =
    let
        maybe_str = printString' a
    in case maybe_str of
        Just str ->
            -- T.Text cannot represent certain unicode Char's that are valid in Strings and that might
            -- be returned from the SMT solver.  This means we must do the initial conversion of non-printable
            -- Char's via Haskell Strings, and only convert into Text later.
            T.pack $ 
                if all isPrint str then "\"" <> concatMap addEscapeStr str <> "\""
                else ("[" <> intercalate ", " (map stringToEnum $ str) <> "]")
        Nothing -> printList 0 pg a
    where
        stringToEnum c
            | isPrint c = "\'" <> addEscapeChar c <> "\'"
            | otherwise = "toEnum " ++ show (ord c)

        addEscapeStr '"' = "\\\""
        addEscapeStr '\\' = "\\\\"
        addEscapeStr c = [c]

        addEscapeChar '\'' = "\\'"
        addEscapeChar '\\' = "\\\\"
        addEscapeChar c = [c]

printString' :: Expr -> Maybe String
printString' (App (App _ (App _ (Lit (LitChar c)))) e') =
    case printString' e' of
        Nothing -> Nothing
        Just str -> Just (c:str)
printString' e | Data (DataCon n _ _ _) <- appCenter e
               , nameOcc n == "[]" = Just ""
               | otherwise = Nothing

isTuple :: Name -> Bool
isTuple (Name n _ _ _) = fmap fst (T.uncons n) == Just '(' && fmap snd (T.unsnoc n) == Just ')'
                     && T.all (\c -> c == '(' || c == ')' || c == ',') n

isPrimTuple :: Name -> Bool
isPrimTuple (Name n _ _ _) = fmap fst (T.uncons n) == Just '(' && fmap snd (T.unsnoc n) == Just ')'
                     && T.all (\c -> c == '(' || c == ')' || c == ',' || c == '#') n
                     && T.any (\c -> c == '#') n

printTuple :: PrettyGuide -> Expr -> T.Text
printTuple pg a = "(" <> T.intercalate ", " (reverse $ printTuple' pg a) <> ")"

printPrimTuple :: PrettyGuide -> Expr -> T.Text
printPrimTuple pg a = "(#" <> T.intercalate ", " (reverse $ printTuple' pg a) <> "#)"

printTuple' :: PrettyGuide -> Expr -> [T.Text]
printTuple' pg (App e e') = mkExprHaskell Cleaned pg e':printTuple' pg e
printTuple' _ _ = []

isInfixable :: PrettyGuide -> Expr -> Bool
isInfixable _ (Var (Id n _)) = isInfixableName n
isInfixable _ (Data (DataCon n _ _ _)) = isInfixableName n
isInfixable pg (Prim p _) = not . T.any isAlphaNum $ mkPrimHaskellNoDistFloat pg p
isInfixable _ _ = False

isInfixableName :: Name -> Bool
isInfixableName = not . T.any isAlphaNum . nameOcc

isChar :: Expr -> Bool
isChar (App (Data (DataCon { dc_name = Name "C#" _ _ _ })) (Lit (LitChar _))) = True
isChar _ = False

data UseHash = UseHash | NoHash deriving Eq

mkLitHaskell :: UseHash -> Lit -> T.Text
mkLitHaskell use = lit
    where
        hs = if use == UseHash then "#" else ""

        lit (LitInt i) = T.pack $ if i < 0 then "(" <> show i <> hs <> ")" else show i <> hs
        lit (LitInteger i) = T.pack $ if i < 0 then "(" <> show i <> hs <> ")" else show i <> hs
        lit (LitWord w) = T.pack $ show w <> hs
        lit (LitFloat r) = mkFloat (T.pack hs) r
        lit (LitDouble r) = mkFloat (T.pack (hs ++ hs)) r
        lit (LitRational r) = "(" <> T.pack (show r) <> ")"
        lit (LitBV bv) = "#b" <> T.concat (map (T.pack . show) bv)
        lit (LitChar c) | c == '\\' = T.pack "\'\\\\\'"
                        | c == '\'' = T.pack "\'\\\'\'"
                        | isPrint c = T.pack ['\'', c, '\'']
                        | otherwise = "(chr " <> T.pack (show $ ord c) <> ")"
        lit (LitString s) = "\"" <> T.pack s <> "\""

mkFloat :: (Show n, RealFloat n) => T.Text -> n -> T.Text
mkFloat hs r | isNaN r = "(0" <> hs <> " / 0" <> hs <> ")"
             | r == 1 / 0 = "(1" <> hs <> " / 0" <> hs <> ")" -- Infinity
             | r == -1 / 0 = "(-1" <> hs <> " / 0" <> hs <> ")" -- Negative Infinity
             | otherwise = "(" <> T.pack (show r) <> hs <> ")"

mkPrimHaskell :: PrettyGuide -> Primitive -> T.Text
mkPrimHaskell pg = pr
    where
        pr Ge = ">="
        pr Gt = ">"
        pr Eq = "=="
        pr Neq = "/="
        pr Lt = "<"
        pr Le = "<="
        pr And = "&&"
        pr Or = "||"
        pr Xor = "xor"
        pr Not = "not"
        pr Plus = "+"
        pr Minus = "-"
        pr Mult = "*"
        pr Div = "/"
        pr DivInt = "/"
        pr Quot = "quot"
        pr Mod = "mod"
        pr Rem = "rem"
        pr Negate = "-"
        pr Abs = "abs"

        pr Sqrt = "sqrt"
        pr Exp = "exp"

        pr AddBV = "bv.+"
        pr MinusBV = "bv.-"
        pr MultBV = "bv.*"
        pr ConcatBV = "concatBV"
        pr ShiftLBV = "shiftL"
        pr ShiftRBV = "shiftL"

        pr Fp = "fp"
        pr DecodeFloat = "fp.decodeFloat"
        pr EncodeFloat = "fp.encodeFloat"
        pr FpNeg = "fp.-"
        pr FpAdd = "fp.+"
        pr FpSub = "fp.-"
        pr FpMul = "fp.*"
        pr FpDiv = "fp./"
        pr FpLeq = "fp.<="
        pr FpLt = "fp.<"
        pr FpGeq = "fp.>="
        pr FpGt = "fp.>"
        pr FpEq = "fp.=="
        pr FpNeq = "fp./="

        pr FpSqrt = "fp.sqrt"
        pr TruncZero = "fp.truncZero"
        pr DecimalPart = "fp.decimalPart"

        pr IsDenormalized = "isDenormalized#"
        pr FpIsNegativeZero = "isNegativeZero#"
        pr IsNaN = "isNaN#"
        pr IsInfinite = "isInfinite#"

        pr DataToTag = "prim_dataToTag#"
        pr TagToEnum = "prim_tagToEnum#"


        pr IntToFloat = "fromIntegral"
        pr IntToDouble = "fromIntegral"
        pr (IntToFP e s) = "(int_to_fp " <> T.pack (show e) <> " " <> T.pack (show s) <> ")"
        pr IntToRational = "fromIntegral"
        pr RationalToFloat = "fromRational"
        pr RationalToDouble = "fromRational"
        pr FloatToDouble = "float2Double"
        pr DoubleToFloat = "double2Float"
        pr (FPToFP e s) = "(fp_to_fp " <> T.pack (show e) <> " " <> T.pack (show s) <> ")"
        pr ToInteger = "toInteger"
        pr (BVToInt w) = "(bvToInt " <> T.pack (show w) <> ")"
        pr BVToNat = "bvToNat"
        pr (IntToBV w) = "(intToBV " <> T.pack (show w) <> ")"

        pr Raise = "raise#"
        pr Catch = "catch#"

        pr StrGt = "str.>"
        pr StrGe = "str.>="
        pr StrLt = "str.<"
        pr StrLe = "str.<="
        pr StrLen = "str.len"
        pr StrAppend = "str.append"
        pr StrAt = "str.at"
        pr StrSubstr = "str.substr"
        pr StrIndexOf = "str.indexof"
        pr StrContains = "str.contains"
        pr StrReplace = "str.replace"
        pr StrReplaceAll = "str.replace_all"
        pr StrReplaceRe = "str.replace_re"
        pr StrReplaceReAll = "str.replace_re_all"
        pr StrPrefixOf = "str.prefixof"
        pr StrSuffixOf = "str.suffixof"
        pr StrReverse = "str.reverse"
        pr StrUpdate = "str.update"

        pr SeqNth = "seq.nth"

        pr Chr = "chr"
        pr OrdChar = "ord"

        pr WGenCat = "wgencat"

        pr Map = "seq.map"
        -- Note that these two primitives are not SMT constructs,
        -- we build them out of folds
        pr MapConcat = "MapConcat"
        pr MapConcatI = "MapConcatI"
        pr FoldLeft = "seq.fold_left"
        pr FoldLeftI = "seq.fold_lefti"

        pr InRe = "str.in_re"
        pr ToRe = "str.to_re"
        pr ReNone = "re.none"
        pr ReAll = "re.all"
        pr ReAllChar = "re.allchar"
        pr ReConcat = "re.++"
        pr ReUnion = "re.union"
        pr ReInter = "re.inter"
        pr ReStar = "re.*"
        pr ReRange = "re.range"
        pr ReComp = "re.comp"

        pr SeqUnit = "Unit"

        pr (Handle n) = "(Handle " <> mkNameHaskell pg n <> ")"
        pr HandleGetPos = "handle_getPos"
        pr HandleSetPos = "handle_setPos"
        pr HandlePutChar = "handle_putChar"

        pr IntToString = "intToString"

        pr (MutVar m) = "(MutVar " <> mkNameHaskell pg m <> ")"
        pr NewMutVar = "newMutVar##"
        pr ReadMutVar = "readMutVar##"
        pr WriteMutVar = "writeMutVar##"

        pr (IsConstructor dc) = "isConstructor-" <> mkDataConHaskell pg dc
        pr (Selector dc i) = "Selector-" <> mkDataConHaskell pg dc <> "-" <> T.pack (show i)

        pr ToInt = "toInt"

        pr Error = "error"
        pr Undefined = "undefined"
        pr Implies = "pr_implies"
        pr Iff = "pr_iff"
        pr Ite = "pr_ite"

        pr IsSMTRep = "isSMTRep"
        pr EvalsToSMTRep = "evalsToSMTRep"

        pr (TypeIndex _) = "typeIndex"
        pr Force = "force"

        pr (UninterpFunc i) = "(uninterpFunc " <> mkNameHaskell pg i <> ")"

        pr ForAllBoundPr = "forall_bound"

        pr UnspecifiedOutput = "?"

        pr (BuildLitTable) = "buildLitTable#"

mkPrimHaskellNoDistFloat :: PrettyGuide -> Primitive -> T.Text
mkPrimHaskellNoDistFloat pg = pr
    where
        pr FpNeg = "-"
        pr FpAdd = "+"
        pr FpSub = "-"
        pr FpMul = "*"
        pr FpDiv = "/"
        pr FpLeq = "<="
        pr FpLt = "<"
        pr FpGeq = ">="
        pr FpGt = ">"
        pr FpEq = "=="
        pr FpNeq = "/="
        pr FpSqrt = "sqrt"
        pr p = mkPrimHaskell pg p

mkTypeHaskell :: Type -> T.Text
mkTypeHaskell = mkTypeHaskellPG (mkPrettyGuide ())

mkTypeHaskellPG :: PrettyGuide -> Type -> T.Text
mkTypeHaskellPG pg = mkTypeHaskellPG' pg Nothing

mkTypeHaskellDictArrows :: PrettyGuide -> TypeClasses -> Type -> T.Text
mkTypeHaskellDictArrows pg tc = mkTypeHaskellPG' pg (Just tc)

mkTypeHaskellPG' :: PrettyGuide -> Maybe TypeClasses -> Type -> T.Text
mkTypeHaskellPG' pg m_tc = go
    where
        go (TyVar i) = mkIdHaskell pg i
        go TyLitInt = "Int#"
        go TyLitWord = "Word#"
        go TyLitFloat = "Float#"
        go TyLitDouble = "Double#"
        go (TyLitFP e s) = "(FP#" <> T.pack (show e) <> " " <> T.pack (show s) <> ")"
        go TyLitRational = "Rational#"
        go (TyLitBV w) = "BV# " <> T.pack (show w)
        go TyLitChar = "Char#"
        go TyLitString = "String#"
        go (TyFun t1 t2)
            | isTyFun t1 = "(" <> go t1 <> ") -> " <> go t2
            | Just _ <- m_tc
            , TyCon n _:_<- unTyApp t1
            , nameOcc n == "IP" = "HasCallStack => " <> go t2
            | Just tc <- m_tc
            , isTypeClass tc t1 = go t1 <> " => " <> go t2
            | otherwise = go t1 <> " -> " <> go t2
        go (TyCon n _) | nameOcc n == "List"
                                    , nameModule n == Just "GHC.Types" = "[]"
                                    | nameOcc n == "Unit"
                                    , nameModule n == Just "GHC.Tuple" || nameModule n == Just "GHC.Tuple.Prim" = "()"
                                    | ("Tuple", k_str) <- T.splitAt 5 (nameOcc n)
                                    , nameModule n == Just "GHC.Tuple" || nameModule n == Just "GHC.Tuple.Prim"
                                    , Just k <- readMaybe (T.unpack k_str) = "(" <> T.pack (replicate (k - 1) ',') <> ")"
                                    | Just (c, _) <- T.uncons (nameOcc n)
                                    , not (isAlphaNum c) = "(" <> mkNameHaskell pg n <> ")"
                                    | otherwise = mkNameHaskell pg n
        go ty_app@(TyApp _ _)
            | ts <- unTyApp ty_app =
                let
                    mw t@(TyFun _ _) = "(" <> go t <> ")"
                    mw t = go t
                in
                "(" <> T.intercalate " " (map mw ts) <> ")"
        go (TyForAll i t) = "forall " <> mkIdHaskell pg i <> " . " <> go t
        go TyBottom = "Bottom"
        go TYPE = "Type"
        go (TyUnknown) = "Unknown"



duplicate :: T.Text -> Int -> T.Text
duplicate _ 0 = ""
duplicate s n = s <> duplicate s (n - 1)

printTickish :: PrettyGuide -> Tickish -> T.Text
printTickish _ (Breakpoint sp) = printLoc (start sp) <> " - " <> printLoc (end sp)
printTickish _ (HpcTick i m) = "(hpc " <> T.pack (show i) <> " " <> m <> ")" 
printTickish pg (NamedLoc n) = mkNameHaskell pg n
printTickish pg (FCTick fc) = "(fctick " <> printFuncCallPG pg fc <> ")" 

printLoc :: Loc -> T.Text
printLoc (Loc ln cl fl) = "(line " <> T.pack (show ln) <> " column " <> T.pack (show cl) <> " in " <>  T.pack fl <> ")" 

-------------------------------------------------------------------------------

type PrettyTrack t = PrettyGuide -> t -> T.Text

defPrettyTrack :: Show t => PrettyTrack t
defPrettyTrack _ = T.pack . show

prettyState :: PrettyGuide -> PrettyTrack t -> State t -> T.Text
prettyState pg pretty_track s =
    let
        typclasses = [ "----- [Typeclasses] ---------------------"
                     , pretty_tc
                     ]
        internal_names = [ "----- [Pretty] ---------------------"
                         , pretty_names
                         ]
    in
    T.intercalate "\n" $
        [ ">>>>> [State] >>>>>>>>>>>>>>>>>>>>>"
        , "----- [Code] ----------------------"
        , pretty_curr_expr
        , "----- [Stack] ----------------------"
        , pretty_stack
        , "----- [Env] -----------------------"
        , pretty_eenv
        , "----- [Paths] -----------------------"
        , pretty_paths
        , "----- [Non Red Paths] ---------------------"
        , pretty_non_red_paths
        , "----- [Focused] ---------------------"
        , prettyFocus pg (focused s)
        , "----- [Sym Function Constraints] ---------------------"
        , pretty_sym_func_cons
        , "----- [Solving Sym Function Constraints] ---------------------"
        , pretty_solving_sym_func
        , "----- [Handles] ---------------------"
        , pretty_handles
        , "----- [MutVars Env] ---------------------"
        , pretty_mutvars
        , "----- [Types] ---------------------"
        , pretty_tenv
        , "----- [TyVars] ---------------------"
        , pretty_tyvar_env
        , "----- [PolyArgMap] -----------------"
        , pretty_pargm
        ]
        <>
        (if include_typeclasses pg then typclasses else [])
        <>
        [
          "----- [Families] ---------------------"
        , pretty_fams
        , "----- [True Assert] ---------------------"
        , T.pack (show (true_assert s))
        , "----- [Assert FC] ---------------------"
        , pretty_assert_fcs
        , "----- [Tags] ---------------------"
        , pretty_tags
        , "----- [Tracker] ---------------------"
        , pretty_track pg (track s)
        , "----- [HPC] ---------------------"
        , pretty_hpc_ticks
        , "----- [Lit Table Stack] ---------------------"
        , pretty_lit_table_stack
        , "----- [Lit Tables] ---------------------"
        , pretty_lit_tables
        , "----- [Reached FC] ---------------------"
        , pretty_fc_ticks
        ]
        <>
        if include_internal_names pg then internal_names else []
    where
        pretty_curr_expr = prettyCurrExpr pg (curr_expr s)
        pretty_stack = prettyExecStack pg (exec_stack s)
        pretty_eenv = prettyEEnv (tyvar_env s) pg (curr_expr s) (exec_stack s) (expr_env s)
        pretty_paths = prettyPathConds pg (path_conds s)
        pretty_non_red_paths = prettyNonRedPaths pg $ non_red_path_conds s
        pretty_sym_func_cons = prettyFuncConstraints pg $ sym_func_constraints s
        pretty_solving_sym_func = prettyFCStatus pg $ solving_sym_func_constraints s
        pretty_handles = prettyHandles pg $ handles s
        pretty_mutvars = prettyMutVars pg . HM.map mv_val_id $ mutvar_env s
        pretty_tenv = prettyTypeEnv (tyvar_env s) pg (type_env s)
        pretty_pargm = prettyPolyArgMap (poly_arg_map s) pg
        pretty_tyvar_env = prettyTypeVarEnv pg (tyvar_env s)
        pretty_tc = prettyTypeClasses pg (type_classes s)
        pretty_fams = prettyFamilies pg (families s)
        pretty_assert_fcs = maybe "None" (printFuncCallPG pg) (assert_ids s)
        pretty_tags = T.intercalate ", " . map (mkNameHaskell pg) $ HS.toList (tags s)
        pretty_hpc_ticks = T.pack $ show (reached_hpc s)
        pretty_lit_table_stack = prettyLitTableStack pg $ lit_table_stack s
        pretty_lit_tables = prettyLitTables pg $ lit_tables s
        pretty_fc_ticks = T.intercalate "\n" $ map (printFuncCallPG pg) (reached_fc_ticks s)
        pretty_names = prettyGuideStr pg

prettyCurrExpr :: PrettyGuide -> CurrExpr -> T.Text
prettyCurrExpr pg (CurrExpr er e) =
    let
        e_str = mkDirtyExprHaskell pg e
    in
    case er of
        Evaluate -> "evaluate: " <> e_str
        Return -> "return: " <> e_str

prettyStack :: PrettyGuide -> (PrettyGuide -> a -> T.Text) -> Stack a -> T.Text
prettyStack pg f = T.intercalate "\n" . map (f pg) . toList

prettyExecStack :: PrettyGuide -> Stack Frame -> T.Text
prettyExecStack pg = prettyStack pg prettyFrame

prettyLitTableStack :: PrettyGuide -> Stack LitTable -> T.Text
prettyLitTableStack pg = prettyStack pg prettyLitTable

prettyFrame :: PrettyGuide -> Frame -> T.Text
prettyFrame pg (CaseFrame i _ as) =
    "case frame: bindee:" <> mkIdHaskell pg i <> "\n" <> T.intercalate "\n" (map (mkAltHaskell 1 Dirty pg i) as)
prettyFrame pg (ApplyFrame e) = "apply frame: " <> mkDirtyExprHaskell pg e
prettyFrame pg (UpdateFrame n) = "update frame: " <> mkNameHaskell pg n
prettyFrame pg (CastFrame (t1 :~ t2)) = "cast frame: " <> mkTypeHaskellPG pg t1 <> " ~ " <> mkTypeHaskellPG pg t2
prettyFrame pg (CatchFrame e) = "catch frame: " <> mkDirtyExprHaskell pg e
prettyFrame pg (CurrExprFrame act ce) = "curr_expr frame: " <> prettyCEAction pg act <> " " <> prettyCurrExpr pg ce
prettyFrame pg (AssumeFrame e) = "assume frame: " <> mkDirtyExprHaskell pg e
prettyFrame pg (AssertFrame m_fc e) =
    let
        fc = case m_fc of
                  Just fc_ -> "(from call " <> printFuncCallPG pg fc_ <> ")"
                  Nothing -> ""
    in
    "assert frame: " <> fc <> mkDirtyExprHaskell pg e
prettyFrame pg (LitTableFrame ltc up) = header <> update_str <> ":\n" <> printLiteralTableCond pg ltc
    where
        header = "literal table frame, updating = "
        update_str = (T.pack $ show up)

printLiteralTableCond :: PrettyGuide -> LitTableCond -> T.Text
printLiteralTableCond pg ltc
    | (Exploring pc) <- ltc = "exploring " <> prettyPathConds pg (PC.fromList pc)
    | (Diff sd pc) <- ltc = prettyStateDiff pg sd <> "\nold conds to put back:\n"
                                <> prettyPathConds pg pc <> "---\n"
    | (StartedBuilding n) <- ltc = "started building " <> mkNameHaskell pg n

prettyStateDiff :: PrettyGuide -> StateDiff -> T.Text
prettyStateDiff pg (SD { new_conc_entries = nce
                       , new_sym_entries = nse
                       , new_path_conds = pc
                       , concretized = concIds
                       , new_true_assert = nta
                       , new_assert_ids = nai
                       , new_curr_expr = n_curre
                       , new_conc_types = nct
                       , new_sym_types = nst
                       , new_mut_vars = nmv }) =
    T.intercalate "\n"
        [ "--- state diff: "
        , "  concrete entries -> " <> T.intercalate ", " (map prettyConc nce)
        , "  symbolic entries -> " <> T.intercalate ", " (map (mkIdHaskell pg) nse)
        , "  new path conds -> " <> T.intercalate ", " (map (prettyPathCond pg) pc)
        , "  concretized -> " <> T.intercalate ", " (map (mkIdHaskell pg) concIds)
        , "  true assert -> " <> T.pack (show nta)
        , "  assert ids -> " <> maybe "Nothing" (printFuncCallPG pg) nai
        , "  curr expr -> " <> prettyCurrExpr pg n_curre
        , "  new conc types -> " <> T.intercalate ", " (map prettyConcType nct)
        , "  new sym types -> " <> T.intercalate ", " (map (mkIdHaskell pg) nst)
        , "  new mut vars -> " <> T.intercalate ", " (map prettyMutVar nmv)
        , "---"
        ]
    where
        prettyConc (n, e) = mkNameHaskell pg n <> " = " <> mkDirtyExprHaskell pg e
        prettyConcType (n, t) = mkNameHaskell pg n <> " = " <> mkTypeHaskellPG pg t
        prettyMutVar (n, i, orig) = "(" <> mkNameHaskell pg n <> ", " <> mkIdHaskell pg i <> ", " <> T.pack (show orig) <> ")"

prettyLitTable :: PrettyGuide -> LitTable -> T.Text
prettyLitTable pg (LitTable { lt_arg = lta, lt_rec_funs = ltf, lt_mapping = ltm
                            , lt_errored = lte, lt_init_pcs = lip, lt_partial = ltp
                            , lt_ret_ty = lrt })
    | L.null ltm = header <> "empty literal table"
    | otherwise =
        header <> (T.intercalate "\n----------------\n"
                       (map (\(conds, e) -> prettyPathConds pg (PC.fromList conds) <> "\n->\n" <> mkDirtyExprHaskell pg e)
                        ltm))
        <> "\n-- end lit table --"
    where
        sym_id = T.intercalate " " $ map (mkIdHaskell pg) lta
        fun_exps = map (mkDirtyExprHaskell pg) $ HS.toList ltf
        header = "-- start lit table --\n"
                     <> "symbolic ids: " <> sym_id <> "\n"
                     <> "function return type: " <> mkTypeHaskellPG pg lrt <> "\n"
                     <> "evaluated recursive function expr set:\n" <> (T.pack $ show fun_exps) <> "\n"
                     <> "error found: " <> (T.pack $ show lte) <> "\n"
                     <> "partial table: " <> (T.pack $ show ltp) <> "\n"
                     <> "initial path conds: " <> prettyPathConds pg lip <> "\n"
                     <> "mapping:\n"

prettyLitTables :: PrettyGuide -> HM.HashMap Name LitTable -> T.Text
prettyLitTables pg lts = T.concat (map pair $ HM.toList lts)
    where
        pair (n, lt) = "table name: " <> mkNameHaskell pg n <> "\n" <> prettyLitTable pg lt <> "\n"

prettyCEAction :: PrettyGuide -> CEAction -> T.Text
prettyCEAction pg (EnsureEq e) = "EnsureEq " <> mkDirtyExprHaskell pg e
prettyCEAction pg (UpdateSolvingFCs fc_stat) = "UpdateSolving " <> prettyFCStatus pg fc_stat
prettyCEAction _ DiscardIfNoError = "DiscardIfNoError"
prettyCEAction _ DisableForcingVar = "DisableForcingVar"
prettyCEAction _ NoAction = "NoAction"

prettyEEnv :: TV.TyVarEnv -> PrettyGuide -> CurrExpr -> Stack Frame -> ExprEnv -> T.Text
prettyEEnv tv pg@(PG {env_ordering=e_ord}) cexpr estack eenv = T.intercalate "\n\n"
                   . map (uncurry printFunc)
                   . (case e_ord of Ordered -> reorder
                                    Unordered -> id)
                   . E.toList $ eenv
    where
        printFunc n e = mkNameHaskell pg n <> " :: " <> mkTypeHaskellPG pg (concOrSymType tv eenv e)
                            <> "\n" <> mkNameHaskell pg n <> " = " <> printConcOrSym pg e
        reorder :: [(Name, E.ConcOrSym)] -> [(Name, E.ConcOrSym)]
        reorder el = let
                        ce_names = HS.fromList . F.toList . names $ cexpr
                        es_names = HS.fromList . F.toList . names $ estack
                    in
                     L.filter (\(x, _) -> HS.member x ce_names) el
                  ++ L.filter (\(x, _) -> HS.member x es_names && not (HS.member x ce_names)) el
                  ++ L.filter (\(x, _) -> not (HS.member x ce_names) && not (HS.member x es_names)) el

printConcOrSym :: PrettyGuide -> E.ConcOrSym -> T.Text
printConcOrSym pg (E.Conc e) = mkDirtyExprHaskell pg e
printConcOrSym pg (E.Sym (Id _ t)) = "symbolic " <> mkTypeHaskellPG pg t

concOrSymType :: TV.TyVarEnv -> ExprEnv -> E.ConcOrSym -> Type
concOrSymType tvnv _ (E.Conc e) = typeOf tvnv e
concOrSymType _ _ (E.Sym (Id _ t)) = t

prettyPathConds :: PrettyGuide -> PathConds -> T.Text
prettyPathConds pg = T.intercalate "\n" . map (prettyPathCond pg) . PC.toList

prettyPathCond :: PrettyGuide -> PathCond -> T.Text
prettyPathCond pg (ExtCond e b) =
    if b then mkDirtyExprHaskell pg e else "not (" <> mkDirtyExprHaskell pg e <> ")"
prettyPathCond pg (SoftPC pc) =
    "soft (" <> prettyPathCond pg pc <> ")"
prettyPathCond pg (MinimizePC e) =
    "minimize (" <> mkDirtyExprHaskell pg e <> ")"
prettyPathCond pg (AssumePC i l pc) =
    let
        pc' = map PC.unhashedPC $ HS.toList pc
    in
    mkIdHaskell pg i <> " = " <> T.pack (show l) <> "=> (" <> T.intercalate "\nand " (map (prettyPathCond pg) pc') <> ")"

prettyNonRedPaths :: PrettyGuide -> NonRedPathConds -> T.Text
prettyNonRedPaths pg nrpc =
    "unique = " <> (T.pack . show $ getNRPCUnique nrpc)
    <>
    "\n"
    <>
    (T.intercalate "\n"
    . map (\(NRPC focus e1 e2) -> mkDirtyExprHaskell pg e1 <> " == "
                            <> mkDirtyExprHaskell pg e2 <> "\t"
                            <> prettyFocus pg focus)
    $ toListNRPC nrpc)

prettyFuncConstraints :: PrettyGuide -> FuncConstraints -> T.Text
prettyFuncConstraints pg = T.intercalate "\n---\n" . map goFuncRec . toListFC
    where
        goFuncRec (fn, fc) = T.intercalate "\n" (map (goFuncCons fn) fc)

        goFuncCons f fc =
            let
                pretty_precond = T.intercalate " , " $ map (mkDirtyExprHaskell pg) (fc_preconds fc)
                pretty_func_call = mkDirtyExprHaskell pg (mkApp $ Var (Id f TyUnknown):fc_args fc)
                pretty_ret = mkDirtyExprHaskell pg (fc_ret fc)

                call_and_ret = pretty_func_call <> " = " <> pretty_ret
            in
            case L.null $ fc_preconds fc of
                True -> call_and_ret
                False -> pretty_precond <> " => " <> call_and_ret

prettyFCStatus :: PrettyGuide -> FCStatus -> T.Text
prettyFCStatus _ InitialRun = "Initial Run"
prettyFCStatus pg (SolvingFCs is_lits) =
    "Solving FCs " <> 
        T.intercalate " "
            (map (\(i, l) -> "(" <> mkIdHaskell pg i <> " = " <> mkLitHaskell UseHash l <> ")") is_lits)
prettyFCStatus _ SolvedFCs = "Solved FCs"

prettyFocus :: PrettyGuide -> Focus -> T.Text
prettyFocus _ Focused = "focused"
prettyFocus pg (Unfocused n) = "unfocused " <> printName pg n

prettyHandles :: PrettyGuide -> HM.HashMap Name Handle -> T.Text
prettyHandles pg = T.intercalate "\n" . map (\(n, h) -> printName pg n
                                                <> "\tfilepath = " <> T.pack (h_filepath h)
                                                <> "\tstart = " <> printName pg (idName (h_start h))
                                                <> "\tpos = " <> printName pg (idName (h_pos h))
                                                <> "\tstatus = " <> T.pack (show (h_status h))) . HM.toList

prettyMutVars :: PrettyGuide -> HM.HashMap Name Id -> T.Text
prettyMutVars pg = T.intercalate "\n" . map (\(n, i) -> printName pg n <> " , " <> mkIdHaskell pg i) . HM.toList

prettyTypeEnv :: TV.TyVarEnv -> PrettyGuide -> TypeEnv -> T.Text
prettyTypeEnv tv pg = T.intercalate "\n" . map (uncurry (prettyADT tv pg)) . HM.toList

prettyADT :: TV.TyVarEnv -> PrettyGuide -> Name -> AlgDataTy -> T.Text
prettyADT tv pg n DataTyCon { bound_ids = bids, data_cons = dcs } =
    "data " <> mkNameHaskell pg n <> " "
            <> T.intercalate " " (map (mkIdHaskell pg) bids)
            <> " = " <> T.intercalate " | " (map (prettyDCWithType tv pg) dcs)
prettyADT tv pg n NewTyCon { bound_ids = bids, data_con = dc } =
    "newtype " <> mkNameHaskell pg n <> " "
               <> T.intercalate " " (map (mkIdHaskell pg) bids)
               <> " = " <> prettyDCWithType tv pg dc
prettyADT _ pg n TypeSynonym { bound_ids = bids, synonym_of = t } =
    "type " <> mkNameHaskell pg n <> " "
            <> T.intercalate " " (map (mkIdHaskell pg) bids)
            <> " = " <> mkTypeHaskellPG pg t

prettyDCWithType :: TV.TyVarEnv ->  PrettyGuide -> DataCon -> T.Text
prettyDCWithType tv pg dc = mkDataConHaskell pg dc <> " :: " <> mkTypeHaskellPG pg (typeOf tv dc)

prettyTypeVarEnv :: PrettyGuide -> TV.TyVarEnv -> T.Text
prettyTypeVarEnv pg = T.intercalate "\n"
                    . map (\(n, t) -> mkNameHaskell pg n <> " -> " <> prettyTyConcOrSym t)
                    . concatMap (\(ns, t) -> map (,t) ns)
                    . TV.toListConcOrSym
    where
        prettyTyConcOrSym (TV.TyConc t) = mkTypeHaskellPG pg t
        prettyTyConcOrSym (TV.TySym i) = "symbolic " <> mkIdHaskell pg i

prettyPolyArgMap :: PM.PolyArgMap -> PrettyGuide -> T.Text
prettyPolyArgMap pargm pg = "-- Arg_Map --\n" `T.append` T.intercalate "\n" (map entryText (fst . PM.toLists $ pargm)) `T.append` 
        "\n-- Run_to_Env --\n" `T.append` runToEnvText (snd . PM.toLists $ pargm)
            where
                entryText :: (Name, [(Name, Name, Maybe Type)]) -> T.Text
                entryText (n, sets) = mkNameHaskell pg n <> " -> " <> setText sets
                setText :: [(Name, Name, Maybe Type)] -> T.Text
                setText hm = "{" <> T.intercalate ", " (map lrText hm) <> "}"
                lrText :: (Name, Name, Maybe Type) -> T.Text
                lrText (l, r, mt) = "[" <> mkNameHaskell pg l <> " -> " <> mkNameHaskell pg r <> "] : " 
                    <> maybe "Val" (\t -> "Func" <> mkTypeHaskell t) mt
                runToEnvText :: [(Name, Name)] -> T.Text
                runToEnvText = T.intercalate "\n" . map (\(rTv, eTv) -> 
                    mkNameHaskell pg rTv <> " -> " <> mkNameHaskell pg eTv)

prettyTypeClasses :: PrettyGuide -> TypeClasses -> T.Text
prettyTypeClasses pg = T.intercalate "\n" . map (\(n, tc) -> mkNameHaskell pg n <> " = " <> prettyClass pg tc) . HM.toList . toMap

prettyClass :: PrettyGuide -> Class -> T.Text
prettyClass pg cls =
    let
        sc = T.intercalate ", " $ map (\(t, i) -> mkTypeHaskellPG pg t <> " " <> mkIdHaskell pg i) (superclasses cls)
        ti = T.intercalate " " . map (mkIdHaskell pg) $ typ_ids cls
        ins = T.intercalate "\n\t\t" $ map (\(t, i) -> mkTypeHaskellPG pg t <> " " <> mkIdHaskell pg i) (insts cls)
    in
       "\n\tsuper_classes = " <> sc
    <> "\n\ttype_ids = " <> ti
    <> "\n\tinsts = " <> ins

prettyFamilies :: PrettyGuide -> Families -> T.Text
prettyFamilies pg = T.intercalate "\n"
                  . concatMap (\(n, Family { axioms = axs }) -> map (prettyAxiom pg n) axs)
                  . HM.toList

prettyAxiom :: PrettyGuide -> Name -> Axiom -> T.Text
prettyAxiom pg n (Axiom { lhs_types = lhs, rhs_type = rhs }) =
    mkNameHaskell pg n <> " " <> T.intercalate " " (map (mkTypeHaskellPG pg) lhs) <> " = " <> mkTypeHaskellPG pg rhs

prettyTypeClasses :: PrettyGuide -> TypeClasses -> T.Text
prettyTypeClasses pg = T.intercalate "\n" . map (\(n, tc) -> mkNameHaskell pg n <> " = " <> prettyClass pg tc) . HM.toList . toMap

prettyClass :: PrettyGuide -> Class -> T.Text
prettyClass pg cls =
    let
        sc = T.intercalate ", " $ map (\(t, i) -> mkTypeHaskellPG pg t <> " " <> mkIdHaskell pg i) (superclasses cls)
        ti = T.intercalate " " . map (mkIdHaskell pg) $ typ_ids cls
        ins = T.intercalate "\n\t\t" $ map (\(t, i) -> mkTypeHaskellPG pg t <> " " <> mkIdHaskell pg i) (insts cls)
    in
       "\n\tsuper_classes = " <> sc
    <> "\n\ttype_ids = " <> ti
    <> "\n\tinsts = " <> ins

-------------------------------------------------------------------------------

injNewLine :: [String] -> String
injNewLine strs = intercalate "\n" strs

-- | More raw version of state dumps.
pprExecStateStr :: Show t => State t -> Bindings -> String
pprExecStateStr ex_state b = injNewLine acc_strs
  where
    eenv_str = pprExecEEnvStr (expr_env ex_state)
    tenv_str = pprTEnvStr (type_env ex_state)
    estk_str = pprExecStackStr (exec_stack ex_state)
    code_str = pprExecCodeStr (curr_expr ex_state)
    names_str = pprExecNamesStr (name_gen b)
    input_str = pprInputIdsStr (E.symbolicIds . expr_env $ ex_state)
    paths_str = pprPathsStr (PC.toList $ path_conds ex_state)
    pargm_str = pprPolyArgMapStr (poly_arg_map ex_state)
    non_red_paths_str = injNewLine (map show . toListNRPC $ non_red_path_conds ex_state)
    tc_str = pprTCStr (type_classes ex_state)
    cleaned_str = pprCleanedNamesStr (cleaned_names b)
    model_str = pprModelStr (model ex_state)
    rules_str = intercalate "\n" $ map show (zip ([0..] :: [Integer]) $ rules ex_state)
    track_str = show (track ex_state)
    acc_strs = [ ">>>>> [State] >>>>>>>>>>>>>>>>>>>>>"
               , "----- [Code] ----------------------"
               , code_str
               , "----- [Stack] ---------------------"
               , estk_str
               , "----- [Env] -----------------------"
               , eenv_str
               , "----- [TEnv] -----------------------"
               , tenv_str
               , "----- [Names] ---------------------"
               , names_str
               , "----- [Input Ids] -----------------"
               , input_str
               , "----- [Paths] ---------------------"
               , paths_str
               , "----- [Non Red Paths] ---------------------"
               , non_red_paths_str
               , "----- [PolyArgMap] ----------------"
               , pargm_str 
               , "----- [True Assert] ---------------------"
               , "True Assert = " ++ show (true_assert ex_state)
               , "----- [Assert Ids] ---------------------"
               , show (assert_ids ex_state)
               , "----- [TypeClasses] ---------------------"
               , tc_str
               , "----- [Cleaned] -------------------"
               , cleaned_str
               , "----- [Model] -------------------"
               , model_str
               , "----- [Track] -------------------"
               , track_str
               , "----- [Rules] -------------------"
               , rules_str
               , "<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<" 
               ]

pprExecEEnvStr :: E.ExprEnv -> String
pprExecEEnvStr eenv = injNewLine kv_strs
  where
    kv_strs = map (show) $ E.toList eenv

pprTEnvStr :: TypeEnv -> String
pprTEnvStr tenv = injNewLine kv_strs
  where
    kv_strs = map show $ HM.toList tenv

pprModelStr :: Model -> String
pprModelStr m = injNewLine kv_strs
  where
    kv_strs = map show $ HM.toList m

pprExecStackStr :: Stack Frame -> String
pprExecStackStr stk = injNewLine frame_strs
  where
    frame_strs = map pprExecFrameStr $ toList stk

pprExecFrameStr :: Frame -> String
pprExecFrameStr frame = show frame

pprExecCodeStr :: CurrExpr -> String
pprExecCodeStr code = show code

pprExecNamesStr :: NameGen -> String
pprExecNamesStr _ = ""

pprPathsStr :: [PathCond] -> String
pprPathsStr paths = injNewLine cond_strs
  where
    cond_strs = map pprPathCondStr paths

pprPolyArgMapStr :: PM.PolyArgMap -> String
pprPolyArgMapStr pargm = "-- Arg_Map --\n" ++ concatMap (\(k, ents) -> show k ++ " -> " ++ showEntry ents) (fst . PM.toLists $ pargm)
        ++ "\n-- Run_to_Env --\n" ++ concatMap (\(k, v) -> show k ++ " -> " ++ show v) (snd . PM.toLists $ pargm)
    where
    showEntry :: [(Name, Name, Maybe Type)]-> String
    showEntry hm = T.unpack $ T.intercalate ", " (map (T.pack . show) hm)

pprTCStr :: TypeClasses -> String
pprTCStr tc = injNewLine cond_strs
  where
    cond_strs = map show $ HM.toList $ toMap tc

pprInputIdsStr :: InputIds -> String
pprInputIdsStr i = injNewLine id_strs
  where
    id_strs = map show i

pprPathCondStr :: PathCond -> String
pprPathCondStr = show

pprCleanedNamesStr :: CleanedNames -> String
pprCleanedNamesStr = injNewLine . map show . HM.toList

printFuncCall :: FuncCall -> T.Text
printFuncCall = printFuncCallPG (mkPrettyGuide ())

printFuncCallPG :: PrettyGuide -> FuncCall -> T.Text
printFuncCallPG pg (FuncCall { funcName = f, arguments = ars, returns = r}) =
    let
        call_str fn = mkDirtyExprHaskell pg . foldl (\a a' -> App a a') (Var (Id fn TyUnknown)) $ ars
        r_str = mkDirtyExprHaskell pg r
    in
    "(" <> call_str f <> " " <> r_str <> ")"

-------------------------------------------------------------------------------
-- Pretty Guide
-------------------------------------------------------------------------------

data TypePrinting = LaxTypes | AggressiveTypes deriving Eq

data EnvOrdering = Unordered | Ordered deriving Eq

data TyLamPrinting = ShowTyLam | OmitTyLam deriving Eq

-- | See Note [PrettyGuide AssignedLvl]
data AssignedLvl = TypeLvl | ValLvl | BothLvl deriving (Eq, Show)

unionLvl :: AssignedLvl -> AssignedLvl -> AssignedLvl
unionLvl TypeLvl TypeLvl = TypeLvl
unionLvl ValLvl ValLvl = ValLvl
unionLvl _ _ = BothLvl

data PrintInfo = PI { assigned_lvl :: !AssignedLvl, print_num :: !Int }

-- | Maps G2 `Name`s to printable `String`s uniquely and consistently
-- (two `Name`s will not map to the same `String`, unless one `Name` is on the
-- type level and one is on the value level.  Further, on a per `PrettyGuide`
-- basis the same `Name` will always map to the same `String`.)
-- The `PrettyGuide` will only work on `Name`s it "knows" about.
-- It "knows" about names in the `Named` value it is passed in it's creation
-- (via `mkPrettyGuide`) and all `Name`s that it is passed via `updatePrettyGuide`.
data PrettyGuide = PG { pg_assigned :: !(HM.HashMap Name T.Text) -- ^ Mapping of G2 `Name`s to printable `T.Text`
                      , pg_nums :: !(HM.HashMap T.Text PrintInfo) -- ^ Tracking information to ensure distinct
                                                                        -- name assignments. For a given text X, the Int
                                                                        -- is the greatest Int I such that  X'I has been used
                                                                        -- as a printable name.
                                                                        -- See also Note [PrettyGuide AssignedLvl].
                      , print_unq :: Bool -- ^ Toggle whether to print uniques when a name has not been assigned

                      , qual_mods :: HS.HashSet T.Text
                      , strict_case :: Bool -- ^ Should we ensure that case expressions are strictly evaluated?
                      , type_printing :: TypePrinting -- ^ How detailed should the type information we print be?
                      , env_ordering :: EnvOrdering -- ^ Should the environment be ordered?
                      , ty_lam_printing :: TyLamPrinting -- ^ Should type-level lambdas be printed?

                      , include_typeclasses :: Bool -- ^ Should typclasses be printed in log files?
                      , include_internal_names :: Bool -- ^ Should internal names be printed in log files?
                      }

-- Note [PrettyGuide AssignedLvl]
-- Consider the following code:
--
-- @ data X = X
--   f :: X -> X
--   f X = X
-- @
--
-- The name `X` is bound as both the name of a type (at the type level) and the name of a
-- data constructor (at the value level.)  When pretty printing- especially for the purpose
-- of showing output to the user, or running validation (G2.Translation.ValidateState)
-- we want/need to be able to print both names as `X`, rather than one as `X` and one as i.e. `X'1`.
--
-- To enable this the PrettyGuide keeps track of whether a specific name has been assigned on
-- only the value level, on only the type level or (potentially) on both levels.
-- The first type a name is assigned on a specific level, it is not given any disambiguating num-tick ('#).
-- This enables the name `X` to be used for exactly one value, and exactly one type.

-- | Creates a `PrettyGuide` with mappings for all `Name`s in the `Named` argument.
-- Does not draw any distinction between type level and value level names.
mkPrettyGuide :: Named a => a -> PrettyGuide
mkPrettyGuide = foldr insertPG (PG { pg_assigned = HM.empty
                                   , pg_nums = HM.empty
                                   , print_unq = False

                                   , qual_mods = HS.empty
                                   , strict_case = False
                                   , type_printing = LaxTypes
                                   , env_ordering = Unordered
                                   , ty_lam_printing = ShowTyLam
                                   , include_typeclasses = True
                                   , include_internal_names = True }) . names

-- | Update the `PrettyGuide` with mappings for all `Name`s in the `Named` argument.
-- Does not draw any distinction between type level and value level names.
updatePrettyGuide :: Named a => a -> PrettyGuide -> PrettyGuide
updatePrettyGuide ns pg = foldr insertPG pg $ names ns

updatePGValAndTypeNames :: (ASTContainer a Expr, ASTContainer a Type) => a -> PrettyGuide -> PrettyGuide
updatePGValAndTypeNames e = updatePGValNames e . updatePGTypeNames e

-- | Update the `PrettyGuide` with mappings for all Expr `Name`s in the `Named` argument.
updatePGValNames :: ASTContainer a Expr => a -> PrettyGuide -> PrettyGuide
updatePGValNames e pg = foldr (insertPGLvl ValLvl) pg $ exprNames e

-- | Update the `PrettyGuide` with mappings for all Type `Name`s in the `Named` argument.
updatePGTypeNames :: ASTContainer a Type => a -> PrettyGuide -> PrettyGuide
updatePGTypeNames e pg = foldr (insertPGLvl TypeLvl) pg $ typeNames e

setPrintUnique :: Bool -> PrettyGuide -> PrettyGuide
setPrintUnique b pg = pg { print_unq = b }

updateQualMods :: T.Text -> PrettyGuide -> PrettyGuide
updateQualMods m pg@(PG { qual_mods = qm }) = pg { qual_mods = HS.insert m qm }

setStrictCase :: Bool -> PrettyGuide -> PrettyGuide
setStrictCase b pg = pg { strict_case = b }

setLogTypeClasses :: Bool -> PrettyGuide -> PrettyGuide
setLogTypeClasses b pg = pg { include_typeclasses = b }

setLogInternalName :: Bool -> PrettyGuide -> PrettyGuide
setLogInternalName b pg = pg { include_internal_names = b }

insertPG :: Name -> PrettyGuide -> PrettyGuide
insertPG = insertPGLvl BothLvl

insertPGLvl :: AssignedLvl -> Name -> PrettyGuide -> PrettyGuide
insertPGLvl lvl n pg@(PG { pg_assigned = as, pg_nums = nms })
    | not (HM.member n as) =
        let
            n' = if | Just m <- nameModule n
                    , m `HS.member` qual_mods pg -> m <> "." <> nameOcc n
                    | otherwise -> nameOcc n
        in
        case HM.lookup n' nms of
            Just (PI { assigned_lvl = curr_lvl, print_num = i }) | lvl == curr_lvl || lvl == BothLvl || curr_lvl == BothLvl ->
                let  j = i + 1 in
                pg { pg_assigned = HM.insert n (n' <> "'" <> T.pack (show j)) as
                   , pg_nums = HM.insert n' (PI { assigned_lvl = lvl `unionLvl` curr_lvl, print_num = j }) nms }
            _ ->
                pg { pg_assigned = HM.insert n n' as
                   , pg_nums = HM.insert n' (PI { assigned_lvl = lvl, print_num = 1 }) nms }
    | otherwise = pg

lookupPG :: Name -> PrettyGuide -> Maybe T.Text
lookupPG n = HM.lookup n . pg_assigned

setTypePrinting :: TypePrinting -> PrettyGuide -> PrettyGuide
setTypePrinting tp p = p {type_printing = tp}

setEnvOrdering :: EnvOrdering -> PrettyGuide -> PrettyGuide
setEnvOrdering eo p = p {env_ordering = eo}

setTyLamPrinting :: TyLamPrinting -> PrettyGuide -> PrettyGuide
setTyLamPrinting tlp p = p {ty_lam_printing = tlp}

-- | Print `pg_assigned`. Exposes internal of the `PrettyGuide` to aid in debugging.
prettyGuideStr :: PrettyGuide -> T.Text
prettyGuideStr = T.intercalate "\n" . map (\(n, s) -> s <> " <-> " <> T.pack (show $ locToNothing n)) . HM.toList . pg_assigned
    where
        locToNothing (Name n m u _) = Name n m u Nothing

-- | Print `pg_nums`. Exposes internal of the `PrettyGuide` to aid in debugging.
prettyGuideNumsStr :: PrettyGuide -> T.Text
prettyGuideNumsStr = T.intercalate "\n" . map (\(n, PI al i) -> n <> " -> " <> T.pack (show al) <> ", " <> T.pack (show i)) . HM.toList . pg_nums

-------------------------------------------------------------------------------
-- Inlining
-------------------------------------------------------------------------------

inlinePretty :: ASTContainer c Expr => ExprEnv -> c -> c
inlinePretty eenv = modifyContainedASTs (go HS.empty)
    where
        go seen v@(Var (Id n _)) | n `HS.member` seen = v
                                        | Just (E.Conc e) <- E.lookupConcOrSym n eenv =
                                        if | Data _:_ <- unApp e -> go (HS.insert n seen) e
                                            | Var _:_ <- unApp e -> go (HS.insert n seen) e
                                            | Tick t te <- e -> Tick t (go seen te)
                                            | otherwise -> v
        go seen (App e1 e2) = App (go seen e1) (go seen e2)
        go seen (Tick h e) = Tick h (go seen e)
        go _ e = e

