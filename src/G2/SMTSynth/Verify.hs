{-# LANGUAGE OverloadedStrings, TupleSections #-}

module G2.SMTSynth.Verify ( VerifyRes (..)
                          , TermCheck (..)
                          , checkEquiv
                          , checkProp
                          , insertFCTick ) where

import G2.Config
import G2.Initialization.MkCurrExpr
import G2.Interface
import qualified G2.Initialization.Types as IT
import G2.Language as L
import qualified G2.Language.ExprEnv as E
import G2.Language.KnownValues as KV
import G2.Language.TyVarEnv as TV

import Control.Monad
import Control.Monad.IO.Class
import qualified Data.Foldable as F
import qualified Data.HashMap.Lazy as HM
import qualified Data.HashSet as HS
import Data.List
import Data.Maybe
import qualified Data.Text as T

data TermCheck = DoTermCheck | NoTermCheck deriving Eq

data EquivNames = EquivNames { symbolic_tc :: Name
                             , to_symbolic_func :: Name
                             , from_symbolic_func :: Name }

data VerifyRes = EVerified
               | ECounterexample
               | ENonTerminating
               | ETimeout
               | EUnknown
               | EOther
               deriving (Eq, Show)

------------------------------------------------------------------------------
-- Various Checks
------------------------------------------------------------------------------

checkEquiv :: TermCheck -> Config -> HM.HashMap Name Id -> SimpleState -> Name -> Name -> IO (VerifyRes, SolverStats)
checkEquiv = check equivOutput

checkProp :: TermCheck -> Config -> HM.HashMap Name Id -> SimpleState -> Name -> IO (VerifyRes, SolverStats)
checkProp term_check func_config equiv_annots simp_state@(IT.SimpleState { IT.expr_env = eenv, IT.known_values = kv }) entry_real
    | Just (entry_real_name, real_e) <- E.lookupNameMod (nameOcc entry_real) (L.nameModule entry_real) (IT.expr_env simp_state)
    , let t = L.typeOf TV.empty real_e
    , returnType t == L.tyBool kv = do
        -- Generate a function with the same input parameters as real_e, which always returns True
        let argtypes = spArgumentTypes t
            
            lam_uses = map argTypeToLamUse argtypes
            ts = map argTypeToType argtypes
            is = zipWith (\i -> Id (Name "__!!_x__" Nothing i Nothing)) [1..] ts
            e = L.mkLams (zip lam_uses is) (mkTrue kv)
        
            entry_smt = Name "__!!__G2__!!__entry_smt_name" Nothing 0 Nothing
            smt_id = Id entry_smt $ typeOf TV.empty e

            simp_state' = simp_state { IT.expr_env = E.insert entry_smt e eenv }

        check propOutput term_check func_config (HM.insert entry_real_name smt_id equiv_annots) simp_state' entry_real entry_smt
    | otherwise = do
        putStrLn "checkProp: functions not found"
        return (EOther, emptySolverStats)

check :: CheckOutput -> TermCheck -> Config -> HM.HashMap Name Id -> SimpleState -> Name -> Name -> IO (VerifyRes, SolverStats)
check check_output term_check func_config equiv_annots simp_state entry_real entry_smt_name
    | Just (entry_real_name, real_e) <- E.lookupNameMod (nameOcc entry_real) (nameModule entry_real) (IT.expr_env simp_state) = do
        -- Get a Config to run this specific function
        let func_config' = func_config { step_limit = False
                                       , smt_strings_strictness = StrictSMTStrings
                                       , using_smt_lams = UseSMTLams
                                       , literal_tables = UseLiteralTables
                                       , search_strat = Subpath
                                       , smt_discard_on_unknown = KeepUnknown
                                       , maxOutputs = Just 1 }

        let entry_id = Id entry_real_name $ typeOf TV.empty real_e
            (init_state, bindings) = initStateFromSimpleState simp_state [nameModule entry_real] False
                                (mkCurrExpr TV.empty Nothing Nothing entry_id)
                                (E.higherOrderExprs TV.empty . IT.expr_env)
                                func_config'
            bindings' = bindings { higher_order_inst = HS.empty }
        
        case term_check == NoTermCheck || checkTermination entry_real_name real_e of
            True -> checkEquivInputOutput check_output func_config' equiv_annots init_state bindings' entry_id real_e entry_smt_name
            False -> do
                putStrLn $ if_not_proven check_output entry_real_name entry_smt_name
                                    <> ", termination not proven"
                return (ENonTerminating, emptySolverStats)
    | otherwise = do
        putStrLn "check: functions not found"
        return (EOther, emptySolverStats)

checkEquivInputOutput :: CheckOutput -> Config -> HM.HashMap Name Id -> State () -> Bindings -> Id -> Expr -> Name -> IO (VerifyRes, SolverStats)
checkEquivInputOutput check_output func_config equiv_annots init_state bindings entry_id@(Id entry_real_name _) real_e entry_smt_name
    | Just (comp_name, comp_e) <- E.lookupNameMod "comp" (Just "G2.Plugin") (expr_env init_state)
    , Just smt_entry_e <- E.lookup entry_smt_name (expr_env init_state) = do
        let eenv = expr_env init_state
            kv = known_values init_state
            tv_env = tyvar_env init_state
            tc = type_classes init_state

            real_entry_ty = typeOf tv_env real_e
            smt_entry_ty = typeOf tv_env smt_entry_e

            real_var = Var entry_id
            smt_var = Var (Id entry_smt_name smt_entry_ty)

            equiv_names = setupEquivNames init_state

            -- Modify the real function to replace recursive calls with calls to the SMT definitions
            real_e_mod_def = case E.lookup entry_real_name eenv of
                                    Just e -> e
                                    Nothing -> error "checkEquiv: definition not found"
            real_e' = replaceVars equiv_annots real_e_mod_def
            eenv' = E.insert entry_real_name real_e' eenv
            eenv'' = insertFCTickForAll [(entry_real_name, entry_smt_name)] eenv' tv_env
            eenv''' = foldl' (\eenv_ (n, i) -> E.insert n (Var i) eenv_) eenv'' (HM.toList $ HM.delete entry_real_name equiv_annots)
        
            -- Add uses of Symbolic type class
            real_entry_ty_args = anonArgumentTypes real_entry_ty
            smt_entry_ty_args = anonArgumentTypes smt_entry_ty
            in_real_vars = mapMaybe (flip E.lookup eenv''') (input_names bindings)
            in_sym_vars = zipWith3 (addToSymbolicCalls equiv_names tc) real_entry_ty_args smt_entry_ty_args in_real_vars
            
            -- Set up a call to compare the real and SMT definitions
            real_all_in_vars = fixed_inputs bindings ++ in_real_vars
            sym_all_in_vars = fixed_inputs bindings ++ in_sym_vars
            call_real = mkApp (real_var:real_all_in_vars)
            call_smt = mkApp (smt_var:sym_all_in_vars)

            call_real_t = typeOf tv_env call_real
            call_smt_t = typeOf tv_env call_smt

            call_real_wrapped = addToSymbolicCalls equiv_names tc call_real_t call_smt_t call_real

            eq = fromMaybe (error $ "checkEquiv: could not generate Eq typeclass" ++ "\n" ++ show (typeOf tv_env call_real) ++ "\n" ++ show call_real)
               $ typeClassInst (type_classes init_state) HM.empty (KV.eqTC kv) call_smt_t

            comp_expr = mkApp [ Var (Id comp_name $ typeOf tv_env comp_e)
                              , Type TyUnknown
                              , eq
                              , call_real_wrapped
                              , call_smt]
            comp_state = init_state { expr_env = eenv'''
                                    , curr_expr = CurrExpr Evaluate comp_expr
                                    , true_assert = False }
            config_no_output = func_config { print_output = False }
        (ers, got_unknown, _, time_outs, _, stats) <- liftIO $ runG2WithConfig
                                                                    [] [] entry_id "" []
                                                                    [nameModule entry_real_name]
                                                                    comp_state
                                                                    config_no_output
                                                                    bindings
 
        -- Get States corresponding to SMT calls from the states that violated the spec.
        -- Consider some functions:
        --      {-# ANN corr (SMTEquivIs "smtCorr") #-}
        --      corr :: Int -> Int
        --      corr = incorr

        --      smtCorr :: Int -> Int
        --      smtCorr x = x + 1

        --      {-# ANN incorr (SMTEquivIs "smtIncorr") #-}
        --      incorr :: Int -> Int
        --      incorr x = x + 1

        --      smtIncorr :: Int -> Int
        --      smtIncorr x = x + 2
        -- If we run corr, we may get a "counterexample" that corr 0 = 2. However, the glitch here is actually that
        -- the specification of incorr is wrong. We figure this out by logging all values passed into and returned from
        -- SMT definitions, and then checking if those values actually conform to the behavior of the real function.
        -- We fold over the possible erroring functions until we find one that exposes the error (then, we stop executing.) 
        let smt_call_xs = checkFCStateBindings equiv_names eenv ers bindings
        (call_stats, _) <- foldM (\(all_stats, found) (func_n, new_s, new_b) -> 
                                case found of
                                    True -> return (all_stats, found)
                                    False -> do
                                        (call_ers, _, _, _, _, call_stat) <- runG2WithConfig [] [] (Id func_n TyUnknown) "" [] [nameModule entry_real_name] new_s func_config new_b
                                        return (call_stat:all_stats, not $ null call_ers))
                                  ([], False)
                                  smt_call_xs

        res <- case (ers, got_unknown) of
            ([], NoUnknowns) | NoTimeOut <- time_outs -> do
                putStrLn $ if_proven check_output entry_real_name entry_smt_name
                return EVerified
            _ | TimedOut _ <- time_outs -> do
                putStrLn $ if_timeout check_output entry_real_name entry_smt_name
                return ETimeout
            (_:_, _) -> do
                putStrLn $ if_not_proven check_output entry_real_name entry_smt_name
                                    <> (if got_unknown == GotUnknown then ", SMT solver returned unknown" else "")
                return ECounterexample
            _ -> do
                putStrLn $ if_not_proven check_output entry_real_name entry_smt_name
                                    <> (if got_unknown == GotUnknown then ", SMT solver returned unknown" else "")
                return EUnknown
        return (res, foldl' mergeSolverStats stats call_stats)

    | otherwise = do
        putStrLn "checkEquivInputOutput: functions not found"
        return (EOther, emptySolverStats)

replaceVars :: HM.HashMap Name Id -> Expr -> Expr
replaceVars m = modify go
    where
        go (Var (Id n _)) | Just i <- HM.lookup n m = Var i
        go e = e

setupEquivNames :: State t -> EquivNames
setupEquivNames s =
    EquivNames { symbolic_tc = fromMaybe err $ nameModMatch (Name "Symbolic" (Just "G2.Plugin") 0 Nothing) (type_env s)
               , to_symbolic_func = maybe err fst $ E.lookupNameMod "toSymbolic" (Just "G2.Plugin") (expr_env s)
               , from_symbolic_func = maybe err fst $ E.lookupNameMod "fromSymbolic" (Just "G2.Plugin") (expr_env s) }
    where
        err = error "setupEquivNames: Name not found"

addToSymbolicCalls :: EquivNames
                   -> TypeClasses
                   -> Type -- ^ Real argument type
                   -> Type -- ^ SMT argument type
                   -> Expr
                   -> Expr
addToSymbolicCalls equiv_names = addSymbolicCalls equiv_names (to_symbolic_func equiv_names)

addFromSymbolicCalls :: EquivNames
                     -> TypeClasses
                     -> Type -- ^ Real argument type
                     -> Type -- ^ SMT argument type
                     -> Expr
                     -> Expr
addFromSymbolicCalls equiv_names = addSymbolicCalls equiv_names (from_symbolic_func equiv_names)

addSymbolicCalls :: EquivNames
                 -> Name
                 -> TypeClasses
                 -> Type -- ^ Real argument type
                 -> Type -- ^ SMT argument type
                 -> Expr
                 -> Expr
addSymbolicCalls equiv_names symb_call tc real_ty smt_ty e
    | real_ty /= smt_ty
    , Just symb_dict <- lookupTCDict tc (symbolic_tc equiv_names) [real_ty, smt_ty] =
        mkApp [ Var $ Id symb_call TyUnknown
              , Type real_ty
              , Type smt_ty
              , Var symb_dict
              , e]
    | otherwise = e

insertFCTickForAll :: [(Name, Name)] -> ExprEnv -> TyVarEnv -> ExprEnv
insertFCTickForAll ns eenv tv_env =
    F.foldl' (\eenv_ (real_n, smt_n) -> case E.lookup smt_n eenv_ of
                            Just e -> E.insert smt_n (insertFCTick e real_n tv_env) eenv_
                            Nothing -> eenv_) eenv ns

insertFCTick :: Expr -> Name -> TyVarEnv -> Expr
insertFCTick expr func tv_env =
    let ret_name = Name "G2_!!_RET_VAR" Nothing 0 Nothing in
    insertInLams (\is e ->
                    let
                        ty_e = typeOf tv_env e
                        tys = spArgumentTypes ty_e
                        new_lam_is = zipWith (\i at -> (argTypeToLamUse at, Id (Name "G2_!!_LAM" Nothing i Nothing) (argTypeToType at))) [1..] tys
                        ret_id = Id ret_name (returnType ty_e)

                        all_is = is ++ map snd new_lam_is
                        e' = mkApp $ e:map (Var . snd) new_lam_is
                    in
                       mkLams new_lam_is
                    $ Let [(ret_id, e')] $ Tick (FCTick $ FuncCall { funcName = func, arguments = map Var all_is, returns = Var ret_id }) (Var ret_id)) expr

checkFCStateBindings :: EquivNames -> ExprEnv -> [ExecRes ()] -> Bindings -> [(Name, State (), Bindings)]
checkFCStateBindings equiv_names orig_eenv er bindings = concatMap checkExecRes er
    where
        checkExecRes (ExecRes { final_state = s@State { expr_env = eenv, tyvar_env = tv_env, known_values = kv, type_classes = tc } }) =
            zipWith (\fc i ->
                    let
                        func_t = typeOf tv_env $ fromMaybe (error "runFunc: func not found") $ E.lookup (funcName fc) eenv
                        num_ty = length $ leadingTyForAllBindings func_t

                        (arg_ns, ng') = freshIds (map (typeOf tv_env) $ arguments fc) (name_gen bindings)
                        ty_args_ns = take num_ty arg_ns
                        var_args_ns = drop num_ty arg_ns

                        tv_env' = foldr (\(Id n _, e) -> TV.insert n (fromMaybe TyBottom $ TV.deepLookup tv_env e)) tv_env (zip ty_args_ns $ arguments fc)
                        
                        -- Set up the expression environment. We want function definitions from the ORIGINAL expression environment,
                        -- but also all bindings from the new expression environment.
                        -- We also introduce bindings for the arguments that we are running the function on.
                        eenv' = orig_eenv `E.union` eenv
                        eenv'' = foldr (\(Id n _, e) -> E.insert n e) eenv' (zip var_args_ns . drop num_ty $ arguments fc)

                        -- Set up the current expression
                        var_args = zipWith (\real_t e -> addFromSymbolicCalls equiv_names tc real_t (typeOf tv_env e) e)
                                   (anonArgumentTypes func_t)
                                 $ map Var var_args_ns
                        apply_to_args = mkApp $ Var (Id (funcName fc) func_t):map (Type . TyVar) ty_args_ns ++ var_args
                        ret_val = returns fc
                        t = tyVarSubst tv_env' . returnType $ typeOf tv_env' apply_to_args

                        eq_func = Var (Id (eqFunc kv) TyUnknown)
                        eq_dict = fromMaybe (error $ "checkEquiv: could not generate Eq typeclass" ++ "\n" ++ show t ++ "\n" ++ show ret_val)
                                $ typeClassInst  tc HM.empty (KV.eqTC kv) t
                        
                        call_res_i = Id (Name "CALL_!!_RES_G2__" Nothing 0 Nothing) t
                        call_res_v = Var call_res_i
                        eq_call = mkApp [ eq_func
                                        , Type t
                                        , eq_dict
                                        , call_res_v
                                        , ret_val
                                        ]
                        assert_eq = Assert Nothing eq_call call_res_v
                        let_e = Let [(call_res_i, apply_to_args)] assert_eq
                    in
                    ( funcName fc
                    , s { expr_env = eenv''
                        , tyvar_env = tv_env'
                        , true_assert = False
                        , curr_expr = CurrExpr Evaluate let_e
                        , log_path = log_path s ++ [i] }
                    , bindings { input_names = map idName arg_ns, name_gen = ng' })
                ) (reached_fc_ticks s) [1..]

------------------------------------------------------------------------------
-- Checking Termination
------------------------------------------------------------------------------

-- We check termination by ensure that there is some parameter that decreases
-- in size on every function call.

data Decrease = Decrease | NoDecreasing deriving (Eq, Show)

checkTermination :: Name -> Expr -> Bool
checkTermination n e =
    let
        is = leadingLamIds e
        decs = getDecreases is n HM.empty e
    in
    -- There are no recursive calls, or all recursive calls decrease on the same parameter
    null decs || any (all (== Decrease)) (transpose decs)

getDecreases :: [Id] -- ^ Initial function inputs
             -> Name -- ^ Function name
             -> HM.HashMap Name Name -- ^ DC argument names point to parent name
             -> Expr -- ^ Function body
             -> [[Decrease]]
getDecreases is func_name = go
    where
        go unfoldings e
            | Var f:es <- unApp e
            , func_name == idName f =
                [zipWith (calcDecreases unfoldings) is (es ++ repeat (Prim Undefined TyUnknown))]
        go unfoldings (Case (Var (Id case_n _)) _ _ as) =
            let
                updateUnfoldings (DataAlt _ bs) u = foldl' (\u_ i -> HM.insert (idName i) case_n u_) u bs
                updateUnfoldings _ u = u
            in
            concatMap (\(Alt am e) -> go (updateUnfoldings am unfoldings) e) as
        go unfoldings e = evalChildren (go unfoldings) e 

        calcDecreases unfoldings (Id n _) (Var (Id n' _)) | HM.lookup n' unfoldings == Just n = Decrease
        calcDecreases _ _ _ = NoDecreasing

------------------------------------------------------------------------------
-- Specifying output
------------------------------------------------------------------------------

data CheckOutput = CheckOutput { if_proven :: Name -> Name -> String
                               , if_not_proven :: Name -> Name -> String
                               , if_timeout :: Name -> Name -> String }

equivOutput :: CheckOutput
equivOutput = CheckOutput { if_proven = \f_real f_smt -> "Equivalent: "
                                                        <> T.unpack (nameOcc f_real) <> " and "
                                                        <> T.unpack (nameOcc f_smt)
                          , if_not_proven = \f_real f_smt -> "Equivalence not proven: "
                                                            <> T.unpack (nameOcc f_real) <> " and "
                                                            <> T.unpack (nameOcc f_smt)
                          , if_timeout = \f_real f_smt -> "Timeout: "
                                                            <> T.unpack (nameOcc f_real) <> " and "
                                                            <> T.unpack (nameOcc f_smt)
                          }

propOutput :: CheckOutput
propOutput = CheckOutput { if_proven = \f_real _ -> "Proven: "<> T.unpack (nameOcc f_real)
                         , if_not_proven = \f_real _ -> "Not Proven: " <> T.unpack (nameOcc f_real)
                         , if_timeout = \f_real _ -> "Timeout: " <> T.unpack (nameOcc f_real)
                         }
