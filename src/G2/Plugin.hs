{-# LANGUAGE BangPatterns, CPP, DefaultSignatures, DeriveDataTypeable, DeriveGeneric,
             FlexibleContexts, LambdaCase, MagicHash, MultiParamTypeClasses, OverloadedStrings,
             ScopedTypeVariables, TypeApplications, TupleSections #-}

module G2.Plugin (SymEx (..)
                 , plugin
                 , logAcceptedStateTime
                 
                 , assume
                 , G2.Plugin.assert
                 , (==>)

                -- Symbolic
                , Symbolic (..)

                -- Standard Sequence
                 , smtEq
                 , smtLen
                 , smtNth
                 , smtExtract
                 , ($++)
                 , smtAppend
                 , smtAt
                 , smtContains
                 , smtIndexOf
                 , smtReplace
                 , smtReplaceAll
                 , smtReverse
                 , smtPrefixOf
                 , smtSuffixOf
                 , smtUpdate
                 
                 , smtMap
                 , smtFoldLeft
                --  , smtFoldLeftI

                -- Standard Regex
                , smtReRange
                , smtInRe
                , smtToRe
                , smtReNone
                , smtReAll
                , smtReAllChar
                , smtReUnion
                , smtReConcat
                , smtReInter
                , smtReStar
                , smtReComp

                -- Extended Sequence
                , ($&&)
                , ($||)
                , smtFilter
                , smtConcat
                , smtAny
                , smtAll
                , smtTake
                , smtDrop
                , smtZip

                -- Checking
                , pMap
                , pFoldLeft
                , pZip
                , comp
                ) where

#if MIN_VERSION_GLASGOW_HASKELL(9,0,2,0)
import GHC.Plugins as GHC hiding ((<>))
#else
import GhcPlugins as GHC hiding ((<>))
#endif
import GHC.Unit.External
import GHC.Core.FamInstEnv
import GHC.Core.InstEnv
import GHC.Exts
import GHC.Types.TyThing

import G2.Config
import G2.Data.Utils (firstJust, splitOn)
import G2.Execution.FuncConstraints
import G2.Initialization.MkCurrExpr
import G2.Interface
import G2.Initialization.Types as IT
import G2.Language.CallGraph
import G2.Language as L
import qualified G2.Language.ExprEnv as E
import G2.Plugin.Prim
import G2.Solver
import G2.Translation as T

import qualified Control.Exception as Ex
import Control.Monad
import qualified Control.Monad.State.Strict as SM
import Data.Data
import qualified Data.Foldable as F
import GHC.Generics (Generic)
import Control.DeepSeq
import Data.IORef
import Data.List as L
import System.IO.Unsafe
import System.Directory
import qualified Data.HashMap.Lazy as HM
import qualified Data.HashSet as HS
import Data.Maybe
import Data.Ord
import qualified Data.Set as S
import qualified Data.Sequence as Seq
import qualified Data.Text.IO as T
import Options.Applicative
import G2.Language.TyVarEnv as TV
import G2.Plugin.Unsafe
import qualified G2.SMTSynth.Verify as V
import qualified Data.Text as TX

import System.Clock

data SymEx = SymEx
           | SymExWithConfig String
           | Prop -- ^ A property, which we check always returns true
           | PropWithConfig String -- ^ A property, which we check always returns true
           | SMTEquivIs String -- ^ A corresponding SMT definition function name, which should be checked for equivalence
           | SMTEquivIsWithConfig String String -- ^ A corresponding SMT definition function name, which should be checked for equivalence
             deriving (Show, Data, Generic)

instance NFData SymEx

{-# NOINLINE assert #-}
-- | Assert that a condition is true
assert :: Bool -- ^ Condition to assert
       -> a -- ^ 
       -> a
assert _ x = x

-- | Implies
(==>) :: Bool -> Bool -> Bool
(==>) = assume
infixr 0 ==>

-- | During symbolic execution, we need to know definitions, types, etc.
-- from previously compiled modules.  We also need to avoid reusing the same
-- names.  We use `compiledModules` to store both previously compiled modules
-- and existing Expression/Type Name maps.
compiledModules :: IORef (Maybe ([CommandLineOption], ExtractedG2, NameMap, TypeNameMap, S.Set L.Name))
compiledModules = unsafePerformIO $ newIORef Nothing
{-# NOINLINE compiledModules #-}

-- | Keep track of equivalence annotations loaded in by previous modules.
prevEquivAnnots :: IORef (HM.HashMap L.Name L.Id)
prevEquivAnnots = unsafePerformIO $ newIORef HM.empty
{-# NOINLINE prevEquivAnnots #-}

plugin :: Plugin
plugin = defaultPlugin { installCoreToDos = install }

-- pluginConfig :: FilePath -> ParserInfo Config
-- pluginConfig homedir = 
--     info (mkConfig homedir <**> helper)
--           ( fullDesc
--           <> progDesc "Symbolic Execution of Haskell code"
--           <> header "The G2 Symbolic Execution Engine" )


install :: [CommandLineOption] -> [CoreToDo] -> CoreM [CoreToDo]
install cmd_lne todo = do
    return $ CoreDoPluginPass "G2" (g2PluginPass cmd_lne):todo

g2PluginPass :: [CommandLineOption] -> ModGuts -> CoreM ModGuts
g2PluginPass cmd_lne modguts = do
    glob_cmd_lne <- getModuleAnnot modguts
    let cmd_lne' = concatMap words cmd_lne ++ concatMap words glob_cmd_lne

    env <- getHscEnv
    homedir <- liftIO $ getHomeDirectory
    config <- liftIO . handleParseResult $ execParserPure defaultPrefs (pluginConfig homedir) cmd_lne'

    _ <- g2PluginPass' cmd_lne' config env modguts
    return modguts

g2PluginPass' :: [CommandLineOption] -> PluginConfig -> HscEnv -> ModGuts -> CoreM ()
g2PluginPass' cmd_lne config env modguts = do
    (new_nm, new_tm, ex_g2, prev_explored) <- loadExtractedG2 cmd_lne (g2_config config) env modguts
    let very_simp_state = initSimpleState ex_g2 new_nm new_tm
        ld_mod_name = moduleNameString . moduleName . mg_module $ modguts

    -- Get the names of functions we are going to be symbolically executing
    ann_fs_g2 <- if maybe True (ld_mod_name `elem`) (only_run_in config) then getBinderAnnotations new_nm new_tm modguts else return []
    prev_annots <- liftIO $ readIORef prevEquivAnnots
    let equivTo (Name _ eq_m _ _) (SMTEquivIs eq_n) | Just (smt_n, smt_e) <- (E.lookupNameMod (TX.pack eq_n) eq_m $ IT.expr_env very_simp_state) =
            Just (Id smt_n $ L.typeOf TV.empty smt_e)
        equivTo (Name _ eq_m _ _) (SMTEquivIsWithConfig eq_n _) | Just (smt_n, smt_e) <- (E.lookupNameMod (TX.pack eq_n) eq_m $ IT.expr_env very_simp_state) =
            Just (Id smt_n $ L.typeOf TV.empty smt_e)
        equivTo _ _ = Nothing
        
        new_equiv_annots = HM.fromList $ mapMaybe (\(n, anns) -> (n,) <$> firstJust (equivTo n) anns) ann_fs_g2
        equiv_annots = new_equiv_annots `HM.union` prev_annots
    liftIO $ writeIORef prevEquivAnnots equiv_annots

    let fs_g2 = map fst ann_fs_g2 ++ map L.idName (HM.elems equiv_annots)

    -- Get an initial set of relevant bindings to load from imports
    let rel_names = Seq.fromList
                  . filter (`elem` fs_g2)
                  $ HM.elems new_nm
        -- comp is a function defined in this module used for checking equivalence,
        -- we add it to rel_names here to make sure it is loaded
        (comp_name, comp_nm) = addName "comp" (Just "G2.Plugin") new_nm
        (to_symb_name, to_symb_nm) = addName "toSymbolic" (Just "G2.Plugin") comp_nm
        (from_symb_name, from_symb_nm) = addName "fromSymbolic" (Just "G2.Plugin") to_symb_nm
        (map_name, map_nm) = addName "pMap" (Just "G2.Plugin") from_symb_nm
        (fold_name, fold_nm) = addName "pFoldLeft" (Just "G2.Plugin") map_nm
        (zip_name, zip_nm) = addName "pZip" (Just "G2.Plugin") fold_nm

    (imports_nm, import_tnm, injected_exg2) <- setUpImports (g2_config config) cmd_lne zip_nm new_tm env ex_g2 prev_explored
                                                            (comp_name Seq.:<| to_symb_name Seq.:<| from_symb_name
                                                             Seq.:<| map_name Seq.:<| fold_name Seq.:<| zip_name Seq.:<| rel_names)
    let !simp_state = initSimpleState injected_exg2 imports_nm import_tnm

    let mod_name = unpackFS . moduleNameFS . moduleName $ mg_module modguts

    let ord_ann_fs_g2 = orderAnnotations (IT.expr_env simp_state) ann_fs_g2
    end_equiv_annots <-liftIO $ foldM (\ea (f, symex) -> do
                                                (res, time) <- timeInSeconds (runSymexAnnots cmd_lne ea simp_state f symex)
                                                let (res', stats) = case res of r:_ -> r; [] -> (V.EOther, emptySolverStats)
                                                logEquivTime (logs_folder config) mod_name (TX.unpack $ nameOcc f) res' (show time) stats
                                                if res' == V.EVerified
                                                    then return ea
                                                    else return $ HM.delete f ea) equiv_annots ord_ann_fs_g2
    liftIO $ writeIORef prevEquivAnnots end_equiv_annots


addName :: TX.Text -> Maybe TX.Text -> NameMap -> (L.Name, NameMap)
addName occ md nm | Just n <- HM.lookup (occ, md) nm = (n, nm)
                  | otherwise = (Name occ md 0 Nothing, HM.insert (occ, md) (Name occ md 0 Nothing) nm)

timeInSeconds :: IO b -> IO (b, Double)
timeInSeconds io_action = do
    init_time <- getTime Realtime
    res <- io_action
    end_time <- getTime Realtime
    let diff = diffTimeSpec end_time init_time
        diff_secs = (fromInteger (toNanoSecs diff)) / (10 ^ (9 :: Int) :: Double)
    return (res, diff_secs)

------------------------------------------------------------------------------
-- Run Symbolic Execution
------------------------------------------------------------------------------

runSymexAnnots :: [CommandLineOption]
               -> HM.HashMap L.Name L.Id -- Real definitions to SMT definitions
               -> SimpleState
               -> L.Name
               -> [SymEx]
               -> IO [(V.VerifyRes, SolverStats)]
runSymexAnnots cmd_lne equiv_annots simp_state entry symexes = do
    mapM (\symex -> do
                r <- Ex.try (runSymexAnnot cmd_lne equiv_annots simp_state entry symex) :: IO (Either Ex.SomeException (V.VerifyRes, SolverStats))
                case r of
                    Left e -> do
                        putStrLn $ displayException e
                        return (V.EOther, emptySolverStats)
                    Right b -> return b
            ) symexes

runSymexAnnot :: [CommandLineOption] -> HM.HashMap L.Name L.Id -> SimpleState -> L.Name -> SymEx -> IO (V.VerifyRes, SolverStats)
runSymexAnnot cmd_lne _ simp_state entry SymEx = do
    stats <- runFunc cmd_lne simp_state entry
    return (V.EOther, stats)
runSymexAnnot cmd_lne _ simp_state entry (SymExWithConfig extra_cmd_lne) = do
    stats <- runFunc (cmd_lne ++ words extra_cmd_lne) simp_state entry
    return (V.EOther, stats)

runSymexAnnot cmd_lne equiv_annots simp_state entry Prop =
    checkProp cmd_lne equiv_annots simp_state entry
runSymexAnnot cmd_lne equiv_annots simp_state entry (PropWithConfig extra_cmd_lne) =
    checkProp (cmd_lne ++ words extra_cmd_lne) equiv_annots simp_state entry

runSymexAnnot cmd_lne equiv_annots simp_state entry (SMTEquivIs smt_equiv_f) =
    checkEquiv cmd_lne equiv_annots simp_state entry smt_equiv_f
runSymexAnnot cmd_lne equiv_annots simp_state entry (SMTEquivIsWithConfig smt_equiv_f extra_cmd_lne) =
    checkEquiv (cmd_lne ++ words extra_cmd_lne) equiv_annots simp_state entry smt_equiv_f

runFunc :: [CommandLineOption] -> SimpleState -> L.Name -> IO SolverStats
runFunc cmd_lne simp_state entry
    | Just (entry_name, e) <- E.lookupNameMod (L.nameOcc entry) (L.nameModule entry) (IT.expr_env simp_state) = do
        -- Get a Config to run this specific function
        homedir <- liftIO $ getHomeDirectory
        (PluginConfig { g2_config = func_config }) <- liftIO . handleParseResult $ execParserPure defaultPrefs (pluginConfig homedir) cmd_lne

        -- Run symbolic execution
        let entry_id = Id entry_name $ L.typeOf TV.empty e
            entry_name' = case higherOrderSolver func_config of
                            SymConstraints -> nameOcc entry <> "_sym_constraints"
                            SymbolicFunc -> nameOcc entry <> "_symbolic"
                            _ -> nameOcc entry
        T.putStrLn $ "Running " <> entry_name'
        logAcceptedStateTime (TX.unpack entry_name')
        let (init_state, bindings) = initStateFromSimpleState simp_state [L.nameModule entry] False
                                    (mkCurrExpr TV.empty Nothing Nothing entry_id)
                                    (E.higherOrderExprs TV.empty . IT.expr_env)
                                    func_config
            bindings' = bindings { higher_order_inst = HS.empty }

        (_, _, _, time_outs, TimeInFC timeInFC, stats) <- liftIO $ runG2WithConfig [] [] entry_id "" [] [L.nameModule entry] init_state func_config bindings'
        logFCTime (TX.unpack entry_name') timeInFC
        reportTerminationResults time_outs func_config
        return stats
    | otherwise = return emptySolverStats

logAcceptedStateTime :: [Char] -> IO ()
logAcceptedStateTime entryName  = do
    let file_name = "logs/state_accept_log.txt"
    file_exists <- doesFileExist file_name
    when file_exists $ appendFile file_name $ "\n" ++ entryName ++ " : "

logFCTime :: String -> TimeSpec -> IO ()
logFCTime entry_name timeInFC = do
    let seconds_in_fc = fromInteger (toNanoSecs timeInFC) / (10 ^ (9 :: Int) :: Double)
    let fc_file = "logs/fc_time.txt"
    file_exists <- doesFileExist fc_file
    when file_exists $ appendFile fc_file $ "\n" ++ entry_name ++ " : " ++ show seconds_in_fc

checkProp :: [CommandLineOption] -> HM.HashMap L.Name L.Id -> SimpleState -> L.Name -> IO (V.VerifyRes, SolverStats)
checkProp cmd_lne equiv_annots simp_state entry_real = do
        T.putStrLn $ "Checking property " <> nameOcc entry_real
        -- Get a Config to run this specific function
        homedir <- liftIO getHomeDirectory
        func_config <- liftIO . handleParseResult $ execParserPure defaultPrefs (pluginConfig homedir) cmd_lne
        V.checkProp (check_term func_config) (g2_config func_config) equiv_annots simp_state entry_real

checkEquiv :: [CommandLineOption] -> HM.HashMap L.Name L.Id -> SimpleState -> L.Name -> String -> IO (V.VerifyRes, SolverStats)
checkEquiv cmd_lne equiv_annots simp_state entry_real entry_smt 
    | Just (entry_smt_name, _) <- E.lookupNameMod (TX.pack entry_smt) (L.nameModule entry_real) (IT.expr_env simp_state) = do
        T.putStrLn $ "Checking " <> nameOcc entry_real <> " and " <> TX.pack entry_smt 
        -- Get a Config to run this specific function
        homedir <- liftIO $ getHomeDirectory
        func_config <- liftIO . handleParseResult $ execParserPure defaultPrefs (pluginConfig homedir) cmd_lne
        V.checkEquiv (check_term func_config) (g2_config func_config) equiv_annots simp_state entry_real entry_smt_name
    | otherwise = do
        putStrLn "checkEquiv: functions not found"
        return (V.EOther, emptySolverStats)

orderAnnotations :: ExprEnv -> [(L.Name, [SymEx])] -> [(L.Name, [SymEx])]
orderAnnotations eenv symexes =
    let
        cg = getCallGraph $ E.filterWithKey (\k _ -> k `elem` map fst symexes)  eenv
        
        in_ord = concat $ bottomUpNameLevels cg
        ord_map = HM.fromList $ zip in_ord [1 :: Int ..]
        lookup_ind = flip HM.lookup ord_map . fst
    in
    sortBy (comparing lookup_ind) symexes

logEquivTime :: Maybe FilePath -> String -> String -> V.VerifyRes -> String -> SolverStats -> IO ()
logEquivTime Nothing _ _ _ _ _ = return ()
logEquivTime (Just log_folder) mod_name entry ver_res time stats = do
    dir_exists <- doesDirectoryExist log_folder
    unless dir_exists (createDirectory log_folder)

    let file_name = log_folder ++ "/" ++ mod_name ++ "_times.txt"
    file_exists <- doesFileExist file_name
    unless file_exists (writeFile file_name "")
    let show_time = if ver_res == V.EVerified || ver_res == V.ECounterexample then time else "-"
    let solver_time_str = maybe "" (("," ++) . show . solverTime) (solver_time stats)
        sat_unsat_unknown_str = maybe "" satUnsatUnknown (result_count stats)
    appendFile file_name $ "\n" ++ entry ++ "," ++ show ver_res ++ "," ++ show_time ++ solver_time_str ++ sat_unsat_unknown_str
    where
        satUnsatUnknown sc = "," <> show (satCount sc) <> "," <> show (unsatCount sc) <> "," <> show (unknownCount sc)

------------------------------------------------------------------------------
-- Loading in functions and function annotations
------------------------------------------------------------------------------

-- | Set up an initial extracted G2 with the base library and the functions from the module currently being compiled.
loadExtractedG2 :: [CommandLineOption] -> Config -> HscEnv -> ModGuts -> CoreM (NameMap, TypeNameMap, ExtractedG2, S.Set L.Name)
loadExtractedG2 cmd_lne config env modguts = do
    -- We want simpl to be False so the simplifier does not run, because
    -- this plugin gets inserted into the simplifier.  Thus, running the simplifier
    -- results in an infinite loop.
    let tconfig = (simplTranslationConfig { simpl = False
                                          , load_rewrite_rules = True
                                          , hpc_ticks = True })
        ems = EnvModSumModGuts env [] [modguts]

    prev_comp <- liftIO $ readIORef compiledModules
    (_, base_exg2, base_nm, base_tnm, prev_explored) <- case prev_comp of
                                        Just prev@(prev_cmd_lne, _, _, _, _)
                                            | prev_cmd_lne == cmd_lne -> return prev
                                            | otherwise -> do
                                                liftIO . putStrLn $ "WARNING:\nCommand line changed"
                                                return prev
                                        _ -> do
                                            (b_exg2, b_nm, b_tnm) <- liftIO $ translateBase tconfig config [] Nothing
                                            let expl = S.fromList . map fst . HM.toList $ exg2_binds b_exg2
                                            return (cmd_lne, b_exg2, b_nm, b_tnm, expl)

    (new_nm, new_tm, exg2) <- liftIO $ hskToG2ViaEMS tconfig ems base_nm base_tnm
    let merged_exg2 = mergeExtractedG2s [exg2, base_exg2]
        injected_exg2 = specialInject merged_exg2
    return (new_nm, new_tm, injected_exg2, prev_explored)

getBinderAnnotations :: forall ann . (Data ann, NFData ann) => NameMap -> TypeNameMap -> ModGuts -> CoreM [(L.Name, [ann])]
getBinderAnnotations nm tm modguts = do
    let binders (NonRec b _) = [b]
        binders (Rec b) = map fst b
    all_fs <- mapM (\b -> (,b) <$> (annotationsOn modguts b :: CoreM [ann])) (concatMap binders $ mg_binds modguts)
    let fs = filter (not . null . fst) all_fs
    let anns = SM.evalState (mapM (\(ann, b) -> do
                                    n <- valNameLookup . varName $ b
                                    return (n, ann)) fs) (nm, tm)
    return $ deepseq anns anns

-- | Add relevant functions from the imports into the ExtractedG2.
setUpImports :: SM.MonadIO m => Config -> [CommandLineOption] -> NameMap -> TypeNameMap -> HscEnv -> ExtractedG2 -> S.Set L.Name -> Seq.Seq L.Name -> m (NameMap, TypeNameMap, ExtractedG2)
setUpImports config cmd_lne nm tm env ex_g2 prev_explored rel_names = do
    (imports_exg2, (imports_nm, import_tnm)) <- SM.runStateT (loadImports env (exg2_binds ex_g2) prev_explored rel_names) (nm, tm)
    let adj_funcs_exg2 = adjustFunctions config imports_nm imports_exg2

    let merged_exg2 = mergeExtractedG2s [ex_g2, adj_funcs_exg2]
        injected_exg2 = specialInject merged_exg2
    liftIO $ writeIORef compiledModules $ Just (cmd_lne, merged_exg2, imports_nm, import_tnm, prev_explored)
    return (imports_nm, import_tnm, injected_exg2)

-- Based on https://dl.acm.org/doi/pdf/10.1145/3495272
loadImports :: SM.MonadIO m => HscEnv -> HM.HashMap L.Name L.Expr -> S.Set L.Name -> Seq.Seq L.Name -> NamesT m ExtractedG2
loadImports env local_binds prev_explored ns = do
    external_package_state <- liftIO $ hscEPS env
    let all_ids = nonDetNameEnvElts $ eps_PTE external_package_state
        all_tys = mapMaybe (\case
                                ATyCon t -> Just t
                                _ -> Nothing) all_ids
        all_imp_binds = mapMaybe (\case
                                        AnId i -> fmap (i,) . maybeUnfoldingTemplate $ realIdUnfolding i
                                        _ -> Nothing) all_ids

    -- liftIO . print . nub . map L.nameModule $ map (mkName . varName . fst) all_imp_binds

    -- Compute bindings. The total number of binds is (very) large. As an optimization, we only convert binds
    -- that are actually relevant to the function(s) we are symbolically executing.
    rel_binds <- convertRelBinds local_binds all_imp_binds prev_explored (S.fromList $ F.toList ns) []
    binds <- mapM (uncurry (mkBindTuple Nothing)) rel_binds
    
    tycons <- mapM T.mkTyCon all_tys
    cls_insts <- mapM mkClass . instEnvElts $ eps_inst_env external_package_state
    fam_insts <- mapM mkFamilyAxioms . famInstEnvElts $ eps_fam_inst_env external_package_state
    let tycons' = mapMaybe (\(n, t) -> case t of Just t' -> Just (n, t'); Nothing -> Nothing) tycons
    return $ ExtractedG2 { exg2_mod_names = []
                         , exg2_binds = HM.fromList binds
                         , exg2_tycons = HM.fromList tycons'
                         , exg2_classes = cls_insts
                         , exg2_axioms = fam_insts
                         , exg2_exports = []
                         , exg2_deps = []
                         , exg2_rules = []}

-- | Compute bindings that are actually relevant to the passed list of "relevant names".
convertRelBinds :: SM.MonadIO m =>
                    HM.HashMap L.Name L.Expr
                -> [(GHC.Id, CoreExpr)]
                -> S.Set L.Name -- ^ Previously explored/loaded names
                -> S.Set L.Name -- ^ Relevant names
                -> [(GHC.Id, CoreExpr)]
                -> NamesT m [(GHC.Id, CoreExpr)]
convertRelBinds local_binds binds = go
    where
        go _ to_explore rel | S.null to_explore = return rel
        go explored to_explore so_far_rel
            | n `notElem` explored = do
                -- Find relevent bindings from the imports
                rel_binds <- filterM (\(i, _) -> liftM2 (==) (valNameLookup $ varName i) (return n)) binds
                let n_rel_call = S.toList . mconcat $ map (relVar . snd) rel_binds
                n_rel_call_g2 <- mapM (valNameLookup . varName) n_rel_call

                -- Find relevant local bindings to search deeper for needed imports
                let local_names = maybe S.empty topVarNames $ HM.lookup n local_binds
                -- liftIO . putStrLn $ "n = " ++ show n ++  "     local = " ++ show (length local_names) ++ "     ns = " ++ show (length ns)

                let ns' = ((S.fromList n_rel_call_g2 <> local_names) `S.difference` explored) <> ns
                    explored' = S.insert n explored
                go explored' ns' (rel_binds ++ so_far_rel)
            | otherwise = go explored ns so_far_rel
            where
                (n, ns) = fromJust $ S.minView to_explore

topVarNames :: L.Expr -> S.Set L.Name
topVarNames = go HS.empty
    where
        go bound (L.Var (Id n _)) | n `notElem` bound = S.singleton n
        go bound (L.Lam _ (Id b _) e) = go (HS.insert b bound) e
        go bound (L.Let kvs e) =
            let
                bound' = foldr HS.insert bound (map (L.idName . fst) kvs) 
            in
            S.unions $ map (go bound') (e:map snd kvs)
        go bound (L.Case e cvar _ as) =
            let
                bound' = HS.insert (L.idName cvar) bound

                add (L.DataAlt _ is) = foldr (HS.insert) bound' (map L.idName is)
                add (L.LitAlt _) = bound'
                add L.Default = bound'
            in
            S.unions $ go bound' e:map (\(L.Alt am ae) -> go (add am) ae) as
        go bound e = evalChildren (go bound) e

-- Compute the set of variables used in a (GHC Core) Expr
relVar :: GHC.CoreExpr -> S.Set GHC.Id
relVar = go S.empty
    where
        go bound (GHC.Var i) | i `notElem` bound = S.singleton i
                            | otherwise = S.empty
        go _ (GHC.Lit _) = S.empty
        go bound (GHC.App e1 e2) = go bound e1 <> go bound e2
        go bound (GHC.Lam i e) = go (S.insert i bound) e
        go bound (GHC.Let b e) =
            let
                newIds (NonRec i _) = S.singleton i
                newIds (Rec nr_es) = S.fromList $ map fst nr_es

                bound' = bound `S.union` newIds b

                relB (NonRec _ nr_e) = go bound' nr_e
                relB (Rec nr_es) = mconcat $ map (go bound' . snd) nr_es
            in
            relB b <> go bound' e
        go bound (GHC.Case e i _ as) =
            let
                bound' = S.insert i bound
            in
            go bound' e <> mconcat (map (\(GHC.Alt _ is a_e) -> go (foldr S.insert bound' is) a_e) as)
        go bound (GHC.Cast e _) = go bound e
        go bound (GHC.Tick _ e) = go bound e
        go _ (GHC.Type _) = S.empty
        go _ (GHC.Coercion _) = S.empty

annotationsOn :: Data a => ModGuts -> CoreBndr -> CoreM [a]
annotationsOn guts bndr = do
  (_, anns) <- getAnnotations deserializeWithData guts
  return $ lookupWithDefaultUFM anns [] (varName bndr)

getModuleAnnot :: ModGuts -> CoreM [String]
getModuleAnnot modguts = do
    (mod_anns, _) <- getAnnotations deserializeWithData modguts
    case lookupModuleEnv mod_anns (mg_module modguts) of
            Just anns -> return anns
            Nothing   -> return []

adjustFunctions :: Config -> NameMap -> ExtractedG2 -> ExtractedG2
adjustFunctions config nm ex_g2 =
    let
        using_seq = smt_strings config == UseSMTStrings || useSMTSeqs (smt_prim_lists config)
        basic_adjust = adjustMkSymbolicPrim SNoLog "pSymGen#" (Just "G2.Plugin.Prim") nm
                     . adjustFunction ("$&&", Just "G2.Plugin.Prim") nm (callPrim nm "&&#")
                     . adjustFunction ("$||", Just "G2.Plugin.Prim") nm (callPrim nm "||#")
                     . adjustAssert "assert" "G2.Plugin" nm
                     $ adjustAssume (Just "G2.Plugin.Unsafe") nm ex_g2
    in
    if using_seq then
        -- Replace functions in G2.Plugin.Prim
          adjustFunction ("pSmtEq#", Just "G2.Plugin.Prim") nm (callPrimIgnoringEq nm "strEq#")
        . adjustFunction ("pSmtLen#", Just "G2.Plugin.Prim") nm (callPrim nm "strLen#")
        . adjustFunction ("pSmtNth#", Just "G2.Plugin.Prim") nm (callPrim nm "seqNthInt#")
        . adjustFunction ("pSmtUpdate#", Just "G2.Plugin.Prim") nm (callPrim nm "strUpdate#")
        . adjustFunction ("pSmtExtract#", Just "G2.Plugin.Prim") nm (callPrim nm "strSubstr#")
        . adjustFunction ("pSmtAppend#", Just "G2.Plugin.Prim") nm (callPrim nm "strAppend#")
        . adjustFunction ("pSmtAt#", Just "G2.Plugin.Prim") nm (callPrim nm "strAt#")
        . adjustFunction ("pSmtContains#", Just "G2.Plugin.Prim") nm (callPrimIgnoringEq nm "strContains#")
        . adjustFunction ("pSmtIndexOf#", Just "G2.Plugin.Prim") nm (callPrimIgnoringEq nm "strIndexOf#")
        . adjustFunction ("pSmtReplace#", Just "G2.Plugin.Prim") nm (callPrim nm "strReplace#")
        . adjustFunction ("pSmtReplaceAll#", Just "G2.Plugin.Prim") nm (callPrim nm "strReplaceAll#")
        . adjustFunction ("pSmtReverse#", Just "G2.Plugin.Prim") nm (callPrim nm "strReverse#")
        . adjustFunction ("pSmtPrefixOf#", Just "G2.Plugin.Prim") nm (callPrimIgnoringEq nm "strPrefixOf#")
        . adjustFunction ("pSmtSuffixOf#", Just "G2.Plugin.Prim") nm (callPrimIgnoringEq nm "strSuffixOf#")

        . adjustFunction ("pBuildLitTable#", Just "G2.Plugin.Prim") nm (callPrim nm "buildLitTable#")
        . adjustFunction ("pSmtMap#", Just "G2.Plugin.Prim") nm (callPrim nm "smtMap#")
        . adjustFunction ("pSmtFoldLeft#", Just "G2.Plugin.Prim") nm (callPrim nm "smtFoldLeft#")
        . adjustFunction ("pSmtFoldLeftI#", Just "G2.Plugin.Prim") nm (callPrim nm "smtFoldLeftI#")

        . adjustFunction ("pIsSMTRep#", Just "G2.Plugin.Prim") nm (callPrim nm "isSMTRep#")

        . adjustFunction ("pSmtReRange#", Just "G2.Plugin.Prim") nm (callPrim nm "reRange#")
        . adjustFunction ("pSmtInRe#", Just "G2.Plugin.Prim") nm (callPrim nm "inRe#")
        . adjustFunction ("pSmtToRe#", Just "G2.Plugin.Prim") nm (callPrim nm "toRe#")
        . adjustFunction ("pSmtReNone#", Just "G2.Plugin.Prim") nm (callPrim nm "reNone#")
        . adjustFunction ("pSmtReAll#", Just "G2.Plugin.Prim") nm (callPrim nm "reAll#")
        . adjustFunction ("pSmtReAllChar#", Just "G2.Plugin.Prim") nm (callPrim nm "reAllChar#")
        . adjustFunction ("pSmtReConcat#", Just "G2.Plugin.Prim") nm (callPrim nm "reConcat#")
        . adjustFunction ("pSmtReUnion#", Just "G2.Plugin.Prim") nm (callPrim nm "reUnion#")
        . adjustFunction ("pSmtReInter#", Just "G2.Plugin.Prim") nm (callPrim nm "reInter#")
        . adjustFunction ("pSmtReComp#", Just "G2.Plugin.Prim") nm (callPrim nm "reComp#")
        . adjustFunction ("pSmtReStar#", Just "G2.Plugin.Prim") nm (callPrim nm "reStar#")
        -- Replace functions in this module
        . adjustFunction ("smtMap'", Just "G2.Plugin") nm (callPrimMod nm "pMap" (Just "G2.Plugin"))
        . adjustFunction ("smtFoldLeft'", Just "G2.Plugin") nm (callPrimMod nm "pFoldLeft" (Just "G2.Plugin"))
        . adjustFunction ("smtZip", Just "G2.Plugin") nm (callPrimMod nm "pZip" (Just "G2.Plugin"))
        $ basic_adjust
    else
        basic_adjust

callPrim :: NameMap -> TX.Text -> L.Expr 
callPrim nm n = callPrimMod nm n (Just "GHC.Prim")

callPrimMod :: NameMap -> TX.Text -> Maybe TX.Text -> L.Expr 
callPrimMod nm n m_mod =
    case HM.lookup (n, m_mod) nm of
        Just prim_n -> L.Var (Id prim_n TyUnknown)
        Nothing -> error $ "callPrim: primitive not found" ++ show n ++ "\n" ++ show m_mod

callPrimIgnoringEq :: NameMap -> TX.Text -> L.Expr 
callPrimIgnoringEq nm n =
    let
        ty_i = Id (Name "a" Nothing 0 Nothing) TYPE
        eq_i = Id (Name "e" Nothing 0 Nothing) TYPE
    in
    case HM.lookup (n, Just "GHC.Prim") nm of
        Just prim_n -> L.Lam TypeL ty_i . L.Lam TermL eq_i $ L.App (L.Var (Id prim_n TyUnknown)) (L.Var ty_i)
        Nothing -> error "callPrim: primitive not found"

------------------------------------------------------------------------------
-- Symbolic Type class
------------------------------------------------------------------------------
class Symbolic base sym where
    toSymbolic :: base -> sym
    fromSymbolic :: sym -> base

    default fromSymbolic :: Eq sym => sym -> base
    fromSymbolic x = let !y = pSymGen# @base in assume (x == toSymbolic y) y

------------------------------------------------------------------------------
-- Functions for use in plugins
------------------------------------------------------------------------------
smtEq :: Eq a => [a] -> [a] -> Bool
smtEq xs ys = xs `evalSeq` ys `evalSeq` pSmtEq# xs ys

smtLen :: [a] -> Int
smtLen xs = xs `evalSeq` I# (pSmtLen# xs)

smtNth :: [a] -> Int -> a
smtNth xs (I# x) = xs `evalSeq` pSmtNth# xs x

smtExtract :: [a] -> Int -> Int -> [a]
smtExtract xs (I# i) (I# j) = xs `evalSeq` pSmtExtract# xs i j

($++) :: [a] -> [a] -> [a]
($++) = smtAppend

smtAppend :: [a] -> [a] -> [a]
smtAppend xs ys = xs `evalSeq` ys `evalSeq` pSmtAppend# xs ys

smtAt :: [a] -> Int -> [a]
smtAt xs (I# x) = xs `evalSeq` pSmtAt# xs x

smtContains :: Eq a => [a] -> [a] -> Bool
smtContains xs ys = xs `evalSeq` ys `evalSeq` pSmtContains# xs ys

smtIndexOf :: Eq a => [a] -> [a] -> Int -> Int
smtIndexOf xs ys (I# i) = xs `evalSeq` ys `evalSeq` I# (pSmtIndexOf# xs ys i)

smtReplace :: [a] -> [a] -> [a] -> [a]
smtReplace xs ys zs = xs `evalSeq` ys `evalSeq` zs `evalSeq` pSmtReplace# xs ys zs

smtReplaceAll :: [a] -> [a] -> [a] -> [a]
smtReplaceAll xs ys zs = xs `evalSeq` ys `evalSeq` zs `evalSeq` pSmtReplaceAll# xs ys zs

smtReverse :: [a] -> [a]
smtReverse xs = xs `evalSeq` pSmtReverse# xs

smtUpdate :: [a] -> Int -> [a] -> [a]
smtUpdate xs (I# x) ys = xs `evalSeq` ys `evalSeq` pSmtUpdate# xs x ys

smtPrefixOf :: Eq a => [a] -> [a] -> Bool
smtPrefixOf xs ys = xs `evalSeq` ys `evalSeq` pSmtPrefixOf# xs ys

smtSuffixOf :: Eq a => [a] -> [a] -> Bool
smtSuffixOf xs ys = xs `evalSeq` ys `evalSeq` pSmtSuffixOf# xs ys

smtMap :: (a -> b) -> [a] -> [b]
smtMap f xs = xs `evalSeq` smtMap' f xs 

smtMap' :: (a -> b) -> [a] -> [b]
smtMap' = map
{-# NOINLINE smtMap' #-}

pMap :: (a -> b) -> [a] -> [b]
pMap f xs = 
    let !(LTI lt success inLT partial) = pBuildLitTable# f
        !mapped = pSmtMap# lt xs
        !pt_a = if not partial then True else pSmtFoldLeft# (\acc e -> acc $&& inLT e) True xs
    in assume pt_a $ if success then mapped else map f xs

-- type FuncTable a b = LitTableInfo a b

-- buildFT :: (a -> b) -> FuncTable a b
-- buildFT f = pBuildLitTable# f

-- appFT :: FuncTable a b -> a -> b
-- appFT (LTI lt success inLt partial) =
--     let !pt_a = if not partial then True else pSmtFoldLeft# (\acc e -> acc $&& inLT e) True xs

smtFoldLeft :: (a -> b -> a) -> a -> [b] -> a
smtFoldLeft f !x xs = xs `evalSeq` smtFoldLeft' f x xs 

smtFoldLeft' :: (a -> b -> a) -> a -> [b] -> a
smtFoldLeft' =  F.foldl'
{-# NOINLINE smtFoldLeft' #-}

pFoldLeft :: (a -> b -> a) -> a -> [b] -> a
pFoldLeft f x xs =
    let !(LTI lt success _ {- inLT -} partial) = pBuildLitTable# f
        !folded = pSmtFoldLeft# lt x xs
        -- !pt_a = if not partial then True else pSmtFoldLeft# (\acc e -> acc $&& inLT e) True xs
    in if success && not partial then folded else F.foldl' f x xs

-- smtFoldLeftI :: (Int -> a -> b -> a) -> Int -> a -> [b] -> a
-- smtFoldLeftI f (I# i) !x xs =
--     let f' j = f (I# j) in
--     xs `evalSeq` pSmtFoldLeftI# f' i x xs 

smtReRange :: String -> String -> String
smtReRange xs ys = xs `evalSeq` ys `evalSeq` pSmtReRange# xs ys

smtInRe :: String -> String -> Bool
smtInRe xs rl = xs `evalSeq` rl `evalSeq` pSmtInRe# xs rl

smtToRe :: String -> String
smtToRe xs = xs `evalSeq` pSmtToRe# xs

smtReNone :: String
smtReNone = pSmtReNone#

smtReAll :: String
smtReAll = pSmtReAll#

smtReAllChar :: String
smtReAllChar = pSmtReAllChar#

smtReConcat :: String -> String -> String
smtReConcat f s = f `evalSeq` s `evalSeq` pSmtReConcat# f s

smtReUnion :: String -> String -> String
smtReUnion f s = f `evalSeq` s `evalSeq` pSmtReUnion# f s

smtReInter :: String -> String -> String
smtReInter f s = f `evalSeq` s `evalSeq` pSmtReInter# f s

smtReStar :: String -> String
smtReStar r = r `evalSeq` pSmtReStar# r

smtReComp :: String -> String
smtReComp r = r `evalSeq` pSmtReComp# r

-- Extended Functions

smtFilter :: (a -> Bool) -> [a] -> [a]
smtFilter p = smtFoldLeft (\acc e -> if p e then acc $++ [e] else acc) []

smtConcat :: [[a]] -> [a]
smtConcat = smtFoldLeft (\acc ys -> acc $++ ys) []

smtAny :: (a -> Bool) -> [a] -> Bool
smtAny p = smtFoldLeft (\acc x -> p x || acc) False

smtAll :: (a -> Bool) -> [a] -> Bool
smtAll p = smtFoldLeft (\acc x -> p x && acc) True

smtTake :: Int -> [a] -> [a]
smtTake n xs = smtExtract xs 0 n

smtDrop :: Int -> [a] -> [a]
smtDrop n xs = 
  if n >= 0
    then smtExtract xs n (smtLen xs - n)
    else xs

smtZip :: (Eq a, Eq b) => [a] -> [b] -> [(a, b)]
smtZip = zip

pZip :: (Eq a, Eq b) => [a] -> [b] -> [(a, b)]
pZip xs ys | smtLen xs < smtLen ys = exists (\zs -> xs `smtEq` smtMap fst zs
                                                 && smtMap snd zs `smtPrefixOf` ys)
           | otherwise = exists (\zs -> smtMap fst zs `smtPrefixOf` xs
                                     && ys `smtEq` smtMap snd zs)

-- Forcing Evaluation

{-# NOINLINE evalSeq #-}
evalSeq :: [a] -> b -> b
evalSeq xs b = evalSeq' xs `seq` b

evalSeq' :: [a] -> [a]
evalSeq' xs = go xs
  where
    go ys | pIsSMTRep# ys = ys
    go !ys | pIsSMTRep# ys = ys
    go [] = []
    go ((!y):ys) = let !ys' = go ys in y:ys'

-- Equivalence Checking
tryMaybe :: IO a -> IO (Maybe a)
tryMaybe a = Ex.catch (a >>= \v -> return (Just v)) (\(_ :: Ex.SomeException) -> return Nothing)

tryMaybeUnsafe :: a -> Maybe a
tryMaybeUnsafe x = unsafePerformIO $ tryMaybe (let !y = x in return y)

comp :: Eq a => a -> a -> a
comp real_def smt_def = 
    let b = tryMaybeUnsafe smt_def == tryMaybeUnsafe real_def in G2.Plugin.assert b real_def

------------------------------------------------------------------------------
-- Configs
------------------------------------------------------------------------------

data PluginConfig = PluginConfig { only_run_in :: Maybe [String]
                                 , logs_folder :: Maybe FilePath
                                 , check_term :: V.TermCheck
                                 , g2_config :: Config }

pluginConfig :: String -> ParserInfo PluginConfig
pluginConfig homedir =
    info ((PluginConfig
                <$> option (maybeReader (Just . Just . splitOn ','))
                    (long "only-run-in"
                        <> metavar "F"
                        <> value Nothing
                        <> help "folder to store logs in")
                <*> option (maybeReader (Just . Just))
                    (long "logs-folder"
                        <> metavar "F"
                        <> value Nothing
                        <> help "folder to store logs in")
                <*> flag V.DoTermCheck V.NoTermCheck (long "no-term-check" <> help "Do not check termination")
                <*> mkConfig homedir) <**> helper)
          ( fullDesc
          <> progDesc "G2 Symbolic Execution Plugin"
          <> header "The G2 Symbolic Execution Engine" )