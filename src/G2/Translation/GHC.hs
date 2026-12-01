{-# LANGUAGE CPP #-}

#if MIN_VERSION_GLASGOW_HASKELL(9,0,2,0)

module G2.Translation.GHC ( module GHC
                          , module GHC.Core
                          , module GHC.Core.Class
                          , module GHC.Core.Coercion
                          , module GHC.Core.Coercion.Axiom
                          , module GHC.Core.DataCon
                          , module GHC.Core.FamInstEnv
                          , module GHC.Core.InstEnv
                          , module GHC.Core.TyCo.Rep
                          , module GHC.Core.TyCon
                          , module GHC.Data.FastString
                          , module GHC.Data.Pair
                          , module GHC.Driver.Main
                          , module GHC.Driver.Session
-- 
#if __GLASGOW_HASKELL__ == 900 && __GLASGOW_HASKELL_PATCHLEVEL1__ == 2
                          , module GHC.Driver.Types
#else
                          , module GHC.Types.SourceError
#endif
                          , module GHC.Iface.Tidy
                          , module GHC.Paths
                          , module GHC.Types.Avail
                          , module GHC.Types.Id.Info
                          , module GHC.Types.Literal
                          , module GHC.Types.Name
                          , module GHC.Types.SrcLoc
                          , module GHC.Types.Unique
                          , module GHC.Types.Var
                          , module GHC.Unit.Types
#if MIN_VERSION_GLASGOW_HASKELL(9,2,0,0)
                          , module GHC.Platform.Ways
                          , module GHC.Types.Tickish
                          , module GHC.Types.TypeEnv
                          , module GHC.Unit.Module.Deps
                          , module GHC.Unit.Module.ModDetails
                          , module GHC.Unit.Module.ModGuts

                          , HscTarget
#else
                          , module GHC.Driver.Types
                          , module GHC.Driver.Ways
#endif
#if MIN_VERSION_GLASGOW_HASKELL(9,3,0,0)
                          , module GHC.Driver.Config.Tidy
#endif
#if MIN_VERSION_GLASGOW_HASKELL(9,5,0,0)
#else
                          , module GHC.Unit.Module.Name
#endif
#if MIN_VERSION_GLASGOW_HASKELL(9,8,0,0)
                          , module GHC.Utils.Word64
#endif
#if MIN_VERSION_GLASGOW_HASKELL(9,14,0,0)
                          , classTyCon
                          , isUnaryClassId
                          , module GHC.Driver.Config.CoreToStg.Prep
                          , module GHC.CoreToStg.AddImplicitBinds
                          , module GHC.Driver.Env.Types
#endif

                          ) where
import GHC
import GHC.Core ( Alt (..)
                , AltCon (..)
                , Bind (..)
                , CoreAlt
                , CoreBind
                , CoreExpr
                , CoreProgram
                , CoreRule (..)
                , Expr (..)

#if MIN_VERSION_GLASGOW_HASKELL(9,2,0,0)
#else
                , Tickish (..)
#endif

                , bindersOf)
import GHC.Core.Class (classAllSelIds, className, classSCTheta, classTyVars)
import GHC.Core.Coercion
import GHC.Core.Coercion.Axiom
import GHC.Core.DataCon
import GHC.Core.FamInstEnv hiding (pprFamInst)
import GHC.Core.InstEnv
import GHC.Core.TyCo.Rep
import GHC.Core.TyCon
import GHC.Data.FastString
import GHC.Data.Pair
import GHC.Driver.Main
import GHC.Driver.Session
#if __GLASGOW_HASKELL__ == 900 && __GLASGOW_HASKELL_PATCHLEVEL1__ == 2
import GHC.Driver.Types
#else 
import GHC.Types.SourceError
#endif
import GHC.Iface.Tidy
import GHC.Paths
import GHC.Types.Avail
import GHC.Types.Id.Info
import GHC.Types.Literal
import GHC.Types.Name hiding (varName)
import GHC.Types.SrcLoc
import GHC.Types.Unique
import GHC.Types.Var
import GHC.Unit.Types

#if MIN_VERSION_GLASGOW_HASKELL(9,8,0,0)
import GHC.Utils.Word64
#endif

#if MIN_VERSION_GLASGOW_HASKELL(9,5,0,0)
#else
import GHC.Unit.Module.Name
#endif

#if MIN_VERSION_GLASGOW_HASKELL(9,3,0,0)
import GHC.Driver.Config.Tidy
#endif

#if MIN_VERSION_GLASGOW_HASKELL(9,14,0,0)
import GHC.Core.Class (classTyCon)
import GHC.Core.Utils (isUnaryClassId)
import GHC.Driver.Config.CoreToStg.Prep
import GHC.CoreToStg.AddImplicitBinds
import GHC.Driver.Env.Types
#endif

#if MIN_VERSION_GLASGOW_HASKELL(9,2,0,0)
import GHC.Platform.Ways
import GHC.Types.Tickish
import GHC.Types.TypeEnv
import GHC.Unit.Module.Deps
import GHC.Unit.Module.ModDetails
import GHC.Unit.Module.ModGuts

type HscTarget = Backend
#else
import GHC.Driver.Types
import GHC.Driver.Ways
#endif

#else

module G2.Translation.GHC ( module Avail
                          , module Class
                          , module CoAxiom
                          , module Coercion
                          , module CoreSyn
                          , module DataCon
                          , module DynFlags
                          , module FamInstEnv
                          , module FastString
                          , module GHC
                          , module GHC.Paths
                          , module HscMain
                          , module HscTypes
                          , module IdInfo
                          , module InstEnv
                          , module Literal
                          , module Module
                          , module Name
                          , module Pair
                          , module SrcLoc
                          , module TidyPgm
                          , module TyCon
                          , module TyCoRep
                          , module Unique
                          , module Var) where

import Avail
import Class (classAllSelIds, className, classSCTheta, classTyVars)
import CoAxiom
import Coercion
import CoreSyn
import DataCon
import DynFlags
import FamInstEnv hiding (pprFamInst)
import FastString
import GHC hiding (AnnKeywordId (..), AnnExpr' (..))
import GHC.Paths
import HscMain
import HscTypes
import IdInfo
import InstEnv
import Literal
import Module
import Name hiding (varName)
import Pair
import SrcLoc
import TidyPgm
import TyCon
import TyCoRep
import Unique
import Var

#endif
