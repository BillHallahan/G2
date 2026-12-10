{-# LANGUAGE CPP, DeriveDataTypeable, FlexibleContexts, LambdaCase, OverloadedStrings #-}
{-# OPTIONS_GHC -Wno-incomplete-patterns #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

module Main where

import Test.Tasty
import Test.Tasty.HUnit ( testCase, assertBool, assertFailure )
import Test.Tasty.Options
import Test.Tasty.Runners

import G2.Config

import G2.Interface
import G2.Language as G2
import G2.Lib.Printers

import G2.Verify.Config
import G2.Verify.Interface

import Control.Exception
import Data.Maybe
import Data.Proxy
import Data.Tagged
import qualified Data.Text as T
import System.Environment
import System.FilePath

import PeanoTest
import HigherOrderMathTest
import DefuncTest
import CaseTest
import Expr
import ExecSkip
import Simplifications
import Solver
import Typing
import UnionFindTests
import UFMapTests

import RewriteVerify.RewriteVerifyTest
import G2.Translation

import InputOutputTest
import Reqs
import TestUtils

import Data.List

-- Run with no arguments for default test cases.
-- All default test cases should pass.
-- Run with flag '--test-options="todo yes"' to run test cases corresponding to to-be-fixed bugs.
main :: IO ()
main = do
    as <- getArgs
    let todo = "--todo" `elem` as
    defaultMainWithIngredients
        (defaultIngredients ++ 
            [TestReporter 
                [ Option (Proxy :: Proxy ToDo) ] 
                (\_ _ -> Just (\_ -> return (\_ -> return False)))
            ])
        (if todo then todoTests else tests)

tests :: TestTree
tests = testGroup "Tests"
        [ sampleTests
        , testFileTests
        , extensionTests
        , baseTests
        , primTests
        , ioTests

        , verifierTests

        , exprTests
        , typingTests
        , execSkipTests
        , simplificationTests
        , solverTests
        , ufMapQuickcheck
        , unionFindQuickcheck
        -- , fuzzExecutionQuickCheck
        
        , rewriteTests
        ]

timeout :: Timeout
timeout = mkTimeout 1

-- Test based on examples that are also good for demos
sampleTests :: TestTree
sampleTests = testGroup "Samples"
    [
      checkExprAssert "tests/Samples/Peano.hs" 900 (Just "equalsFour") "add"
        [RForAll $ not . peano_4_out, AtLeast 10]
    , checkExprAssumeAssert "tests/Samples/Peano.hs" 900 (Just "fstIsEvenAddToFour") (Just "fstIsTwo") "add"
        [RExists peano_0_4, RExists peano_4_0, Exactly 2]
    , checkExprAssumeAssert "tests/Samples/Peano.hs" 1200 (Just "multiplyToFour") (Just "equalsFour") "add"
        [RExists peano_1_4_5, RExists peano_4_1_5, Exactly 2]
    , checkExprAssumeAssert "tests/Samples/Peano.hs" 750 (Just "eqEachOtherAndAddTo4") Nothing "add"
        [RForAll peano_2_2, Exactly 1]
    , checkExprAssumeAssert "tests/Samples/Peano.hs" 600 (Just "equalsFour") Nothing "add"
        [ RExists peano_0_4
        , RExists peano_1_3
        , RExists peano_2_2
        , RExists peano_3_1
        , RExists peano_4_0
        , Exactly 5]
    , checkExprAssumeAssert "tests/Samples/Peano.hs" 750 (Just "equalsFour") Nothing "multiply"
        [ RExists peano_1_4
        , RExists peano_2_2
        , RExists peano_4_1
        , Exactly 3]

    , checkExprAssume "tests/Samples/HigherOrderMath.hs" 800 (Just "isTrue0") "notNegativeAt0NegativeAt1"
        [RExists negativeSquareRes, AtLeast 1]
    , checkExprAssume "tests/Samples/HigherOrderMath.hs" 600 (Just "isTrue1") "fixed"
        [ RExists abs2NonNeg
        , RExists squareRes
        , RExists fourthPowerRes
        , RForAll allabs2NonNeg
        , AtLeast 4]
    , checkExpr "tests/Samples/HigherOrderMath.hs" 600 "fixed" [ RExists abs2NonNeg
                                                               , AtLeast 4]
    , checkExprAssumeAssert "tests/Samples/HigherOrderMath.hs" 450 (Just "isTrue2") Nothing "sameFloatArgLarger"
        [ RExists addRes
        , RExists subRes
        , AtLeast 2]
    , checkExpr "tests/Samples/HigherOrderMath.hs" 600 "functionSatisfies" [RExists functionSatisfiesRes, AtLeast 1]
    , checkExprWithConfig "tests/Samples/HigherOrderMath.hs" Nothing Nothing Nothing
                                "approxSqrt" [AtLeast 2] (do config <- mkConfigTestIO; return $ config { fp_handling = RationalFP })
    -- The below test fails because Z3 returns unknown.
    -- , checkExprAssume "tests/Samples/HigherOrderMath.hs" 1200 (Just "isTrue2") "sameFloatArgLarger" 2
    --                                                             [ RExists approxSqrtRes
                                                                -- , RExists pythagoreanRes
                                                                -- , AtLeast 2]
    
    , checkExprAssumeAssert "tests/Samples/McCarthy91.hs" 1000 (Just "lessThan91") Nothing "mccarthy"
        [ RForAll (\[App _ (Lit (LitInt x)), _] -> x <= 100)
        , AtLeast 1]
    , checkExprAssumeAssert "tests/Samples/McCarthy91.hs" 400 (Just "greaterThan10Less") Nothing "mccarthy"
        [ RForAll (\[App _ (Lit (LitInt x)), _] -> x > 100)
        , AtLeast 1]
    , checkExprAssumeAssert "tests/Samples/McCarthy91.hs" 1000 (Just "lessThanNot91") Nothing "mccarthy" [Exactly 0]
    , checkExprAssumeAssert "tests/Samples/McCarthy91.hs" 1000 (Just "greaterThanNot10Less") Nothing "mccarthy"
        [Exactly 0]

    , checkInputOutput "tests/Samples/GetNth.hs" "getNth" 600 [AtLeast 10]
    , checkInputOutputs "tests/Samples/GetNthPoly.hs" [ ("getNthInt", 600, [AtLeast 10])
                                                      , ("getNthX", 600, [AtLeast 10])
                                                      , ("getNthPeano", 600, [AtLeast 10])
                                                      , ("getNthCListInt", 600, [AtLeast 10])
                                                      , ("getNthCListX", 600, [AtLeast 10])
                                                      , ("getNth", 1000, [AtLeast 10])

                                                      , ("cfmapInt", 1000, [AtLeast 10])
                                                      , ("cfmapIntX", 1600, [AtLeast 10])
                                                      , ("cfmapIntCListInt", 300, [AtLeast 2]) ]

    , checkExprReaches "tests/Samples/GetNthErr.hs" 1200 Nothing Nothing (Just "error") "getNth"
        [AtLeast 8, RForAll errors]

    , checkInputOutputs "tests/Samples/FoldlUses.hs" [ ("sum_foldl", 1600, [AtLeast 3])
                                                     , ("dotProd", 1000, [AtLeast 3]) ]

    , checkInputOutputs "tests/Samples/FoldlUsesPoly.hs" [ ("sumMinAndMax", 600, [AtLeast 10])
                                                         , ("maxes", 400, [AtLeast 10])
                                                         , ("switchInt", 400, [AtLeast 1])
                                                         , ("getInInt", 400, [AtLeast 1])
                                                         , ("switchP", 400, [AtLeast 1]) ]

    , checkInputOutput "tests/Samples/NQueens.hs" "allQueensSafe" 2000 [AtLeast 14]

    ]

-- Tests that are intended to ensure a specific feature works, but that are not neccessarily interesting beyond that
testFileTests :: TestTree
testFileTests = testGroup "TestFiles"
    [
      checkInputOutputs "tests/TestFiles/Array1.hs" [ ("buildArray1", 15000, [AtLeast 1])
                                                    , ("buildArray2", 15000, [AtLeast 1])]
    , checkExpr "tests/TestFiles/IfTest.hs" 400 "f"
        [ RForAll (\[App _ (Lit (LitInt x)), App _ (Lit (LitInt y)), App _ (Lit (LitInt r))] -> 
            if x == y then r == x + y else r == y)
        , AtLeast 2]

    , checkExprAssert "tests/TestFiles/AssumeAssert.hs" 400 (Just "assertGt5") "outShouldBeGt5" [Exactly 0]
    , checkExprAssert "tests/TestFiles/AssumeAssert.hs" 400 (Just "assertGt5") "outShouldBeGe5" [AtLeast 1]
    , checkExprAssumeAssert "tests/TestFiles/AssumeAssert.hs" 400
        (Just "assumeGt5") (Just "assertGt5") "outShouldBeGt5" [Exactly 0]
    , checkExprAssumeAssert "tests/TestFiles/AssumeAssert.hs" 400
        (Just "assumeGt5") (Just "assertGt5") "outShouldBeGe5" [Exactly 0]

    , checkInputOutputs "tests/TestFiles/Char.hs" [ ("char", 400, [Exactly 2])
                                                  , ("f", 1000, [AtLeast 3])
                                                  , ("g", 1000, [AtLeast 8])
                                                  , ("isDigitTest", 1000, [AtLeast 2])
                                                  , ("toUp", 5000, [Exactly 6])
                                                  , ("toLow", 5000, [Exactly 6]) ]

    , checkExpr "tests/TestFiles/CheckSq.hs" 400 "checkSq"
        [AtLeast 2, RExists (\[x, _] -> isInt x (\x' -> x' == 3 || x' == -3))]

    , checkExpr "tests/TestFiles/Defunc1.hs" 400 "f"
        [RExists defunc1Add1, RExists defunc1Multiply2, RExists defuncB, AtLeast 3]
    , checkInputOutputs "tests/TestFiles/Defunc1.hs" [ ("x", 400, [AtLeast 1])
                                                     , ("mapYInt", 600, [AtLeast 1])
                                                     , ("makeMoney", 600, [AtLeast 2])
                                                     , ("compZZ", 1600, [AtLeast 2])
                                                     , ("compZZ2", 1600, [AtLeast 2]) ]

    , checkInputOutput "tests/TestFiles/Defunc2.hs" "funcMap" 500 [AtLeast 30]

    , checkInputOutput "tests/TestFiles/Ix.hs" "ixRange1" 1000 [AtLeast 10]

    , checkInputOutput "tests/TestFiles/ListComp.hs" "list1" 10000 [Exactly 1]

    , checkInputOutput "tests/TestFiles/Imports/MakesSound.hs" "makesSound" 1000 [Exactly 3]
    , checkInputOutput "tests/TestFiles/Imports/Underscore/Main.hs" "call" 1000 [AtLeast 5]

    , checkExpr "tests/TestFiles/MultCase.hs" 400 "f"
        [ RExists (\[App _ (Lit (LitInt x)), y] -> x == 2 && getBoolB y id)
        , RExists (\[App _ (Lit (LitInt x)), y] -> x == 1 && getBoolB y id)
        , RExists (\[App _ (Lit (LitInt x)), y] -> x /= 2 && x /= 1 && getBoolB y not)]

    , checkExprAssumeAssert "tests/TestFiles/LetFloating/LetFloating.hs" 400 (Just "output6") Nothing "f"
        [AtLeast 1, RExists (\[App _ (Lit (LitInt x)), _] -> x == 6)]
    , checkExprAssumeAssert "tests/TestFiles/LetFloating/LetFloating2.hs" 400 (Just "output16") Nothing "f"
        [AtLeast 1, RExists (\[App _ (Lit (LitInt x)), _] -> x == 15)]
    , checkExprAssumeAssert "tests/TestFiles/LetFloating/LetFloating3.hs" 600 (Just "output32") Nothing "f"
        [AtLeast 1, RExists (\[App _ (Lit (LitInt x)), _] -> x == 4)]
    , checkExprAssumeAssert "tests/TestFiles/LetFloating/LetFloating4.hs" 400 (Just "output12") Nothing "f"
        [AtLeast 1, RExists (\[App _ (Lit (LitInt x)), _] -> x == 11)]
    , checkExprAssumeAssert "tests/TestFiles/LetFloating/LetFloating5.hs" 400 (Just "output19") Nothing "f"
        [AtLeast 1, RForAll (\[App _ (Lit (LitInt x)), App _ (Lit (LitInt y)), _] -> x + y + 1 == 19)]
    , checkExprAssumeAssert "tests/TestFiles/LetFloating/LetFloating6.hs" 400 (Just "output32") Nothing "f"
        [AtLeast 1, RExists (\[App _ (Lit (LitInt x)), _] -> x == 25)]

    , checkExpr "tests/TestFiles/TypeClass/TypeClass1.hs" 400 "f" [RExists (\[x, y] -> x == y), Exactly 1]
    , checkExpr "tests/TestFiles/TypeClass/TypeClass2.hs" 400 "f" [RExists (\[x, y] -> x == y), Exactly 1]
    , checkExpr "tests/TestFiles/TypeClass/TypeClass3.hs" 400 "f"
        [RExists (\[x, y] -> getIntB x $ \x' -> getIntB y $ \y' -> x' + 8 == y'), Exactly 1]
    , checkExpr "tests/TestFiles/TypeClass/TypeClass4.hs" 1000 "f" [AtLeast 1]

    , checkExprAssumeAssert "tests/TestFiles/TypeClass/HKTypeClass1.hs" 400 (Just "largeJ") Nothing "extractJ"
        [RForAll (\[x, ly@(App _ (Lit (LitInt y)))] -> appNthArgIs x (ly ==) 2 && y > 100), Exactly 1]
    , checkExprAssumeAssert "tests/TestFiles/TypeClass/HKTypeClass1.hs" 400 (Just "largeE") Nothing "extractE"
        [RForAll (\[x, ly@(App _ (Lit (LitInt y)))] -> appNthArgIs x (ly ==) 4 && y > 100), Exactly 1]
    , checkExpr "tests/TestFiles/TypeClass/HKTypeClass1.hs" 400 "changeJ"
        [RForAll (\[_, x, y] -> dcInAppHasName "J" x 2 && (dcInAppHasName "J" y 2 || isError y)), AtLeast 2]

    , checkExpr "tests/TestFiles/Case1.hs" 400 "f"
        [ RExists (\[App _ (Lit (LitInt x)), y] -> x < 0 && dcHasName "A" y)
        , RExists (\[App _ (Lit (LitInt x)), y] -> x >= 0 && dcHasName "C" y), Exactly 2]
    , checkExpr "tests/TestFiles/Case2.hs" 400 "f"
        [ RExists exists1
        , RExists exists2
        , RExists exists3
        , RExists exists4
        , AtLeast 4]

    , checkExprAssumeAssert "tests/TestFiles/Guards.hs" 400 (Just "g") Nothing "f"
        [AtLeast 1, RExists (\[dc, _] -> getBoolB dc id)]

    , checkExprAssumeAssert "tests/TestFiles/Infinite.hs" 400 (Just "g") Nothing "f"
        [AtLeast 1, RExists (\[App _ (Lit (LitInt x)), _] -> x <= 100 && x /= 80)]

    , checkExpr "tests/TestFiles/Strictness1.hs" 400 "f"
        [AtLeast 1, RExists (\[(App x (App _ (Lit (LitInt y))))] -> dcHasName "A" x && y == 9)]

    , checkExpr "tests/TestFiles/Where1.hs" 400 "f"
        [ RExists (\[App _ (Lit (LitInt x)), App _ (Lit (LitInt y))] -> x == 4 && y == 1)
        , RExists (\[App _ (Lit (LitInt x)), App _ (Lit (LitInt y))] -> x /= 4 && y == 1) ]
    
    , checkInputOutputs "tests/TestFiles/Error/Error1.hs" [ ("f", 800, [AtLeast 1])
                                                          , ("g", 800, [AtLeast 1]) ]
    , checkInputOutputs "tests/TestFiles/Error/Catch1.hs" [ ("f", 1000, [Exactly 1])
                                                          , ("g", 1000, [Exactly 2])
                                                          , ("patOrCall1", 3000, [Exactly 3])
                                                          , ("patOrCall2", 3000, [Exactly 3]) ]
    , checkInputOutputs "tests/TestFiles/Error/Catch2.hs" [ ("run", 1000, [Exactly 1]) ]
    , checkInputOutputs "tests/TestFiles/Error/Undefined1.hs" [ ("undefined1", 800, [AtLeast 1])
                                                              , ("undefined2", 800, [AtLeast 1])]
    , checkInputOutput "tests/TestFiles/Error/IrrefutError.hs" "f" 400 [AtLeast 2]

    , checkInputOutputs "tests/TestFiles/BadNames1.hs" [ ("abs'", 400, [Exactly 2])
                                                       , ("xswitch", 400, [AtLeast 10]) ]

    , checkInputOutputs "tests/TestFiles/ListCallStack.hs" [ ("indexOf", 400, [AtLeast 2]) 
                                                           , ("headOf", 400, [AtLeast 2])
                                                           , ("tailOf", 400, [AtLeast 2])
                                                           , ("lastOf", 400, [AtLeast 2])
                                                           , ("initOf", 400, [AtLeast 2])
                                                           , ("cycleOf", 400, [AtLeast 2]) ]

    , checkExpr "tests/TestFiles/PolyDataTy1.hs" 400 "f"
        [Exactly 2, RExists (\[x, _, y] -> x == y), RExists (\[_, App _ x, y] -> x == y)]
    , checkExpr "tests/TestFiles/PolyDataTy1.hs" 400 "getFstXIntInt"
        [AtLeast 2, RExists (\[x, y] -> isApp x && isError y)]
    , checkExpr "tests/TestFiles/PolyDataTy1.hs" 400 "sum" [AtLeast 3, RExists (\[x, y] -> isApp x && isError y)]

    , checkExprAssumeAssert "tests/TestFiles/MultiSplit.hs" 1000 (Just "equals1") Nothing "f" [Exactly 0]

    , checkExpr "tests/TestFiles/MatchesFunc1.hs" 400 "f"
        [RExists (\[x, y] -> getIntB x $ \x' -> getIntB y $ \y' ->  y' == 6 + x'), AtLeast 1]

    , checkInputOutput "tests/TestFiles/Read.hs" "concRead" 20000 [Exactly 1]

    , checkExpr "tests/TestFiles/RecordFields1.hs" 400 "f"
        [ RExists 
            (\[x, y] -> appNthArgIs x notCast 0
                     && appNthArgIs x (\x' -> getIntB x' $ \x'' -> getIntB y $ \y' -> x'' + 1 == y') 1)
        , Exactly 1]
    , checkExpr "tests/TestFiles/RecordFields1.hs" 400 "fCall" [RExists (\[x] -> isInt x ((==) 35)), Exactly 1]
    , checkExpr "tests/TestFiles/RecordFields1.hs" 400 "g"
        [ RExists (\[x, y] -> appNthArgIs x (dcHasName "A") 2 && appNthArgIs y (dcHasName "B") 2)
        , RExists (\[x, y] -> appNthArgIs x (dcHasName "B") 2 && appNthArgIs y (dcHasName "C") 2)
        , RExists (\[x, y] -> appNthArgIs x (dcHasName "C") 2 && appNthArgIs y (dcHasName "A") 2)
        , Exactly 3]

    , checkInputOutputs "tests/TestFiles/Deriving/DerivingSimple.hs" [ ("eq", 400, [AtLeast  2])
                                                                     , ("lt", 400, [AtLeast 2]) ]
    , checkInputOutputs "tests/TestFiles/Deriving/DerivingComp.hs" [ ("eq", 800, [AtLeast 2])
                                                                   , ("lt", 800, [AtLeast 2]) ]

    , checkInputOutputs "tests/TestFiles/Coercions/Age.hs" [ ("born", 400, [Exactly 1])
                                                           , ("yearPasses", 400, [AtLeast 1])
                                                           , ("age", 400, [AtLeast 1])
                                                           , ("diffAge", 400, [AtLeast 1])
                                                           , ("yearBefore", 400, [AtLeast 5])]
    , checkInputOutputsTemplate "tests/TestFiles/Coercions/Cast1.hs"
                                                             [ ("castInt", 1000, [Exactly 1]) 
                                                             , ("badCastInt", 1000, [Exactly 1]) 
                                                             , ("castMaybeInt", 1000, [Exactly 2])
                                                             , ("castFunc", 1000, [Exactly 1])
                                                             , ("callTypeOf1", 1000, [Exactly 4])
                                                             , ("callTypeOf2", 1000, [AtLeast 4])
                                                             , ("callTypeOf3", 1000, [Exactly 1]) ]
    , checkInputOutputs "tests/TestFiles/Coercions/NewType1.hs" [ ("add1N4", 400, [Exactly 1])
                                                                , ("f", 400, [Exactly 1])
                                                                , ("g", 400, [Exactly 1])
                                                                , ("mapWInt", 400, [AtLeast 2])
                                                                , ("appLeftFloat", 400, [AtLeast 2])
                                                                , ("getLIntFloat", 400, [AtLeast 2])
                                                                , ("getRIntFloat", 400, [AtLeast 2])
                                                                , ("getCIntFloatDouble", 400, [AtLeast 2])
                                                                , ("getRIntFloatX'", 400, [AtLeast 2])]

    , checkInputOutput "tests/TestFiles/Coercions/BadCoerce.hs" "f" 400 [AtLeast 1]
    , checkInputOutput "tests/TestFiles/Expr.hs" "leadingLams" 400 [AtLeast 5]

    , checkExprAssume "tests/TestFiles/Subseq.hs" 1200 (Just "assume") "subseqTest" [AtLeast 1]

    , checkInputOutputs "tests/TestFiles/Strings/Strings1.hs" [ ("con", 400, [AtLeast 10])
                                                              , ("con2", 600, [AtLeast 10])
                                                              , ("con3", 1000, [AtLeast 10])
                                                              , ("eq", 700, [AtLeast 10])
                                                              , ("eqGt1", 700, [AtLeast 10])
                                                              , ("capABC", 100, [AtLeast 10])
                                                              , ("quoteChar", 1000, [Exactly 2])
                                                              , ("appendEq", 500, [AtLeast 5])
                                                              , ("stringSub1", 7000, [AtLeast 40])
                                                              , ("stringSub2", 7000, [AtLeast 35])
                                                              , ("stringSub3", 7000, [AtLeast 16])
                                                              , ("nStringSub3", 2000, [AtLeast 13])
                                                              , ("stringSub4", 7000, [AtLeast 7])
                                                              , ("nStringSub4", 2000, [AtLeast 5])
                                                              , ("strLen", 1000, [AtLeast 5])
                                                              , ("strLen2", 1000, [AtLeast 5])
                                                              , ("strLen3", 1000, [AtLeast 5])
                                                              , ("taker2", 2000, [AtLeast 5])
                                                              , ("infix1", 1000, [AtLeast 5])
                                                              , ("elem1", 1000, [AtLeast 5])
                                                              , ("notElem1", 1000, [AtLeast 5])
                                                              , ("elemIndex1", 1000, [AtLeast 5])

                                                              , ("strGt", 1000, [AtLeast 5])
                                                              , ("strGe", 1000, [AtLeast 5])
                                                              , ("strLt", 1000, [AtLeast 5])
                                                              , ("strLe", 1000, [AtLeast 5])
                                                              , ("compare1", 1000, [AtLeast 5])
                                                              , ("max1", 1000, [AtLeast 5])
                                                              , ("max2", 1000, [AtLeast 5])
                                                              , ("min1", 1000, [AtLeast 5])
                                                              , ("min2", 1000, [AtLeast 5])
                                                              , ("maxChar1", 1000, [Exactly 2])
                                                              , ("minChar1", 1000, [Exactly 2])

                                                              , ("delete1", 2500, [AtLeast 10])
                                                              , ("stripPrefix1", 1000, [AtLeast 5])
                                                              , ("stripPrefix2", 1000, [AtLeast 10])
                                                              , ("isPrefixOf1", 1000, [AtLeast 10])
                                                              , ("isSuffixOf1", 1000, [AtLeast 10])

                                                              , ("genericLength1", 1000, [AtLeast 5])
                                                              , ("genericTake1", 2000, [AtLeast 10])
                                                              , ("genericDrop1", 1000, [AtLeast 5])
                                                              , ("genericSplitAt1", 2000, [AtLeast 10])
                                                              , ("genericIndex1", 2000, [AtLeast 10])
                                                              , ("genericReplicate1", 4000, [AtLeast 5])
#if MIN_VERSION_base(4,19,0)
                                                              , ("unsnoc1", 1000, [AtLeast 5])
                                                              , ("unsnoc2", 1000, [AtLeast 5])
                                                              , ("totalIndex1", 10000, [AtLeast 5])
#endif
                                                              , ("splitAt1", 5000, [AtLeast 5])
                                                              , ("notEq1", 5000, [AtLeast 10])
                                                              , ("reverse1", 2000, [AtLeast 10])
                                                              , ("reverse2", 2000, [AtLeast 8])
                                                              , ("reverse3", 1000, [ AtLeast 2
                                                                                   , RExists "rev3Returns1"])
                                                              , ("insert1", 1500, [AtLeast 10])
                                                              , ("intersperse1", 3000, [AtLeast 10])
                                                              , ("replicate1", 4000, [AtLeast 5])
                                                              , ("minimum1", 1000, [AtLeast 6])
                                                              , ("maximum1", 1000, [AtLeast 6])
                                                              , ("elemIndices1", 1000, [AtLeast 10])
                                                              , ("lines1", 1200, [AtLeast 10])

                                                              , ("all1", 500, [AtLeast 5])
                                                              , ("all2", 500, [AtLeast 5])
                                                              , ("all3", 500, [AtLeast 5])
                                                              , ("all4", 500, [AtLeast 5])
                                                              , ("any1", 1000, [AtLeast 5])
                                                              , ("filter1", 500, [AtLeast 5])
                                                              , ("dropWhile1", 500, [AtLeast 5])
                                                              , ("dropWhile2", 500, [AtLeast 5])
                                                              , ("takeWhile1", 500, [AtLeast 5])
                                                              , ("map1", 1000, [AtLeast 4])
                                                              , ("map2", 1000, [AtLeast 5])
                                                              ]

    , checkInputOutputsSMTStrings "tests/TestFiles/Strings/Strings1.hs"
                                        [ ("toEnum1", 2000, [Exactly 1])
                                        , ("con", 1000, [Exactly 1])
                                        , ("appendEq", 1000, [Exactly 1])
                                        , ("strLen", 1000, [Exactly 2])
                                        , ("strLen2", 1000, [Exactly 3])
                                        , ("strLen3", 1000, [Exactly 2])
                                        , ("strApp", 1000, [Exactly 3])
                                        , ("con2", 1000, [Exactly 3])
                                        , ("con3", 1000, [Exactly 3])
                                        , ("strIndex", 1000, [Exactly 4])
                                        , ("taker1", 5000, [Exactly 2])
                                        , ("taker2", 5000, [Exactly 2])
                                        , ("take1", 5000, [Exactly 2])
                                        , ("takeInf", 5000, [Exactly 1])
                                        , ("takeUndefined", 5000, [Exactly 1])
                                        , ("conTaker1", 2500, [Exactly 4])
                                        , ("conTaker2", 2500, [Exactly 2])
                                        , ("lengthCon1", 2500, [Exactly 2])
                                        , ("conIndex1", 2500, [AtLeast 2])
                                        , ("eq1", 5000, [Exactly 2])
                                        , ("eq2", 5000, [Exactly 2])
                                        , ("eq3", 5000, [Exactly 2])
                                        , ("init1", 5000, [Exactly 4])
                                        , ("null1", 5000, [Exactly 2])
                                        , ("last1", 5000, [Exactly 4])
                                        , ("drop1", 5000, [Exactly 2])
                                        , ("drop2", 5000, [Exactly 2])
                                        , ("drop3", 5000, [Exactly 3])
                                        , ("infix1", 5000, [Exactly 2])
                                        , ("elem1", 5000, [Exactly 2])
                                        , ("notElem1", 5000, [Exactly 4])
                                        , ("elemIndex1", 5000, [Exactly 4])

                                        , ("strGt", 5000, [Exactly 4])
                                        , ("strGe", 5000, [Exactly 5])
                                        , ("strLt", 5000, [Exactly 4])
                                        , ("strLe", 5000, [Exactly 5])
                                        , ("compare1", 5000, [Exactly 5])
                                        , ("max1", 5000, [Exactly 1])
                                        , ("max2", 5000, [Exactly 4])
                                        , ("min1", 5000, [Exactly 1])
                                        , ("min2", 5000, [Exactly 4])
                                        , ("maxChar1", 1000, [Exactly 1])
                                        , ("minChar1", 1000, [Exactly 1])

                                        , ("delete1", 5000, [Exactly 3])
                                        , ("stripPrefix1", 1000, [Exactly 2])
                                        , ("stripPrefix2", 1000, [Exactly 5])

                                        , ("genericLength1", 5000, [Exactly 4])
                                        , ("genericTake1", 5000, [Exactly 4])
                                        , ("genericDrop1", 5000, [Exactly 3])
                                        , ("genericSplitAt1", 5000, [Exactly 4])
                                        , ("genericIndex1", 5000, [Exactly 4])
                                        , ("genericReplicate1", 1000, [Exactly 2])

                                        , ("bigString", 1000, [Exactly 2])

                                        , ("delete1", 5000, [Exactly 3])
                                        , ("stripPrefix1", 1000, [Exactly 2])
                                        , ("stripPrefix2", 1000, [Exactly 5])
                                        , ("isPrefixOf1", 10000, [Exactly 6])
                                        , ("isSuffixOf1", 10000, [Exactly 6])

#if MIN_VERSION_base(4,19,0)
                                        , ("unsnoc1", 5000, [Exactly 4])
                                        , ("unsnoc2", 5000, [Exactly 2])
                                        , ("totalIndex1", 5000, [Exactly 3])
#endif
                                        , ("splitAt1", 5000, [Exactly 4])
                                        , ("notEq1", 5000, [Exactly 2])
                                        , ("reverse1", 2000, [Exactly 6])
                                        , ("reverse2", 5000, [Exactly 3])
                                        , ("reverse3", 1000, [ AtLeast 2
                                                             , RExists "rev3Returns1"])
                                        , ("reverse4", 5000, [Exactly 1])
                                        , ("insert2", 2000, [AtLeast 1, AtMost 2]) -- Allowing for SMT failures
                                        , ("insert3", 2000, [Exactly 1])

                                        , ("intersperse1", 3000, [Exactly 3])

                                        , ("minimum1", 3000, [AtLeast 4, AtMost 6]) -- Allowing for SMT failures
                                        , ("minimum2", 2000, [AtLeast 1, AtMost 2]) -- Allowing for SMT failures
                                        , ("maximum1", 3000, [AtLeast 5, AtMost 6]) -- Allowing for SMT failures
                                        , ("maximum2", 1000, [AtLeast 1, AtMost 2]) -- Allowing for SMT failures

                                        , ("lines1", 4000, [AtLeast 10])

                                        , ("repeat1", 1200, [AtLeast 5])

                                        , ("testQualImp", 4000, [Exactly 2])
                                        ]
    , checkInputOutputsSMTStringsStrict "tests/TestFiles/Strings/Strings1.hs"
                                        [ ("showInt1", 4000, [Exactly 2])
                                        , ("test1", 1500, [ AtLeast 1
                                                         , RExists "test1InitTailEq"])
                                        ]
    , checkInputOutputsSMTStringsWithSubPath "tests/TestFiles/Strings/Strings1.hs"
                                        [ ("lines2", 2000, [AtLeast 10])
                                        , ("reverse5", 5000, [Exactly 1])]
    , checkInputOutputsQuantifiedSMTStrings "tests/TestFiles/Strings/Strings1.hs"
                                        [ ("genericReplicate1", 1000, [Exactly 2])
                                        , ("reverse1", 5000, [AtLeast 5, AtMost 6]) 
                                        , ("reverse2", 5000, [Exactly 3])
                                        , ("insert1", 3000, [AtLeast 2, AtMost 6]) -- Quantifier causes SMT failures
                                        -- Flaky; occasionally causes Z3 to blow up. Note that
                                        -- this is most likely fixed in newer versions of Z3.
                                        -- , ("intersperse1", 3000, [AtLeast 2, AtMost 3])
                                        , ("replicate1", 3000, [Exactly 2])
                                        , ("elemIndices1", 4000, [AtLeast 10])
                                        , ("minimum1", 3000, [AtLeast 1, AtMost 6]) -- Quantifier causes SMT failures
                                        , ("maximum1", 3000, [AtLeast 1, AtMost 6]) -- Quantifier causes SMT failures
                                        ]
    
    , checkInputOutputsWithCVC5SMTStrings "tests/TestFiles/Strings/Strings1.hs"
                                        [ ("reverse1", 5000, [Exactly 6]) 
                                        , ("reverse2", 5000, [Exactly 3])
                                        , ("reverse3", 5000, [Exactly 2])
                                        ]

    , checkInputOutputsLambdaSMTStrings "tests/TestFiles/Strings/Strings1.hs"
                                        [ ("intersperse1", 3000, [Exactly 3])
                                        , ("intersperse2", 1000, [Exactly 3]) ]

    , checkInputOutputsLitTablesSMTStrings "tests/TestFiles/Strings/Strings1.hs"
                                           [ ("all1", 5000, [Exactly 2])
                                           , ("all2", 5000, [Exactly 2])
                                           , ("all3", 5000, [Exactly 3])
                                           , ("all4", 5000, [Exactly 3])
                                           , ("any1", 5000, [Exactly 3])
                                           , ("filter1", 10000, [Exactly 4])
                                           , ("dropWhile1", 10000, [Exactly 4])
                                           , ("dropWhile2", 10000, [Exactly 1])
                                           , ("takeWhile1", 10000, [Exactly 4])
                                           , ("takeWhile2", 10000, [Exactly 6])
                                           , ("map1", 10000, [AtLeast 3, AtMost 4])
                                           , ("map2", 10000, [AtLeast 4, AtMost 5])
                                           -- Functions that error
                                           , ("filter3", 3000, [AtLeast 5])
                                           , ("any2", 2000, [AtLeast 5])
                                           ]

    , checkInputOutputsSMTLists "tests/TestFiles/Seq/Seq1.hs" [ ("toEnum1", 2000, [Exactly 1])
                                                              , ("conInt", 1000, [Exactly 1]) 
                                                              , ("conInteger", 1000, [Exactly 1])
                                                              , ("appendEq", 1000, [Exactly 1])
                                                              , ("strIndex", 1000, [Exactly 4])
                                                              , ("taker1", 5000, [Exactly 2])
                                                              , ("taker2", 5000, [Exactly 2])
                                                              , ("takeInf", 5000, [Exactly 1])
                                                              , ("takeUndefined", 5000, [Exactly 1])
                                                              , ("listLen", 1000, [Exactly 2])
                                                              , ("listLen2", 1000, [Exactly 3])
                                                              , ("listLen3", 1000, [Exactly 2])
                                                              , ("listApp", 10000, [Exactly 3])
                                                              , ("con2Int", 1000, [Exactly 3])
                                                              , ("con2Integer", 1000, [Exactly 3])
                                                              , ("con2Float", 1000, [Exactly 3])
                                                              , ("con2Double", 1000, [Exactly 3])
                                                            --   , ("con3Int", 1000, [Exactly 3])
                                                            --   , ("con3Integer", 1000, [Exactly 3])
                                                            --   , ("con3Float", 1000, [Exactly 3])
                                                            --   , ("con3Double", 1000, [Exactly 3])
                                                              , ("init1", 5000, [Exactly 4])
                                                              , ("null1", 5000, [Exactly 2])
                                                              , ("last1", 5000, [Exactly 4])
                                                              , ("drop1", 5000, [Exactly 2])
                                                              , ("drop2", 5000, [Exactly 2])
                                                              , ("drop3", 5000, [Exactly 3])
                                                              , ("infix1", 5000, [Exactly 2])
                                                              , ("elem1", 5000, [Exactly 2])
                                                              , ("notElem1", 5000, [Exactly 4])
                                                              , ("elemIndex1", 5000, [Exactly 4])

                                                              , ("genericLength1", 5000, [Exactly 4])
                                                              , ("genericTake1", 5000, [Exactly 4])
                                                              , ("genericDrop1", 5000, [Exactly 3])
                                                              , ("genericSplitAt1", 5000, [Exactly 4])
                                                              , ("genericIndex1", 5000, [Exactly 4])
                                                              , ("genericReplicate1", 4000, [Exactly 2])

                                                              , ("delete1", 5000, [Exactly 3])
                                                              , ("stripPrefix1", 1000, [Exactly 2])
                                                              , ("stripPrefix2", 1000, [Exactly 5])
                                                              , ("isPrefixOf1", 10000, [Exactly 6])
                                                              , ("isSuffixOf1Int", 10000, [Exactly 6])
                                                            --   , ("isSuffixOf1Double", 10000, [Exactly 6])
#if MIN_VERSION_base(4,19,0)
                                                              , ("unsnoc1", 5000, [Exactly 4])
                                                              , ("unsnoc2", 5000, [Exactly 2])
                                                              , ("totalIndex1", 5000, [Exactly 3])
#endif
                                                            --   , ("insert1", 3000, [AtLeast 2, AtMost 6]) -- Quantifier causes SMT failures
                                                            --   , ("insert2", 2000, [Exactly 2])
                                                            --   , ("insert3", 2000, [Exactly 1])

                                                              , ("intersperse1", 3000, [Exactly 3])

                                                              , ("all1", 5000, [AtLeast 5])
                                                              , ("all2", 1000, [AtLeast 5])
                                                              , ("any1", 5000, [AtLeast 5])
                                                              , ("filter1", 1000, [AtLeast 5])
                                                              , ("filter2", 1000, [AtLeast 5])
                                                              , ("map1", 5000, [AtLeast 5])
                                                              , ("dropWhile1", 1000, [AtLeast 5])
                                                              , ("takeWhile1", 1000, [AtLeast 5])
                                                              , ("find1", 1000, [AtLeast 5])
                                                              , ("findIndex1", 1000, [AtLeast 5])
                                                              , ("findIndices1", 1000, [AtLeast 5])
                                                              , ("or1", 1000, [AtLeast 5])
                                                              , ("and1", 1000, [AtLeast 5])
                                                              , ("span1", 2000, [AtLeast 5])

                                                              ]

    , checkInputOutputsSMTLists "tests/TestFiles/Seq/SeqTuple.hs" [ ("con", 2000, [Exactly 2])
                                                                  , ("listLen", 1000, [Exactly 2])
                                                                  , ("listLen2", 1000, [Exactly 3])
                                                                  , ("listLen3", 1000, [Exactly 2])
                                                                  , ("listApp", 10000, [Exactly 3])
                                                                  , ("take1", 5000, [Exactly 2]) ]

    , checkInputOutputs "tests/TestFiles/Seq/SeqNat.hs" [ ("con", 2000, [Exactly 3])
                                                        , ("listLen", 1000, [Exactly 2])
                                                        , ("listLen2", 1000, [Exactly 3])
                                                        , ("listLen3", 1000, [Exactly 2])
                                                        , ("listApp", 10000, [Exactly 3])
                                                        , ("take1", 5000, [Exactly 2])
                                                        , ("drop1", 5000, [Exactly 4])
                                                        , ("compLen", 5000, [Exactly 4]) ]

    , checkInputOutputs "tests/TestFiles/Seq/SeqADT.hs" [ ("conLen", 2000, [Exactly 5])
                                                        , ("pairExtract", 2000, [AtLeast 6, AtMost 8]) ]

    , checkInputOutputs "tests/TestFiles/Seq/ADTLitTable.hs" [ ("takeWhile1", 10000, [Exactly 4])
                                                             , ("takeWhile2", 10000, [Exactly 4])
                                                             , ("takeWhile3", 10000, [Exactly 3])
                                                             , ("takeWhile4", 50000, [AtLeast 6])
                                                             , ("takeWhile5", 50000, [AtLeast 6])
                                                             , ("takeWhile6", 50000, [Exactly 6])
                                                             , ("map1", 10000, [Exactly 7]) ]

    , checkInputOutputs "tests/TestFiles/Seq/ADTLitTableStrict.hs" [ ("takeWhile1", 10000, [Exactly 2])
                                                                   , ("takeWhile2", 10000, [Exactly 2])
                                                                   , ("map1", 10000, [Exactly 2]) ]

    , checkInputOutputs "tests/TestFiles/Seq/Uninterpreted.hs" [ ("call1", 10000, [Exactly 4])
                                                               , ("call2", 10000, [Exactly 8])
                                                               , ("call3", 10000, [Exactly 4])
                                                               , ("map1", 10000, [Exactly 4])
                                                               , ("map2", 10000, [Exactly 6])
                                                               , ("map3", 10000, [Exactly 6])
                                                               , ("mapInt1", 10000, [Exactly 12]) ]

    , checkInputOutputsSMTListsWith "tests/TestFiles/Seq/Seq1.hs" "floatListEq" [ ("conFloat", 1000, [Exactly 1])
                                                                                , ("conDouble", 1000, [Exactly 1])]


    , checkInputOutputsLambdaSMTLists "tests/TestFiles/Seq/Seq1.hs"
                                        [ ("intersperse1", 3000, [Exactly 3])
                                        , ("intersperse2", 1000, [Exactly 3]) ]
    , checkInputOutputsLitTablesSMTLists "tests/TestFiles/Seq/Seq1.hs"
                                        [ ("any1", 20000, [Exactly 2])
                                        , ("all1", 20000, [Exactly 2])
                                        , ("all2", 1000, [AtLeast 20])
                                        , ("all3", 3000, [AtLeast 0])
                                        , ("filter1", 20000, [Exactly 6])
                                        , ("filter2", 20000, [Exactly 3])
                                        , ("filter3", 20000, [Exactly 1])
                                        , ("map1", 20000, [Exactly 8])
                                        , ("map2", 20000, [Exactly 1])
                                        , ("dropWhile1", 20000, [Exactly 6])
                                        , ("takeWhile1", 20000, [Exactly 5])
                                        , ("takeWhile2", 20000, [Exactly 2])
                                        , ("find1", 20000, [AtLeast 3, AtMost 4])
                                        , ("findIndex1", 20000, [Exactly 3])
                                        , ("findIndices1", 40000, [AtLeast 5, AtMost 12])
                                        , ("findIndices2", 20000, [Exactly 1])
                                        , ("or1", 20000, [Exactly 2])
                                        , ("and1", 20000, [Exactly 2])
                                        , ("span1", 20000, [AtLeast 3, AtMost 10])
                                        ]

    , checkExpr "tests/TestFiles/Strings/Strings1.hs" 1000 "exclaimEq"
        [AtLeast 5, RExists (\[_, _, r] -> dcHasName "True" r)]

    , checkExpr "tests/TestFiles/Strings/Strings2.hs" 1250 "main" [AtLeast 1]

    , checkInputOutputs "tests/TestFiles/Strings/StringCrash.hs" [ ("f", 700, [AtLeast 2])]

    , checkExpr "tests/TestFiles/Strings/StringCrash.hs" 1500 "g" [ AtLeast 2 ]

    , checkExpr "tests/TestFiles/Sets/SetInsert.hs" 700 "prop" [AtLeast 3]
    
    , checkInputOutputs "tests/TestFiles/BadDC.hs" [ ("f", 800, [AtLeast 5])
                                                   , ("g", 800, [AtLeast 3]) ]

    , checkInputOutputsTemplate "tests/HigherOrder/HigherOrder.hs" [ ("f", 50, [AtLeast 5])
                                                                   , ("h", 150, [AtLeast 3])
                                                                   , ("assoc", 200, [AtLeast 5])
                                                                   , ("sf", 175, [AtLeast 5])
                                                                   , ("thirdOrder", 75, [AtLeast 10])
                                                                   , ("tupleTestMono", 175, [AtLeast 10])
                                                                   , ("multiPrim", 300, [AtLeast 8])
                                                                   , ("inList", 1000, [AtLeast 10])]
    , checkInputOutputsWith "tests/HigherOrder/HigherOrder.hs" "eqRetFunc" [ ("retFunc", 500, [AtLeast 5])
                                                                           , ("retFunc2", 500, [AtLeast 5]) ]
    , checkInputOutputsTemplate "tests/HigherOrder/PolyHigherOrder.hs" [ ("f", 50, [AtLeast 5])
                                                                       , ("h", 200, [AtLeast 3])
                                                                       , ("assoc", 200, [AtLeast 5])
                                                                       , ("sf", 175, [AtLeast 5])
                                                                       , ("tupleTest", 175, [AtLeast 8])]
    , checkInputOutputsTemplate "tests/HigherOrder/RankN.hs" [ ("identity", 50, [Exactly 1])
                                                             , ("twoArgs", 60, [Exactly 2])
                                                             , ("calledInMaybe", 60, [Exactly 1])
                                                             , ("twoTVs", 60, [Exactly 2])
                                                             , ("twoTVsMultiCall", 200, [Exactly 1])
                                                             , ("nested", 100, [Exactly 2])
                                                             , ("calledInTuple", 100, [Exactly 2])
                                                             , ("intArg", 100, [Exactly 2])
                                                             , ("intArgCalledTwice", 200, [Exactly 5])
                                                             , ("intArgCaseFourCalls", 500, [Exactly 44])
                                                             , ("multiIntArgs", 200, [Exactly 4])
                                                             , ("fromMaybe", 100, [Exactly 3])
                                                             , ("fromMaybeInvalid", 100, [Exactly 0])
                                                             , ("fromTuples", 100, [Exactly 8])
                                                             , ("twoFunctions", 200, [Exactly 4])
                                                             , ("partiallyApply", 200, [Exactly 2])] 
    , checkInputOutputsNonRedHigher "tests/HigherOrder/HigherOrder.hs" [ ("f", 200, [AtLeast 3])
                                                                       , ("h", 150, [AtLeast 2])
                                                                       , ("j", 150, [AtLeast 2])
                                                                       , ("k", 150, [AtLeast 3])
                                                                       , ("assoc", 250, [AtLeast 2])
                                                                       , ("sf", 250, [AtLeast 2])
                                                                       , ("thirdOrder", 300, [AtLeast 2])
                                                                       , ("thirdOrder2", 150, [AtLeast 3])
                                                                       , ("tupleTestMono", 175, [AtLeast 2])
                                                                       , ("multiPrim", 300, [AtLeast 2])
                                                                       , ("polyHigher", 50, [AtLeast 4])]                                                                                         
    , checkInputOutputsNonRedHigher "tests/Validate/Val1.hs" [("call", 1000, [AtLeast 3])]
    , checkInputOutputsNonRedHigherNoFuncArgs "tests/HigherOrder/HigherOrder2.hs" [ ("compHigher", 1000 * 1000, [Exactly 1]) ]

    , checkInputOutputsSymFuncConstraints "tests/HigherOrder/HigherOrder.hs"
                                                                       [ ("f", 200, [Exactly 3])
                                                                       , ("h", 150, [AtLeast 2])
                                                                       , ("j", 150, [Exactly 2])
                                                                       , ("k", 200, [Exactly 3])
                                                                       , ("abc", 1000, [AtLeast 6])
                                                                       , ("abc2", 1000, [Exactly 3])
                                                                       , ("abc3", 1000, [Exactly 4])
                                                                       , ("abc4", 1000, [Exactly 3])
                                                                       , ("abc5", 1000, [Exactly 3])
                                                                       , ("abc6", 1000, [Exactly 2])
                                                                       , ("abc7", 1000, [Exactly 3])
                                                                       , ("abc8", 1000, [Exactly 4])
                                                                       , ("abc9", 1000, [Exactly 4])
                                                                       , ("assoc", 250, [Exactly 2])
                                                                       , ("sf", 250, [Exactly 2])
                                                                       , ("thirdOrder", 300, [Exactly 2])
                                                                       , ("thirdOrder2", 150, [AtLeast 3])
                                                                       , ("tupleTestMono", 175, [Exactly 2])
                                                                       , ("multiPrim", 300, [AtLeast 2])
                                                                       , ("polyHigher", 50, [Exactly 1])
                                                                       , ("funcGen", 20000, [Exactly 2])
                                                                       , ("repFix", 1000, [AtLeast 5])
                                                                       , ("repF", 1000, [AtLeast 3])
                                                                       , ("repIte1", 1000 * 1000, [AtLeast 2, AtMost 3])
                                                                       , ("repIte2", 1000 * 1000, [AtLeast 2, AtMost 3])
                                                                       , ("duplicate", 1000, [Exactly 2])
                                                                       , ("map1", 500, [AtLeast 10])
                                                                       , ("map2", 500, [AtLeast 10])
                                                                       ]                                                                                         

    , checkInputOutputsSymFuncConstraints "tests/HigherOrder/FAHigherOrder.hs"
                                                                        [ ("test1", 1000, [AtLeast 2])
                                                                        , ("test2", 1000, [AtLeast 4])
                                                                        , ("test3", 1000, [AtLeast 4])
                                                                        , ("test4", 1000, [AtLeast 4])
                                                                        , ("test5", 1000, [AtLeast 4])
                                                                        , ("test6", 1000, [AtLeast 4])
                                                                        , ("test7", 1000, [AtLeast 4])
                                                                        , ("test8", 1000, [AtLeast 5])
                                                                        , ("test9", 1000, [AtLeast 3])
                                                                        , ("test10", 1000, [AtLeast 6]) 
                                                                        , ("test11", 1000, [AtLeast 3]) ]

    , checkInputOutputsSymFuncConstraintsFCArgStepLimit "tests/HigherOrder/HigherOrder.hs" 100 [("repCons", 1000, [Exactly 3])]

    , checkInputOutputsSymFuncConstraints "tests/HigherOrder/PolyHigherOrder.hs"
                                                                       [ ("f", 100, [Exactly 3])
                                                                       , ("h", 200, [Exactly 2])
                                                                       , ("assoc", 200, [Exactly 2])
                                                                       , ("sf", 175, [Exactly 1])
                                                                       , ("retStream", 250, [Exactly 1])
                                                                       , ("retStream2", 250, [Exactly 2])
                                                                       , ("tupleTest", 200, [Exactly 2])
                                                                       , ("list1", 1000, [Exactly 8])
                                                                       , ("list2", 1000, [AtLeast 14])                                                                       
                                                                       , ("list3", 1000, [Exactly 7])
                                                                       , ("list4", 1000, [Exactly 4])
                                                                       , ("funcsEither", 1000, [Exactly 6])                                                                       
                                                                       , ("funcs", 1000, [Exactly 3])                                                                       
                                                                       , ("funcs2", 1000, [Exactly 3])                                                                       
                                                                       , ("maybeFuncs", 1000, [Exactly 4])                                                                       
                                                                       , ("eitherFuncs", 1000, [Exactly 3])                                                                       
                                                                       , ("tupleFunc", 1000, [Exactly 2])                                                                       
                                                                       ]
    , checkInputOutputsSymFuncConstraintsSubPath "tests/HigherOrder/PolyHigherOrder.hs" [ ("funcs", 1000, [Exactly 3])]
    , checkInputOutputs "tests/HigherOrder/HigherOrder3.hs"
                                                                       [ ("propFalse", 1000 * 1000, [AtLeast 5])
                                                                       , ("prop2", 1000 * 1000, [AtLeast 5]) ]
    , checkInputOutputsSymFuncConstraintsSubPathReturnsTrue "tests/HigherOrder/UncurryHigherOrder.hs" [ ("prop", 1000, [Exactly 1]) ]
    , checkInputOutputOfPaths "tests/PathsTests/PathsTest1.hs" [ ("test1", 2000, [Exactly 1])
                                                                , ("test2", 2000, [Exactly 2])
                                                                , ("test3", 2000, [Exactly 1])
                                                                , ("test4", 2000, [Exactly 1])
                                                                , ("test5", 2000, [Exactly 1])
                                                                , ("test6", 2000, [Exactly 1])
                                                                , ("test7", 2000, [Exactly 1])
                                                                , ("test8", 2000, [Exactly 1])
                                                                , ("test9", 2000, [Exactly 1])
                                                                , ("test10", 2000, [Exactly 1])
                                                                , ("test11", 2000, [Exactly 1])
                                                                , ("test12", 2000, [Exactly 1])
                                                                ]
    , checkInputOutputOfPaths "tests/PathsTests/PathsTest2.hs" [ ("test1", 2000, [Exactly 2])
                                                                , ("test2", 2000, [AtLeast 4])
                                                                , ("test3", 2000, [AtLeast 4])
                                                                , ("test4", 2000, [AtLeast 2])
                                                                ]
    , checkExprRetTrueSymFunc "tests/HigherOrder/HigherAssume.hs" 2500 "propA" [Exactly 0]

    , checkInputOutputsSymFuncConstraints "tests/HigherOrder/HigherChar1.hs" [("eval", 10000, [AtLeast 2])]
    , checkInputOutputsSymFuncConstraints "tests/HigherOrder/HigherChar2.hs" [("eval", 10000, [AtLeast 2])]

    , checkInputOutputsSymFuncConstraints "tests/HigherOrder/HigherNot.hs" [ ("check1", 10000, [AtLeast 2])
                                                                           , ("check2", 10000, [AtLeast 2]) ]

    , checkInputOutputsSymFuncConstraints "tests/HigherOrder/MaybeFuncHigherOrder.hs" [ ("f", 10000, [Exactly 2])
                                                                                      , ("f2", 10000, [Exactly 4])
                                                                                      , ("h", 10000, [Exactly 4]) ]

    , checkInputOutputsWithValidate "tests/BaseTests/ListTests.hs" [ ("lengthN", 2000, [AtLeast 1])
                                                                , ("lengthBranch", 2000, [AtLeast 4])]
    , checkInputOutputsNonRedLib "tests/BaseTests/ListTests.hs" [ ("lengthN", 20000, [Exactly 1])
                                                                , ("lengthBranch", 20000, [Exactly 4])
                                                                , ("map2", 20000, [Exactly 3])
                                                                , ("filterCall1", 20000, [Exactly 7])
                                                                , ("nubCall1", 5000, [Exactly 4])
                                                                , ("indexCall1", 20000, [Exactly 6])
                                                                , ("indexCall2", 20000, [AtLeast 5])
                                                                , ("lastCall1", 20000, [Exactly 4])
                                                                , ("dropCall1", 20000, [Exactly 6])
                                                                , ("initCall1", 20000, [Exactly 4])
                                                                , ("testFib", 20000, [Exactly 4])]
                                                                
    , checkInputOutputsNonRedLib "tests/TestFiles/NRPC/EmptyTuple.hs" [ ("main", 1000, [AtLeast 1])]
    , checkExprLibNRPC "tests/TestFiles/NRPC/Print.hs" 2500 "f" [AtLeast 5]
    -- , checkInputOutput "tests/TestFiles/BadBool.hs" "BadBool" "f" 1400 [AtLeast 1]
    -- , checkExprAssumeAssert "tests/TestFiles/Coercions/GADT.hs" 400 Nothing Nothing "g" 2
    --     [ AtLeast 2
    --     , RExists (\[x, y] -> x == Lit (LitInt 0) && y == App (Data (PrimCon I)) (Lit (LitInt 0)))
    --     , RExists (\[x, _] -> x /= Lit (LitInt 0))]
    -- , checkExprAssumeAssert "tests/TestFiles/HigherOrderList.hs" 400 Nothing Nothing "g" [AtLeast  10] 
    , checkExpr "tests/TestFiles/MkSymbolic.hs" 1500 "f" [ Exactly 9 ]
    , checkExpr "tests/TestFiles/MkSymbolic.hs" 1500 "testAssume" [ AtLeast 1
                                                                  , RForAll (\[_, r] -> not (isError r)) ]
    , checkExprWithConfig "tests/TestFiles/MkSymbolic.hs" Nothing Nothing Nothing "testAssert" [ Exactly 0 ]
                                                                                    (do
                                                                                        config <- mkConfigTestIO
                                                                                        return $ config { check_asserts = True })

    , checkInputOutputsWithCVC5 "tests/TestFiles/Show.hs"
                                                  [ ("show1", 1000, [Exactly 1])
                                                  , ("show2", 1000, [Exactly 1])
                                                  , ("show3", 1000, [AtLeast 3])
                                                  , ("show4", 1000, [Exactly 2])
                                                  , ("show5", 1300, [AtLeast 12])
                                                  , ("checkWS", 1000, [Exactly 5]) ]

    , checkInputOutputs "tests/TestFiles/Floats1.hs" [ ("infinite", 1000, [AtLeast 3])
                                                     , ("zero", 1000, [AtLeast 3])
                                                     , ("f", 1000, [AtLeast 2])
                                                     , ("fConc", 2000, [Exactly 1])
                                                     , ("g", 1300, [AtLeast 2])
                                                     , ("gConc", 2000, [Exactly 1])
                                                     , ("k", 2000, [AtLeast 4])
                                                     , ("kConc", 2000, [Exactly 1])
                                                     , ("m", 1000, [AtLeast 2])
                                                     , ("n", 1000, [AtLeast 2])
                                                     , ("sqrtSquared", 1000, [AtLeast 2])
                                                     , ("floorAndCeiling", 1500, [AtLeast 6])
                                                     , ("roundTest", 1600, [AtLeast 8])
                                                     , ("decodeFloatTest1", 5000, [AtLeast 11])
                                                     , ("decodeFloatTest2", 5000, [AtLeast 8])
                                                     , ("decodeFloatTest3", 5000, [AtLeast 2])
                                                     , ("decodeFloatConst", 5000, [Exactly 1])
                                                     , ("decodeFloatCheck", 2000, [AtLeast 2])
                                                     , ("exponentTest", 2000, [AtLeast 6])
                                                     , ("encodeFloatTest1", 4000, [AtLeast 100])
                                                     , ("significandTest", 800, [AtLeast 5]) 
                                                     , ("scaleFloatTest", 2000, [AtLeast 6])
                                                     , ("scaleFloatTest2", 2000, [AtLeast 3])
                                                     , ("doubleToFloat", 2000, [AtLeast 4])
                                                     , ("enum", 50000, [Exactly 1]) ]

    , checkInputOutputs "tests/TestFiles/Doubles1.hs" [ ("infinite", 1000, [AtLeast 3])
                                                      , ("zero", 1000, [AtLeast 3])
                                                      , ("f", 1000, [AtLeast 2])
                                                      , ("fConc", 2000, [Exactly 1])
                                                      , ("g", 1300, [AtLeast 2])
                                                      , ("gConc", 2000, [Exactly 1])
                                                      , ("k", 2000, [AtLeast 4])
                                                      , ("kConc", 2000, [Exactly 1])
                                                      , ("m", 1000, [AtLeast 2])
                                                      , ("n", 1000, [AtLeast 2])
                                                      , ("sqrtSquared", 1000, [AtLeast 2])
                                                      , ("floorAndCeiling", 1500, [AtLeast 6])
                                                      , ("roundTest", 1600, [AtLeast 8])
                                                      , ("decodeFloatTest1", 5000, [AtLeast 11])
                                                      , ("decodeFloatTest2", 5000, [AtLeast 8])
                                                      , ("decodeFloatTest3", 5000, [AtLeast 2])
                                                      , ("decodeFloatConst", 5000, [Exactly 1])
                                                      , ("decodeFloatCheck", 2000, [AtLeast 2])
                                                      , ("exponentTest", 2000, [AtLeast 6])
                                                      , ("encodeFloatTest1", 8000, [AtLeast 225]) 
                                                      , ("significandTest", 800, [AtLeast 5])
                                                      , ("scaleFloatTest", 2000, [AtLeast 6])
                                                      , ("scaleFloatTest2", 2000, [AtLeast 3])
                                                      , ("floatToDouble", 2000, [AtLeast 4])
                                                      , ("enum", 50000, [Exactly 1]) ]
    
    , checkInputOutputs "tests/TestFiles/Word.hs" [ ("addWords", 5000, [Exactly 1])
                                                  , ("subWords1", 5000, [Exactly 1])
                                                  , ("subWords2", 5000, [Exactly 2]) ]

    , checkInputOutputsInstType "tests/TestFiles/InstTypes1.hs" [ ("lengthList", 200, [AtLeast 1])
                                                        , ("myTuple", 200, [AtLeast 1])
                                                        , ("myZip", 200, [AtLeast 1])
                                                        , ("complement", 200, [AtLeast 1])
                                                        , ("myListId", 200, [AtLeast 1])
                                                        , ("takeMyList", 200, [AtLeast 1])
                                                        , ("takeMyList2", 200, [AtLeast 1]) 
                                                        , ("contains", 200, [AtLeast 1])
                                                        , ("headMyList", 200, [AtLeast 1])
                                                        , ("myListMap", 200, [AtLeast 1])
                                                        , ("idlr", 200, [AtLeast 1])
                                                        , ("extractLeft", 200, [AtLeast 1])
                                                        , ("extractRight", 200, [AtLeast 1])
                                                        , ("take2", 200, [AtLeast 1])
                                                        , ("triId", 200, [AtLeast 1])
                                                        , ("triFun", 200, [AtLeast 1])
                                                        , ("triFuna", 200, [AtLeast 1])
                                                        , ("triFunb", 200, [AtLeast 1])
                                                        , ("triFunc", 200, [AtLeast 1])
                                                        , ("take3", 200, [AtLeast 1])
                                                        , ("takeTri2", 200, [AtLeast 1]) ]
    , checkInputOutputsWithTemplatesAndHpc "tests/TestFiles/TypeKeyword.hs" [ ("yearPasses", 400, [Exactly 1])
                                                                            , ("callAlts", 400, [AtLeast 1]) ]
    , checkInputOutputs "tests/TestFiles/InfLoop.hs" [ ("f", 500, [Exactly 1]) ]

    -- ADT Height
    , checkInputOutputsADTHeight "tests/Samples/Peano.hs" [ ("add", 6, [Exactly 6]) ]
    , checkInputOutputsADTHeight "tests/TestFiles/Strings/Strings1.hs" [ ("last1", 60, [Exactly 60]) ]
 ]

extensionTests :: TestTree
extensionTests = testGroup "Extensions"
    [
      checkInputOutputs "tests/TestFiles/Extensions/GADTSyntax.hs" [("cons3", 500, [Exactly 1])]
    , checkInputOutputs "tests/TestFiles/Extensions/PatternSynonyms1.hs" [ ("isNineInt", 400, [AtLeast 2])
                                                                         , ("isNineInteger", 400, [AtLeast 1])
                                                                         , ("isNineFloat", 400, [AtLeast 1])
                                                                         , ("isFunc", 400, [AtLeast 2])
                                                                         , ("funcArg", 400, [AtLeast 2])
                                                                         
                                                                         , ("consArrow", 400, [AtLeast 1]) ]
    , checkInputOutputs "tests/TestFiles/Extensions/ViewPatterns1.hs" [ ("shapeToNumSides", 4000, [Exactly 4]) ]
    , checkInputOutputs "tests/TestFiles/Extensions/MultiParamTypeClasses1.hs" [ ("total", 2000, [Exactly 8])
                                                                               , ("totalGenPair", 2000, [AtLeast 2])
                                                                               , ("totalGenNum", 2000, [AtLeast 2])
                                                                               , ("total3", 2000, [AtLeast 8])
                                                                               , ("totalGen3Pair", 2000, [AtLeast 2])
                                                                               , ("totalGenNum3", 2000, [AtLeast 2])
                                                                               , ("testG", 2000, [AtLeast 2])
                                                                               ]
    , checkInputOutputs "tests/TestFiles/Extensions/FlexibleContexts1.hs" [ ("callF", 400, [AtLeast 2])
                                                                          , ("callF2", 400, [AtLeast 2])
                                                                          , ("callF3", 400, [AtLeast 2])
                                                                          , ("callG", 400, [AtLeast 1])
                                                                          , ("callG2", 400, [AtLeast 1]) ]
                                                                          
    , checkInputOutputsInstType "tests/TestFiles/Extensions/GADTs1.hs"  [ -- Concrete GADTs
                                                                          ("vecZipConc", 400, [Exactly 1])
                                                                        , ("vecZipConc2", 400, [Exactly 1])
                                                                        , ("vecHeadEx", 400, [Exactly 1])
                                                                        , ("doubleVec", 400, [Exactly 1])
                                                                        , ("tailVec", 400, [Exactly 1])
                                                                        , ("tailPairVec", 400, [Exactly 1])
                                                                        , ("exampleExpr1", 400, [Exactly 1])
                                                                        , ("exampleExpr2", 400, [Exactly 1])
                                                                        , ("exampleExpr3", 400, [Exactly 1])
                                                                        , ("exampleExpr4", 400, [Exactly 1])
                                                                        , ("exampleExpr5", 400, [Exactly 1])
                                                                        
                                                                        -- Symbolic GADTs
                                                                        , ("eval", 250, [AtLeast 60])

                                                                        , ("vecTail", 1000, [AtLeast 1])
                                                                        , ("vecLength", 1000, [AtLeast 10])
                                                                        , ("vecZip", 1000, [AtLeast 10])
                                                                        , ("vecInit", 1000, [AtLeast 10])
                                                                        ]

    , checkInputOutputsInstType "tests/TestFiles/Extensions/GADTs2.hs"  [ ("notValue", 1000, [Exactly 2])
                                                                        , ("incValue", 1000, [Exactly 1])
                                                                        , ("someVecToList", 1000, [AtLeast 10])                                                                        
                                                                        , ("lengthSV", 1000, [AtLeast 10])
                                                                        ]

    , checkInputOutputsInstType "tests/TestFiles/Extensions/TypeFamilies1.hs" [ ("f", 400, [Exactly 2])
                                                                              -- , ("f2", 400, [Exactly 2])
                                                                              , ("f3", 400, [Exactly 3])
                                                                              , ("g", 400, [Exactly 2])
                                                                              , ("h", 400, [Exactly 2])
                                                                              , ("age1", 400, [Exactly 1])
                                                                              -- , ("age2", 400, [Exactly 1])
                                                                              , ("app", 400, [AtLeast 5])
                                                                              -- , ("vecIntersperse", 400, [AtLeast 5])
                                                                              , ("vecTake", 400, [AtLeast 5])
                                                                              ]
    , checkInputOutputsInstType "tests/TestFiles/Extensions/DataFamilies1.hs" [ ("f1", 400, [Exactly 1])
                                                                              , ("f2", 400, [Exactly 1])
    --                                                                           , ("app3Char", 400, [AtLeast 1])
    --                                                                           , ("app3Unit", 400, [AtLeast 1])
                                                                              ]
    ]

baseTests ::  TestTree
baseTests = testGroup "Base"
    [
      checkInputOutput "tests/Samples/Peano.hs" "add" 400 [AtLeast 4]

    , checkInputOutputs "tests/BaseTests/IdentityTest.hs" [ ("call", 1000, [Exactly 1]) ]
    , checkInputOutputs "tests/BaseTests/MonadFix.hs" [ ("fac", 1500, [AtLeast 8])
                                                      , ("nJustOnes", 2000, [AtLeast 5]) ]
    , checkInputOutputs "tests/BaseTests/MonadZip.hs" [ ("callList", 1000, [AtLeast 15])
                                                      , ("callMaybe", 1000, [AtLeast 3]) ]
    , checkInputOutputs "tests/BaseTests/Monoid.hs" [ ("endo1", 1000, [Exactly 2])
                                                    , ("sum1", 1000, [Exactly 2]) ]
    , checkInputOutputs "tests/BaseTests/NonEmpty.hs" [ ("callMap", 1000, [AtLeast 6])
                                                      , ("nonemptySemigroup", 1000, [AtLeast 6])
                                                      , ("nonemptyFunctor", 1000, [AtLeast 6])
                                                      , ("nonemptyApp", 5000, [AtLeast 6])
                                                      , ("nonemptyMonad", 1000, [AtLeast 6]) ]
    , checkInputOutputs "tests/BaseTests/ListTests.hs" [ ("test", 1000, [AtLeast 1])
                                                       , ("maxMap", 1000, [AtLeast 4])
                                                       , ("minTest", 1000, [AtLeast 2])
                                                       , ("initsTest", 4000, [AtLeast 6])
                                                       , ("foldrTest2", 1000, [AtLeast 1])
                                                       , ("unionTest", 1200, [AtLeast 7]) ]

    , checkInputOutputs "tests/BaseTests/Tuples.hs" [ ("addTupleElems", 1000, [AtLeast 2])
                                                    , ("applicativeTuple", 1000, [Exactly 1])
                                                    , ("monadTuple", 1000, [Exactly 1]) ]

    , checkInputOutputs "tests/BaseTests/MaybeTest.hs" [ ("headMaybeInt", 1000, [AtLeast 2])
                                                       , ("sumN", 1000, [AtLeast 6])
                                                       , ("lengthN", 1000, [AtLeast 6])
                                                       , ("listToMaybeFloat", 1000, [AtLeast 2]) ]

    , checkInputOutputs "tests/BaseTests/Other.hs" [ ("check4VeryEasy2", 600, [AtLeast 1])
                                                   , ("callFlip", 1000, [Exactly 2])]
    , checkInputOutputs "tests/BaseTests/Ratio.hs" [ ("manipRatio", 20000, [AtLeast 5])
                                                   , ("callApprox", 20000, [AtLeast 5]) ]
    , checkInputOutput "tests/BaseTests/ZipList.hs" "callApp" 2000 [AtLeast 10]
    , checkInputOutputs "tests/BaseTests/UnsafeIO.hs" [ ("numTest", 1000, [Exactly 2])
                                                      , ("rwNumTest", 1000, [Exactly 2]) ]
    ]

primTests :: TestTree
primTests = testGroup "Prims"
    [
      checkInputOutputs "tests/Prim/Prim2.hs" [ ("quotI1", 1000, [AtLeast 4])
                                              , ("quotI2", 1000, [AtLeast 4])
                                              , ("remI1", 1000, [AtLeast 4])
                                              , ("remI2", 1000, [AtLeast 3])
                                              , ("remI3", 1000, [AtLeast 1])
                                              , ("remI4", 1000, [AtLeast 1])

                                              , ("p1List", 300000, [AtLeast 1])
                                              , ("p2List", 700000, [AtLeast 1])

                                              , ("integerToFloatList", 150000, [AtLeast 1]) ]

    , checkInputOutputs "tests/Prim/Prim3.hs" [ ("int2FloatTest", 1000, [AtLeast 1])
                                              , ("int2DoubleTest", 1000, [AtLeast 1]) ]

    , checkInputOutputs "tests/Prim/Prim4.hs" [ ("divIntTest", 1500, [AtLeast 4])
                                              , ("divIntegerTest", 1500, [AtLeast 1])
                                              , ("divIntegerTest2", 1500, [AtLeast 4])
                                              , ("divFloatTest", 1500, [AtLeast 1]) ]

    , checkInputOutputs "tests/Prim/DataTag.hs" [ ("dataToTag1", 1000, [Exactly 1])
                                                , ("dataToTag2", 1000, [AtLeast 1])
                                                , ("dataToTag3", 1000, [Exactly 5])
                                                , ("tagToEnum1", 1000, [AtLeast 1])
                                                , ("tagToEnum3", 1000, [AtLeast 4])
                                                , ("tagToEnum4", 1000, [AtLeast 4])
                                                , ("tagToEnum5", 1000, [Exactly 1])
                                                , ("tagToEnum6", 1000, [AtLeast 4]) ]

    , checkExpr "tests/Prim/DataTag.hs" 1000 "tagToEnum2" [Exactly 1, RForAll (\[r] -> isError r)]

    , checkInputOutputs "tests/Prim/Chr.hs" [ ("lowerLetters", 9000, [AtLeast 1])
                                            , ("allLetters", 20000, [AtLeast 1])
                                            , ("printBasedOnChr", 1500, [AtLeast 7])
                                            , ("printBasedOnOrd", 1500, [AtLeast 7]) ]

    , checkInputOutputs "tests/Prim/MutVar.hs" [ ("f", 10000, [Exactly 3])
                                               , ("fIn", 10000, [Exactly 4])
                                               , ("g", 10000, [Exactly 1])
                                               , ("h", 10000, [Exactly 1])
                                               , ("i", 10000, [Exactly 1])
                                               , ("j", 10000, [Exactly 1])
                                               , ("k1", 10000, [Exactly 2])
                                               , ("k2", 10000, [Exactly 1]) ]

    , checkInputOutputs "tests/Prim/STRef.hs" [ ("f", 10000, [Exactly 1]) ]
    ]

ioTests :: TestTree
ioTests = testGroup "IO"
    [
      checkInputOutput "tests/IO/UnsafePerformIO1.hs" "f" 1000 [Exactly 1]
    , checkInputOutput "tests/IO/IORef1.hs" "unsafeF" 5000 [Exactly 1]
    , checkInputOutput "tests/IO/IORef1.hs" "unsafeG" 5000 [Exactly 2]

    , checkExpr "tests/IO/Handles1.hs" 2500 "compareInitChars" [Exactly 4]
    , checkExpr "tests/IO/Handles1.hs" 5000 "take10Contents" [Exactly 11]
    , checkExpr "tests/IO/Handles1.hs" 5000 "output1" [Exactly 1]
    , checkExpr "tests/IO/Handles1.hs" 5000 "output2" [Exactly 1]
    , checkExpr "tests/IO/Handles1.hs" 5000 "output3" [Exactly 1]
    , checkExpr "tests/IO/Handles1.hs" 3000 "interact1" [AtLeast 10]
    ]

verifierTests :: TestTree
verifierTests = testGroup "Verifier"
    [
      checkExprVerified "tests/Verify/Peano1.hs" "p1"
    , checkExprVerified "tests/Verify/Peano1.hs" "p2"
    , checkExprVerified "tests/Verify/Peano1.hs" "p3"
    , checkExprVerified "tests/Verify/Peano1.hs" "p4"
    , checkExprVerified "tests/Verify/Peano1.hs" "p5"
    , checkExprNotCExWithDataArgs "tests/Verify/Peano1.hs" "p7"

    , checkExprCEx "tests/Verify/Peano1.hs" "p1False"
    -- p2False intentionally requires a large counterexample, and will timeout
    , checkExprNotVerified "tests/Verify/Peano1.hs" "p2False"
    , checkExprCEx "tests/Verify/Peano1.hs" "p3False"
    , checkExprCEx "tests/Verify/Peano1.hs" "p4False"
    , checkExprCEx "tests/Verify/Peano1.hs" "p5False"

    , checkExprVerified "tests/Verify/Int1.hs" "p1"
    , checkExprVerified "tests/Verify/Int1.hs" "p2"
    , checkExprVerified "tests/Verify/Int1.hs" "p2'"
    , checkExprVerified "tests/Verify/Int1.hs" "p3"
    , checkExprVerified "tests/Verify/Int1.hs" "p4"

    , checkExprCEx "tests/Verify/Int1.hs" "p1False"
    , checkExprCEx "tests/Verify/Int1.hs" "p2False"
    , checkExprCEx "tests/Verify/Int1.hs" "p2False'"
    , checkExprCEx "tests/Verify/Int1.hs" "p3False"

    , checkExprVerified "tests/Verify/List1.hs" "prop1"
    , checkExprVerified "tests/Verify/List1.hs" "prop2"
    , checkExprVerified "tests/Verify/List1.hs" "prop3"
    , checkExprVerified "tests/Verify/List1.hs" "prop4"
    , checkExprVerified "tests/Verify/List1.hs" "prop5"
    , checkExprVerified "tests/Verify/List1.hs" "prop6"
    , checkExprVerified "tests/Verify/List1.hs" "prop7Simple"
    , checkExprVerified "tests/Verify/List1.hs" "prop7"
    , checkExprVerifiedSubpath "tests/Verify/List1.hs" "prop7"
    , checkExprVerified "tests/Verify/List1.hs" "prop8"
    , checkExprVerified "tests/Verify/List1.hs" "prop9"
    , checkExprVerified "tests/Verify/List1.hs" "prop10"
    -- , checkExprVerified "tests/Verify/List1.hs" "prop11"
    , checkExprVerified "tests/Verify/List1.hs" "prop12"

    , checkExprCEx "tests/Verify/List1.hs" "prop1False"
    , checkExprCEx "tests/Verify/List1.hs" "prop4False"
    , checkExprCEx "tests/Verify/List1.hs" "prop5False"
    , checkExprCEx "tests/Verify/List1.hs" "prop6False"
    , checkExprCEx "tests/Verify/List1.hs" "prop7False"
    , checkExprCEx "tests/Verify/List1.hs" "prop9False"
    , checkExprCEx "tests/Verify/List1.hs" "prop10False"
    , checkExprCEx "tests/Verify/List1.hs" "prop10False2"
    , checkExprCEx "tests/Verify/List1.hs" "prop11False"
    , checkExprCEx "tests/Verify/List1.hs" "prop12False"

    , checkExprVerified "tests/Verify/List2.hs" "p1"
    , checkExprVerified "tests/Verify/List2.hs" "p2"
    , checkExprVerified "tests/Verify/List2.hs" "p3"
    , checkExprCEx "tests/Verify/List2.hs" "p2False"
    , checkExprCEx "tests/Verify/List2.hs" "p2False'"
    , checkExprCEx "tests/Verify/List2.hs" "p3False"
    , checkExprCEx "tests/Verify/List2.hs" "p3False'"
    , checkExprCEx "tests/Verify/List2.hs" "p3False''"

    , checkExprCEx "tests/Verify/List3.hs" "p1False"
    , checkExprCEx "tests/Verify/List3.hs" "p2False"
    , checkExprCEx "tests/Verify/List3.hs" "p3False"
    , checkExprCEx "tests/Verify/List3.hs" "p4False"

    , checkExprVerified "tests/Verify/List4.hs" "p1"
    , checkExprVerified "tests/Verify/List4.hs" "p2"
    , checkExprVerified "tests/Verify/List4.hs" "p4"
    , checkExprVerified "tests/Verify/List4.hs" "p5"
    , checkExprVerified "tests/Verify/List4.hs" "p6"
    , checkExprVerifiedSubpath "tests/Verify/List4.hs" "p6"
    , checkExprVerified "tests/Verify/List4.hs" "p7"
    , checkExprVerifiedSubpath "tests/Verify/List4.hs" "p7"
    , checkExprCExWithNoArgRevAbs "tests/Verify/List4.hs" "p1False"

    , checkExprCEx "tests/Verify/List5.hs" "p1False"
    , checkExprVerified "tests/Verify/List5.hs" "p2"
    , checkExprVerifiedSubpath "tests/Verify/List5.hs" "p2"

    , checkExprCEx "tests/Verify/List6.hs" "p1False"

    , checkExprVerified "tests/Verify/List7.hs" "p1"

    , checkExprCExSubpath "tests/Verify/List8.hs" "p1False"

    , checkExprVerified "tests/Verify/ListComp.hs" "p1"
    , checkExprVerifiedSubpath "tests/Verify/ListComp.hs" "p1"
    , checkExprVerified "tests/Verify/ListComp.hs" "p2"
    , checkExprVerifiedSubpath "tests/Verify/ListComp2.hs" "prop"

    -- , checkExprVerified "tests/Verify/NatList1.hs" "prop1"
    , checkExprVerified "tests/Verify/NatList1.hs" "prop2"
    , checkExprCEx "tests/Verify/NatList1.hs" "prop1False"
    , checkExprCEx "tests/Verify/NatList1.hs" "prop2False"
    , checkExprCEx "tests/Verify/NatList1.hs" "prop2False'"

    , checkExprVerified "tests/Verify/Infinite1.hs" "p1"
    , checkExprCEx "tests/Verify/Infinite1.hs" "p1False"

    , checkExprVerifiedWithNoSharedVar "tests/Verify/NonEmpty1.hs" "prop1"

    , checkExprCEx "tests/Verify/NonStrict1.hs" "prop1False"

#if MIN_VERSION_GLASGOW_HASKELL(9,2,0,0)
    , checkExprVerified "tests/Verify/Function1.hs" "p1"
    , checkExprCEx "tests/Verify/Function1.hs" "p1False"
    , checkExprCExSubpath "tests/Verify/Function1.hs" "p1False"
#endif

    , checkExprVerified "tests/Verify/HigherOrder.hs" "prop1"
    , checkExprVerified "tests/Verify/HigherOrder.hs" "prop2"
    , checkExprVerifiedSubpath "tests/Verify/HigherOrder.hs" "prop2"

    , checkExprVerifiedSubpath "tests/Verify/HigherOrder2.hs" "prop"

    , checkExprVerified "tests/Verify/IdCall.hs" "idCall"
    , checkExprVerified "tests/Verify/IdCall.hs" "idCall2"
    , checkExprVerified "tests/Verify/IdCall.hs" "p1"
    , checkExprVerifiedSubpathTL 60 "tests/Verify/IdCall.hs" "p1"

    , checkExprVerified "tests/Verify/Maybe1.hs" "p1"

    , checkExprVerified "tests/Verify/Tree1.hs" "fmapIdTree"
    , checkExprVerified "tests/Verify/Tree1.hs" "fmapCompositionTree"

    , checkExprVerified "tests/Verify/Tuple1.hs" "p1"

    , checkExprVerified "tests/Verify/State1.hs" "simple1"
    , checkExprVerified "tests/Verify/State1.hs" "p1"
    , checkExprVerified "tests/Verify/State1.hs" "p2"
    , checkExprCEx "tests/Verify/State1.hs" "simple1False"
    , checkExprCEx "tests/Verify/State1.hs" "p1False"
    , checkExprCExSubpath "tests/Verify/State1.hs" "p1False"

    , checkExprVerified "tests/Verify/State2.hs" "p1"
    , checkExprVerified "tests/Verify/State3.hs" "p1"
    , checkExprVerifiedNoLemmas "tests/Verify/State4.hs" "p1"
    , checkExprVerifiedWithNoRevAbs "tests/Verify/State5.hs" "p1"

    , checkExprVerified "tests/Verify/Reader1.hs" "p1"
    , checkExprCEx "tests/Verify/Reader1.hs" "p1False"


#if MIN_VERSION_GLASGOW_HASKELL(9,2,0,0)
    , checkExprVerified "tests/Verify/Tuple2.hs" "prop"
#endif

    , checkExprVerifiedWithNoSharedVar "tests/Verify/FMap.hs" "prop"
    , checkExprVerifiedWithNoSharedVar "tests/Verify/FMap.hs" "prop2"

    , checkExprNotCExSubPathWithNoSharedVar "tests/Verify/NonEmpty2.hs" "prop"

    , checkRuleVerified "tests/Verify/Rules1.hs" "justJust"
    , checkRuleVerified "tests/Verify/Rules1.hs" "justJust2"
    , checkRuleVerified "tests/Verify/Rules1.hs" "polyJustJust"
    ]

-- To Do Tests
--------------

todoTests :: TestTree
todoTests = testGroup "To Do"
    [
      checkExpr "tests/TestFiles/TypeClass/TypeClass5.hs" 800 "run" [AtLeast 1]
    , checkExpr "tests/TestFiles/TypeClass/TypeClass5.hs" 800 "run2" [AtLeast 0]
    , checkInputOutput "tests/Prim/Prim2.hs" "sqrtList" 10000 [AtLeast 1]
    
    , checkInputOutputs "tests/BaseTests/MaybeTest.hs" [ ("average", 2000, [AtLeast 6])
                                                       , ("averageF", 2000, [AtLeast 6])
                                                       , ("maybeAvg", 200, [AtLeast 6])
                                                       ]

    , checkInputOutputs "tests/Prim/Prim3.hs" [ ("float2IntTest", 1000, [AtLeast 1])
                                              , ("double2IntTest", 1000, [AtLeast 1])]
    ]

data ToDo = RunMain
          | RunToDo
          deriving Eq


instance IsOption ToDo where
    defaultValue = RunMain
    parseValue s =
        let
            ws = words s
        in
        if "y" `elem` ws || "yes" `elem` ws then Just RunToDo else Nothing
    optionName = Tagged "todo"
    optionHelp = Tagged "Specifies whether to run the main, passing tests, or the todo tests."

-- Generic helpers for tests
----------------------------

checkExpr :: String -> Int -> String -> [Reqs ([Expr] -> Bool)] -> TestTree
checkExpr src stps entry reqList =
    checkExprReaches src stps Nothing Nothing Nothing entry reqList

checkExprLibNRPC :: String
                 -> Int
                 -> String
                 -> [Reqs ([Expr] -> Bool)]
                 -> TestTree
checkExprLibNRPC src stps entry reqList = do
    checkExprWithConfig src Nothing Nothing Nothing entry reqList
            (do
                config <- mkConfigTestWithSetIO
                return $ config {steps = stps, lib_nrpc = Nrpc})

checkExprAssume :: String -> Int -> Maybe String -> String -> [Reqs ([Expr] -> Bool)] -> TestTree
checkExprAssume src stps m_assume entry reqList =
    checkExprReaches src stps m_assume Nothing Nothing entry reqList

checkExprAssert :: String -> Int -> Maybe String -> String -> [Reqs ([Expr] -> Bool)] -> TestTree
checkExprAssert src stps m_assert entry reqList =
    checkExprReaches src stps Nothing m_assert Nothing entry reqList

checkExprAssumeAssert :: String
                      -> Int
                      -> Maybe String
                      -> Maybe String
                      -> String
                      -> [Reqs ([Expr] -> Bool)]
                      -> TestTree
checkExprAssumeAssert src stps m_assume m_assert entry reqList =
    checkExprReaches src stps m_assume m_assert Nothing entry reqList

checkExprReaches :: String
                 -> Int
                 -> Maybe String
                 -> Maybe String
                 -> Maybe String
                 -> String
                 -> [Reqs ([Expr] -> Bool)]
                 -> TestTree
checkExprReaches src stps m_assume m_assert m_reaches entry reqList = do
    checkExprWithConfig src m_assume m_assert m_reaches entry reqList
            (do
                config <- mkConfigTestIO
                return $ config {steps = stps})

checkExprRetTrueSymFunc :: String
                        -> Int
                        -> String
                        -> [Reqs ([Expr] -> Bool)]
                        -> TestTree
checkExprRetTrueSymFunc src stps entry reqList = do
    checkExprWithConfig src Nothing Nothing Nothing entry reqList
            (do
                config <- mkConfigTestIO
                return $ config {steps = stps, returnsTrue = True, higherOrderSolver = SymConstraints })

checkExprWithMap :: String
                 -> Int
                 -> Maybe String
                 -> Maybe String
                 -> Maybe String
                 -> String
                 -> [Reqs ([Expr] -> Bool)]
                 -> TestTree
checkExprWithMap src stps m_assume m_assert m_reaches entry reqList = do
    checkExprWithConfig src m_assume m_assert m_reaches entry reqList
            (do
                config <- mkConfigTestWithMapIO
                return $ config {steps = stps})

checkExprWithSet :: String
                 -> Int
                 -> Maybe String
                 -> Maybe String
                 -> Maybe String
                 -> String
                 -> [Reqs ([Expr] -> Bool)]
                 -> TestTree
checkExprWithSet src stps m_assume m_assert m_reaches entry reqList = do
    checkExprWithConfig src m_assume m_assert m_reaches entry reqList
            (do
                config <- mkConfigTestWithSetIO
                return $ config {steps = stps})

checkExprWithConfig :: String
                    -> Maybe String
                    -> Maybe String
                    -> Maybe String
                    -> String
                    -> [Reqs ([Expr] -> Bool)]
                    -> IO Config
                    -> TestTree
checkExprWithConfig src m_assume m_assert m_reaches entry reqList config_f = do
    testCase (src ++ " " ++ entry) (do
        config <- config_f
        res <- testFile src m_assume m_assert m_reaches entry config

        let (reqRes, res_print) =
                case res of
                    Left _ -> (Nothing, [])
                    Right (exec_res, b) ->
                            let
                                reqs = checkExprGen exec_res reqList

                                pg = mkPrettyGuide exec_res
                                res_pretty = map (printInputOutput pg (Id (Name (T.pack entry) Nothing 0 Nothing) TyUnknown) b) exec_res
                                res_print_ = map T.unpack $ map (\(_, inp, out, _) -> inp <> " = " <> out) res_pretty
                            in
                            (Just reqs, res_print_)



        assertBool ("Assume/Assert for file " ++ src
                                    ++ " with functions [" ++ (fromMaybe "" m_assume) ++ "] "
                                    ++ "[" ++ (fromMaybe "" m_assert) ++ "] "
                                    ++  entry ++ " failed.\n" ++ intercalate "\n" res_print ++ "\n" ++ show reqRes)
                   (maybe False null reqRes)
        )

checkExprVerified :: String -> String -> TestTree
checkExprVerified = checkExprVerifier (\case Verified -> True; Counterexample _ -> False; VerifyTimeOut -> False)

checkExprVerifiedSubpath :: String -> String -> TestTree
checkExprVerifiedSubpath = checkExprVerifierSubpath (\case Verified -> True; Counterexample _ -> False; VerifyTimeOut -> False)

checkExprVerifiedSubpathTL :: Int -> String -> String -> TestTree
checkExprVerifiedSubpathTL time_lim =
    checkExprVerifierWithConfig
        (do config <- configTL time_lim; return $ config { search_strat = Subpath })
        defVerifyConfig
        (\case Verified -> True; Counterexample _ -> False; VerifyTimeOut -> False)

checkExprVerifiedWithNoRevAbs :: String -> String -> TestTree
checkExprVerifiedWithNoRevAbs =
    let
        vr_config = defVerifyConfig { rev_abs = False }
    in
    checkExprVerifierWithConfig configTL30 vr_config (\case Verified -> True; Counterexample _ -> False; VerifyTimeOut -> False)

checkExprNotCExSubPathWithNoSharedVar :: String -> String -> TestTree
checkExprNotCExSubPathWithNoSharedVar =
    let
        vr_config = defVerifyConfig { shared_var_heuristic = NoSharedVarHeuristic }
    in
    checkExprVerifierWithConfig 
        (do config <- configTL30; return $ config { search_strat = Subpath })
        vr_config
        (\case Verified -> True; Counterexample _ -> False; VerifyTimeOut -> True)

checkExprVerifiedWithNoSharedVar :: String -> String -> TestTree
checkExprVerifiedWithNoSharedVar =
    let
        vr_config = defVerifyConfig { shared_var_heuristic = NoSharedVarHeuristic }
    in
    checkExprVerifierWithConfig configTL30 vr_config (\case Verified -> True; Counterexample _ -> False; VerifyTimeOut -> False)

checkExprCEx :: String -> String -> TestTree
checkExprCEx = checkExprVerifier (\case Verified -> False; Counterexample _ -> True; VerifyTimeOut -> False)

checkExprCExSubpath :: String -> String -> TestTree
checkExprCExSubpath = checkExprVerifierSubpath (\case Verified -> False; Counterexample _ -> True; VerifyTimeOut -> False)

checkExprNotVerified :: String -> String -> TestTree
checkExprNotVerified = checkExprVerifier (\case Verified -> False; Counterexample _ -> True; VerifyTimeOut -> True)

checkExprNotCExWithDataArgs :: String -> String -> TestTree
checkExprNotCExWithDataArgs =
    let
        vr_config = defVerifyConfig { data_arg_rev_abs = AbsDataArgs }
    in
    checkExprVerifierWithConfig configTL30 vr_config (\case Verified -> True; Counterexample _ -> False; VerifyTimeOut -> True)

checkExprCExWithNoArgRevAbs :: String -> String -> TestTree
checkExprCExWithNoArgRevAbs =
    let
        vr_config = defVerifyConfig { arg_rev_abs = NoAbsFuncArgs }
    in
    checkExprVerifierWithConfig configTL30 vr_config (\case Verified -> False; Counterexample _ -> True; VerifyTimeOut -> False)

checkExprVerifiedNoLemmas :: String -> String -> TestTree
checkExprVerifiedNoLemmas = checkExprVerifierWithConfig configTL30 (defVerifyConfig { use_lemmas = False}) (\case Verified -> True; Counterexample _ -> False; VerifyTimeOut -> False)

checkExprVerifierSubpath :: (VerifyResult -> Bool) -> String -> String -> TestTree
checkExprVerifierSubpath = checkExprVerifierWithConfig (do config <- configTL30; return $ config { search_strat = Subpath }) defVerifyConfig

checkExprVerifier :: (VerifyResult -> Bool) -> String -> String -> TestTree
checkExprVerifier = checkExprVerifierWithConfig configTL30 defVerifyConfig

checkExprVerifierWithConfig :: IO Config -> VerifyConfig -> (VerifyResult -> Bool) -> String -> String -> TestTree
checkExprVerifierWithConfig io_config vr_config vr_check src entry = 
    testCase ("Verifier:" ++ src ++ " " ++ entry) $ do
        res <- try (do
                let proj = takeDirectory src
                config <- io_config
                verifyFromFile [proj] [src] (T.pack entry) simplTranslationConfig config vr_config)
                    :: IO (Either SomeException ((VerifyResult, Double, Bindings, Id)))
        let res' = case res of
                        Left _ -> VerifyTimeOut
                        Right (vr, _, _, _) -> vr

        assertBool
            ("Incorrect verification result for " ++ entry ++ " in " ++ show src ++ "\nresult = " ++ resToString res')
            (vr_check res') 
        where
            resToString Verified = "Verified"
            resToString VerifyTimeOut = "TimeOut"
            resToString (Counterexample _) = "Counterexample"

configTL30 :: IO Config
configTL30 = configTL 30

configTL :: Int -> IO Config
configTL time_lim = do
    config <- mkConfigTestIO
    return $ config { timeLimit = time_lim }


checkRuleVerified :: String -> String -> TestTree
checkRuleVerified = checkRuleVerifier (\case Verified -> True; Counterexample _ -> False; VerifyTimeOut -> False)

checkRuleVerifier :: (VerifyResult -> Bool) -> String -> String -> TestTree
checkRuleVerifier = checkRuleVerifierWithConfig defVerifyConfig

checkRuleVerifierWithConfig :: VerifyConfig -> (VerifyResult -> Bool) -> String -> String -> TestTree
checkRuleVerifierWithConfig vr_config vr_check src entry =
    checkExprVerifierWithConfig configTL30 (vr_config { rewrite_rule = True }) vr_check src entry

testFile :: String
         -> Maybe String
         -> Maybe String
         -> Maybe String
         -> String
         -> Config
         -> IO (Either SomeException ([ExecRes ()], Bindings))
testFile src m_assume m_assert m_reaches entry config =
    try (testFileWithConfig src m_assume m_assert m_reaches entry config)

testFileWithConfig :: String
                   -> Maybe String
                   -> Maybe String
                   -> Maybe String
                   -> String
                   -> Config
                   -> IO ([ExecRes ()], Bindings)
testFileWithConfig src m_assume m_assert m_reaches entry config = do
    let proj = takeDirectory src
    r <- doTimeout (timeLimit config)
            $ runG2FromFile 
                [proj]
                [src]
                []
                (fmap T.pack m_assume)
                (fmap T.pack m_assert)
                (fmap T.pack m_reaches)
                (isJust m_assert || isJust m_reaches)
                (T.pack entry)
                simplTranslationConfig
                config

    return $ maybe (error "Timeout") (\(er, _, b, _, _, _, _, _) -> (er, b)) r

-- For mergeState unit tests
checkFn :: Either String Bool -> String -> IO TestTree
checkFn f testName = do
    let res = f
    case res of
       Left e -> return . testCase testName $ assertFailure e
       Right _ -> return . testCase testName $ return ()

checkFnIO :: IO (Either String Bool) -> String -> IO TestTree
checkFnIO f testName = do
    res <- f
    case res of
        Left e -> return . testCase testName $ assertFailure e
        Right _ -> return . testCase testName $ return ()

errors :: [Expr] -> Bool
errors e =
    case last e of
        Prim Error _ -> True
        _ -> False
