{-# LANGUAGE MultiParamTypeClasses #-}

module Symbolic where

import G2.Plugin

{-# ANN module ("--smt-lists --smt-strings --smt-tuples")
    #-}

data ABC = A | B | C

instance Eq ABC where
    A == A = True
    B == B = True
    C == C = True
    _ == _ = False

instance Symbolic ABC Int where
    toSymbolic A = 0
    toSymbolic B = 1
    toSymbolic C = 2

{-# ANN abcToInt (SMTEquivIsWithConfig "abcToIntSMT" "")
    #-}
abcToInt :: ABC -> Int
abcToInt A = 2
abcToInt B = 1
abcToInt C = 0

abcToIntSMT :: Int -> Int
abcToIntSMT 0 = 2
abcToIntSMT 1 = 1
abcToIntSMT _ = 0

{-# ANN abcToIntBad (SMTEquivIsWithConfig "abcToIntBadSMT" "")
    #-}
abcToIntBad :: ABC -> Int
abcToIntBad A = 2
abcToIntBad B = 1
abcToIntBad C = 0

abcToIntBadSMT :: Int -> Int
abcToIntBadSMT 1 = 2
abcToIntBadSMT 0 = 1
abcToIntBadSMT _ = 0

{-# ANN intToABC (SMTEquivIsWithConfig "intToABCSMT" "")
    #-}
intToABC :: Int -> ABC
intToABC 4 = A
intToABC 5 = B
intToABC _ = C

intToABCSMT :: Int -> Int
intToABCSMT 4 = 0
intToABCSMT 5 = 1
intToABCSMT _ = 2

{-# ANN intToABCBad (SMTEquivIsWithConfig "intToABCSMTBad" "")
    #-}
intToABCBad :: Int -> ABC
intToABCBad 4 = A
intToABCBad 5 = B
intToABCBad _ = C

intToABCSMTBad :: Int -> Int
intToABCSMTBad 4 = 1
intToABCSMTBad 5 = 0
intToABCSMTBad _ = 2