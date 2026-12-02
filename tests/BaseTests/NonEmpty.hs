module NonEmpty where

import Prelude hiding (map)
import Data.List.NonEmpty

callMap :: NonEmpty (Int, Int) -> (NonEmpty Int, NonEmpty Int)
callMap xs = (map fst xs, map snd xs)

nonemptySemigroup :: NonEmpty Int -> NonEmpty Int -> NonEmpty Int
nonemptySemigroup = (<>)

nonemptyFunctor :: NonEmpty Int -> NonEmpty Int
nonemptyFunctor = fmap (+ 1)

nonemptyApp :: NonEmpty Int -> NonEmpty Int
nonemptyApp xs = ((+ 1) :| [(* 2), (+ 10)]) <*> xs

nonemptyMonad :: NonEmpty Int -> NonEmpty Int
nonemptyMonad xs = xs >>= (\x -> x :| [x])