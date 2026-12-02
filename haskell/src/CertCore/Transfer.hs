{-# LANGUAGE OverloadedStrings #-}

module CertCore.Transfer
  ( Abs (..)
  , topAbs
  , initAbs
  , evalExprOn
  , assignAbsOn
  , storeAbsOn
  , refineAbs
  , bleAbs
  , joinAbs
  , widenAbs
  , lenInterval
  , idxWithin
  ) where

import CertCore.Ast
import CertCore.Interval
import qualified Data.Map.Strict as M
import Data.Text (Text)

data Abs = Abs
  { absVars :: M.Map Text Interval
  , absMem :: M.Map Int Interval
  }
  deriving (Eq, Show)

topAbs :: Abs
topAbs = Abs M.empty M.empty

initAbs :: [Text] -> [Int] -> Abs
initAbs vars arrays =
  Abs
    (M.fromList [(x, toInterval 0) | x <- vars])
    (M.fromList [(a, toInterval 0) | a <- arrays])

lenInterval :: (Int -> Int) -> Int -> Interval
lenInterval lengths a
  | n < 0 || n > 2147483647 = top
  | otherwise = toInterval (fromIntegral n)
  where
    n = lengths a

evalExprOn :: (Int -> Int) -> [Text] -> [Int] -> Abs -> Expr -> Interval
evalExprOn lengths vars arrays st e =
  case e of
    Const n -> toInterval n
    Var x
      | x `elem` vars -> M.findWithDefault top x (absVars st)
      | otherwise -> top
    Add l r -> add (eval l) (eval r)
    Sub l r -> sub (eval l) (eval r)
    Mul _ _ -> top
    Div l r -> divide (eval l) (eval r)
    Read a _ ->
      let ai = fromInteger a
       in if ai `elem` arrays then M.findWithDefault top ai (absMem st) else top
    Len a ->
      let ai = fromInteger a
       in if ai `elem` arrays then lenInterval lengths ai else top
  where
    eval = evalExprOn lengths vars arrays st

assignAbsOn :: (Int -> Int) -> [Text] -> [Int] -> Abs -> Text -> Expr -> Abs
assignAbsOn lengths vars arrays st x e =
  st {absVars = M.insert x (evalExprOn lengths vars arrays st e) (absVars st)}

storeAbsOn :: [Int] -> Abs -> Integer -> Abs
storeAbsOn _ st a =
  st {absMem = M.insert (fromInteger a) top (absMem st)}

refineAbs :: [Text] -> Abs -> BExp -> Bool -> Abs
refineAbs vars st b positive =
  case b of
    Cmp op (Var x) (Const c) ->
      if x `elem` vars
        then st {absVars = M.insert x (refineVar (M.findWithDefault top x (absVars st)) op c positive) (absVars st)}
        else st
    Cmp op (Const c) (Var x) ->
      if x `elem` vars
        then st {absVars = M.insert x (refineVar (M.findWithDefault top x (absVars st)) (swapCmp op) c positive) (absVars st)}
        else st
    And l r ->
      if positive
        then refineAbs vars (refineAbs vars st l True) r True
        else st
    Not x -> refineAbs vars st x (not positive)
    _ -> st

bleAbs :: [Text] -> [Int] -> Abs -> Abs -> Bool
bleAbs vars arrays a b =
  all (\x -> ble (M.findWithDefault top x (absVars a)) (M.findWithDefault top x (absVars b))) vars
    && all (\x -> ble (M.findWithDefault top x (absMem a)) (M.findWithDefault top x (absMem b))) arrays

joinAbs :: Abs -> Abs -> Abs
joinAbs a b =
  Abs
    (unionWithTop (absVars a) (absVars b))
    (unionWithTop (absMem a) (absMem b))
  where
    unionWithTop x y =
      M.fromList
        [ (k, join (M.findWithDefault top k x) (M.findWithDefault top k y))
        | k <- M.keys (M.union x y)
        ]

widenAbs :: Abs -> Abs -> Abs
widenAbs a b =
  Abs
    (unionWithWiden (absVars a) (absVars b))
    (unionWithWiden (absMem a) (absMem b))
  where
    unionWithWiden x y =
      M.fromList
        [ (k, widen (M.findWithDefault top k x) (M.findWithDefault top k y))
        | k <- M.keys (M.union x y)
        ]

idxWithin :: Interval -> Int -> Bool
idxWithin Bot _ = True
idxWithin (Itv (Just lo) (Just hi)) len =
  lo >= 0 && toInteger hi < toInteger len
idxWithin _ _ = False
