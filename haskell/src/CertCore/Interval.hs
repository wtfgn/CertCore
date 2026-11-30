{-# LANGUAGE OverloadedStrings #-}

module CertCore.Interval
  ( Interval (..)
  , i32Min
  , i32Max
  , top
  , bot
  , toInterval
  , ofBounds
  , addI32
  , subI32
  , divI32
  , predI32
  , succI32
  , singleton
  , ble
  , meet
  , join
  , add
  , sub
  , mul
  , divide
  , restrictHi
  , restrictLo
  , restrictEq
  , restrictHiPred
  , restrictLoSucc
  , refineVar
  , swapCmp
  , widen
  ) where

import CertCore.Ast (CmpOp (..))
import Data.Int (Int32)

i32Min, i32Max :: Int32
i32Min = -2147483648
i32Max = 2147483647

data Interval
  = Bot
  | Itv (Maybe Int32) (Maybe Int32)
  deriving (Eq, Show)

bot :: Interval
bot = Bot

top :: Interval
top = Itv Nothing Nothing

toInterval :: Int32 -> Interval
toInterval n = Itv (Just n) (Just n)

ofBounds :: Maybe Int32 -> Maybe Int32 -> Interval
ofBounds lo hi =
  case (lo, hi) of
    (Just a, Just b)
      | a <= b -> Itv (Just a) (Just b)
      | otherwise -> Bot
    _ -> Itv lo hi

checked :: Integer -> Maybe Int32
checked n
  | n < toInteger i32Min || n > toInteger i32Max = Nothing
  | otherwise = Just (fromInteger n)

addI32 :: Int32 -> Int32 -> Maybe Int32
addI32 a b = checked (toInteger a + toInteger b)

subI32 :: Int32 -> Int32 -> Maybe Int32
subI32 a b = checked (toInteger a - toInteger b)

divI32 :: Int32 -> Int32 -> Maybe Int32
divI32 a b
  | b == 0 = Nothing
  | a == i32Min && b == (-1) = Nothing
  | otherwise = Just (a `quot` b)

predI32 :: Int32 -> Maybe Int32
predI32 c = subI32 c 1

succI32 :: Int32 -> Maybe Int32
succI32 c = addI32 c 1

singleton :: Interval -> Maybe Int32
singleton (Itv (Just lo) (Just hi))
  | lo == hi = Just lo
singleton _ = Nothing

leLo :: Maybe Int32 -> Maybe Int32 -> Bool
leLo Nothing _ = True
leLo (Just a) Nothing = a == i32Min
leLo (Just a) (Just b) = a <= b

leHi :: Maybe Int32 -> Maybe Int32 -> Bool
leHi Nothing Nothing = True
leHi Nothing (Just b) = b == i32Max
leHi (Just _) Nothing = True
leHi (Just a) (Just b) = a <= b

ble :: Interval -> Interval -> Bool
ble Bot Bot = True
ble Bot _ = True
ble (Itv _ _) Bot = False
ble (Itv lo1 hi1) (Itv lo2 hi2) = leLo lo2 lo1 && leHi hi1 hi2

minLo :: Maybe Int32 -> Maybe Int32 -> Maybe Int32
minLo Nothing _ = Nothing
minLo (Just _) Nothing = Nothing
minLo (Just a) (Just b) = if a <= b then Just a else Just b

maxHi :: Maybe Int32 -> Maybe Int32 -> Maybe Int32
maxHi Nothing _ = Nothing
maxHi (Just _) Nothing = Nothing
maxHi (Just a) (Just b) = if a <= b then Just b else Just a

maxLo :: Maybe Int32 -> Maybe Int32 -> Maybe Int32
maxLo Nothing y = y
maxLo x Nothing = x
maxLo (Just a) (Just b) = if a <= b then Just b else Just a

minHi :: Maybe Int32 -> Maybe Int32 -> Maybe Int32
minHi Nothing y = y
minHi x Nothing = x
minHi (Just a) (Just b) = if a <= b then Just a else Just b

join :: Interval -> Interval -> Interval
join Bot i = i
join i Bot = i
join (Itv lo1 hi1) (Itv lo2 hi2) = Itv (minLo lo1 lo2) (maxHi hi1 hi2)

meet :: Interval -> Interval -> Interval
meet Bot _ = Bot
meet _ Bot = Bot
meet (Itv lo1 hi1) (Itv lo2 hi2) = ofBounds (maxLo lo1 lo2) (minHi hi1 hi2)

addLower :: Maybe Int32 -> Maybe Int32 -> Maybe (Maybe Int32)
addLower Nothing _ = Just Nothing
addLower _ Nothing = Just Nothing
addLower (Just a) (Just b) = Just <$> addI32 a b

addUpper :: Maybe Int32 -> Maybe Int32 -> Maybe (Maybe Int32)
addUpper = addLower

subLower :: Maybe Int32 -> Maybe Int32 -> Maybe (Maybe Int32)
subLower Nothing _ = Just Nothing
subLower _ Nothing = Just Nothing
subLower (Just a) (Just b) = Just <$> subI32 a b

subUpper :: Maybe Int32 -> Maybe Int32 -> Maybe (Maybe Int32)
subUpper = subLower

add :: Interval -> Interval -> Interval
add Bot _ = Bot
add _ Bot = Bot
add (Itv lo1 hi1) (Itv lo2 hi2) =
  case (addLower lo1 lo2, addUpper hi1 hi2) of
    (Just lo, Just hi) -> ofBounds lo hi
    _ -> top

sub :: Interval -> Interval -> Interval
sub Bot _ = Bot
sub _ Bot = Bot
sub (Itv lo1 hi1) (Itv lo2 hi2) =
  case (subLower lo1 hi2, subUpper hi1 lo2) of
    (Just lo, Just hi) -> ofBounds lo hi
    _ -> top

mul :: Interval -> Interval -> Interval
mul _ _ = top

divide :: Interval -> Interval -> Interval
divide a b =
  case (singleton a, singleton b) of
    (Just x, Just y) ->
      case divI32 x y of
        Just q -> toInterval q
        Nothing -> top
    _ -> top

restrictHi :: Interval -> Int32 -> Interval
restrictHi i c = meet i (ofBounds Nothing (Just c))

restrictLo :: Interval -> Int32 -> Interval
restrictLo i c = meet i (ofBounds (Just c) Nothing)

restrictEq :: Interval -> Int32 -> Interval
restrictEq i c = meet i (toInterval c)

restrictHiPred :: Interval -> Int32 -> Interval
restrictHiPred i c =
  case predI32 c of
    Just c' -> restrictHi i c'
    Nothing -> Bot

restrictLoSucc :: Interval -> Int32 -> Interval
restrictLoSucc i c =
  case succI32 c of
    Just c' -> restrictLo i c'
    Nothing -> Bot

swapCmp :: CmpOp -> CmpOp
swapCmp Eq = Eq
swapCmp Ne = Ne
swapCmp Lt = Gt
swapCmp Le = Ge
swapCmp Gt = Lt
swapCmp Ge = Le


thresholds :: [Int32]
thresholds =
  [ i32Min, -1024, -64, -16, -4, -1, 0, 1, 4, 16, 64, 1024, i32Max ]

lowerThreshold :: Int32 -> Maybe Int32
lowerThreshold x =
  case [t | t <- thresholds, t <= x] of
    [] -> Nothing
    ts -> Just (last ts)

upperThreshold :: Int32 -> Maybe Int32
upperThreshold x =
  case [t | t <- thresholds, t >= x] of
    [] -> Nothing
    t : _ -> Just t

-- | Threshold widening. Lower bounds only move down, upper bounds only move up.
-- Applied on loop back edges; the finite threshold set guarantees termination.
widen :: Interval -> Interval -> Interval
widen Bot b = b
widen a Bot = a
widen (Itv oldLo oldHi) (Itv newLo newHi) =
  ofBounds lo hi
  where
    lo =
      case oldLo of
        Nothing -> Nothing
        Just o ->
          case newLo of
            Nothing -> Nothing
            Just n
              | n >= o -> Just o
              | otherwise -> lowerThreshold n
    hi =
      case oldHi of
        Nothing -> Nothing
        Just o ->
          case newHi of
            Nothing -> Nothing
            Just n
              | n <= o -> Just o
              | otherwise -> upperThreshold n
refineVar :: Interval -> CmpOp -> Int32 -> Bool -> Interval
refineVar i op c positive =
  case (op, positive) of
    (Lt, True) -> restrictHiPred i c
    (Lt, False) -> restrictLo i c
    (Le, True) -> restrictHi i c
    (Le, False) -> restrictLoSucc i c
    (Gt, True) -> restrictLoSucc i c
    (Gt, False) -> restrictHi i c
    (Ge, True) -> restrictLo i c
    (Ge, False) -> restrictHiPred i c
    (Eq, True) -> restrictEq i c
    (Eq, False) -> i
    (Ne, True) -> i
    (Ne, False) -> restrictEq i c
