{-# LANGUAGE OverloadedStrings #-}

module CertCore.Cert
  ( emitCertificate
  , emitCertificateAt
  , emitCertificateLabeled
  , certificateText
  ) where

import CertCore.Ast (Program (..), renderProgram)
import CertCore.Cfg (CFG (..), compileProgram, programVars)
import CertCore.Interval (Interval (..))
import CertCore.Sha256 (sha256Hex)
import Data.Int (Int32)
import CertCore.Transfer (Abs (..), initAbs)
import qualified Data.Map.Strict as M
import Data.Text (Text)
import qualified Data.Text as T
import qualified Data.Text.Encoding as TE

jsonQuote :: Text -> Text
jsonQuote s = "\"" <> T.concatMap esc s <> "\""
  where
    esc '"' = "\\\""
    esc '\\' = "\\\\"
    esc '\n' = "\\n"
    esc '\r' = "\\r"
    esc '\t' = "\\t"
    esc c = T.singleton c

jsonInt :: Integer -> Text
jsonInt = T.pack . show

jsonObject :: [(Text, Text)] -> Text
jsonObject fs =
  "{" <> T.intercalate "," [jsonQuote k <> ":" <> v | (k, v) <- fs] <> "}"

jsonArray :: [Text] -> Text
jsonArray xs = "[" <> T.intercalate "," xs <> "]"

boundJson :: Maybe Int32 -> Text
boundJson Nothing = "null"
boundJson (Just n) = jsonInt (toInteger n)

intervalJson :: Interval -> Text
intervalJson Bot = jsonObject [("kind", jsonQuote "bot")]
intervalJson (Itv lo hi) =
  jsonObject [("lo", boundJson lo), ("hi", boundJson hi)]

isTop :: Interval -> Bool
isTop (Itv Nothing Nothing) = True
isTop _ = False

isBot :: Interval -> Bool
isBot Bot = True
isBot _ = False

absBot :: [Text] -> [Int] -> Abs -> Bool
absBot vars arrays a =
  any (\x -> isBot (M.findWithDefault (Itv Nothing Nothing) x (absVars a))) vars
    || any (\x -> isBot (M.findWithDefault (Itv Nothing Nothing) x (absMem a))) arrays

absTop :: [Text] -> [Int] -> Abs -> Bool
absTop vars arrays a =
  all (\x -> isTop (M.findWithDefault (Itv Nothing Nothing) x (absVars a))) vars
    && all (\x -> isTop (M.findWithDefault (Itv Nothing Nothing) x (absMem a))) arrays

varsFields :: [Text] -> Abs -> [(Text, Text)]
varsFields vars a =
  [ (x, intervalJson v)
  | x <- vars
  , let v = M.findWithDefault (Itv Nothing Nothing) x (absVars a)
  , not (isTop v)
  ]

memFields :: [Int] -> Abs -> [(Text, Text)]
memFields arrays a =
  [ (T.pack (show x), intervalJson v)
  | x <- arrays
  , let v = M.findWithDefault (Itv Nothing Nothing) x (absMem a)
  , not (isTop v)
  ]

stateJson :: [Text] -> [Int] -> Abs -> Text
stateJson vars arrays a
  | absBot vars arrays a = jsonObject [("kind", jsonQuote "bot")]
  | null mf = jsonObject [("kind", jsonQuote "itv"), ("vars", jsonObject vf)]
  | otherwise =
      jsonObject
        [ ("kind", jsonQuote "itv")
        , ("vars", jsonObject vf)
        , ("mem", jsonObject mf)
        ]
  where
    vf = varsFields vars a
    mf = memFields arrays a

pointStateJson :: Integer -> Integer -> Text -> Text
pointStateJson p label st =
  jsonObject
    [ ("point", jsonInt p)
    , ("label", jsonInt label)
    , ("state", st)
    ]

stateCellJson :: [Text] -> [Int] -> Maybe Abs -> Text
stateCellJson vars arrays Nothing = jsonObject [("kind", jsonQuote "bot")]
stateCellJson vars arrays (Just a) = stateJson vars arrays a

pointStateJsonCell :: [Text] -> [Int] -> Integer -> Integer -> Maybe Abs -> Text
pointStateJsonCell vars arrays p label cell =
  pointStateJson p label (stateCellJson vars arrays cell)

certificateText :: Program -> M.Map Integer Abs -> Int -> Text
certificateText p states depth =
  jsonObject
    [ ("format", jsonQuote "certcore/1")
    , ("program_hash", jsonQuote (sha256Hex (TE.encodeUtf8 (renderProgram p))))
    , ("domain", jsonObject [("kind", jsonQuote "interval")])
    , ("labels", jsonObject [("kind", jsonQuote "flat"), ("size", jsonInt nLabels), ("scheme", jsonQuote scheme)])
    , ("entry", pointStateJson entryPoint 0 (stateJson vars arrays entryState))
    , ("states", jsonArray stateRows)
    ]
  where
    cfg = compileProgram p
    points = cfgSize cfg
    halt = toInteger (points - 1)
    entryPoint = cfgEntry cfg
    vars = programVars p
    arrays = [0 .. length (programArrays p) - 1]
    entryState = M.findWithDefault (initAbs vars arrays) entryPoint states
    nLabels = 2 ^ depth
    scheme = if depth == 0 then "none" else "branch-history"
    stateRows =
      [ pointStateJson p' l (stateJson vars arrays a)
      | p' <- [0 .. toInteger (points - 1)]
      , l <- [0 .. toInteger (nLabels - 1)]
      , p' /= halt
      , p' /= entryPoint || l /= 0
      , Just a <- [M.lookup p' states]
      , not (absTop vars arrays a)
      ]

emitCertificate :: Program -> M.Map Integer Abs -> Text
emitCertificate p states = certificateText p states 0

emitCertificateAt :: Program -> M.Map Integer Abs -> Int -> Text
emitCertificateAt = certificateText

certificateTextLabeled :: Program -> M.Map (Integer, Int) Abs -> Int -> Text
certificateTextLabeled p states depth =
  jsonObject
    [ ("format", jsonQuote "certcore/1")
    , ("program_hash", jsonQuote (sha256Hex (TE.encodeUtf8 (renderProgram p))))
    , ("domain", jsonObject [("kind", jsonQuote "interval")])
    , ("labels", jsonObject [("kind", jsonQuote "flat"), ("size", jsonInt nLabels), ("scheme", jsonQuote scheme)])
    , ("entry", pointStateJson entryPoint 0 (stateJson vars arrays entryState))
    , ("states", jsonArray stateRows)
    ]
  where
    cfg = compileProgram p
    points = cfgSize cfg
    halt = toInteger (points - 1)
    entryPoint = cfgEntry cfg
    vars = programVars p
    arrays = [0 .. length (programArrays p) - 1]
    entryState = M.findWithDefault (initAbs vars arrays) (entryPoint, 0) states
    nLabels = 2 ^ depth
    scheme = if depth == 0 then "none" else "branch-history"
    stateRows =
      [ pointStateJsonCell vars arrays p' l (M.lookup (p', fromInteger l) states)
      | p' <- [0 .. toInteger (points - 1)]
      , l <- [0 .. toInteger (nLabels - 1)]
      , p' /= halt
      , p' /= entryPoint || l /= 0
      ]

emitCertificateLabeled :: Program -> M.Map (Integer, Int) Abs -> Int -> Text
emitCertificateLabeled = certificateTextLabeled
