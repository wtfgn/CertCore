{-# LANGUAGE OverloadedStrings #-}

module CertCore.Cert
  ( emitCertificate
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

pointStateJson :: Integer -> Text -> Text
pointStateJson p st =
  jsonObject
    [ ("point", jsonInt p)
    , ("label", jsonInt 0)
    , ("state", st)
    ]

certificateText :: Program -> M.Map Integer Abs -> Text
certificateText p states =
  jsonObject
    [ ("format", jsonQuote "certcore/1")
    , ("program_hash", jsonQuote (sha256Hex (TE.encodeUtf8 (renderProgram p))))
    , ("domain", jsonObject [("kind", jsonQuote "interval")])
    , ("labels", jsonObject [("kind", jsonQuote "flat"), ("size", jsonInt 1), ("scheme", jsonQuote "none")])
    , ("entry", pointStateJson entryPoint (stateJson vars arrays entryState))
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
    stateRows =
      [ pointStateJson p' (stateJson vars arrays a)
      | p' <- [0 .. toInteger (points - 1)]
      , p' /= entryPoint
      , p' /= halt
      , Just a <- [M.lookup p' states]
      , not (absTop vars arrays a)
      ]

emitCertificate :: Program -> M.Map Integer Abs -> Text
emitCertificate = certificateText
