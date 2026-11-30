{-# LANGUAGE OverloadedStrings #-}

module Main (main) where

import CertCore.Ast (CmpOp (..), parseExpr)
import CertCore.Interval
import CertCore.Json (JValue (..), parseJson)
import CertCore.Transfer (Abs (..), evalExprOn)
import qualified Data.Map.Strict as M
import Data.Int (Int32)
import qualified Data.ByteString as BS
import Data.Text (Text)
import Text.Read (readMaybe)
import qualified Data.Text as T
import qualified Data.Text.Encoding as TE
import qualified Data.Text.IO as TIO
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (stderr)

field :: [(Text, JValue)] -> Text -> Maybe JValue
field fs k = lookup k fs

parseBound :: JValue -> Either Text (Maybe Int32)
parseBound JNull = Right Nothing
parseBound (JInt n)
  | n < -2147483648 || n > 2147483647 = Left "bound out of range"
  | otherwise = Right (Just (fromInteger n))
parseBound _ = Left "bound must be null or integer"

parseInterval :: JValue -> Either Text Interval
parseInterval (JObject fs) =
  case field fs "kind" of
    Just (JString "bot") -> Right Bot
    Just (JString "itv") ->
      case (field fs "lo", field fs "hi") of
        (Just lo, Just hi) -> ofBounds <$> parseBound lo <*> parseBound hi
        _ -> Left "interval missing lo/hi"
    _ ->
      case (field fs "lo", field fs "hi") of
        (Just lo, Just hi) -> ofBounds <$> parseBound lo <*> parseBound hi
        _ -> Left "bad interval"
parseInterval _ = Left "interval must be object"

cmpOf :: Text -> Maybe CmpOp
cmpOf "eq" = Just Eq
cmpOf "ne" = Just Ne
cmpOf "lt" = Just Lt
cmpOf "le" = Just Le
cmpOf "gt" = Just Gt
cmpOf "ge" = Just Ge
cmpOf _ = Nothing

binary :: Text -> (Interval -> Interval -> Interval) -> [(Text, JValue)] -> JValue
binary name f fs =
  case (field fs "a", field fs "b") of
    (Just aj, Just bj) ->
      case (parseInterval aj, parseInterval bj) of
        (Right a, Right b) -> renderInterval (f a b)
        (Left e, _) -> err e
        (_, Left e) -> err e
    _ -> err (name <> ": missing operands")

renderInterval :: Interval -> JValue
renderInterval Bot = JObject [("kind", JString "bot")]
renderInterval (Itv lo hi) =
  JObject [("lo", bound lo), ("hi", bound hi)]
  where
    bound Nothing = JNull
    bound (Just n) = JInt (toInteger n)

err :: Text -> JValue
err e = JObject [("error", JString e)]

parseVars :: JValue -> Either Text (M.Map Text Interval)
parseVars (JObject fs) =
  M.fromList <$> mapM one fs
  where
    one (k, v) = (,) k <$> parseInterval v
parseVars _ = Left "vars not object"

parseMem :: JValue -> Either Text (M.Map Int Interval)
parseMem (JObject fs) =
  M.fromList <$> mapM one fs
  where
    one (k, v) =
      case readMaybe (T.unpack k) :: Maybe Int of
        Just n -> (,) n <$> parseInterval v
        Nothing -> Left "mem key"
parseMem _ = Left "mem not object"

parseArrays :: JValue -> Either Text [Int]
parseArrays (JArray xs) = mapM one xs
  where
    one (JInt n)
      | n >= 0 && n <= 2147483647 = Right (fromInteger n)
      | otherwise = Left "array length"
    one _ = Left "array length"
parseArrays _ = Left "arrays not array"

evalCase :: [(Text, JValue)] -> JValue
evalCase fs =
  case (field fs "expr", field fs "vars", field fs "mem", field fs "arrays") of
    (Just ej, Just vj, Just mj, Just aj) ->
      case (parseExpr ej, parseVars vj, parseMem mj, parseArrays aj) of
        (Right e, Right vars, Right mem, Right arrays) ->
          let abs' = Abs vars mem
              lengths a = arrays !! a
              support = [0 .. length arrays - 1]
           in renderInterval (evalExprOn lengths (M.keys vars) support abs' e)
        (Left e, _, _, _) -> err e
        (_, Left e, _, _) -> err e
        (_, _, Left e, _) -> err e
        (_, _, _, Left e) -> err e
    _ -> err "eval fields"
caseJson :: JValue -> JValue
caseJson (JObject fs) =
  case field fs "op" of
    Just (JString "eval") -> evalCase fs
    Just (JString "add") -> binary "add" add fs
    Just (JString "sub") -> binary "sub" sub fs
    Just (JString "mul") -> binary "mul" (\_ _ -> top) fs
    Just (JString "div") -> binary "div" divide fs
    Just (JString "meet") -> binary "meet" meet fs
    Just (JString "join") -> binary "join" join fs
    Just (JString "ble") ->
      case (field fs "a", field fs "b") of
        (Just aj, Just bj) ->
          case (parseInterval aj, parseInterval bj) of
            (Right a, Right b) -> JBool (ble a b)
            (Left e, _) -> err e
            (_, Left e) -> err e
        _ -> err "ble: missing operands"
    Just (JString "refine") ->
      case (field fs "a", field fs "cmp", field fs "c", field fs "positive") of
        (Just aj, Just (JString c), Just (JInt n), Just (JBool pos)) ->
          case (parseInterval aj, cmpOf c) of
            (Right a, Just op)
              | n >= -2147483648 && n <= 2147483647 ->
                  renderInterval (refineVar a op (fromInteger n) pos)
              | otherwise -> err "refine: c out of range"
            (Left e, _) -> err e
            (_, Nothing) -> err "refine: bad cmp"
        _ -> err "refine: bad fields"
    Just (JString op) -> err ("unknown op " <> op)
    _ -> err "missing op"
caseJson _ = err "case not object"

run :: JValue -> JValue
run (JObject fs) =
  case field fs "cases" of
    Just (JArray xs) -> JArray (map caseJson xs)
    _ -> err "missing cases"
run _ = err "request not object"


quote :: Text -> Text
quote s = "\"" <> T.concatMap esc s <> "\""
  where
    esc '"' = "\\\""
    esc '\\' = "\\\\"
    esc '\n' = "\\n"
    esc '\r' = "\\r"
    esc '\t' = "\\t"
    esc c = T.singleton c

renderJ :: JValue -> Text
renderJ JNull = "null"
renderJ (JBool b) = if b then "true" else "false"
renderJ (JInt n) = T.pack (show n)
renderJ (JString s) = quote s
renderJ (JArray xs) = "[" <> T.intercalate "," (map renderJ xs) <> "]"
renderJ (JObject fs) =
  "{" <> T.intercalate "," [quote k <> ":" <> renderJ v | (k, v) <- fs] <> "}"
main :: IO ()
main = do
  args <- getArgs
  case args of
    [path] -> do
      bytes <- BS.readFile path
      case TE.decodeUtf8' bytes of
        Left e -> TIO.hPutStrLn stderr ("invalid UTF-8: " <> T.pack (show e)) >> exitFailure
        Right text ->
          case parseJson text of
            Left e -> TIO.hPutStrLn stderr ("invalid JSON: " <> T.pack (show e)) >> exitFailure
            Right j -> TIO.putStrLn (renderJ (run j))
    _ -> TIO.hPutStrLn stderr "usage: certcore-transfer <cases.json>" >> exitFailure
