{-# LANGUAGE OverloadedStrings #-}

module CertCore.Ast
  ( Program (..)
  , Cmd (..)
  , Expr (..)
  , BExp (..)
  , CmpOp (..)
  , parseProgram
  , parseExpr
  , renderProgram
  , validateProgram
  ) where

import CertCore.Json
import Data.Int (Int32)
import Data.List (intercalate, sort)
import Data.Text (Text)
import qualified Data.Text as T

type Fields = [(Text, JValue)]

exactFields :: Text -> [Text] -> JValue -> Either Text Fields
exactFields what expected (JObject fs) =
  let names = map fst fs
   in if length names /= length expected || sort names /= sort expected
        then Left (what <> ": expected fields " <> T.pack (show (sort expected)))
        else Right fs
exactFields what _ _ = Left (what <> ": expected object")

fieldsOf :: Text -> JValue -> Either Text Fields
fieldsOf _ (JObject fs) = Right fs
fieldsOf what _ = Left (what <> ": expected object")

intField :: Text -> Text -> Fields -> Either Text Integer
intField what name fs =
  case lookup name fs of
    Just (JInt n) -> Right n
    _ -> Left (what <> ": " <> name <> " must be an integer")

natField :: Text -> Text -> Fields -> Either Text Integer
natField what name fs = do
  n <- intField what name fs
  if n < 0 then Left (what <> ": " <> name <> " must be non-negative") else Right n

textField :: Text -> Text -> Fields -> Either Text Text
textField what name fs =
  case lookup name fs of
    Just (JString s) -> Right s
    _ -> Left (what <> ": " <> name <> " must be a string")

kindOf :: Text -> Fields -> Either Text Text
kindOf what = textField what "kind"

data CmpOp = Eq | Ne | Lt | Le | Gt | Ge
  deriving (Eq, Show)

data Expr
  = Const Int32
  | Var Text
  | Add Expr Expr
  | Sub Expr Expr
  | Mul Expr Expr
  | Div Expr Expr
  | Read Integer Expr
  | Len Integer
  deriving (Eq, Show)

data BExp
  = Cmp CmpOp Expr Expr
  | Not BExp
  | And BExp BExp
  | Or BExp BExp
  deriving (Eq, Show)

data Cmd
  = Skip Integer
  | Assign Integer Text Expr
  | Store Integer Integer Expr Expr
  | Assert Integer BExp
  | Ite Integer BExp Cmd Cmd
  | While Integer BExp Cmd
  | Seq Cmd Cmd
  deriving (Eq, Show)

data Program = Program
  { programArrays :: [Integer]
  , programBody :: Cmd
  }
  deriving (Eq, Show)

parseProgram :: JValue -> Either Text Program
parseProgram j = do
  fs <- exactFields "program" ["arrays", "body"] j
  arrays <-
    case lookup "arrays" fs of
      Just (JArray xs) -> mapM one xs
      Just _ -> Left "program: arrays must be an array"
      Nothing -> Left "program: missing arrays"
  body <-
    case lookup "body" fs of
      Just b -> parseCmd b
      Nothing -> Left "program: missing body"
  pure (Program arrays body)
  where
    one (JInt n)
      | n >= 0 = Right n
      | otherwise = Left "arrays: lengths must be non-negative"
    one _ = Left "arrays: entries must be integers"

parseExpr :: JValue -> Either Text Expr
parseExpr j = do
  fs <- fieldsOf "expression" j
  k <- kindOf "expression" fs
  case k of
    "const" -> do
      f <- exactFields "const" ["kind", "value"] j
      n <- intField "const" "value" f
      if n < -2147483648 || n > 2147483647
        then Left "const: value out of signed 32-bit range"
        else Right (Const (fromInteger n))
    "var" -> do
      f <- exactFields "var" ["kind", "name"] j
      Var <$> textField "var" "name" f
    "add" -> binary Add "add"
    "sub" -> binary Sub "sub"
    "mul" -> binary Mul "mul"
    "div" -> binary Div "div"
    "read" -> do
      f <- exactFields "read" ["array", "index", "kind"] j
      a <- natField "read" "array" f
      e <- fieldExpr "read" "index" f
      pure (Read a e)
    "len" -> do
      f <- exactFields "len" ["array", "kind"] j
      Len <$> natField "len" "array" f
    _ -> Left ("expression: unknown kind " <> k)
  where
    binary ctor what = do
      f <- exactFields what ["kind", "left", "right"] j
      l <- fieldExpr what "left" f
      r <- fieldExpr what "right" f
      pure (ctor l r)

fieldExpr :: Text -> Text -> Fields -> Either Text Expr
fieldExpr what name fs =
  case lookup name fs of
    Just e -> parseExpr e
    Nothing -> Left (what <> ": missing " <> name)

parseBExp :: JValue -> Either Text BExp
parseBExp j = do
  fs <- fieldsOf "condition" j
  k <- kindOf "condition" fs
  case k of
    "cmp" -> do
      f <- exactFields "cmp" ["kind", "left", "operator", "right"] j
      op <- textField "cmp" "operator" f
      cmp <- case op of
        "eq" -> Right Eq
        "ne" -> Right Ne
        "lt" -> Right Lt
        "le" -> Right Le
        "gt" -> Right Gt
        "ge" -> Right Ge
        _ -> Left ("cmp: bad operator " <> op)
      l <- fieldExpr "cmp" "left" f
      r <- fieldExpr "cmp" "right" f
      pure (Cmp cmp l r)
    "not" -> do
      f <- exactFields "not" ["kind", "operand"] j
      Not <$> fieldBExp "not" "operand" f
    "and" -> binary And "and"
    "or" -> binary Or "or"
    _ -> Left ("condition: unknown kind " <> k)
  where
    binary ctor what = do
      f <- exactFields what ["kind", "left", "right"] j
      l <- fieldBExp what "left" f
      r <- fieldBExp what "right" f
      pure (ctor l r)

fieldBExp :: Text -> Text -> Fields -> Either Text BExp
fieldBExp what name fs =
  case lookup name fs of
    Just b -> parseBExp b
    Nothing -> Left (what <> ": missing " <> name)

parseCmd :: JValue -> Either Text Cmd
parseCmd j = do
  fs <- fieldsOf "command" j
  k <- kindOf "command" fs
  case k of
    "skip" -> do
      f <- exactFields "skip" ["kind", "point"] j
      Skip <$> natField "skip" "point" f
    "assign" -> do
      f <- exactFields "assign" ["expression", "kind", "point", "variable"] j
      p <- natField "assign" "point" f
      x <- textField "assign" "variable" f
      e <- fieldExpr "assign" "expression" f
      pure (Assign p x e)
    "store" -> do
      f <- exactFields "store" ["array", "index", "kind", "point", "value"] j
      p <- natField "store" "point" f
      a <- natField "store" "array" f
      i <- fieldExpr "store" "index" f
      v <- fieldExpr "store" "value" f
      pure (Store p a i v)
    "assert" -> do
      f <- exactFields "assert" ["kind", "point", "predicate"] j
      p <- natField "assert" "point" f
      b <- fieldBExp "assert" "predicate" f
      pure (Assert p b)
    "ite" -> do
      f <- exactFields "ite" ["condition", "else", "kind", "point", "then"] j
      p <- natField "ite" "point" f
      b <- fieldBExp "ite" "condition" f
      t <- fieldCmd "ite" "then" f
      e <- fieldCmd "ite" "else" f
      pure (Ite p b t e)
    "while" -> do
      f <- exactFields "while" ["body", "condition", "kind", "point"] j
      p <- natField "while" "point" f
      b <- fieldBExp "while" "condition" f
      body <- fieldCmd "while" "body" f
      pure (While p b body)
    "seq" -> do
      f <- exactFields "seq" ["first", "kind", "second"] j
      a <- fieldCmd "seq" "first" f
      b <- fieldCmd "seq" "second" f
      pure (Seq a b)
    _ -> Left ("command: unknown kind " <> k)

fieldCmd :: Text -> Text -> Fields -> Either Text Cmd
fieldCmd what name fs =
  case lookup name fs of
    Just c -> parseCmd c
    Nothing -> Left (what <> ": missing " <> name)

validateProgram :: JValue -> Either Text ()
validateProgram j = parseProgram j >> Right ()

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

jsonArray :: [Text] -> Text
jsonArray xs = "[" <> T.pack (intercalate "," (map T.unpack xs)) <> "]"

jsonObject :: [(Text, Text)] -> Text
jsonObject fields =
  "{" <> T.pack (intercalate "," (map (\(k, v) -> T.unpack (jsonQuote k <> ":" <> v)) fields)) <> "}"

renderExpr :: Expr -> Text
renderExpr e = case e of
  Const n -> jsonObject [("kind", jsonQuote "const"), ("value", jsonInt (toInteger n))]
  Var x -> jsonObject [("kind", jsonQuote "var"), ("name", jsonQuote x)]
  Add l r -> binary "add" l r
  Sub l r -> binary "sub" l r
  Mul l r -> binary "mul" l r
  Div l r -> binary "div" l r
  Read a i ->
    jsonObject [("array", jsonInt a), ("index", renderExpr i), ("kind", jsonQuote "read")]
  Len a -> jsonObject [("array", jsonInt a), ("kind", jsonQuote "len")]
  where
    binary k l r = jsonObject [("kind", jsonQuote k), ("left", renderExpr l), ("right", renderExpr r)]

renderCmp :: CmpOp -> Text
renderCmp op = case op of
  Eq -> "eq"
  Ne -> "ne"
  Lt -> "lt"
  Le -> "le"
  Gt -> "gt"
  Ge -> "ge"

renderBExp :: BExp -> Text
renderBExp b = case b of
  Cmp op l r ->
    jsonObject
      [ ("kind", jsonQuote "cmp")
      , ("left", renderExpr l)
      , ("operator", jsonQuote (renderCmp op))
      , ("right", renderExpr r)
      ]
  Not x -> jsonObject [("kind", jsonQuote "not"), ("operand", renderBExp x)]
  And l r -> binary "and" l r
  Or l r -> binary "or" l r
  where
    binary k l r = jsonObject [("kind", jsonQuote k), ("left", renderBExp l), ("right", renderBExp r)]

renderCmd :: Cmd -> Text
renderCmd c = case c of
  Skip p -> jsonObject [("kind", jsonQuote "skip"), ("point", jsonInt p)]
  Assign p x e ->
    jsonObject
      [ ("expression", renderExpr e)
      , ("kind", jsonQuote "assign")
      , ("point", jsonInt p)
      , ("variable", jsonQuote x)
      ]
  Store p a i v ->
    jsonObject
      [ ("array", jsonInt a)
      , ("index", renderExpr i)
      , ("kind", jsonQuote "store")
      , ("point", jsonInt p)
      , ("value", renderExpr v)
      ]
  Assert p b ->
    jsonObject [("kind", jsonQuote "assert"), ("point", jsonInt p), ("predicate", renderBExp b)]
  Ite p b t e ->
    jsonObject
      [ ("condition", renderBExp b)
      , ("else", renderCmd e)
      , ("kind", jsonQuote "ite")
      , ("point", jsonInt p)
      , ("then", renderCmd t)
      ]
  While p b body ->
    jsonObject
      [ ("body", renderCmd body)
      , ("condition", renderBExp b)
      , ("kind", jsonQuote "while")
      , ("point", jsonInt p)
      ]
  Seq a b -> jsonObject [("first", renderCmd a), ("kind", jsonQuote "seq"), ("second", renderCmd b)]

renderProgram :: Program -> Text
renderProgram p =
  jsonObject
    [ ("arrays", jsonArray (map jsonInt (programArrays p)))
    , ("body", renderCmd (programBody p))
    ]
