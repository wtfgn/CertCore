{-# LANGUAGE OverloadedStrings #-}

module CertCore.Ast
  ( validateProgram
  ) where

import CertCore.Json
import Data.List (sort)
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

validateArray :: JValue -> Either Text ()
validateArray (JArray xs) = mapM_ one xs
  where
    one (JInt n)
      | n >= 0 = Right ()
      | otherwise = Left "arrays: lengths must be non-negative"
    one _ = Left "arrays: entries must be integers"
validateArray _ = Left "arrays: expected array"

validateProgram :: JValue -> Either Text ()
validateProgram j = do
  fs <- exactFields "program" ["arrays", "body"] j
  case lookup "arrays" fs of
    Just a -> validateArray a
    Nothing -> Left "program: missing arrays"
  case lookup "body" fs of
    Just b -> validateCmd b
    Nothing -> Left "program: missing body"

validateExpr :: JValue -> Either Text ()
validateExpr j = do
  fs <- fieldsOf "expression" j
  k <- kindOf "expression" fs
  case k of
    "const" -> do
      fs' <- exactFields "const" ["kind", "value"] j
      _ <- intField "const" "value" fs'
      pure ()
    "var" -> do
      fs' <- exactFields "var" ["kind", "name"] j
      _ <- textField "var" "name" fs'
      pure ()
    "add" -> binary "add"
    "sub" -> binary "sub"
    "mul" -> binary "mul"
    "div" -> binary "div"
    "read" -> do
      fs' <- exactFields "read" ["array", "index", "kind"] j
      _ <- natField "read" "array" fs'
      case lookup "index" fs' of
        Just e -> validateExpr e
        Nothing -> Left "read: missing index"
    "len" -> do
      fs' <- exactFields "len" ["array", "kind"] j
      _ <- natField "len" "array" fs'
      pure ()
    _ -> Left ("expression: unknown kind " <> k)
  where
    binary what = do
      fs' <- exactFields what ["kind", "left", "right"] j
      mapM_ (\n -> case lookup n fs' of
        Just e -> validateExpr e
        Nothing -> Left (what <> ": missing " <> n)) ["left", "right"]

validateBExp :: JValue -> Either Text ()
validateBExp j = do
  fs <- fieldsOf "condition" j
  k <- kindOf "condition" fs
  case k of
    "cmp" -> do
      fs' <- exactFields "cmp" ["kind", "left", "operator", "right"] j
      op <- textField "cmp" "operator" fs'
      if op `elem` ["eq", "ne", "lt", "le", "gt", "ge"]
        then pure ()
        else Left ("cmp: bad operator " <> op)
      mapM_ (\n -> case lookup n fs' of
        Just e -> validateExpr e
        Nothing -> Left ("cmp: missing " <> n)) ["left", "right"]
    "not" -> do
      fs' <- exactFields "not" ["kind", "operand"] j
      case lookup "operand" fs' of
        Just b -> validateBExp b
        Nothing -> Left "not: missing operand"
    "and" -> binary "and"
    "or" -> binary "or"
    _ -> Left ("condition: unknown kind " <> k)
  where
    binary what = do
      fs' <- exactFields what ["kind", "left", "right"] j
      mapM_ (\n -> case lookup n fs' of
        Just b -> validateBExp b
        Nothing -> Left (what <> ": missing " <> n)) ["left", "right"]

validateCmd :: JValue -> Either Text ()
validateCmd j = do
  fs <- fieldsOf "command" j
  k <- kindOf "command" fs
  case k of
    "skip" -> do
      fs' <- exactFields "skip" ["kind", "point"] j
      _ <- natField "skip" "point" fs'
      pure ()
    "assign" -> do
      fs' <- exactFields "assign" ["expression", "kind", "point", "variable"] j
      _ <- natField "assign" "point" fs'
      _ <- textField "assign" "variable" fs'
      case lookup "expression" fs' of
        Just e -> validateExpr e
        Nothing -> Left "assign: missing expression"
    "store" -> do
      fs' <- exactFields "store" ["array", "index", "kind", "point", "value"] j
      _ <- natField "store" "array" fs'
      _ <- natField "store" "point" fs'
      mapM_ (\n -> case lookup n fs' of
        Just e -> validateExpr e
        Nothing -> Left ("store: missing " <> n)) ["index", "value"]
    "assert" -> do
      fs' <- exactFields "assert" ["kind", "point", "predicate"] j
      _ <- natField "assert" "point" fs'
      case lookup "predicate" fs' of
        Just b -> validateBExp b
        Nothing -> Left "assert: missing predicate"
    "ite" -> do
      fs' <- exactFields "ite" ["condition", "else", "kind", "point", "then"] j
      _ <- natField "ite" "point" fs'
      case lookup "condition" fs' of
        Just b -> validateBExp b
        Nothing -> Left "ite: missing condition"
      mapM_ (\n -> case lookup n fs' of
        Just c -> validateCmd c
        Nothing -> Left ("ite: missing " <> n)) ["then", "else"]
    "while" -> do
      fs' <- exactFields "while" ["body", "condition", "kind", "point"] j
      _ <- natField "while" "point" fs'
      case lookup "condition" fs' of
        Just b -> validateBExp b
        Nothing -> Left "while: missing condition"
      case lookup "body" fs' of
        Just c -> validateCmd c
        Nothing -> Left "while: missing body"
    "seq" -> do
      fs' <- exactFields "seq" ["first", "kind", "second"] j
      mapM_ (\n -> case lookup n fs' of
        Just c -> validateCmd c
        Nothing -> Left ("seq: missing " <> n)) ["first", "second"]
    _ -> Left ("command: unknown kind " <> k)
