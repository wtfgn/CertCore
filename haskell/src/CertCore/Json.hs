{-# LANGUAGE OverloadedStrings #-}

module CertCore.Json
  ( JValue (..)
  , parseJson
  ) where

import Data.Char (chr, digitToInt, ord)
import Data.Text (Text)
import qualified Data.Text as T
import Text.Parsec
import Text.Parsec.Text (Parser)

data JValue
  = JNull
  | JBool Bool
  | JInt Integer
  | JString Text
  | JArray [JValue]
  | JObject [(Text, JValue)]
  deriving (Eq, Show)

parseJson :: Text -> Either ParseError JValue
parseJson = parse (spaces *> value <* spaces <* eof) "ast-json"

value :: Parser JValue
value =
  choice
    [ JNull <$ try (string "null")
    , JBool True <$ try (string "true")
    , JBool False <$ try (string "false")
    , JString <$> stringLit
    , JArray <$> array
    , JObject <$> object
    , JInt <$> number
    ]

stringLit :: Parser Text
stringLit = char '"' *> (T.pack <$> many strChar) <* char '"'

strChar :: Parser Char
strChar =
  satisfy (\c -> c /= '"' && c /= '\\' && ord c >= 0x20)
    <|> (char '\\' *> escape)

escape :: Parser Char
escape =
  choice
    [ '"' <$ char '"'
    , '\\' <$ char '\\'
    , '/' <$ char '/'
    , '\b' <$ char 'b'
    , '\f' <$ char 'f'
    , '\n' <$ char 'n'
    , '\r' <$ char 'r'
    , '\t' <$ char 't'
    , char 'u' *> unicodeEscape
    ]

unicodeEscape :: Parser Char
unicodeEscape = do
  n <- hex4
  if n >= 0xD800 && n <= 0xDBFF
    then do
      _ <- char '\\'
      _ <- char 'u'
      m <- hex4
      if m >= 0xDC00 && m <= 0xDFFF
        then pure (chr (0x10000 + (n - 0xD800) * 0x400 + (m - 0xDC00)))
        else fail "invalid low surrogate"
    else if n >= 0xDC00 && n <= 0xDFFF
      then fail "unpaired low surrogate"
      else pure (chr n)

hex4 :: Parser Int
hex4 = do
  ds <- count 4 hexDigit
  pure (foldl (\n d -> n * 16 + digitToInt d) 0 ds)

number :: Parser Integer
number = do
  sign <- option 1 (char '-' *> pure (-1))
  ds <- many1 digit
  pure (sign * read ds)

array :: Parser [JValue]
array = between (symbol "[") (symbol "]") (sepBy value (symbol ","))

object :: Parser [(Text, JValue)]
object = between (symbol "{") (symbol "}") (sepBy pair (symbol ","))
  where
    pair = do
      k <- stringLit
      _ <- symbol ":"
      v <- value
      pure (k, v)

symbol :: String -> Parser String
symbol s = string s <* spaces
