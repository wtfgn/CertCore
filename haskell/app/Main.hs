{-# LANGUAGE OverloadedStrings #-}

module Main (main) where

import CertCore.Ast (validateProgram)
import CertCore.Json (parseJson)
import CertCore.Sha256 (sha256Hex)
import Control.Monad (unless, when)
import qualified Data.ByteString as BS
import Data.Text (Text)
import qualified Data.Text as T
import qualified Data.Text.Encoding as TE
import qualified Data.Text.IO as TIO
import System.Environment (getArgs)
import System.IO (stderr)
import System.Exit (exitFailure, exitSuccess)

checkSha :: IO ()
checkSha = do
  let empty = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
      abc = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
      gotEmpty = sha256Hex ""
      gotAbc = sha256Hex "abc"
  TIO.putStrLn ("sha256(\"\")  = " <> gotEmpty)
  TIO.putStrLn ("sha256(abc)  = " <> gotAbc)
  unless (gotEmpty == empty && gotAbc == abc) exitFailure

checkAst :: FilePath -> Text -> IO ()
checkAst path expected = do
  bytes <- BS.readFile path
  let actual = sha256Hex bytes
  case TE.decodeUtf8' bytes of
    Left err -> do
      TIO.hPutStrLn stderr ("invalid UTF-8: " <> T.pack (show err))
      exitFailure
    Right text ->
      case parseJson text of
        Left err -> do
          TIO.hPutStrLn stderr ("invalid JSON: " <> T.pack (show err))
          exitFailure
        Right value ->
          case validateProgram value of
            Left err -> do
              TIO.hPutStrLn stderr ("schema error: " <> err)
              exitFailure
            Right () -> do
              TIO.putStrLn ("schema: ok")
              TIO.putStrLn ("sha256: " <> actual)
              when (actual /= expected) $ do
                TIO.hPutStrLn stderr ("hash mismatch: expected " <> expected)
                exitFailure

main :: IO ()
main = do
  args <- getArgs
  case args of
    ["--selftest"] -> checkSha *> exitSuccess
    [path, expected] -> checkAst path (T.pack expected) *> exitSuccess
    _ -> do
      TIO.hPutStrLn stderr "usage: certcore-ast-check <ast.json> <expected-sha256>"
      TIO.hPutStrLn stderr "       certcore-ast-check --selftest"
      exitFailure
