{-# LANGUAGE OverloadedStrings #-}

module Main (main) where

import CertCore.Ast (BExp (..), Cmd (..), CmpOp (..), Expr (..), Program (..), parseProgram, renderProgram)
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

typedSample :: Program
typedSample =
  Program
    [3]
    ( Seq
        (Skip 0)
        ( Seq
            (Assign 1 "x" (Add (Const 1) (Var "x")))
            ( Seq
                (Store 2 0 (Const 1) (Mul (Var "x") (Div (Const 8) (Const 2))))
                ( Seq
                    (Assert 3 (And (Cmp Lt (Var "x") (Const 2)) (Or (Cmp Eq (Var "x") (Const 1)) (Not (Cmp Ge (Var "x") (Const 0))))))
                    ( Seq
                        (Ite 4 (Cmp Ne (Var "x") (Const 0)) (Assign 5 "y" (Sub (Var "x") (Const 3))) (Skip 6))
                        ( Seq
                            (While 7 (Cmp Le (Var "x") (Const 10)) (Assign 8 "x" (Add (Var "x") (Const 1))))
                            (Assign 9 "z" (Read 0 (Len 0)))))))))

checkTyped :: IO ()
checkTyped =
  case parseJson (renderProgram typedSample) of
    Left err -> do
      TIO.hPutStrLn stderr ("typed AST parse error: " <> T.pack (show err))
      exitFailure
    Right value ->
      case parseProgram value of
        Left err -> do
          TIO.hPutStrLn stderr ("typed AST schema error: " <> err)
          exitFailure
        Right parsed
          | parsed == typedSample -> TIO.putStrLn "typed: ok"
          | otherwise -> do
              TIO.hPutStrLn stderr "typed AST mismatch"
              exitFailure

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
          case parseProgram value of
            Left err -> do
              TIO.hPutStrLn stderr ("schema error: " <> err)
              exitFailure
            Right program -> do
              let canonical = TE.encodeUtf8 (renderProgram program)
                  canonicalHash = sha256Hex canonical
              if canonical /= bytes
                then do
                  TIO.hPutStrLn stderr "canonical: input bytes are not the canonical AST JSON"
                  exitFailure
                else do
                  TIO.putStrLn "schema: ok"
                  TIO.putStrLn "canonical: ok"
                  TIO.putStrLn ("sha256: " <> canonicalHash)
                  when (canonicalHash /= expected) $ do
                    TIO.hPutStrLn stderr ("hash mismatch: expected " <> expected)
                    exitFailure

main :: IO ()
main = do
  args <- getArgs
  case args of
    ["--selftest"] -> checkSha *> checkTyped *> exitSuccess
    [path, expected] -> checkAst path (T.pack expected) *> exitSuccess
    _ -> do
      TIO.hPutStrLn stderr "usage: certcore-ast-check <ast.json> <expected-sha256>"
      TIO.hPutStrLn stderr "       certcore-ast-check --selftest"
      exitFailure
