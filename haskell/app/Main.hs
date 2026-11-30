{-# LANGUAGE OverloadedStrings #-}

module Main (main) where

import CertCore.Ast (BExp (..), Cmd (..), CmpOp (..), Expr (..), Program (..), parseProgram, renderProgram)
import CertCore.Cfg
import CertCore.Interval
import CertCore.Json (parseJson)
import CertCore.Transfer
import CertCore.Sha256 (sha256Hex)
import Control.Monad (unless, when)
import qualified Data.ByteString as BS
import qualified Data.Map.Strict as M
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

assertEq :: (Eq a, Show a) => String -> a -> a -> IO ()
assertEq name expected actual =
  if expected == actual
    then pure ()
    else do
      TIO.hPutStrLn stderr (T.pack name <> ": expected " <> T.pack (show expected) <> ", got " <> T.pack (show actual))
      exitFailure

checkTransfer :: IO ()
checkTransfer = do
  let i10 = Itv (Just 0) (Just 10)
  assertEq "add lower" (Itv (Just 3) (Just 4)) (add (toInterval 1) (Itv (Just 2) (Just 3)))
  assertEq "sub" (Itv (Just (-2)) (Just (-1))) (sub (toInterval 1) (Itv (Just 2) (Just 3)))
  assertEq "mul top" top (mul (toInterval 1) (toInterval 2))
  assertEq "div singleton" (toInterval 4) (divide (toInterval 8) (toInterval 2))
  assertEq "div zero top" top (divide (toInterval 8) (toInterval 0))
  assertEq "add overflow top" top (add (toInterval i32Max) (toInterval 1))
  assertEq "meet" (Itv (Just 3) (Just 5)) (meet (Itv (Just 0) (Just 10)) (Itv (Just 3) (Just 5)))
  assertEq "join" (Itv (Just 0) (Just 10)) (join (Itv (Just 0) (Just 4)) (Itv (Just 6) (Just 10)))
  assertEq "ble" True (ble (Itv (Just 1) (Just 2)) i10)
  assertEq "refine lt" (Itv (Just 0) (Just 4)) (refineVar i10 Lt 5 True)
  assertEq "refine ge false" (Itv (Just 0) (Just 4)) (refineVar i10 Ge 5 False)
  assertEq "refine underflow" Bot (refineVar top Lt i32Min True)
  let lengths _ = 3
      vars = ["x"]
      arrays = [0]
      abs0 = initAbs vars arrays
  assertEq "init x" (toInterval 0) (evalExprOn lengths vars arrays abs0 (Var "x"))
  assertEq "unknown var" top (evalExprOn lengths vars arrays abs0 (Var "y"))
  assertEq "len" (toInterval 3) (evalExprOn lengths vars arrays abs0 (Len 0))
  assertEq "read" (toInterval 0) (evalExprOn lengths vars arrays abs0 (Read 0 (Const 0)))
  let abs1 = assignAbsOn lengths vars arrays abs0 "x" (Add (Var "x") (Const 5))
  assertEq "assign" (toInterval 5) (evalExprOn lengths vars arrays abs1 (Var "x"))
  let abs2 = storeAbsOn arrays abs1 0
  assertEq "store top" top (evalExprOn lengths vars arrays abs2 (Read 0 (Const 0)))
  assertEq "refineAbs" (Itv (Just 0) (Just 0)) (evalExprOn lengths vars arrays (refineAbs vars abs0 (Cmp Lt (Var "x") (Const 5)) True) (Var "x"))
  assertEq "idxWithin ok" True (idxWithin (Itv (Just 0) (Just 2)) 3)
  assertEq "idxWithin bad" False (idxWithin (Itv (Just (-1)) (Just 2)) 3)
  TIO.putStrLn "transfer: ok"

checkCfg :: IO ()
checkCfg = do
  let p =
        Program
          []
          ( Seq
              (Assign 0 "x" (Const 1))
              (Assign 1 "y" (Add (Var "x") (Const 2)))
          )
      lengths _ = 0
      vars = ["x", "y"]
      arrays = [] :: [Int]
  case analyze lengths vars arrays 1000 p of
    Left err -> do
      TIO.hPutStrLn stderr ("cfg analysis failed: " <> T.pack err)
      exitFailure
    Right states -> do
      let get p' v = case M.lookup p' states of
            Nothing -> top
            Just a -> evalExprOn lengths vars arrays a (Var v)
      assertEq "cfg entry x" (toInterval 0) (get 0 "x")
      assertEq "cfg p1 x" (toInterval 1) (get 1 "x")
      assertEq "cfg p2 x" (toInterval 1) (get 2 "x")
      assertEq "cfg p2 y" (toInterval 3) (get 2 "y")
      TIO.putStrLn "cfg: ok"

checkWiden :: IO ()
checkWiden = do
  let old = Itv (Just 0) (Just 1)
      new = Itv (Just 1) (Just 2)
      w = widen old new
  assertEq "widen" (Itv (Just 0) (Just 4)) w
  assertEq "widen contains old" True (ble old w)
  assertEq "widen contains new" True (ble new w)
  let down = widen (Itv (Just 5) (Just 10)) (Itv (Just 3) (Just 11))
  assertEq "widen down contains old" True (ble (Itv (Just 5) (Just 10)) down)
  assertEq "widen down contains new" True (ble (Itv (Just 3) (Just 11)) down)
  let p =
        Program
          []
          ( Seq
              (Assign 0 "i" (Const 0))
              (While 1 (Cmp Lt (Var "i") (Const 3)) (Assign 2 "i" (Add (Var "i") (Const 1))))
          )
      lengths _ = 0
      vars = ["i"]
      arrays = [] :: [Int]
  case analyze lengths vars arrays 1000 p of
    Left err -> do
      TIO.hPutStrLn stderr ("widened loop failed: " <> T.pack err)
      exitFailure
    Right states ->
      case M.lookup 1 states of
        Nothing -> do
          TIO.hPutStrLn stderr "widened loop has no header state"
          exitFailure
        Just _ -> TIO.putStrLn "widen: ok"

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
    ["--selftest"] -> checkSha *> checkTyped *> checkTransfer *> checkCfg *> checkWiden *> exitSuccess
    [path, expected] -> checkAst path (T.pack expected) *> exitSuccess
    _ -> do
      TIO.hPutStrLn stderr "usage: certcore-ast-check <ast.json> <expected-sha256>"
      TIO.hPutStrLn stderr "       certcore-ast-check --selftest"
      exitFailure
