{-# LANGUAGE OverloadedStrings #-}

module Main (main) where

import CertCore.Ast (Program (..), parseProgram)
import CertCore.Cert (emitCertificate)
import CertCore.Cfg (analyze, programVars)
import CertCore.Json (parseJson)
import qualified Data.ByteString as BS
import qualified Data.Text as T
import qualified Data.Text.Encoding as TE
import qualified Data.Text.IO as TIO
import System.Environment (getArgs)
import System.Exit (exitFailure, exitSuccess)
import System.IO (stderr)

main :: IO ()
main = do
  args <- getArgs
  case args of
    [astPath, certPath] -> run astPath certPath *> exitSuccess
    _ -> do
      TIO.hPutStrLn (errorHandle) "usage: certcore-analyze <program.ast.json> <cert.json>"
      exitFailure
  where
    errorHandle = undefined

run :: FilePath -> FilePath -> IO ()
run astPath certPath = do
  bytes <- BS.readFile astPath
  case TE.decodeUtf8' bytes of
    Left err -> do
      TIO.hPutStrLn stderr ("invalid UTF-8: " <> T.pack (show err))
      exitFailure
    Right text ->
      case parseJson text of
        Left err -> do
          TIO.hPutStrLn stderr ("invalid JSON: " <> T.pack (show err))
          exitFailure
        Right j ->
          case parseProgram j of
            Left err -> do
              TIO.hPutStrLn stderr ("schema error: " <> err)
              exitFailure
            Right p -> do
              let arrays = [0 .. length (programArrays p) - 1]
                  lengths a = fromIntegral (programArrays p !! a)
                  vars = programVars p
              case analyze lengths vars arrays 100000 p of
                Left err -> do
                  TIO.hPutStrLn stderr ("analysis failed: " <> T.pack err)
                  exitFailure
                Right states -> TIO.writeFile certPath (emitCertificate p states)
