{-# LANGUAGE OverloadedStrings #-}

module Main (main) where

import CertCore.Ast (Program (..), parseProgram)
import CertCore.Cert (emitCertificateLabeled)
import CertCore.Cfg (analyzeLabeled, programVars)
import CertCore.Json (parseJson)
import qualified Data.ByteString as BS
import qualified Data.Text as T
import qualified Data.Text.Encoding as TE
import qualified Data.Text.IO as TIO
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (stderr)
import Text.Read (readMaybe)

main :: IO ()
main = do
  args <- getArgs
  case args of
    [astPath, certPath] -> run astPath certPath 0
    ["--depth", d, astPath, certPath] ->
      case readMaybe d :: Maybe Int of
        Just depth | depth >= 0 && depth <= 2 -> run astPath certPath depth
        _ -> usage
    _ -> usage
  where
    usage = do
      TIO.hPutStrLn stderr "usage: certcore-analyze [--depth 0|1|2] <program.ast.json> <cert.json>"
      exitFailure

run :: FilePath -> FilePath -> Int -> IO ()
run astPath certPath depth = do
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
              case analyzeLabeled lengths vars arrays 100000 depth p of
                Left err -> do
                  TIO.hPutStrLn stderr ("analysis failed: " <> T.pack err)
                  exitFailure
                Right states -> TIO.writeFile certPath (emitCertificateLabeled p states depth)
