{-# LANGUAGE OverloadedStrings #-}

module Main (main) where

import CertCore.Ast (Program (..), parseProgram)
import CertCore.Cert (emitCertificate)
import CertCore.Cfg (analyze, programVars)
import CertCore.Json (parseJson)
import CertCore.Transfer (Abs, topAbs)
import qualified Data.ByteString as BS
import qualified Data.Map.Strict as M
import qualified Data.Text as T
import qualified Data.Text.Encoding as TE
import qualified Data.Text.IO as TIO
import System.Environment (getArgs)
import System.Exit (ExitCode (..), exitFailure, exitSuccess, exitWith)
import System.IO (stderr)
import System.Process (CreateProcess (..), proc, readCreateProcessWithExitCode)
import System.Directory (doesFileExist, getCurrentDirectory, makeAbsolute)
import System.FilePath ((</>), takeDirectory)
import Control.Exception (IOException, try)
import Text.Read (readMaybe)

analysis :: Program -> Either String (M.Map Integer Abs)
analysis p =
  let arrays = [0 .. length (programArrays p) - 1]
      lengths a = fromIntegral (programArrays p !! a)
   in analyze lengths (programVars p) arrays 100000 p

loadProgram :: FilePath -> IO (Either String Program)
loadProgram path = do
  r <- try (BS.readFile path) :: IO (Either IOException BS.ByteString)
  case r of
    Left err -> pure (Left ("cannot read file: " <> show err))
    Right bytes ->
      case TE.decodeUtf8' bytes of
        Left err -> pure (Left ("invalid UTF-8: " <> show err))
        Right text ->
          case parseJson text of
            Left err -> pure (Left ("invalid JSON: " <> show err))
            Right j ->
              case parseProgram j of
                Left err -> pure (Left ("schema error: " <> T.unpack err))
                Right p -> pure (Right p)

writeCert :: Program -> M.Map Integer Abs -> FilePath -> IO ()
writeCert p states path = TIO.writeFile path (emitCertificate p states)

findProjectRoot :: FilePath -> IO FilePath
findProjectRoot dir = do
  here <- doesFileExist (dir </> "lakefile.toml")
  if here
    then pure dir
    else
      let parent = takeDirectory dir
       in if parent == dir then pure dir else findProjectRoot parent

check :: FilePath -> FilePath -> IO (ExitCode, String, String)
check prog cert = do
  root <- findProjectRoot =<< getCurrentDirectory
  readCreateProcessWithExitCode
    (proc "lake" ["exe", "certcore", "check", prog, cert]) {cwd = Just root}
    ""

diagnosticPoint :: String -> Maybe Integer
diagnosticPoint out =
  let ws = words out
      vals = [drop 6 w | w <- ws, take 6 w == "point="]
   in case vals of
        (x : _) -> readMaybe x
        [] -> Nothing

main :: IO ()
main = do
  args <- getArgs
  case args of
    [progPath, astPath, certPath] -> run progPath astPath certPath
    _ -> do
      TIO.hPutStrLn stderr "usage: certcore-repair <program.imp> <program.ast.json> <cert.json>"
      exitFailure

run :: FilePath -> FilePath -> FilePath -> IO ()
run progPath astPath certPath = do
  progAbs <- makeAbsolute progPath
  astAbs <- makeAbsolute astPath
  certAbs <- makeAbsolute certPath
  ep <- loadProgram astAbs
  case ep of
    Left err -> do
      TIO.hPutStrLn stderr ("malformed program: " <> T.pack err)
      exitWith (ExitFailure 2)
    Right p -> runWith p progAbs certAbs
  where
    runWith p progAbs certAbs = do
      case analysis p of
          Left err -> do
            TIO.hPutStrLn stderr ("analysis failed: " <> T.pack err)
            exitWith (ExitFailure 2)
          Right states -> do
            writeCert p states certAbs
            (code, out, errOut) <- check progAbs certAbs
            case code of
              ExitSuccess -> do
                putStrLn "accept"
                exitSuccess
              ExitFailure 2 -> do
                putStr out
                putStr errOut
                exitWith (ExitFailure 2)
              ExitFailure _ ->
                case diagnosticPoint out of
                  Nothing -> do
                    putStr out
                    TIO.hPutStrLn stderr "repair: diagnostic has no point; cannot repair"
                    exitWith (ExitFailure 1)
                  Just point -> do
                    let repaired = M.map (const topAbs) states
                    writeCert p repaired certAbs
                    (code2, out2, errOut2) <- check progAbs certAbs
                    case code2 of
                      ExitSuccess -> do
                        putStrLn ("accept after reduced-precision repair (diagnostic point " <> show point <> ")")
                        exitSuccess
                      _ -> do
                        putStr out2
                        putStr errOut2
                        TIO.hPutStrLn stderr ("repair: second check failed (exit " <> T.pack (show code2) <> ")")
                        exitWith code2
