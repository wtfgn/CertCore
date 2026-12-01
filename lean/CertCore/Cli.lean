import CertCore.AstJson
import CertCore.CertDecode
import CertCore.CertJson
import CertCore.Check
import CertCore.Domain.IntervalInstance
import CertCore.ImpParser
import CertCore.TransferCli

/-!
# `certcore` — command-line entry point (M4.5b)

    certcore check <program.imp> <cert.json>

Exit codes: 0 accept, 1 semantic reject, 2 malformed program/certificate/hash.
-/

namespace CertCore

open Interval

def kindName : Obligation → String
  | .malformed => "malformed"
  | .unsupportedDomain => "unsupportedDomain"
  | .hashMismatch => "hashMismatch"
  | .init => "init"
  | .edge => "edge"
  | .safety => "safety"

def diagnosticText {Abs : Type} (d : Diagnostic Abs) : String :=
  let point := match d.point with | some p => s!" point={p}" | none => ""
  let label := match d.label with | some l => s!" label={l}" | none => ""
  let detail := if d.detail = "" then "" else s!" detail={d.detail}"
  s!"{kindName d.kind}{point}{label}{detail}"

def readFile? (path : String) : IO (Except String String) :=
  try
    let s ← IO.FS.readFile path
    pure (.ok s)
  catch e =>
    pure (.error (toString e))

def runCheck (progPath certPath : String) : IO UInt32 := do
  match ← readFile? progPath with
  | .error e =>
      IO.println s!"malformed program: cannot read file: {e}"
      return 2
  | .ok src =>
      match ImpParser.parse src with
      | .error e =>
          IO.println s!"malformed program: {e}"
          return 2
      | .ok p =>
          if !p.checkWF then
            IO.println "malformed program: failed Program.checkWF"
            return 2
          else
            match ← readFile? certPath with
            | .error e =>
                IO.println s!"malformed certificate: cannot read file: {e}"
                return 2
            | .ok certSrc =>
                match CertDecode.decode p certSrc with
                | .error d =>
                    IO.println s!"malformed certificate: {diagnosticText d}"
                    return 2
                | .ok c =>
                    let D : CertDomain :=
                      intervalDomain (fun a => p.arrays.getD a 0)
                        (CertJson.programVars p) (List.range p.arrays.size)
                    let c' : Certificate D.Abs := c
                    match check D p c' with
                    | .ok () =>
                        IO.println "accept"
                        return 0
                    | .error d =>
                        IO.println s!"reject: {diagnosticText d}"
                        return 1


/-- `certcore check-batch <program.imp> <cases.json>`: check an array of raw
certificate JSON strings in one process. Used by the M10.3 mutation fuzzer. -/
def runCheckBatch (progPath casesPath : String) : IO UInt32 := do
  match ← readFile? progPath with
  | .error e =>
      IO.println s!"malformed program: cannot read file: {e}"
      return 2
  | .ok src =>
      match ImpParser.parse src with
      | .error e =>
          IO.println s!"malformed program: {e}"
          return 2
      | .ok p =>
          if !p.checkWF then
            IO.println "malformed program: failed Program.checkWF"
            return 2
          else
            match ← readFile? casesPath with
            | .error e =>
                IO.println s!"malformed cases: cannot read file: {e}"
                return 2
            | .ok text =>
                match JValue.parse text with
                | none =>
                    IO.println "malformed cases: invalid JSON"
                    return 2
                | some (.array xs) =>
                    let D : CertDomain :=
                      intervalDomain (fun a => p.arrays.getD a 0)
                        (CertJson.programVars p) (List.range p.arrays.size)
                    for j in xs do
                      match j with
                      | .string certSrc =>
                          match CertDecode.decode p certSrc with
                          | .error _ => IO.println "malformed"
                          | .ok c =>
                              let certT : Certificate D.Abs := c
                              match check D p certT with
                              | .ok () => IO.println "accept"
                              | .error _ => IO.println "reject"
                      | _ => IO.println "malformed"
                    return 0
                | some _ =>
                    IO.println "malformed cases: expected an array of certificate strings"
                    return 2

/-- `certcore transfer <cases.json>`: evaluate a batch of interval transfer cases. -/
def runTransfer (casesPath : String) : IO UInt32 := do
  match ← readFile? casesPath with
  | .error e =>
      IO.println s!"malformed cases: cannot read file: {e}"
      return 2
  | .ok text =>
      match JValue.parse text with
      | none =>
          IO.println "malformed cases: invalid JSON"
          return 2
      | some j =>
          IO.println (JValue.render (TransferCli.run j))
          return 0
/-- `certcore ast <program.imp>`: emit the canonical AST JSON bytes. -/
def runAst (progPath : String) : IO UInt32 := do
  match ← readFile? progPath with
  | .error e =>
      IO.println s!"malformed program: cannot read file: {e}"
      return 2
  | .ok src =>
      match ImpParser.parse src with
      | .error e =>
          IO.println s!"malformed program: {e}"
          return 2
      | .ok p =>
          if !p.checkWF then
            IO.println "malformed program: failed Program.checkWF"
            return 2
          else
            let bytes := JValue.renderBytes (AstJson.programJson p)
            let out ← IO.getStdout
            out.write (ByteArray.mk bytes.toArray)
            return 0

/-- `certcore hash <program.imp>`: print the canonical program hash. -/
def runHash (progPath : String) : IO UInt32 := do
  match ← readFile? progPath with
  | .error e =>
      IO.println s!"malformed program: cannot read file: {e}"
      return 2
  | .ok src =>
      match ImpParser.parse src with
      | .error e =>
          IO.println s!"malformed program: {e}"
          return 2
      | .ok p =>
          if !p.checkWF then
            IO.println "malformed program: failed Program.checkWF"
            return 2
          else
            IO.println (AstJson.programHash p)
            return 0

end CertCore

def main (args : List String) : IO UInt32 :=
  match args with
  | ["check", prog, cert] => CertCore.runCheck prog cert
  | ["check-batch", prog, cases] => CertCore.runCheckBatch prog cases
  | ["ast", prog] => CertCore.runAst prog
  | ["hash", prog] => CertCore.runHash prog
  | ["transfer", cases] => CertCore.runTransfer cases
  | _ => do
      IO.println "usage: certcore (check <program.imp> <cert.json> | ast <program.imp> | hash <program.imp>)"
      return 2
