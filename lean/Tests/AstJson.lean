import CertCore.AstJson

/-!
# AST JSON / program hash tests (M4.5a)

Run with:

    lake env lean lean/Tests/AstJson.lean
-/

open CertCore

def p : Program := { body := .skip 0, arrays := #[] }

#guard JValue.render (AstJson.programJson p) =
  "{\"arrays\":[],\"body\":{\"kind\":\"skip\",\"point\":0}}"

#guard Sha256.ofString "" =
  "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard Sha256.ofString "abc" =
  "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"

#guard AstJson.programHash p =
  "d2b8e8e13ff0058f87c6815e83cfa560d9b68276b8388c9258b2d7fad92fcfb8"

def assignProg : Program :=
  { body := .assign 0 "x" (.const (I32.ofIntWrap 1)), arrays := #[] }

#guard AstJson.programHash assignProg =
  "6bde955af1a40df0c0f654f3e55a6af511022486d92919b9119e6911e8f6352d"

#guard (AstJson.programHash p).length = 64
