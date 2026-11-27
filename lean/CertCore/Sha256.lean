import CertCore.Semantics

/-!
# `CertCore.Sha256` — trusted

A total SHA-256 implementation used for the program hash (M4.5a). It works on
UTF-8 bytes and returns lowercase hex. There is no external cryptography
dependency and no partial function.

This is not a security proof of SHA-256; it is a deterministic total
implementation used to detect certificate/program mismatches. The checker's
soundness never depends on collision resistance.
-/

namespace CertCore

namespace Sha256

def add (a b : UInt32) : UInt32 := UInt32.add a b

def rotr (x : UInt32) (n : Nat) : UInt32 :=
  UInt32.lor
    (UInt32.shiftRight x (UInt32.ofNat n))
    (UInt32.shiftLeft x (UInt32.ofNat (32 - n)))

def ch (x y z : UInt32) : UInt32 :=
  UInt32.xor (UInt32.land x y) (UInt32.land (UInt32.complement x) z)

def maj (x y z : UInt32) : UInt32 :=
  UInt32.xor (UInt32.xor (UInt32.land x y) (UInt32.land x z))
    (UInt32.land y z)

def bigSigma0 (x : UInt32) : UInt32 :=
  UInt32.xor (UInt32.xor (rotr x 2) (rotr x 13)) (rotr x 22)

def bigSigma1 (x : UInt32) : UInt32 :=
  UInt32.xor (UInt32.xor (rotr x 6) (rotr x 11)) (rotr x 25)

def smallSigma0 (x : UInt32) : UInt32 :=
  UInt32.xor (UInt32.xor (rotr x 7) (rotr x 18))
    (UInt32.shiftRight x (UInt32.ofNat 3))

def smallSigma1 (x : UInt32) : UInt32 :=
  UInt32.xor (UInt32.xor (rotr x 17) (rotr x 19))
    (UInt32.shiftRight x (UInt32.ofNat 10))

def k : List UInt32 :=
  [ 0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5,
    0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
    0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
    0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
    0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
    0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
    0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
    0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
    0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2 ]

def initial : List UInt32 :=
  [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
   0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

def wordAt (ws : List UInt32) (i : Nat) : UInt32 := ws.getD i 0

def be32 (bs : List UInt8) : UInt32 :=
  add (UInt32.shiftLeft (UInt32.ofNat (bs.getD 0 0).toNat) (UInt32.ofNat 24))
    (add (UInt32.shiftLeft (UInt32.ofNat (bs.getD 1 0).toNat) (UInt32.ofNat 16))
      (add (UInt32.shiftLeft (UInt32.ofNat (bs.getD 2 0).toNat) (UInt32.ofNat 8))
        (UInt32.ofNat (bs.getD 3 0).toNat)))

def schedule (block : List UInt8) : List UInt32 :=
  let w0 := (List.range 16).map (fun i => be32 ((block.drop (4 * i)).take 4))
  (List.range 48).foldl
    (fun w i =>
      let s0 := smallSigma0 (wordAt w (i + 1))
      let s1 := smallSigma1 (wordAt w (i + 14))
      w ++ [add (add (add (wordAt w i) s0) (wordAt w (i + 9))) s1])
    w0

structure State where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

def compress (h : List UInt32) (block : List UInt8) : List UInt32 :=
  let w := schedule block
  let init : State :=
    { a := wordAt h 0, b := wordAt h 1, c := wordAt h 2, d := wordAt h 3,
      e := wordAt h 4, f := wordAt h 5, g := wordAt h 6, h := wordAt h 7 }
  let st : State := (List.range 64).foldl
    (fun (s : State) t =>
      let t1 := add (add (add (add s.h (bigSigma1 s.e)) (ch s.e s.f s.g))
        (wordAt k t)) (wordAt w t)
      let t2 := add (bigSigma0 s.a) (maj s.a s.b s.c)
      { a := add t1 t2,
        b := s.a,
        c := s.b,
        d := s.c,
        e := add s.d t1,
        f := s.e,
        g := s.f,
        h := s.g })
    init
  [ add (wordAt h 0) st.a, add (wordAt h 1) st.b,
    add (wordAt h 2) st.c, add (wordAt h 3) st.d,
    add (wordAt h 4) st.e, add (wordAt h 5) st.f,
    add (wordAt h 6) st.g, add (wordAt h 7) st.h ]

def pad (msg : List UInt8) : List UInt8 :=
  let l := msg.length
  let rem := (l + 1) % 64
  let zeros := (56 + 64 - rem) % 64
  let lenBytes :=
    (List.range 8).map (fun i =>
      UInt8.ofNat (((l * 8) / (2 ^ (56 - 8 * i))) % 256))
  msg ++ [0x80] ++ List.replicate zeros 0x00 ++ lenBytes

def blocks (msg : List UInt8) : List (List UInt8) :=
  (List.range ((msg.length + 63) / 64)).map (fun i => (msg.drop (64 * i)).take 64)

def sha256Words (msg : List UInt8) : List UInt32 :=
  (blocks (pad msg)).foldl compress initial

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def hexWord (w : UInt32) : String :=
  String.ofList <| (List.range 8).map (fun i =>
    hexDigit (((UInt32.shiftRight w (UInt32.ofNat (28 - 4 * i))).toNat) % 16))

def hex (msg : List UInt8) : String :=
  String.join ((sha256Words msg).map hexWord)

def ofString (s : String) : String := hex s.toUTF8.toList

end Sha256

end CertCore
