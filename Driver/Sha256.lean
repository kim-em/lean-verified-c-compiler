/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

/-!
# SHA-256

SHA-256 (FIPS 180-4) of a byte array, written as 64 lowercase hexadecimal
digits. The AST records of `lean-cc -fvcc-ast-record=` name the object,
the AST and the compiler by it (docs/LVCC-COMPILE.md), so that a consumer
can recompute each digest with any SHA-256 implementation (`sha256sum`).
The tests check it against NIST's published example values and test
vectors for the algorithm FIPS 180-4 specifies (`tests/lean/DriverTests.lean`).
-/

namespace Driver.Sha256

/-- The round constants (FIPS 180-4, 4.2.2). -/
def k : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The initial hash value (FIPS 180-4, 5.3.3). -/
def h0 : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- Rotate right by `n` (`0 < n < 32`). -/
@[inline] def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- The message padded (FIPS 180-4, 5.1.1): `0x80`, zeros to 56 bytes
modulo 64, and the length in bits as a big-endian 64-bit number. -/
def pad (msg : ByteArray) : ByteArray := Id.run do
  let len := msg.size
  let zeros := (55 + 64 - len % 64) % 64
  let mut out := msg.push 0x80
  for _ in [0:zeros] do out := out.push 0
  let bits := (len * 8) % 2 ^ 64
  for i in [0:8] do out := out.push ((bits >>> (8 * (7 - i))) % 256).toUInt8
  return out

/-- The big-endian 32-bit word at byte `i` of `b` (zero past its end). -/
@[inline] def word (b : ByteArray) (i : Nat) : UInt32 :=
  let at_ (k : Nat) : UInt32 := (b[k]?.getD 0).toUInt32
  at_ i <<< 24 ||| at_ (i + 1) <<< 16 ||| at_ (i + 2) <<< 8 ||| at_ (i + 3)

/-- The working variables `a` to `h` (FIPS 180-4, 6.2.2). -/
structure Vars where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

/-- Extend the message schedule `w` from word `t` to word 63. -/
def schedule (w : Array UInt32) (t : Nat) : Array UInt32 :=
  if t < 64 then
    let x := w[t - 15]!
    let y := w[t - 2]!
    let s0 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
    let s1 := rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10)
    schedule (w.set! t (w[t - 16]! + s0 + w[t - 7]! + s1)) (t + 1)
  else w
termination_by 64 - t

/-- Rounds `t` to 63 of the compression function, on the schedule `w`,
from the working variables `a` to `h` (passed apart, so that no round
allocates). -/
def rounds (w : Array UInt32) (t : Nat) (a b c d e f g h : UInt32) : Vars :=
  if t < 64 then
    let s1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
    let ch := (e &&& f) ^^^ (~~~e &&& g)
    let t1 := h + s1 + ch + k[t]! + w[t]!
    let s0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    rounds w (t + 1) (t1 + s0 + maj) a b c (d + t1) e f g
  else ⟨a, b, c, d, e, f, g, h⟩
termination_by 64 - t

/-- The hash value after the block at byte `off` of the padded message
`b` (FIPS 180-4, 6.2.2), with `w` the message schedule's storage (64
words, overwritten), returned for the next block. -/
def block (b : ByteArray) (off : Nat) (h : Vars) (w : Array UInt32) : Vars × Array UInt32 :=
  let w := (List.range 16).foldl (fun w t => w.set! t (word b (off + 4 * t))) w
  let w := schedule w 16
  let v := rounds w 0 h.a h.b h.c h.d h.e h.f h.g h.h
  ({ a := h.a + v.a, b := h.b + v.b, c := h.c + v.c, d := h.d + v.d, e := h.e + v.e, f := h.f + v.f,
     g := h.g + v.g, h := h.h + v.h }, w)

/-- The blocks from byte `off` of the padded message `b`. -/
def blocks (b : ByteArray) (off : Nat) (h : Vars) (w : Array UInt32) : Vars :=
  if off + 64 ≤ b.size then
    let (h, w) := block b off h w
    blocks b (off + 64) h w
  else h
termination_by b.size - off

/-- The lowercase hexadecimal digits of `x`, eight of them. -/
def hex8 (x : UInt32) : String :=
  let s := String.ofList (Nat.toDigits 16 x.toNat)
  String.ofList (List.replicate (8 - s.length) '0') ++ s

/-- **SHA-256** of `msg`, as 64 lowercase hexadecimal digits. -/
def hashBytes (msg : ByteArray) : String :=
  let v := blocks (pad msg) 0 ⟨h0[0]!, h0[1]!, h0[2]!, h0[3]!, h0[4]!, h0[5]!, h0[6]!, h0[7]!⟩ (Array.replicate 64 0)
  String.join ([v.a, v.b, v.c, v.d, v.e, v.f, v.g, v.h].map hex8)

/-- SHA-256 of the UTF-8 encoding of `s`. -/
def hashString (s : String) : String := hashBytes s.toUTF8

end Driver.Sha256
