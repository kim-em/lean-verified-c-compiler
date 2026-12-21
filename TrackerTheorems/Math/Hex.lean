/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

/-!
# Hexadecimal text

The characters a hexadecimal printer over the table
`static const char hex[] = "0123456789abcdef";` passes to `putchar`:
`hexDigit d`, the character `hex[d]` for `d < 16`, and `hexText ss v`,
the digits `hex[(v >> s) & 15u]` for the shifts `s` of `ss` in order
(as C for a 32-bit `unsigned` `v`, so `v < 2 ^ 32`, the width of
`unsigned` on the pinned target `Target.x86_64_linux`; C17 5.2.4.2.1
asks only at least 16 bits, and each `s < 32`: a shift by the width or more
is undefined, C17 6.5.7p3), so that `hex8 v`, for the shifts `28, 24, …, 0`, is the 8
digits of the low 32 bits of `v`, most significant first (of a 32-bit
`unsigned`, all of it), which

    int i;
    for (i = 28; i >= 0; i -= 4)
      putchar(hex[(v >> i) & 15u]);

passes to `putchar` (`i` signed: an `unsigned` counter would wrap after
`0` and the next shift be undefined, C17 6.2.5p9, 6.5.7p3). `u32` and `rotl32` are the arithmetic of a 32-bit
`unsigned` (modulo `2 ^ 32`, C17 6.2.5p9) of the rotation `s << k | s >> (32 - k)`
used within a checksum's step (6.5.7, 6.5.12), for `0 < k < 32` (`k = 0` would shift by 32, undefined under 6.5.7p3).

The definitions are about numbers and characters only, so a row's model
and math modules use them without importing the C semantics
(docs/design/TRACKER-THEOREMS.md, section 10.1); they keep the
namespace `Common`, where the proofs name them.
-/

namespace TrackerTheorems.Common

/-- The 16 digit characters of the table `hex`, `"0123456789abcdef"`:
the array has 17 elements, its terminating null `hex[16]` included
(C17 6.7.9p14); its bytes are `hxBytes` (TrackerTheorems/Logic/HexLoop.lean). -/
def hexChars : List Char := "0123456789abcdef".toList

/-- The hexadecimal digit `hex[d]`, for `d < 16`. -/
def hexDigit (d : Nat) : Char := hexChars.getD d '0'

/-- The digits `hex[(v >> s) & 15u]` for the shifts `s` of `ss`, in order. -/
def hexText (ss : List Nat) (v : Nat) : List Char := ss.map fun s => hexDigit ((v >>> s) &&& 15)

/-- The shifts `28, 24, …, 0` of an 8-digit printer's loop. -/
def shifts8 : List Nat := (List.range 8).reverse.map (· * 4)

/-- **The 8 hexadecimal digits of the low 32 bits of `v`**, most
significant first. -/
def hex8 (v : Nat) : List Char := hexText shifts8 v

/-- `v` modulo `2 ^ 32`: the value of an operation of a 32-bit `unsigned`
(C17 6.2.5p9), the pinned target's width. -/
abbrev u32 (v : Nat) : Nat := v % 2 ^ 32

/-- `s << k | s >> (32 - k)` for a 32-bit `unsigned` `s < 2 ^ 32` and `0 < k < 32`:
`s` rotated left by `k` bits. -/
def rotl32 (k s : Nat) : Nat := u32 (s <<< k) ||| (s >>> (32 - k))

end TrackerTheorems.Common
