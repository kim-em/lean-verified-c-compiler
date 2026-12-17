/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.BitOps
import VerifiedCC.IR.Lc

/-!
# The overflow-checking builtins as `set`s of two-word arithmetic

The lowering of `__builtin_add_overflow(a, b, p)`,
`__builtin_sub_overflow` and `__builtin_mul_overflow` (`C.Red.overflow`),
with operators every later pass already handles, at `unsigned long` (64
bits), which wraps: the operands, of any promoted integer type of at most
64 bits, are read as 128-bit two's-complement integers `(hi, lo)` (`lo`
the operand modulo `2 ^ 64`, `hi` all ones for a negative operand and
zero otherwise), added or subtracted with a carry or borrow, or
multiplied from the 32-bit halves of the low words, and the result
`(hi, lo)` is that of the infinitely precise one modulo `2 ^ 128`. The
value stored is `lo` converted to the type of `*p`, `r`; the result fits
if `(hi, lo)` is the 128-bit form of `r`. Each intermediate is one `set` of its own
temporary, so that the code is linear in size.
`VerifiedCC/Proof/Lower/OverflowVals.lean` proves the values: each `set`
evaluates to its value (`ovf_eval`), the stored value is the exact result
converted (`ovfVal_store`), and the result is 0 exactly if that fits
(`ovfVal_flag`).
-/

namespace VerifiedCC.Compile.Overflow

open VerifiedCC.IR LeanCFrontend.Ast
open BitOps (U64 c64)

/-- The `unsigned long` temporary `i`. -/
abbrev u (i : Nat) : U64 := .temp ⟨i⟩

/-- An operand modulo `2 ^ 64`. -/
def lowOf {w : Bits} {s : Bool} (e : Expr (.int w s)) : U64 := .conv e

/-- The high word of an operand: `2 ^ 64 - 1` if it is negative, else 0. -/
def highOf {w : Bits} {s : Bool} (e : Expr (.int w s)) : U64 :=
  .bin .sub (c64 0) (.conv (.cmp .lt e (.const 0)))

/-- The test of the result `(hi, lo)` (temporaries `hi`, `lo`) against
the type `.int wk sk` of `*p`, from temporary `b`: `b` is `lo` converted
to that type, the value stored; `b + 1` and `b + 2` are its 128-bit
form; `b + 3` is the `_Bool` result, 1 if the result does not fit. -/
def fit (lo hi : Nat) (wk : Bits) (sk : Bool) (b : Nat) : List AExpr :=
  [⟨.int wk sk, .conv (u lo)⟩,
   ⟨_, lowOf (.temp (⟨b⟩ : Temp (.int wk sk)))⟩,
   ⟨_, highOf (.temp (⟨b⟩ : Temp (.int wk sk)))⟩,
   ⟨.int .b8 false, .conv (.cmp .ne
      (.bin .add (.conv (.cmp .ne (u lo) (u (b + 1)))) (.conv (.cmp .ne (u hi) (u (b + 2)))) : U64) (c64 0))⟩]

/-- The low half of a word: the word modulo `2 ^ 32`. -/
def lo32 (x : U64) : U64 := .conv (.conv x : Expr (.int .b32 false))

/-- The high half of a word: the word divided by `2 ^ 32`. -/
def hi32 (x : U64) : U64 := .shift .shr x (c64 32)

/-- The expressions the lowering sets, in order, into the temporaries
from `n`. A product's low word is the wrapping product of the operands'
low words; its high word is the high word of that 128-bit product, from
the four products of their 32-bit halves, plus the products of each
operand's high word with the other's low word (modulo `2 ^ 64`). -/
def sets (o : OverflowOp) {wa : Bits} {sa : Bool} (ea : Expr (.int wa sa)) {wb : Bits} {sb : Bool}
    (eb : Expr (.int wb sb)) (wk : Bits) (sk : Bool) (n : Nat) : Option (List AExpr) :=
  match o with
  | .add => some ([⟨_, lowOf ea⟩, ⟨_, highOf ea⟩, ⟨_, lowOf eb⟩, ⟨_, highOf eb⟩,
      ⟨_, .bin .add (u n) (u (n + 2))⟩,
      ⟨_, (.conv (.cmp .lt (u (n + 4)) (u n)) : U64)⟩,
      ⟨_, .bin .add (.bin .add (u (n + 1)) (u (n + 3))) (u (n + 5))⟩] ++ fit (n + 4) (n + 6) wk sk (n + 7))
  | .sub => some ([⟨_, lowOf ea⟩, ⟨_, highOf ea⟩, ⟨_, lowOf eb⟩, ⟨_, highOf eb⟩,
      ⟨_, .bin .sub (u n) (u (n + 2))⟩,
      ⟨_, (.conv (.cmp .lt (u n) (u (n + 2))) : U64)⟩,
      ⟨_, .bin .sub (.bin .sub (u (n + 1)) (u (n + 3))) (u (n + 5))⟩] ++ fit (n + 4) (n + 6) wk sk (n + 7))
  | .mul => some ([⟨_, lowOf ea⟩, ⟨_, highOf ea⟩, ⟨_, lowOf eb⟩, ⟨_, highOf eb⟩,
      ⟨_, .bin .mul (lo32 (u n)) (lo32 (u (n + 2)))⟩,
      ⟨_, .bin .mul (lo32 (u n)) (hi32 (u (n + 2)))⟩,
      ⟨_, .bin .mul (hi32 (u n)) (lo32 (u (n + 2)))⟩,
      ⟨_, .bin .mul (hi32 (u n)) (hi32 (u (n + 2)))⟩,
      ⟨_, .bin .add (.bin .add (hi32 (u (n + 4))) (lo32 (u (n + 5)))) (lo32 (u (n + 6)))⟩,
      ⟨_, .bin .mul (u n) (u (n + 2))⟩,
      ⟨_, .bin .add (.bin .add (.bin .add (.bin .add (.bin .add (u (n + 7)) (hi32 (u (n + 5))))
        (hi32 (u (n + 6)))) (hi32 (u (n + 8)))) (.bin .mul (u (n + 1)) (u (n + 2))))
        (.bin .mul (u n) (u (n + 3)))⟩] ++ fit (n + 9) (n + 10) wk sk (n + 11))

/-- The offset of the stored value among the temporaries. -/
def rkOff : OverflowOp → Nat
  | .mul => 11
  | _ => 7

/-- `x := e` for each `⟨t, e⟩`, into the temporaries from `n`. -/
def setsFrom (n : Nat) : List AExpr → List Lc.Stmt
  | [] => []
  | ⟨t, e⟩ :: es => .instr (.set (⟨n⟩ : Temp t) e) :: setsFrom (n + 1) es

/-- The code: the `set`s, then the store of the converted result to `*p`. -/
def code (n : Nat) (es : List AExpr) (wk : Bits) (sk : Bool) (rk : Nat) (ep : Expr .ptr) (al : Nat) :
    List Lc.Stmt :=
  setsFrom n es ++ [.instr (.store ep (.temp (⟨n + rk⟩ : Temp (.int wk sk))) al)]

end VerifiedCC.Compile.Overflow
