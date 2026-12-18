/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Expr
import LeanCFrontend.Ast.Expr

/-!
# The byte swap and bit counts as `IR.Expr` trees

The lowering of GCC's `__builtin_bswap16/32/64`, `__builtin_clz`,
`__builtin_ctz` and `__builtin_popcount` (`C.bitBuiltin`) to one `set`
of an expression built from the operators every later pass already
handles: masks, shifts by constants, unsigned comparisons and additions,
all at `unsigned long` (64 bits). `Proof.Lower.BitOps` proves each tree's
value (`eval_bitTree`).

* `popE x n` is `Σ i < n, (x >> i) & 1`: the number of ones among the
  low `n` bits.
* `clzE x n` is `Σ k < n, (x < 2^k)`: for `0 < x < 2^n`, the number of
  leading zeros of `x` as an `n`-bit value.
* `ctzE x n` is `Σ j < n, ((x & (2^(j+1) - 1)) == 0)`: for `0 < x < 2^n`,
  the number of trailing zeros.
* `bswapE x n` is `((x & 255) << 8(n-1)) + bswapE (x >> 8) (n - 1)`: the
  `n` low bytes of `x` reversed.

These are linear in the width and not fast; the optimisation milestones
may replace them (the asm library has `bswap`, `lzcnt`/`bsr` and
`tzcnt`/`bsf` blocks), with their own proofs.
-/

namespace VerifiedCC.Compile.BitOps

open VerifiedCC.IR LeanCFrontend.Ast

/-- An `unsigned long` expression. -/
abbrev U64 := Expr (.int .b64 false)

/-- The `unsigned long` constant `v` (below `2 ^ 64`). -/
def c64 (v : Nat) : U64 := .const (BitVec.ofNat 64 v)

/-- `(x >> i) & 1`. -/
def bitAt (x : U64) (i : Nat) : U64 := .bin .and (.shift .shr x (c64 i)) (c64 1)

/-- The number of ones among the `n` low bits of `x`. -/
def popE (x : U64) : Nat → U64
  | 0 => c64 0
  | n + 1 => .bin .add (popE x n) (bitAt x n)

/-- The number of `k < n` with `x < 2 ^ k`. -/
def clzE (x : U64) : Nat → U64
  | 0 => c64 0
  | n + 1 => .bin .add (clzE x n) (.conv (.cmp .lt x (c64 (2 ^ n))))

/-- The number of `j < n` with `x % 2 ^ (j + 1) = 0`. -/
def ctzE (x : U64) : Nat → U64
  | 0 => c64 0
  | n + 1 => .bin .add (ctzE x n) (.conv (.cmp .eq (.bin .and x (c64 (2 ^ (n + 1) - 1))) (c64 0)))

/-- The `n` low bytes of `x` in reverse order. -/
def bswapE (x : U64) : Nat → U64
  | 0 => c64 0
  | n + 1 => .bin .add (.shift .shl (.bin .and x (c64 255)) (c64 (8 * n))) (bswapE (.shift .shr x (c64 8)) n)

/-- The operand's `w` low bits, at `unsigned long`. -/
def lowBits {w : Bits} {s : Bool} (x : Expr (.int w s)) : U64 := .bin .and (.conv x) (c64 (2 ^ w.n - 1))

/-- The byte swap and bit counts of the lowering, at this slice's widths
(`C.bitBuiltin`; not `__builtin_bswap128`): the operand's width in bits. -/
def widthOf : Builtin → Option Nat
  | .bswap w => if w = 16 ∨ w = 32 ∨ w = 64 then some w else none
  | .clz w | .ctz w | .popcount w => if w = 32 ∨ w = 64 then some w else none
  | _ => none

/-- The tree of a byte swap or bit count on the operand's bits `y`. -/
def tree (b : Builtin) (y : U64) : U64 :=
  match b with
  | .bswap w => bswapE y (w / 8)
  | .clz w => clzE y w
  | .ctz w => ctzE y w
  | .popcount w => popE y w
  | _ => c64 0

/-- The result type, for an operand of width `w`: the operand's
(unsigned) for a byte swap, `int` for a count. -/
def resTy (b : Builtin) (w : Bits) : Bits × Bool :=
  match b with
  | .bswap _ => (w, false)
  | _ => (.b32, true)

/-- The lowered expression of a byte swap or bit count on the unsigned
operand `x` of the builtin's width (none otherwise), at its result type
(`resTy`). -/
def bitExpr? (b : Builtin) {w : Bits} {s : Bool} (x : Expr (.int w s)) : Option AExpr :=
  if s = false ∧ widthOf b = some w.n then
    some ⟨.int (resTy b w).1 (resTy b w).2, .conv (tree b (lowBits x))⟩
  else none

end VerifiedCC.Compile.BitOps
