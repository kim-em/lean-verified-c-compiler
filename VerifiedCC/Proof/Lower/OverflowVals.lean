/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Overflow
import VerifiedCC.IR.Expr.Sem
import VerifiedCC.IR.Cfg.Sem

/-!
# The values of the lowered overflow-checking builtins

The lowering of `__builtin_add_overflow` and `__builtin_sub_overflow`
(`Compile.Overflow`) sets eleven temporaries in turn. `ovfVal` is the
value each gets, from the operands `x` and `y`, and `ovfTy` its type;
`ovf_eval` is that each `set`'s expression evaluates to it, once the
temporaries before it hold theirs. The two that matter:

* the stored value (temporary 7) is `x ± y` converted to the type of
  `*p` (`ovfVal_store`);
* the result (temporary 10) is 0 exactly if `x ± y` is in that type's
  range (`ovfVal_flag`): `(hi, lo)` is `x ± y` modulo `2 ^ 128`, and the
  stored value's 128-bit form is the same pair only if it is `x ± y`
  itself, both being well inside `(-2 ^ 127, 2 ^ 127)`.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open VerifiedCC.IR VerifiedCC.Compile CFrontend.Ast

/-- `2 ^ 64`. -/
abbrev M64 : Int := 18446744073709551616

/-- The high word of a 64-bit-range operand. -/
def hiOf (z : Int) : Int := if z < 0 then M64 - 1 else 0

/-- The type of temporary `j` of the lowering. -/
def ovfTy (wk : Bits) (sk : Bool) (j : Nat) : Sty :=
  if j = 7 then .int wk sk else if j = 10 then .int .b8 false else .int .b64 false

/-- The low word of the result. -/
def ovfLo (o : OverflowOp) (x y : Int) : Int :=
  match o with
  | .sub => (x % M64 - y % M64) % M64
  | _ => (x % M64 + y % M64) % M64

/-- The carry or borrow out of the low word. -/
def ovfCarry (o : OverflowOp) (x y : Int) : Int :=
  match o with
  | .sub => if x % M64 < y % M64 then 1 else 0
  | _ => if (x % M64 + y % M64) % M64 < x % M64 then 1 else 0

/-- The high word of the result. -/
def ovfHi (o : OverflowOp) (x y : Int) : Int :=
  match o with
  | .sub => ((hiOf x - hiOf y) % M64 - ovfCarry o x y) % M64
  | _ => ((hiOf x + hiOf y) % M64 + ovfCarry o x y) % M64

/-- The value of temporary `j` of the lowering of `o` on `x` and `y`,
storing to an object of type `.int wk sk`. -/
def ovfVal (o : OverflowOp) (x y : Int) (wk : Bits) (sk : Bool) : Nat → Int
  | 0 => x % M64
  | 1 => hiOf x
  | 2 => y % M64
  | 3 => hiOf y
  | 4 => ovfLo o x y
  | 5 => ovfCarry o x y
  | 6 => ovfHi o x y
  | 7 => convTo wk sk (ovfLo o x y)
  | 8 => convTo wk sk (ovfLo o x y) % M64
  | 9 => hiOf (convTo wk sk (ovfLo o x y))
  | _ => if ovfLo o x y = convTo wk sk (ovfLo o x y) % M64 ∧ ovfHi o x y = hiOf (convTo wk sk (ovfLo o x y))
      then 0 else 1

/-- The explicit form of a conversion. -/
theorem convTo_eq (w : Bits) (s : Bool) (z : Int) :
    convTo w s z = if s then (if z % 2 ^ w.n < 2 ^ (w.n - 1) then z % 2 ^ w.n else z % 2 ^ w.n - 2 ^ w.n)
      else z % 2 ^ w.n := by
  cases s
  · simp [convTo, C.wrapU]
  · simp only [convTo, C.wrapS, ite_true, BitVec.toInt_ofInt, Int.bmod]
    cases w <;> simp [Bits.n] <;> omega

/-- The 64-bit range of a lowered operand. -/
def In64 (z : Int) : Prop := -9223372036854775808 ≤ z ∧ z < M64

theorem in64_of_fits {w : Bits} {s : Bool} {z : Int} (h : Sty.IntFits w s z) : In64 z := by
  unfold Sty.IntFits at h; unfold In64 M64
  cases s <;> cases w <;> simp [Bits.n, C.FitsSigned] at h <;> omega

/-- **The stored value** is the exact result converted. -/
theorem ovfVal_store (o : OverflowOp) (x y : Int) (wk : Bits) (sk : Bool) (ho : o ≠ .mul) :
    ovfVal o x y wk sk 7 = convTo wk sk (C.ovfOp o x y) := by
  simp only [ovfVal, ovfLo, convTo_eq, M64]
  cases o <;> simp [C.ovfOp] at ho ⊢ <;> cases wk <;> cases sk <;> simp [Bits.n] <;> omega

/-- **The result** is 0 exactly if the exact result is in range. -/
theorem ovfVal_flag (o : OverflowOp) (x y : Int) (wk : Bits) (sk : Bool) (ho : o ≠ .mul)
    (hx : In64 x) (hy : In64 y) :
    ovfVal o x y wk sk 10 = if Sty.IntFits wk sk (C.ovfOp o x y) then 0 else 1 := by
  unfold In64 M64 at hx hy
  simp only [ovfVal, ovfLo, ovfHi, ovfCarry, convTo_eq, hiOf, Sty.IntFits, C.FitsSigned, M64]
  cases o <;> simp [C.ovfOp] at ho ⊢ <;> cases wk <;> cases sk <;> simp [Bits.n] <;> omega

/-! ### The lowered `set`s evaluate to the values -/

/-- The temporaries from `n` below `n + i` hold their values. -/
def OvfDone (ρ : Cfg.Temps) (o : OverflowOp) (x y : Int) (wk : Bits) (sk : Bool) (n i : Nat) : Prop :=
  ∀ j < i, ρ ⟨ovfTy wk sk j, ⟨n + j⟩⟩ = .int (ovfVal o x y wk sk j)

theorem convTo64 (z : Int) : convTo .b64 false z = z % M64 := by simp [convTo, C.wrapU, Bits.n, M64]

theorem convTo8 (z : Int) : convTo .b8 false z = z % 256 := by simp [convTo, C.wrapU, Bits.n]

/-- The temporaries' values, one by one. -/
theorem OvfDone.vals {ρ : Cfg.Temps} {o : OverflowOp} {x y : Int} {wk : Bits} {sk : Bool} {n i : Nat}
    (h : OvfDone ρ o x y wk sk n i) :
    (0 < i → ρ ⟨.int .b64 false, ⟨n⟩⟩ = .int (x % M64)) ∧
    (1 < i → ρ ⟨.int .b64 false, ⟨n + 1⟩⟩ = .int (hiOf x)) ∧
    (2 < i → ρ ⟨.int .b64 false, ⟨n + 2⟩⟩ = .int (y % M64)) ∧
    (3 < i → ρ ⟨.int .b64 false, ⟨n + 3⟩⟩ = .int (hiOf y)) ∧
    (4 < i → ρ ⟨.int .b64 false, ⟨n + 4⟩⟩ = .int (ovfLo o x y)) ∧
    (5 < i → ρ ⟨.int .b64 false, ⟨n + 5⟩⟩ = .int (ovfCarry o x y)) ∧
    (6 < i → ρ ⟨.int .b64 false, ⟨n + 6⟩⟩ = .int (ovfHi o x y)) ∧
    (7 < i → ρ ⟨.int wk sk, ⟨n + 7⟩⟩ = .int (convTo wk sk (ovfLo o x y))) ∧
    (8 < i → ρ ⟨.int .b64 false, ⟨n + 8⟩⟩ = .int (convTo wk sk (ovfLo o x y) % M64)) ∧
    (9 < i → ρ ⟨.int .b64 false, ⟨n + 9⟩⟩ = .int (hiOf (convTo wk sk (ovfLo o x y)))) :=
  ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9⟩

/-- **Each `set` of the lowering evaluates to its value**, once those
before it have run. -/
theorem ovf_eval {G : Cfg.Ctx} {ρ : Cfg.Temps} {o : OverflowOp} {wa : Bits} {sa : Bool} {wb : Bits} {sb : Bool}
    {ea : Expr (.int wa sa)} {eb : Expr (.int wb sb)} {wk : Bits} {sk : Bool} {n : Nat} {es : List AExpr}
    {x y : Int} (hs : Overflow.sets o ea eb wk sk n = some es) (ha : ea.eval G ρ = some (.int x))
    (hb : eb.eval G ρ = some (.int y)) {i : Nat} (hi : i < 11) (hd : OvfDone ρ o x y wk sk n i) :
    ∃ e : Expr (ovfTy wk sk i), es.drop i = ⟨ovfTy wk sk i, e⟩ :: es.drop (i + 1) ∧
      e.eval G ρ = some (.int (ovfVal o x y wk sk i)) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hd.vals
  clear hd
  cases o <;> simp only [Overflow.sets, Option.some.injEq, reduceCtorEq] at hs <;> subst hs <;>
  (rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
   rotate_right; (· omega)) <;>
  refine ⟨_, rfl, ?_⟩ <;>
  (try have h0 := a0 (by omega)) <;> (try have h1 := a1 (by omega)) <;>
  (try have h2 := a2 (by omega)) <;> (try have h3 := a3 (by omega)) <;>
  (try have h4 := a4 (by omega)) <;> (try have h5 := a5 (by omega)) <;>
  (try have h6 := a6 (by omega)) <;> (try have h7 := a7 (by omega)) <;>
  (try have h8 := a8 (by omega)) <;> (try have h9 := a9 (by omega)) <;>
  clear a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 <;>
  simp (config := { decide := true }) [Expr.eval, Overflow.lowOf, Overflow.highOf,
    BitOps.c64, IR.asInt, *, ovfTy, constVal, IntBin.op, Cmp.op, C.intArith,
    C.cmpNum, convTo64, convTo8, ovfVal, ovfLo, ovfHi, ovfCarry, hiOf, C.wrapU, Bits.n, M64] <;>
  (repeat' split) <;> omega

end VerifiedCC.Proof.Lower
