/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Tactic

/-!
# nauty's `FIRSTBITNZ`

nauty's `FIRSTBITNZ(x)` (nauty.h:608-615, `WORDSIZE` 64, `HAVE_HWLZCNT`
0) is a tree of seven mask tests and eight lookups in the global table
`leftbit` (nautil.c:57-74). `fbnzE` is its expansion as lvcc's frontend
gives it, its 15 occurrences of the operand `x` (the nodes `n0` to `n14`, at
positions `q0` to `q14`; an evaluation evaluates three of them, in the
mask tests, and one in a lookup's index, the arms selected under C17
6.5.15p4) and its other source positions (`l0` to `l92`) left open, `tS` the type of `x` (an `unsigned long`).
`cs_fbnz`, an expression rule of `c_val` (`@[c_expr]`), says it evaluates, with
no undefined behaviour, to `fbN x` (the model's first-set-bit index,
counted from the most significant bit: the leading-zero count, 63 at
`x = 1` and 64 at `x = 0`) for any `x < 2 ^ 64` the reads give (as a
`CS` fact; `exec_CS` turns it into the operational evaluation of a
`NotAsm` context), with `leftbit` holding `lbN` (`IntsAt`), given the
unit's lookup (`L.units[u]? = some P`), the global's declaration in it
(`P.globals.toList.find? (·.symbol == "leftbit") = some g`) and its exact
type (`g.type = tLB`), `leftbit`'s resolution to its block, the target
(x86-64) and the block's alignment.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### The model -/

/-- nauty's `leftbit` table (nautil.c:57-74): `leftbit[b]` is the number
of leading zeros of the byte `b`. -/
def leftbitTab : List Nat :=
  [8, 7, 6, 6] ++ List.replicate 4 5 ++ List.replicate 8 4 ++ List.replicate 16 3 ++ List.replicate 32 2 ++
    List.replicate 64 1 ++ List.replicate 128 0

/-- `leftbit[j]` for `j < 256`; `0` elsewhere (a totalisation of the
proof model, not a C value: `leftbit[256]` is out of bounds). -/
def lbN (j : Nat) : Nat := leftbitTab.getD j 0

/-- `FIRSTBITNZ(x)` (nauty.h:608-615). -/
def fbN (x : Nat) : Nat :=
  if x &&& 0xFFFFFFFF00000000 ≠ 0 then
    if x &&& 0xFFFF000000000000 ≠ 0 then
      if x &&& 0xFF00000000000000 ≠ 0 then 0 + lbN ((x >>> 56) &&& 255) else 8 + lbN (x >>> 48)
    else if x &&& 0x0000FF0000000000 ≠ 0 then 16 + lbN (x >>> 40) else 24 + lbN (x >>> 32)
  else if x &&& 0xFFFF0000 ≠ 0 then
    if x &&& 0xFF000000 ≠ 0 then 32 + lbN (x >>> 24) else 40 + lbN (x >>> 16)
  else if x &&& 0xFF00 ≠ 0 then 48 + lbN (x >>> 8) else 56 + lbN x

theorem leftbitTab_length : leftbitTab.length = 256 := by decide +kernel

theorem lbN_le (j : Nat) : lbN j ≤ 8 := by
  by_cases h : j < 256
  · have := List.all_eq_true.mp (by decide +kernel : (List.range 256).all (fun y => decide (lbN y ≤ 8)) = true) j
      (List.mem_range.mpr h)
    simpa using this
  · unfold lbN; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [leftbitTab_length]; omega)]; simp

/-! ### The expression -/

/-- `int`. -/
abbrev tI : QualType := .mk (.int .int) {} none
/-- `unsigned long`. -/
abbrev tUL : QualType := .mk (.int .ulong) {} none
/-- `const int`. -/
abbrev tCI : QualType := .mk (.int .int) { const := true } none
/-- `const int [256]`, `leftbit`'s type. -/
abbrev tLB : QualType := .mk (.array tCI (.fixed 256)) {} none
/-- `const int *`. -/
abbrev tPCI : QualType := .mk (.pointer tCI) {} none

set_option maxRecDepth 4000 in
/-- **`FIRSTBITNZ(x)`** as the frontend expands it (module documentation). -/
abbrev fbnzE (tS : QualType) (n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 : ExprNode) (q0 q1 q2 q3 q4 q5
    q6 q7 q8 q9 q10 q11 q12 q13 q14 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20
    l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 l38 l39 l40 l41 l42 l43 l44 l45 l46 l47
    l48 l49 l50 l51 l52 l53 l54 l55 l56 l57 l58 l59 l60 l61 l62 l63 l64 l65 l66 l67 l68 l69 l70 l71 l72 l73 l74
    l75 l76 l77 l78 l79 l80 l81 l82 l83 l84 l85 l86 l87 l88 l89 l90 l91 l92 : SrcPos) : Ast.Expr :=
    (Expr.mk (.cond (Expr.mk (.arith .bitAnd (.unsigned 64) (Expr.mk n0 tS .rvalue q0) (Expr.mk (.intConst
    18446744069414584320) tUL .rvalue l0) false) tUL .rvalue l1) (Expr.mk (.cond (Expr.mk (.arith .bitAnd
    (.unsigned 64) (Expr.mk n1 tS .rvalue q1) (Expr.mk (.intConst 18446462598732840960) tUL .rvalue l2) false)
    tUL .rvalue l3) (Expr.mk (.cond (Expr.mk (.arith .bitAnd (.unsigned 64) (Expr.mk n2 tS .rvalue q2) (Expr.mk
    (.intConst 18374686479671623680) tUL .rvalue l4) false) tUL .rvalue l5) (Expr.mk (.arith .add (.signed 32)
    (Expr.mk (.intConst 0) tI .rvalue l6) (Expr.mk (.conv .lvalue (Expr.mk (.deref (Expr.mk (.ptrAdd (Expr.mk
    (.conv .arrayDecay (Expr.mk (.var (.global "leftbit")) tLB .lvalue l7) false false []) tPCI .rvalue l8)
    (Expr.mk (.arith .bitAnd (.unsigned 64) (Expr.mk (.arith .shr (.unsigned 64) (Expr.mk n3 tS .rvalue q3)
    (Expr.mk (.intConst 56) tI .rvalue l9) false) tS .rvalue l10) (Expr.mk (.intConst 255) tUL .rvalue l11)
    false) tUL .rvalue l12) 4 false) tPCI .rvalue l13) true) tCI .lvalue l14) false false []) tI .rvalue l15)
    false) tI .rvalue l16) (Expr.mk (.arith .add (.signed 32) (Expr.mk (.intConst 8) tI .rvalue l17) (Expr.mk
    (.conv .lvalue (Expr.mk (.deref (Expr.mk (.ptrAdd (Expr.mk (.conv .arrayDecay (Expr.mk (.var (.global
    "leftbit")) tLB .lvalue l18) false false []) tPCI .rvalue l19) (Expr.mk (.arith .shr (.unsigned 64)
    (Expr.mk n4 tS .rvalue q4) (Expr.mk (.intConst 48) tI .rvalue l20) false) tS .rvalue l21) 4 false) tPCI
    .rvalue l22) true) tCI .lvalue l23) false false []) tI .rvalue l24) false) tI .rvalue l25)) tI .rvalue l26)
    (Expr.mk (.cond (Expr.mk (.arith .bitAnd (.unsigned 64) (Expr.mk n5 tS .rvalue q5) (Expr.mk (.intConst
    280375465082880) tUL .rvalue l27) false) tUL .rvalue l28) (Expr.mk (.arith .add (.signed 32) (Expr.mk
    (.intConst 16) tI .rvalue l29) (Expr.mk (.conv .lvalue (Expr.mk (.deref (Expr.mk (.ptrAdd (Expr.mk (.conv
    .arrayDecay (Expr.mk (.var (.global "leftbit")) tLB .lvalue l30) false false []) tPCI .rvalue l31) (Expr.mk
    (.arith .shr (.unsigned 64) (Expr.mk n6 tS .rvalue q6) (Expr.mk (.intConst 40) tI .rvalue l32) false) tS
    .rvalue l33) 4 false) tPCI .rvalue l34) true) tCI .lvalue l35) false false []) tI .rvalue l36) false) tI
    .rvalue l37) (Expr.mk (.arith .add (.signed 32) (Expr.mk (.intConst 24) tI .rvalue l38) (Expr.mk (.conv
    .lvalue (Expr.mk (.deref (Expr.mk (.ptrAdd (Expr.mk (.conv .arrayDecay (Expr.mk (.var (.global "leftbit"))
    tLB .lvalue l39) false false []) tPCI .rvalue l40) (Expr.mk (.arith .shr (.unsigned 64) (Expr.mk n7 tS
    .rvalue q7) (Expr.mk (.intConst 32) tI .rvalue l41) false) tS .rvalue l42) 4 false) tPCI .rvalue l43) true)
    tCI .lvalue l44) false false []) tI .rvalue l45) false) tI .rvalue l46)) tI .rvalue l47)) tI .rvalue l48)
    (Expr.mk (.cond (Expr.mk (.arith .bitAnd (.unsigned 64) (Expr.mk n8 tS .rvalue q8) (Expr.mk (.intConst
    4294901760) tUL .rvalue l49) false) tUL .rvalue l50) (Expr.mk (.cond (Expr.mk (.arith .bitAnd (.unsigned
    64) (Expr.mk n9 tS .rvalue q9) (Expr.mk (.intConst 4278190080) tUL .rvalue l51) false) tUL .rvalue l52)
    (Expr.mk (.arith .add (.signed 32) (Expr.mk (.intConst 32) tI .rvalue l53) (Expr.mk (.conv .lvalue (Expr.mk
    (.deref (Expr.mk (.ptrAdd (Expr.mk (.conv .arrayDecay (Expr.mk (.var (.global "leftbit")) tLB .lvalue l54)
    false false []) tPCI .rvalue l55) (Expr.mk (.arith .shr (.unsigned 64) (Expr.mk n10 tS .rvalue q10)
    (Expr.mk (.intConst 24) tI .rvalue l56) false) tS .rvalue l57) 4 false) tPCI .rvalue l58) true) tCI .lvalue
    l59) false false []) tI .rvalue l60) false) tI .rvalue l61) (Expr.mk (.arith .add (.signed 32) (Expr.mk
    (.intConst 40) tI .rvalue l62) (Expr.mk (.conv .lvalue (Expr.mk (.deref (Expr.mk (.ptrAdd (Expr.mk (.conv
    .arrayDecay (Expr.mk (.var (.global "leftbit")) tLB .lvalue l63) false false []) tPCI .rvalue l64) (Expr.mk
    (.arith .shr (.unsigned 64) (Expr.mk n11 tS .rvalue q11) (Expr.mk (.intConst 16) tI .rvalue l65) false) tS
    .rvalue l66) 4 false) tPCI .rvalue l67) true) tCI .lvalue l68) false false []) tI .rvalue l69) false) tI
    .rvalue l70)) tI .rvalue l71) (Expr.mk (.cond (Expr.mk (.arith .bitAnd (.unsigned 64) (Expr.mk n12 tS
    .rvalue q12) (Expr.mk (.intConst 65280) tUL .rvalue l72) false) tUL .rvalue l73) (Expr.mk (.arith .add
    (.signed 32) (Expr.mk (.intConst 48) tI .rvalue l74) (Expr.mk (.conv .lvalue (Expr.mk (.deref (Expr.mk
    (.ptrAdd (Expr.mk (.conv .arrayDecay (Expr.mk (.var (.global "leftbit")) tLB .lvalue l75) false false [])
    tPCI .rvalue l76) (Expr.mk (.arith .shr (.unsigned 64) (Expr.mk n13 tS .rvalue q13) (Expr.mk (.intConst 8)
    tI .rvalue l77) false) tS .rvalue l78) 4 false) tPCI .rvalue l79) true) tCI .lvalue l80) false false []) tI
    .rvalue l81) false) tI .rvalue l82) (Expr.mk (.arith .add (.signed 32) (Expr.mk (.intConst 56) tI .rvalue
    l83) (Expr.mk (.conv .lvalue (Expr.mk (.deref (Expr.mk (.ptrAdd (Expr.mk (.conv .arrayDecay (Expr.mk (.var
    (.global "leftbit")) tLB .lvalue l84) false false []) tPCI .rvalue l85) (Expr.mk n14 tS .rvalue q14) 4
    false) tPCI .rvalue l86) true) tCI .lvalue l87) false false []) tI .rvalue l88) false) tI .rvalue l89)) tI
    .rvalue l90)) tI .rvalue l91)) tI .rvalue l92)

/-! ### Its value -/

theorem CS.congr_val {X : Ctx} {m : Mem} {v w : Int} {r : RExpr} (h : CS X m v r) (e : v = w) : CS X m w r :=
  e ▸ h

attribute [c_bound] lbN_le

theorem fbN_le (x : Nat) : fbN x ≤ 64 := by
  have := lbN_le; unfold fbN; split <;> (try split) <;> (try split) <;> grind

attribute [c_bound] fbN_le

/-- The extent of `leftbit`'s decay. -/
theorem decay_lb {L : Linked} {a : Act} {m : Mem} (hT : L.target = .x86_64_linux) (l : SrcPos) :
    decayExtent L a m (.mk (.var (.global "leftbit" none)) tLB .lvalue l) = (0, 4) := by
  rw [decayExtent_arrayVar rfl]
  have e := arrayExtent_int (T := L.target) (P := L.prog a.unit) (k := .int) (q := { const := true }) (an := none)
    (n := 256) (sz := 4) (al := 4) (by rw [hT]; rfl) (by rw [hT]; rfl)
  simp only [QualType.ty, QualType.quals] at e ⊢
  rw [e]; rfl

macro_rules | `(tactic| c_side_pre) => `(tactic| rw [decay_lb ‹_›])

theorem natCast_ite (c : Prop) [Decidable c] (a b : Nat) :
    ((if c then a else b : Nat) : Int) = if c then (a : Int) else (b : Int) := by
  split <;> rfl

/-- A mask `M` with every bit `k ..< n` set, and `x &&& M = 0` for
`x < 2 ^ n`, bounds `x` below `2 ^ k`. -/
theorem lt_of_and_zero {x n k M : Nat} (hx : x < 2 ^ n) (h : ((x &&& M : Nat) : Int) = 0)
    (hM : ∀ i < n, k ≤ i → M.testBit i = true) : x < 2 ^ k := by
  have h' : x &&& M = 0 := by exact_mod_cast h
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_cases hin : i < n
  · have := congrArg (·.testBit i) h'
    simp only [Nat.testBit_and, hM i hin hi, Bool.and_true, Nat.zero_testBit] at this
    exact this
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))

/-- The shifted index of a `FIRSTBITNZ` branch is below 256. -/
theorem fb_shr {x s k : Nat} (h : x < 2 ^ k) (hk : k ≤ s + 8) : x >>> s < 256 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)]
  have e : 2 ^ (s + 8) = 256 * 2 ^ s := by rw [Nat.pow_add, Nat.mul_comm]
  have := Nat.pow_le_pow_right (by omega : 0 < 2) hk
  omega

/-- The bounds of `FIRSTBITNZ`'s branches, chained from the zero masks
(matched syntactically: the masks are raw literals after `c_val`). -/
macro "fb_bnd" : tactic => `(tactic| (
  c_arith_prep
  have b64 : _ < 2 ^ 64 := ‹_ < 2 ^ 64›
  try have b32 := lt_of_and_zero (k := 32) (M := nat_lit 18446744069414584320) b64 (by with_reducible assumption) (by decide +kernel)
  try have b48 := lt_of_and_zero (k := 48) (M := nat_lit 18446462598732840960) b64 (by with_reducible assumption) (by decide +kernel)
  try have b56 := lt_of_and_zero (k := 56) (M := nat_lit 18374686479671623680) b64 (by with_reducible assumption) (by decide +kernel)
  try have b40 := lt_of_and_zero (k := 40) (M := nat_lit 280375465082880) b48 (by with_reducible assumption) (by decide +kernel)
  try have b16 := lt_of_and_zero (k := 16) (M := nat_lit 4294901760) b32 (by with_reducible assumption) (by decide +kernel)
  try have b24 := lt_of_and_zero (k := 24) (M := nat_lit 4278190080) b32 (by with_reducible assumption) (by decide +kernel)
  try have b8 := lt_of_and_zero (k := 8) (M := nat_lit 65280) b16 (by with_reducible assumption) (by decide +kernel)
  try simp only [Int.toNat_natCast, Int.reduceToNat]
  first
  | exact fb_shr b56 (by decide)
  | exact fb_shr b48 (by decide)
  | exact fb_shr b40 (by decide)
  | exact fb_shr b32 (by decide)
  | exact fb_shr b24 (by decide)
  | exact fb_shr b16 (by decide)
  | (have := b8; omega)))

set_option maxHeartbeats 4000000 in
@[c_expr] theorem cs_fbnz {X : Ctx} {m : Mem} {an : Option String} {n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12
    n13 n14 : ExprNode} {q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10
    l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37
    l38 l39 l40 l41 l42 l43 l44 l45 l46 l47 l48 l49 l50 l51 l52 l53 l54 l55 l56 l57 l58 l59 l60 l61 l62 l63 l64
    l65 l66 l67 l68 l69 l70 l71 l72 l73 l74 l75 l76 l77 l78 l79 l80 l81 l82 l83 l84 l85 l86 l87 l88 l89 l90 l91
    l92 : SrcPos}
    {x : Nat} {P : Program} {g : GlobalVar} {b : BlockId}
    (h0 : pureVal X m (.mk n0 (.mk (.int .ulong) {} an) .rvalue q0) = some (x : Int)) (h1 : pureVal X m (.mk n1
    (.mk (.int .ulong) {} an) .rvalue q1) = some (x : Int)) (h2 : pureVal X m (.mk n2 (.mk (.int .ulong) {} an)
    .rvalue q2) = some (x : Int)) (h3 : pureVal X m (.mk n3 (.mk (.int .ulong) {} an) .rvalue q3) = some (x :
    Int)) (h4 : pureVal X m (.mk n4 (.mk (.int .ulong) {} an) .rvalue q4) = some (x : Int)) (h5 : pureVal X m
    (.mk n5 (.mk (.int .ulong) {} an) .rvalue q5) = some (x : Int)) (h6 : pureVal X m (.mk n6 (.mk (.int
    .ulong) {} an) .rvalue q6) = some (x : Int)) (h7 : pureVal X m (.mk n7 (.mk (.int .ulong) {} an) .rvalue
    q7) = some (x : Int)) (h8 : pureVal X m (.mk n8 (.mk (.int .ulong) {} an) .rvalue q8) = some (x : Int)) (h9
    : pureVal X m (.mk n9 (.mk (.int .ulong) {} an) .rvalue q9) = some (x : Int)) (h10 : pureVal X m (.mk n10
    (.mk (.int .ulong) {} an) .rvalue q10) = some (x : Int)) (h11 : pureVal X m (.mk n11 (.mk (.int .ulong) {}
    an) .rvalue q11) = some (x : Int)) (h12 : pureVal X m (.mk n12 (.mk (.int .ulong) {} an) .rvalue q12) =
    some (x : Int)) (h13 : pureVal X m (.mk n13 (.mk (.int .ulong) {} an) .rvalue q13) = some (x : Int)) (h14 :
    pureVal X m (.mk n14 (.mk (.int .ulong) {} an) .rvalue q14) = some (x : Int))
    (hx : x < 2 ^ 64) (hT : X.L.target = .x86_64_linux) (hu : X.L.units[X.act.unit]? = some P)
    (hres : X.L.resolve X.act.unit "leftbit" = some b) (hA : IntsAt m b 0 4 true 256 (fun j => (lbN j : Int)))
    (hg : P.globals.toList.find? (·.symbol == "leftbit") = some g) (hgt : g.type = tLB)
    (hal : ∀ blk, m.blocks b = some blk → BlkAligned blk 4) :
    CS X m (fbN x : Int) (.src (fbnzE (.mk (.int .ulong) {} an) n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13
    n14 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15
    l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 l38 l39 l40 l41 l42
    l43 l44 l45 l46 l47 l48 l49 l50 l51 l52 l53 l54 l55 l56 l57 l58 l59 l60 l61 l62 l63 l64 l65 l66 l67 l68 l69
    l70 l71 l72 l73 l74 l75 l76 l77 l78 l79 l80 l81 l82 l83 l84 l85 l86 l87 l88 l89 l90 l91 l92)):= by
  apply CS.congr_val
  case h =>
    c_val
    all_goals fb_bnd
  case e =>
    simp only [fbN, ne_eq, Int.natCast_eq_zero, Int.toNat_natCast, Int.reduceToNat, natCast_ite,
      Int.natCast_add]
    rfl

end VerifiedCC.Logic.VCG
