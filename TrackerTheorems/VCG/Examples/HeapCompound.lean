/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapCompound

/-!
# `x |= e;` with `e` reading through a heap pointer

nauty's bestcell (naugraph.c:584) accumulates `setword1 |= workset[i] & gp[i];`
for a local `setword1` of type `setword` (`unsigned long` in the tracked
build) and `gp` a row pointer derived from the heap-allocated graph `g`
(on bestcell's path its allocation's ambiguity, if any, is already
settled; the example's cells `E` are abstract). `fixOrH` is that statement's shape for an
`unsigned long` slot `x` and any right operand `e` of the fragment
(`HFrag`) whose view value is `y`: on x86-64 Linux the slot then holds
`z ||| y` for its old value `z` (`reach_vcg_compoundHSlot`; both below
`2 ^ 64`, so no conversion or wrap changes them). The right operand is a
parameter; `workset[i] & gp[i]`'s view value is the consumer's.
-/

namespace VerifiedCC.Logic.VCG.Examples.HeapCompoundEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- `unsigned long`. -/
abbrev tUL : QualType := .mk (.int .ulong) {} none

theorem convUL_nat {T : Target} (hT : T = .x86_64_linux) {v : Nat} (h : v < 2 ^ 64) :
    convInt T .ulong (v : Int) = v := by
  subst hT
  have e : (Target.x86_64_linux.intLayout IntKind.ulong).size = 8 := rfl
  have hb : (IntKind.ulong == IntKind.bool) = false := rfl
  simp [convInt, Target.isSigned, Target.intWidth, wrapU, e, hb]; omega

theorem wrapUL_nat {v : Nat} (h : v < 2 ^ 64) : wrapInt false 8 (v : Int) = v := by
  simp [wrapInt]; omega

section
variable {L : Linked} {E' : EnvSpec} {I : State × List Event → Prop} {K : BlockId → Prop} {W Q : State × List Event → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {heap : Bool}

/-- **`x |= e;`** for an `unsigned long` slot `x` holding `z` and `e` of
the fragment whose view value through the heap pointer cells `E` is `y`:
the continuation is given the slot holding `z ||| y`, at
`storeMem M₁ s.b 8 _` for a pre-store memory `M₁` satisfying `HInv`. -/
theorem fixOrH (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (hT : L.target = .x86_64_linux) {x : String}
    {s : Slot} (hl : look S x = some s) (hlay : s.lay = .int 8 false 8) {z : Nat} (hv : s.v = .int z)
    (hz : z < 2 ^ 64) {t : QualType} {lx : SrcPos} (hlo : LayOK L A t (.int 8 false 8)) (hkl : t.ty = .int .ulong)
    {rhs : Ast.Expr} {E : List HCell} (hE : HCells M E) (hf : HFrag rhs) {y : Nat}
    (hy : pureVal ⟨L, A⟩ (hview M E) rhs = some y) (hy64 : y < 2 ^ 64) {fe : Bool} {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.compoundAssign .bitOr (.unsigned 64) (.mk (.var (.local x)) t .lvalue lx) rhs tUL
      .usualArith .assign fe) ty cat loc)) k A stk M, log))
    (h : ∀ m₀' M₁, FrB heap L m₀' A S M₁ → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HInv M E M₁ →
      FrB heap L m₀' A (upd S x (.int ((z ||| y : Nat) : Int))) (storeMem M₁ s.b 8 ((z ||| y : Nat) : Int)) →
      I (.stmt .null k A stk (storeMem M₁ s.b 8 ((z ||| y : Nat) : Int)), log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk (storeMem M₁ s.b 8 ((z ||| y : Nat) : Int)), log)) :
    Reach (openLTS L E') I W Q
      (.stmt (.expr (.mk (.compoundAssign .bitOr (.unsigned 64) (.mk (.var (.local x)) t .lvalue lx) rhs tUL
        .usualArith .assign fe) ty cat loc)) k A stk M, log) := by
  have hor : z ||| y < 2 ^ 64 := Nat.or_lt_two_pow hz hy64
  exact reach_vcg_compoundHSlot hIK hF hl hlay hv hlo hkl hE hf (kc := .ulong) (sg' := false) (w := 64) rfl rfl
    rfl rfl hy (convUL_nat hT hz) (ia_or_u hz hy64) (convUL_nat hT hor) (wrapUL_nat hor) hK hI h

end

end VerifiedCC.Logic.VCG.Examples.HeapCompoundEx
