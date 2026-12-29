/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CallArgHeapStmt
import TrackerTheorems.VCG.Examples.CallArgHeap

/-!
# A call whose pointer argument is an ambiguous heap pointer, cast

`g((const int *)(int *)q);`, and its implicit form `g((int *)q)` for a
parameter of type `const int *`, with `q` a pointer local that holds the
ambiguous pointer `.amb b₁ b₂ i`, no choice made for its class (the
cells of `HeapAmb`). These isolate the two conversions of naugraph.c:115's
first argument to `permset`, `GRAPHROW(g,lab[i],M)`: an identity cast of
a pointer read through a cell and, after a scaled pointer addition the
fixture leaves out, the implicit conversion to the parameter's pointer to
`const` (C17 6.3.2.3p2, 6.5.2.2p7). The outer conversion's `fromCast`
flag `cst` is left open: `true` is the spelled cast, `false` the implicit
conversion, which may also step by `Red.convQualImplicit`.

In the view, where `q` is `b₂`'s literal, the argument's value is `b₂`'s
start. The real run loads the stored ambiguity, and both conversions keep
it, so this call is given the raw `.amb`. The callee's contract is asked
only for a pointer at `b₂`'s start in the memory of the call (`PtrTo`,
`VRels.ptrTo`), which the ambiguity is, and which is enough for an
abstract contract.
-/

namespace VerifiedCC.Logic.VCG.Examples.CallArgHeapPtrEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run
open VerifiedCC.Logic.VCG.Examples.HeapAmbEx VerifiedCC.Logic.VCG.Examples.CallArgHeapEx

/-- `const int`. -/
abbrev tCI : QualType := .mk (.int .int) { const := true } none

/-- `const int *`. -/
abbrev tCP : QualType := .mk (.pointer tCI) {} none

/-- `q`, read. -/
abbrev qE (l : SrcPos) : Ast.Expr := .mk (.conv .lvalue (.mk (.var (.local "q")) tP .lvalue l) false false []) tP .rvalue l

/-- `(const int *)(int *)q`: an identity cast, then a conversion adding
`const`, spelled (`cst = true`) or implicit (`cst = false`). -/
abbrev argE (cst : Bool) (l : SrcPos) : Ast.Expr :=
  .mk (.conv .pointerToPointer (.mk (.conv .cast (qE l) true false []) tP .rvalue l) cst false []) tCP .rvalue l

theorem hfrag_argE (cst : Bool) (l : SrcPos) : HFrag (argE cst l) :=
  .conv (.inr (.inr (.inr (.inr (.inr ⟨rfl, tCI, rfl, .inl rfl⟩)))))
    (.conv (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))) (.conv (.inl rfl) .var))

/-- A pointer-to-pointer conversion of a pointer, as `castPtr` makes it. -/
theorem ptrVal_ptp {X : Ctx} {m : Mem} {e : Ast.Expr} {cst fe : Bool} {rp : List ConvKind} {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} {p p' : Ptr} (hp : VerifiedCC.Logic.ptrVal X m e = some p)
    (hc : castPtr X m e.ty.ty ty.ty p = some p') :
    VerifiedCC.Logic.ptrVal X m (.mk (.conv .pointerToPointer e cst fe rp) ty cat loc) = some p' := by
  simp [VerifiedCC.Logic.ptrVal, hp, hc]

/-- `g((const int *)(int *)q)`, or `g((int *)q)` converted implicitly. -/
abbrev gCallP (cst : Bool) (r : VarRef) (tF tFP : QualType) (fty : FunType) (tR : QualType) (l : SrcPos) : Ast.Expr :=
  callGE (gD r tF tFP l) #[argE cst l] fty false tR .rvalue l

section
variable {L : Linked} {E' : EnvSpec} {I : State × List Event → Prop} {K : BlockId → Prop} {W Q : State × List Event → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
  {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody} {bg : BlockId}
  {r : VarRef} {tF tFP tR : QualType} {fty : FunType} {l : SrcPos} {cst : Bool}
  {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}

/-- The real arguments related to the view's `b₂`'s start: one pointer,
at `b₂`'s start in the real memory. -/
theorem wsOf {E : List HCell} {M₁ : Mem} (hE : HCells M E) (hI : HInv M E M₁) {b₂ : BlockId} {ws : List Val}
    (h : VRels E ws [.ptr (.blk b₂ 0 .whole)]) : ∃ p, ws = [.ptr p] ∧ PtrTo M₁ p b₂ 0 := by
  obtain ⟨p, hp, hpt⟩ := VRels.ptrTo hE hI h (i := 0) (b := b₂) (off := 0) rfl (by simp [litC])
  cases h with
  | cons _ h' => cases h'; simp at hp; subst hp; exact ⟨_, rfl, hpt⟩

/-- **`g((const int *)(int *)q);`** through `q`'s ambiguous cell: the
callee's contract is asked for any pointer `p` at `b₂`'s start in a
memory `M₁` of the run (`HInv`), and the continuation is given its
postcondition for that `p`, the entry bound, what the call kept and the
frame after the return. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) {sp sq : Slot}
    (hlp : look S "p" = some sp) (hlq : look S "q" = some sq) (hspq : sp.b ≠ sq.b) (hlo : LayOK L A tP .ptr)
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4)) {b₁ b₂ : BlockId} {i : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.blk b₁ 0 .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) {len₁ : Nat} {f₁ : Nat → Int}
    (hA₁ : IntsAt M b₁ 0 4 true len₁ f₁) (h₁ : 0 < len₁) (ha₂ : M.aliveB b₂ = true) (hs₂ : 0 < M.blockSize b₂)
    (hrb : refBlock ⟨L, A⟩ r = some bg)
    (hS : OpenSpec L E' I W u d b Pre Post) (hstk : Internal stk)
    (hk : ∀ M₁ p, HInv M (cells sp.b sq.b b₁ b₂ i) M₁ → PtrTo M₁ p b₂ 0 →
      CallOK L A u sym d b fty bg #[argE cst l] [.ptr p] M₁)
    (hpre : ∀ M₁ p, HInv M (cells sp.b sq.b b₁ b₂ i) M₁ → PtrTo M₁ p b₂ 0 → Pre log [.ptr p] M₁)
    (hsc : ∀ M₁ p w log' M', HInv M (cells sp.b sq.b b₁ b₂ i) M₁ → PtrTo M₁ p b₂ 0 →
      Post log [.ptr p] M₁ w log' M' → ScalarVal w)
    (bs : List BlockId) (hPK : ∀ M₁ p w log' M', HInv M (cells sp.b sq.b b₁ b₂ i) M₁ → PtrTo M₁ p b₂ 0 →
      Post log [.ptr p] M₁ w log' M' → ∃ cs, KeepsOn M₁ M' bs cs)
    (hI : I (.stmt (.expr (gCallP cst r tF tFP fty tR l)) k A stk M, log))
    (h : ∀ M₁ m₁ p w log' M' cs, HInv M (cells sp.b sq.b b₁ b₂ i) M₁ → PtrTo M₁ p b₂ 0 → m₁.next = m₀.next →
      Post log [.ptr p] M₁ w log' M' → KeepsOn M₁ M' bs cs →
      FrB true L (overlay m₁ M' bs cs) A (forget S bs) M' →
      I (.stmt .null k A stk M', log') → Reach (openLTS L E') I W Q (.stmt .null k A stk M', log')) :
    Reach (openLTS L E') I W Q (.stmt (.expr (gCallP cst r tF tFP fty tR l)) k A stk M, log) := by
  obtain ⟨hE, hqv, -⟩ := storeView (l := l) hF hlp hlq hspq hlo hacc hp hq hne hch hA₁ h₁ ha₂ hs₂
  have hv : argVals ⟨L, A⟩ (hview M (cells sp.b sq.b b₁ b₂ i)) #[argE cst l].toList = some [.ptr (.blk b₂ 0 .whole)] := by
    have hc := ptrVal_cast (cst := true) (fe := false) (rp := []) (ty := tP) (cat := .rvalue) (loc := l) hqv rfl
    have hpv : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M (cells sp.b sq.b b₁ b₂ i)) (argE cst l) =
        some (.blk b₂ 0 .whole) := by
      have hcp : castPtr ⟨L, A⟩ (hview M (cells sp.b sq.b b₁ b₂ i)) tP.ty tCP.ty (.blk b₂ 0 .whole) =
          some (.blk b₂ 0 .whole) := by
        have ha : addsQuals (.pointer tI) tCI = true := by decide
        show castPtr _ _ (CType.pointer tI) (CType.pointer tCI) _ = _
        simp only [castPtr, ha, true_or, ite_true]
      exact ptrVal_ptp hc hcp
    simp only [argVals, argVal_of_ptrVal hpv]
  refine reach_vcg_callGHStmt hF hstk hS hE ⟨_, _, _, _, _, _, _, _, _, rfl⟩ (FnG.src_var hrb)
    (fun e he => by simp at he; subst he; exact hfrag_argE cst l) hv
    (fun M₁ ws hI₁ hws => by obtain ⟨p, rfl, hpt⟩ := wsOf hE hI₁ hws; exact hk M₁ p hI₁ hpt) hIK hK hI
    (fun M₁ ws hI₁ hws => by obtain ⟨p, rfl, hpt⟩ := wsOf hE hI₁ hws; exact hpre M₁ p hI₁ hpt)
    (fun M₁ ws w log' M' hI₁ hws hpo => by
      obtain ⟨p, rfl, hpt⟩ := wsOf hE hI₁ hws; exact hsc M₁ p w log' M' hI₁ hpt hpo) bs
    (fun M₁ ws w log' M' hI₁ hws hpo => by
      obtain ⟨p, rfl, hpt⟩ := wsOf hE hI₁ hws; exact hPK M₁ p w log' M' hI₁ hpt hpo) ?_
  intro M₁ m₁ ws w log' M' cs hI₁ hws _ hn _ _ _ _ hpo hC hF' hI'
  obtain ⟨p, rfl, hpt⟩ := wsOf hE hI₁ hws
  exact h M₁ m₁ p w log' M' cs hI₁ hpt hn hpo hC hF' hI'
end

end VerifiedCC.Logic.VCG.Examples.CallArgHeapPtrEx
