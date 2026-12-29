/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CallArgHeap
import TrackerTheorems.VCG.CondOp
import TrackerTheorems.VCG.Examples.HeapAmb

/-!
# A call whose argument reads through an ambiguous heap pointer

`g(q[0]);` and `if (!g(q[0])) t else e`, with `q` a pointer local that
holds the ambiguous pointer `.amb b₁ b₂ i`, no choice made for its class
(the cells of `HeapAmb`). The premises ask the raw cells and live
arrays; two adjacent `malloc`'d blocks are an instance. The
argument is read in the view, where `q` is `b₂`'s literal, as `b₂`'s
first element `f₂ 0`. The real run may commit `q`'s class while it
evaluates the argument; the callee is given `f₂ 0` all the same
(`CallRun.heap`), in a real memory `M₁` of the run (`HInv`), which
records which choices may have changed, not the choice made. The
conditional is canonio's shape (`if (!putbyte(...)) return 1;`,
canonio.c:84, :87) on a small instance; the discarded call `g(q[0]);` is
a separate fixture of the statement rule.
-/

namespace VerifiedCC.Logic.VCG.Examples.CallArgHeapEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run
open VerifiedCC.Logic.VCG.Examples.HeapAmbEx

/-- The designator `g`, a function's name, decayed. -/
abbrev gD (r : VarRef) (tF tFP : QualType) (l : SrcPos) : Ast.Expr :=
  .mk (.conv .functionDecay (.mk (.var r) tF .lvalue l) false false []) tFP .rvalue l

/-- `g(q[0])`. -/
abbrev gCall (r : VarRef) (tF tFP : QualType) (fty : FunType) (tR : QualType) (l : SrcPos) : Ast.Expr :=
  callGE (gD r tF tFP l) #[idx "q" 0 l] fty false tR .rvalue l

section
variable {L : Linked} {E' : EnvSpec} {I : State × List Event → Prop} {K : BlockId → Prop} {W Q : State × List Event → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
  {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody} {bg : BlockId}
  {r : VarRef} {tF tFP tR : QualType} {fty : FunType} {l : SrcPos}
  {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}

/-- The view's facts: the cells, and the argument's value in the view,
`b₂`'s first element. -/
theorem argView (hF : FrB true L m₀ A S M) {sp sq : Slot} (hlp : look S "p" = some sp)
    (hlq : look S "q" = some sq) (hspq : sp.b ≠ sq.b) (hlo : LayOK L A tP .ptr)
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4)) {b₁ b₂ : BlockId} {i : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.blk b₁ 0 .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) {len₁ len₂ : Nat} {f₁ f₂ : Nat → Int}
    (hA₁ : IntsAt M b₁ 0 4 true len₁ f₁) (h₁ : 0 < len₁) (hA₂ : IntsAt M b₂ 0 4 true len₂ f₂) (h₂ : 0 < len₂) :
    HCells M (cells sp.b sq.b b₁ b₂ i) ∧
      argVals ⟨L, A⟩ (hview M (cells sp.b sq.b b₁ b₂ i)) #[idx "q" 0 l].toList = some [.int (f₂ 0)] := by
  have ⟨_, ⟨blk, hb, ha, _, hs⟩, _⟩ := hA₂
  obtain ⟨hE, hqv, -⟩ := storeView (l := l) hF hlp hlq hspq hlo hacc hp hq hne hch hA₁ h₁
    (by simp only [Mem.aliveB, hb]; exact ha) (by simp only [Mem.blockSize, hb]; omega)
  have hE' : ∀ c ∈ cells sp.b sq.b b₁ b₂ i, ptrCellAt M c.sb c.so 8 = some c.q := fun c hc => (hE c hc).1
  have hx := pv_ptrIdx (k := 0) hqv (IntsAt.to_hview hE' hA₂) rfl h₂ rfl rfl hacc
    (pt := tP) (cat := .rvalue) (l := l) (l' := l) (l'' := l) (f₁ := false) (f₂ := false) (rp := []) (sb := true)
    (ty := tI) (cat' := .rvalue) (i := .mk (.intConst 0) tI .rvalue l)
  refine ⟨hE, ?_⟩
  simp only [argVals, argVal_of_pureVal hx]

/-- **`g(q[0]);`** through `q`'s ambiguous cell: when the call returns
through the callee's specification, the continuation is given its
postcondition of the argument `f₂ 0` at a memory `M₁` with `HInv`, the
entry bound, what the call kept (`KeepsOn`) and the frame after the
return. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) {sp sq : Slot}
    (hlp : look S "p" = some sp) (hlq : look S "q" = some sq) (hspq : sp.b ≠ sq.b) (hlo : LayOK L A tP .ptr)
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4)) {b₁ b₂ : BlockId} {i : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.blk b₁ 0 .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) {len₁ len₂ : Nat} {f₁ f₂ : Nat → Int}
    (hA₁ : IntsAt M b₁ 0 4 true len₁ f₁) (h₁ : 0 < len₁) (hA₂ : IntsAt M b₂ 0 4 true len₂ f₂) (h₂ : 0 < len₂)
    (hrb : refBlock ⟨L, A⟩ r = some bg)
    (hS : OpenSpec L E' I W u d b Pre Post) (hstk : Internal stk)
    (hk : CallOK L A u sym d b fty bg #[idx "q" 0 l] [.int (f₂ 0)] M)
    (hpre : ∀ M₁, HInv M (cells sp.b sq.b b₁ b₂ i) M₁ → Pre log [.int (f₂ 0)] M₁)
    (hsc : ∀ M₁ w log' M', HInv M (cells sp.b sq.b b₁ b₂ i) M₁ → Post log [.int (f₂ 0)] M₁ w log' M' → ScalarVal w)
    (bs : List BlockId) (hPK : ∀ M₁ w log' M', HInv M (cells sp.b sq.b b₁ b₂ i) M₁ →
      Post log [.int (f₂ 0)] M₁ w log' M' → ∃ cs, KeepsOn M₁ M' bs cs)
    (hI : I (.stmt (.expr (gCall r tF tFP fty tR l)) k A stk M, log))
    (h : ∀ M₁ m₁ w log' M' cs, HInv M (cells sp.b sq.b b₁ b₂ i) M₁ → m₁.next = m₀.next →
      Post log [.int (f₂ 0)] M₁ w log' M' → KeepsOn M₁ M' bs cs →
      FrB true L (overlay m₁ M' bs cs) A (forget S bs) M' →
      I (.stmt .null k A stk M', log') → Reach (openLTS L E') I W Q (.stmt .null k A stk M', log')) :
    Reach (openLTS L E') I W Q (.stmt (.expr (gCall r tF tFP fty tR l)) k A stk M, log) := by
  obtain ⟨hE, hv⟩ := argView (l := l) hF hlp hlq hspq hlo hacc hp hq hne hch hA₁ h₁ hA₂ h₂
  have hint : ∀ v ∈ [Val.int (f₂ 0)], ∃ z : Int, v = .int z := by simp
  refine reach_vcg_callRunStmt
    (CallRun.heap hE ⟨_, _, _, _, _, _, _, _, _, rfl⟩ (FnG.src_var hrb)
      (fun e he => by simp at he; subst he; exact hfrag_idx "q" 0 l) hv hint)
    hF.heapRel hS hstk (fun M₁ hI₁ => hk.setChoice hI₁ hint) hIK hK hI hpre
    (fun M₁ w log' M' hI₁ hpo => hsc M₁ w log' M' hI₁ hpo) bs (fun M₁ w log' M' hI₁ hpo => hPK M₁ w log' M' hI₁ hpo) ?_
  intro M₁ m₁ w log' M' cs hI₁ _ hn hpo hC hF' hI'
  exact h M₁ m₁ w log' M' cs hI₁ hn hpo hC hF' hI'

/-- **`if (!g(q[0])) t else e`**, `g` returning integers: when the call
returns through the callee's specification and the evaluation reaches the
branch selection, the branch taken is `t` exactly when `g` returned `0`
for the argument `f₂ 0`; each branch is given the entry bound, what the
call kept and the frame. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) {sp sq : Slot}
    (hlp : look S "p" = some sp) (hlq : look S "q" = some sq) (hspq : sp.b ≠ sq.b) (hlo : LayOK L A tP .ptr)
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4)) {b₁ b₂ : BlockId} {i : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.blk b₁ 0 .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) {len₁ len₂ : Nat} {f₁ f₂ : Nat → Int}
    (hA₁ : IntsAt M b₁ 0 4 true len₁ f₁) (h₁ : 0 < len₁) (hA₂ : IntsAt M b₂ 0 4 true len₂ f₂) (h₂ : 0 < len₂)
    (hrb : refBlock ⟨L, A⟩ r = some bg) {t e : Stmt} {tN : QualType}
    (hS : OpenSpec L E' I W u d b Pre Post) (hstk : Internal stk)
    (hk : CallOK L A u sym d b fty bg #[idx "q" 0 l] [.int (f₂ 0)] M)
    (hpre : ∀ M₁, HInv M (cells sp.b sq.b b₁ b₂ i) M₁ → Pre log [.int (f₂ 0)] M₁)
    (hret : ∀ M₁ w log' M', HInv M (cells sp.b sq.b b₁ b₂ i) M₁ → Post log [.int (f₂ 0)] M₁ w log' M' →
      ∃ x : Int, w = .int x)
    (bs : List BlockId) (hPK : ∀ M₁ w log' M', HInv M (cells sp.b sq.b b₁ b₂ i) M₁ →
      Post log [.int (f₂ 0)] M₁ w log' M' → ∃ cs, KeepsOn M₁ M' bs cs)
    (hI : I (.stmt (.ite (.mk (.logNot (gCall r tF tFP fty tR l)) tN .rvalue l) t e) k A stk M, log))
    (ht : ∀ M₁ m₁ cs log' M', HInv M (cells sp.b sq.b b₁ b₂ i) M₁ → m₁.next = m₀.next →
      Post log [.int (f₂ 0)] M₁ (.int 0) log' M' → KeepsOn M₁ M' bs cs →
      FrB true L (overlay m₁ M' bs cs) A (forget S bs) M' →
      I (.stmt t k A stk M', log') → Reach (openLTS L E') I W Q (.stmt t k A stk M', log'))
    (he : ∀ M₁ m₁ cs x log' M', HInv M (cells sp.b sq.b b₁ b₂ i) M₁ → m₁.next = m₀.next →
      Post log [.int (f₂ 0)] M₁ (.int x) log' M' → KeepsOn M₁ M' bs cs →
      FrB true L (overlay m₁ M' bs cs) A (forget S bs) M' →
      x ≠ 0 → I (.stmt e k A stk M', log') → Reach (openLTS L E') I W Q (.stmt e k A stk M', log')) :
    Reach (openLTS L E') I W Q (.stmt (.ite (.mk (.logNot (gCall r tF tFP fty tR l)) tN .rvalue l) t e) k A stk M, log) := by
  obtain ⟨hE, hv⟩ := argView (l := l) hF hlp hlq hspq hlo hacc hp hq hne hch hA₁ h₁ hA₂ h₂
  have hint : ∀ v ∈ [Val.int (f₂ 0)], ∃ z : Int, v = .int z := by simp
  let R := CallRun.heap (L := L) (a := A) (f := gD r tF tFP l) (fty := fty) (gen := false) (ty := tR) (cat := .rvalue) (l := l)
    hE ⟨_, _, _, _, _, _, _, _, _, rfl⟩ (FnG.src_var hrb)
    (fun e he => by simp at he; subst he; exact hfrag_idx "q" 0 l) hv hint
  have hO := OpReach.vcg_nestH (L := L) (E := E') (I := I) (W := W) (Q := Q) hIK (log₀ := log)
    (.logNot .here) (.logNot .here) rfl R hF.heapRel hS (fun M₁ hI₁ => hk.setChoice hI₁ hint) hK hpre
    (fun M₁ w log' M' hI₁ hpo => by obtain ⟨x, rfl⟩ := hret M₁ w log' M' hI₁ hpo; exact .int x)
    (fun _ _ => .logNot .here) (fun _ _ _ _ _ _ => .logNot .here)
    (fun M₁ w log' M' hI₁ hpo => by
      obtain ⟨x, rfl⟩ := hret M₁ w log' M' hI₁ hpo
      exact ⟨_, _, .logNot .here⟩)
    (fun M₁ w log' M' v M'' _ _ hv => by cases hv with | logNot _ => exact ⟨_, rfl⟩)
    bs (fun M₁ w log' M' hI₁ hpo => hPK M₁ w log' M' hI₁ hpo) (e := .mk (.logNot (gCall r tF tFP fty tR l)) tN .rvalue l)
  refine reach_vcg_iteOp hIK hstk hO ⟨rfl, rfl⟩
    (fun z ps M' log' ⟨hps, M₁, m₁, w, cs, _, _, hn, _, _, hF', _⟩ => hps ▸ PendsFr.nil hF' (hn ▸ hK)) hI ?_ ?_
  · rintro z ps M' log' M₂ ⟨rfl, M₁, m₁, w, cs, hI₁, -, hn, hpo, hC, hF', hnv⟩ hpf hz hI'
    cases hpf.nil_eq
    obtain ⟨x, rfl⟩ := hret M₁ w log' M' hI₁ hpo
    cases hnv with
    | logNot hnv =>
      cases hnv
      by_cases hx : x = 0
      · subst hx; exact ht M₁ m₁ cs log' M' hI₁ hn hpo hC hF' hI'
      · simp [hx] at hz
  · rintro z ps M' log' M₂ ⟨rfl, M₁, m₁, w, cs, hI₁, -, hn, hpo, hC, hF', hnv⟩ hpf hz hI'
    cases hpf.nil_eq
    obtain ⟨x, rfl⟩ := hret M₁ w log' M' hI₁ hpo
    cases hnv with
    | logNot hnv =>
      cases hnv
      by_cases hx : x = 0
      · simp [hx] at hz
      · exact he M₁ m₁ cs x log' M' hI₁ hn hpo hC hF' hx hI'
end

end VerifiedCC.Logic.VCG.Examples.CallArgHeapEx
