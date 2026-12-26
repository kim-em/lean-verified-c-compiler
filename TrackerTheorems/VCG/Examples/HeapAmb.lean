/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapIte
import TrackerTheorems.VCG.Arrays

/-!
# A condition reading two adjacent `malloc`'d arrays

`if (p[1] < q[0])`, `p` and `q` pointer locals: `p` holds a pointer to
the start of the block `b₁`, and `q` the ambiguous pointer `.amb b₁ b₂ i`
of two adjacent `malloc`'d blocks (one past the end of `b₁` is the start
of `b₂`), with both blocks alive and no choice made for its class. Such a
`q` arises from a placement the `malloc` contract admits (the blocks
adjacent; not a claim about glibc's placement) and the boundary address
converted back to a pointer (`(int *)(unsigned long)(p + 4)`): a plain
`p + 4` keeps `b₁`'s provenance. The
memory reads `q` as ambiguous (`Mem.norm`), so `q` points to `b₂` only
by `PtrTo`'s second case. The cells are `HCells`; in the view both read
their literal pointers (`ptrCellAt_hview_lit`) and the arrays read as in
the memory (`IntsAt.to_hview`), so the pure layer gives the condition
its value there (`pv_ptrIdx`), and `reach_vcg_iteTo` takes the `if` to
`t` exactly when `p[1] < q[0]` of the arrays' values. Reads only: the
condition writes nothing.
-/

namespace VerifiedCC.Logic.VCG.Examples.HeapAmbEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run

/-- `int`. -/
abbrev tI : QualType := .mk (.int .int) {} none
/-- `int *`. -/
abbrev tP : QualType := .mk (.pointer tI) {} none

/-- `x[k]`, `x` an `int *` local and `k` an `int` literal (here `0` or
`1`), as the frontend writes it, source locations aside. -/
abbrev idx (x : String) (k : Int) (l : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd
      (.mk (.conv .lvalue (.mk (.var (.local x)) tP .lvalue l) false false []) tP .rvalue l)
      (.mk (.intConst k) tI .rvalue l) 4 false) tP .rvalue l) true) tI .lvalue l) false false []) tI .rvalue l

/-- `p[1] < q[0]`. -/
abbrev cond (l : SrcPos) : Ast.Expr :=
  .mk (.cmp .lt (.signed 32) (idx "p" 1 l) (idx "q" 0 l) false) tI .rvalue l

/-- The cells of `p` and `q`. -/
abbrev cells (sp sq b₁ b₂ : BlockId) (i : Nat) : List HCell :=
  [⟨sp, 0, .blk b₁ 0 .whole, b₁, 0⟩, ⟨sq, 0, .amb b₁ b₂ i .whole, b₂, 0⟩]

/-- The memory reads `q`'s pointer as ambiguous. -/
example {M : Mem} {b₁ b₂ : BlockId} {i : Nat} (hch : M.choiceOf i = none) (ha₁ : M.aliveB b₁ = true)
    (ha₂ : M.aliveB b₂ = true) : M.norm (.amb b₁ b₂ i .whole) = .amb b₁ b₂ i .whole := by
  simp [Mem.norm, hch, ha₁, ha₂]

/-- **The two cells are heap cells**, `q`'s by `PtrTo`'s ambiguous case. -/
theorem hcells {M : Mem} {sp sq b₁ b₂ : BlockId} {i : Nat}
    (hp : ptrCellAt M sp 0 8 = some (.blk b₁ 0 .whole)) (hq : ptrCellAt M sq 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) (ha₁ : M.aliveB b₁ = true) (ha₂ : M.aliveB b₂ = true)
    (hs₁ : 0 < M.blockSize b₁) (hs₂ : 0 < M.blockSize b₂) :
    HCells M (cells sp sq b₁ b₂ i) := by
  intro c hc
  simp only [cells, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨hp, .inl rfl, ha₁, hs₁⟩
  · exact ⟨hq, .inr ⟨rfl, b₁, i, hne, rfl, hch⟩, ha₂, hs₂⟩

/-- The condition is in the engine's fragment. -/
theorem hfrag (l : SrcPos) : HFrag (cond l) := by
  have hc : ∀ x k, HFrag (idx x k l) := fun _ _ =>
    .conv (.inl rfl) (.deref (.ptrAdd (.conv (.inl rfl) .var) .intConst))
  exact .cmp (hc _ _) (hc _ _)

/-- **An array of integers reads the same in the view.** -/
theorem IntsAt.to_hview {m : Mem} {E : List HCell} (hE : ∀ c ∈ E, ptrCellAt m c.sb c.so 8 = some c.q)
    {b : BlockId} {off n : Nat} {sg : Bool} {len : Nat} {f : Nat → Int} (h : IntsAt m b off n sg len f) :
    IntsAt (hview m E) b off n sg len f := by
  obtain ⟨hlt, ⟨blk, hb, hr⟩, hc⟩ := h
  exact ⟨by rw [hview_next]; exact hlt, ⟨wblk E b blk, by rw [hview_blocks, hb]; rfl, hr⟩,
    fun i hi => cellValAt_to_hview hE (hc i hi)⟩

/-- **`if (p[1] < q[0]) t else f`** over the two adjacent blocks: `p`
points to the start of `b₁`, an array of `len₁ ≥ 2` `int`s `f₁`, and `q`
ambiguously to the start of `b₂`, an array of `len₂ ≥ 1` `int`s `f₂`
(`IntsAt`: initialized prefixes of the blocks). The premises ask the raw
cells and arrays, not the blocks' `malloc` origin or adjacency; the two
adjacent `malloc`'d arrays are an instance. The continuation is given
the branch taken, `t` exactly when `f₁ 1 < f₂ 0`, in each memory the
condition can exit in. -/
example {L : Linked} {E' : EnvSpec} {I : State × List Event → Prop} {K : BlockId → Prop} {W Q}
    {log : List Event} (hIK : IKeep I K) {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont}
    {stk : List Frame} (hF : Fr L m₀ A S M) {l : SrcPos} {t f : Stmt}
    {sp sq : Slot} (hlp : look S "p" = some sp) (hlq : look S "q" = some sq) (hspq : sp.b ≠ sq.b)
    (hlo : LayOK L A tP .ptr) (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4))
    {b₁ b₂ : BlockId} {i : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.blk b₁ 0 .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none)
    {len₁ len₂ : Nat} {f₁ f₂ : Nat → Int} (hA₁ : IntsAt M b₁ 0 4 true len₁ f₁) (hA₂ : IntsAt M b₂ 0 4 true len₂ f₂)
    (h₁ : 1 < len₁) (h₂ : 0 < len₂)
    (hI : I (.stmt (.ite (cond l) t f) k A stk M, log))
    (h : ∀ m₀' M', Fr L m₀' A S M' → M'.blocks = M.blocks → HCells M' (cells sp.b sq.b b₁ b₂ i) →
      I (.stmt (if f₁ 1 < f₂ 0 then t else f) k A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt (if f₁ 1 < f₂ 0 then t else f) k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (cond l) t f) k A stk M, log) := by
  have halive {b len g} (hA : IntsAt M b 0 4 true len g) (hl : 0 < len) :
      M.aliveB b = true ∧ 0 < M.blockSize b := by
    obtain ⟨-, ⟨blk, hb, ha, -, hs⟩, -⟩ := hA
    simp only [Mem.aliveB, Mem.blockSize, hb]; exact ⟨ha, by omega⟩
  obtain ⟨ha₁, hs₁⟩ := halive hA₁ (by omega)
  obtain ⟨ha₂, hs₂⟩ := halive hA₂ h₂
  have hE := hcells hp hq hne hch ha₁ ha₂ hs₁ hs₂
  have hE' : ∀ c ∈ cells sp.b sq.b b₁ b₂ i, ptrCellAt M c.sb c.so 8 = some c.q := fun c hc => (hE c hc).1
  have hD : HDisj (cells sp.b sq.b b₁ b₂ i) := by
    intro c hc d hd hcd _ _
    simp only [cells, List.mem_cons, List.not_mem_nil, or_false] at hc hd
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp_all
  have hpv : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M (cells sp.b sq.b b₁ b₂ i))
      (.mk (.conv .lvalue (.mk (.var (.local "p")) tP .lvalue l) false false []) tP .rvalue l) = some (.blk b₁ 0 .whole) :=
    hF.ptrVal_at hlp hlo (ptrCellAt_hview_lit hD (c := ⟨sp.b, 0, .blk b₁ 0 .whole, b₁, 0⟩) (by simp) hp)
  have hqv : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M (cells sp.b sq.b b₁ b₂ i))
      (.mk (.conv .lvalue (.mk (.var (.local "q")) tP .lvalue l) false false []) tP .rvalue l) = some (.blk b₂ 0 .whole) :=
    hF.ptrVal_at hlq hlo (ptrCellAt_hview_lit hD (c := ⟨sq.b, 0, .amb b₁ b₂ i .whole, b₂, 0⟩) (by simp) hq)
  have hx₁ := pv_ptrIdx (k := 1) hpv (IntsAt.to_hview hE' hA₁) rfl (by omega) rfl rfl hacc
    (pt := tP) (cat := .rvalue) (l := l) (l' := l) (l'' := l) (f₁ := false) (f₂ := false) (rp := []) (sb := true)
    (ty := tI) (cat' := .rvalue) (i := .mk (.intConst 1) tI .rvalue l)
  have hx₂ := pv_ptrIdx (k := 0) hqv (IntsAt.to_hview hE' hA₂) rfl h₂ rfl rfl hacc
    (pt := tP) (cat := .rvalue) (l := l) (l' := l) (l'' := l) (f₁ := false) (f₂ := false) (rp := []) (sb := true)
    (ty := tI) (cat' := .rvalue) (i := .mk (.intConst 0) tI .rvalue l)
  have hv : pureVal ⟨L, A⟩ (hview M (cells sp.b sq.b b₁ b₂ i)) (cond l) =
      some (if cmpNum .lt (f₁ 1) (f₂ 0) then 1 else 0) := by
    simp only [pureVal, Ast.Expr.ty] at hx₁ hx₂ ⊢
    simp only [hx₁, hx₂]
    simp (config := { decide := true }) only [↓reduceIte]
  refine reach_vcg_iteTo hIK hF hE (hfrag l) hv hI fun m₀' M' hF' _ _ _ hb _ _ hE₁ hI' => ?_
  have e : (if (if cmpNum .lt (f₁ 1) (f₂ 0) then (1 : Int) else 0) ≠ 0 then t else f) =
      if f₁ 1 < f₂ 0 then t else f := by
    by_cases hc : f₁ 1 < f₂ 0 <;> simp [cmpNum, hc]
  rw [e] at hI' ⊢
  exact h m₀' M' hF' hb hE₁ hI'

end VerifiedCC.Logic.VCG.Examples.HeapAmbEx
