/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapIte
import TrackerTheorems.VCG.HeapAssign
import TrackerTheorems.VCG.Arrays
import TrackerTheorems.VCG.IncAsgH

/-!
# A condition reading two adjacent `malloc`'d arrays

`if (p[1] < q[0])`, `p` and `q` pointer locals: `p` holds a pointer to
the start of the block `b₁`, and `q` the ambiguous pointer `.amb b₁ b₂ i`
of two adjacent `malloc`'d blocks (one past the end of `b₁` is the start
of `b₂`), with both blocks alive and no choice made for its class. Such a
`q` arises from a placement the `malloc` contract admits (the blocks
adjacent; not a claim about glibc's placement) and the boundary address
converted back to a pointer (`(int *)(unsigned long)(p + 4)`, `b₁` of
four `int`s, so `p + 4` is one past its end, C17 6.5.6p8): a plain
`p + 4` keeps `b₁`'s provenance. The
memory reads `q` as ambiguous (`Mem.norm`), so `q` points to `b₂` only
by `PtrTo`'s second case. The cells are `HCells`; in the view both read
their literal pointers (`ptrCellAt_hview_lit`) and the arrays read as in
the memory (`IntsAt.to_hview`), so the pure layer gives the condition
its value there (`pv_ptrIdx`), and `reach_vcg_iteTo` takes the `if` to
`t` exactly when `p[1] < q[0]` of the arrays' values. Reads only: the
condition writes nothing.

The stores (`reach_vcg_assignHHeapInt`, the view-lift twin of the heap
store): `q[1] = p[0];` and `*q = p[0];` store through `q`'s ambiguous
cell into `b₂`, a block of the environment's heap. The view locates the
element at its literal. In the real run `q`'s class is committed at two
different points: for `q[1]` by the pointer step (`Red.ptrAdd`, whose
result `Mem.PtrAdd.ambUp` gives as the block pointer `b₂ + 4` and whose
memory `Mem.commitAdd` records the choice; the store then makes no
choice), for `*q` by the store itself (which cannot be deferred while
the choice is unmade, `Red.defer`). `ptrAdd_amb_commits` (over the
`Red.ptrAdd` step), `store_amb_commits` and `store_amb_not_deferred`
check the two steps. The statement fixtures' continuations run at the
written memory `setMem M₁ …`, for `M₁` the memory before the write, a
real memory of the run (`HInv`, which records which choices may have
changed, not the choice made), and read the stored bytes back at `b₂`
(`cellValAt`) there.
`*r = 7;` stores through a local `r` that is no cell, holding an
ambiguity already committed to its upper block: the view locates it at
its literal (`litC`), with no cell at all.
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

/-! ### Stores through the ambiguous pointer -/

/-- `x[k]` as an lvalue, `x` an `int *` local. -/
abbrev lidx (x : String) (k : Int) (l : SrcPos) : Ast.Expr :=
  .mk (.deref (.mk (.ptrAdd
      (.mk (.conv .lvalue (.mk (.var (.local x)) tP .lvalue l) false false []) tP .rvalue l)
      (.mk (.intConst k) tI .rvalue l) 4 false) tP .rvalue l) true) tI .lvalue l

/-- `*x` as an lvalue, `x` an `int *` local. -/
abbrev lder (x : String) (l : SrcPos) : Ast.Expr :=
  .mk (.deref (.mk (.conv .lvalue (.mk (.var (.local x)) tP .lvalue l) false false []) tP .rvalue l) false)
    tI .lvalue l

/-- The bytes of a stored `int`. -/
abbrev ib (v : Int) : List AByte := (bytesOfInt 4 v).map AByte.int

theorem hfrag_lidx (x : String) (k : Int) (l : SrcPos) : HFrag (lidx x k l) :=
  .deref (.ptrAdd (.conv (.inl rfl) .var) .intConst)

theorem hfrag_lder (x : String) (l : SrcPos) : HFrag (lder x l) := .deref (.conv (.inl rfl) .var)

theorem hfrag_idx (x : String) (k : Int) (l : SrcPos) : HFrag (idx x k l) :=
  .conv (.inl rfl) (.deref (.ptrAdd (.conv (.inl rfl) .var) .intConst))

section
variable {L : Linked} {E' : EnvSpec} {I : State × List Event → Prop} {K : BlockId → Prop} {W Q : State × List Event → Prop}
  {log : List Event} {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- The view's facts for the stores: the cells, `p`'s and `q`'s literals
in the view, and `p[0]`'s value there. -/
theorem storeView (hF : FrB heap L m₀ A S M) {l : SrcPos} {sp sq : Slot} (hlp : look S "p" = some sp)
    (hlq : look S "q" = some sq) (hspq : sp.b ≠ sq.b) (hlo : LayOK L A tP .ptr)
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4)) {b₁ b₂ : BlockId} {i : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.blk b₁ 0 .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) {len₁ : Nat} {f₁ : Nat → Int} (hA₁ : IntsAt M b₁ 0 4 true len₁ f₁)
    (h₁ : 0 < len₁) (ha₂ : M.aliveB b₂ = true) (hs₂ : 0 < M.blockSize b₂) :
    HCells M (cells sp.b sq.b b₁ b₂ i) ∧
      VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M (cells sp.b sq.b b₁ b₂ i))
        (.mk (.conv .lvalue (.mk (.var (.local "q")) tP .lvalue l) false false []) tP .rvalue l) =
          some (.blk b₂ 0 .whole) ∧
      pureVal ⟨L, A⟩ (hview M (cells sp.b sq.b b₁ b₂ i)) (idx "p" 0 l) = some (f₁ 0) := by
  have ⟨_, ⟨blk, hb, ha, _, hs⟩, _⟩ := hA₁
  have hE := hcells hp hq hne hch (by simp only [Mem.aliveB, hb]; exact ha) ha₂
    (by simp only [Mem.blockSize, hb]; omega) hs₂
  have hE' : ∀ c ∈ cells sp.b sq.b b₁ b₂ i, ptrCellAt M c.sb c.so 8 = some c.q := fun c hc => (hE c hc).1
  have hD : HDisj (cells sp.b sq.b b₁ b₂ i) := by
    intro c hc d hd hcd _ _
    simp only [cells, List.mem_cons, List.not_mem_nil, or_false] at hc hd
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp_all
  have hpv : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M (cells sp.b sq.b b₁ b₂ i))
      (.mk (.conv .lvalue (.mk (.var (.local "p")) tP .lvalue l) false false []) tP .rvalue l) = some (.blk b₁ 0 .whole) :=
    hF.ptrVal_at hlp hlo (ptrCellAt_hview_lit hD (c := ⟨sp.b, 0, .blk b₁ 0 .whole, b₁, 0⟩) (by simp) hp)
  refine ⟨hE, hF.ptrVal_at hlq hlo (ptrCellAt_hview_lit hD (c := ⟨sq.b, 0, .amb b₁ b₂ i .whole, b₂, 0⟩) (by simp) hq),
    ?_⟩
  exact pv_ptrIdx (k := 0) hpv (IntsAt.to_hview hE' hA₁) rfl h₁ rfl rfl hacc
    (pt := tP) (cat := .rvalue) (l := l) (l' := l) (l'' := l) (f₁ := false) (f₂ := false) (rp := []) (sb := true)
    (ty := tI) (cat' := .rvalue) (i := .mk (.intConst 0) tI .rvalue l)

/-- **`q[1] = p[0];`** through `q`'s ambiguous cell into the heap block
`b₂`: the continuation runs at the written memory `setMem M₁ b₂ 4 …`,
for `M₁` the memory before the write, a real memory of the run (`HInv`:
`M`, possibly with choices of the cells' classes made), with the frame
written on both sides and the bytes at `b₂ + 4` of the written memory
reading back `p[0]`'s value (`cellValAt`). -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {l : SrcPos} {sp sq : Slot}
    (hlp : look S "p" = some sp) (hlq : look S "q" = some sq) (hspq : sp.b ≠ sq.b) (hlo : LayOK L A tP .ptr)
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4)) {b₁ b₂ : BlockId} {i : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.blk b₁ 0 .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) {len₁ : Nat} {f₁ : Nat → Int} (hA₁ : IntsAt M b₁ 0 4 true len₁ f₁)
    (h₁ : 0 < len₁) (hh : HeapBlock M b₂) (hs : SlotAt M b₂ 4 4 4) (hKb : ¬ K b₂) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign (lidx "q" 1 l) (idx "p" 0 l)) tI .rvalue l)) k A stk M, log))
    (h : ∀ m₀' M₁, FrB heap L (VerifiedCC.Logic.setMem m₀' b₂ 4 (ib (f₁ 0))) A S
        (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))) → HInv M (cells sp.b sq.b b₁ b₂ i) M₁ →
      cellValAt (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))) b₂ 4 4 true 4 = some (wrapInt true 4 (f₁ 0)) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))), log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))), log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr (.mk (.assign (lidx "q" 1 l) (idx "p" 0 l)) tI .rvalue l)) k A stk M, log) := by
  obtain ⟨blk₂, hb₂, hok, hw⟩ := hs
  have ha₂ : M.aliveB b₂ = true := by simp only [Mem.aliveB, hb₂]; exact hok.2.1
  have hs₂ : 0 < M.blockSize b₂ := by simp only [Mem.blockSize, hb₂]; have := hok.2.2.2.1; omega
  obtain ⟨hE, hqv, hv⟩ := storeView (l := l) hF hlp hlq hspq hlo hacc hp hq hne hch hA₁ h₁ ha₂ hs₂
  have hbv : (hview M (cells sp.b sq.b b₁ b₂ i)).blocks b₂ = some (wblk (cells sp.b sq.b b₁ b₂ i) b₂ blk₂) := by
    rw [hview_blocks, hb₂]; rfl
  have hloc : locVal ⟨L, A⟩ (hview M (cells sp.b sq.b b₁ b₂ i)) (lidx "q" 1 l) = some (.blk b₂ 4 .whole) := by
    rw [locVal_deref]
    have := ptrVal_ptrAdd (sz := 4) (k := 1) (i := .mk (.intConst 1) tI .rvalue l) (pt := tP) (cat := .rvalue)
      (l := l) hqv rfl hbv hok.2.1 hok.2.2.1 (Nat.zero_le _) (by decide)
      (by have h8 : 4 + 4 ≤ blk₂.size := hok.2.2.2.1; simp only [wblk]; push_cast; omega)
    simpa using this
  refine reach_vcg_assignHHeapInt hIK hF hE (hfrag_lidx "q" 1 l) hloc rfl
    (by simp [volFree, namedObj, ptrObj]) hacc rfl ⟨blk₂, hb₂, hok, hw⟩ hh (hfrag_idx "p" 0 l) hv hKb hK hI
    fun m₀' M₁ _ _ _ hI₁ _ hF₁ _ hI' => h m₀' M₁ hF₁ hI₁ ?_ hI'
  exact cellValAt_setMem_self ⟨blk₂, by rw [hI₁.blocks]; exact hb₂, hok⟩ _

/-- **`*q = p[0];`**: the store itself commits `q`'s class (no pointer
step); the same continuation at offset `0`. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {l : SrcPos} {sp sq : Slot}
    (hlp : look S "p" = some sp) (hlq : look S "q" = some sq) (hspq : sp.b ≠ sq.b) (hlo : LayOK L A tP .ptr)
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4)) {b₁ b₂ : BlockId} {i : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.blk b₁ 0 .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) {len₁ : Nat} {f₁ : Nat → Int} (hA₁ : IntsAt M b₁ 0 4 true len₁ f₁)
    (h₁ : 0 < len₁) (hh : HeapBlock M b₂) (hs : SlotAt M b₂ 0 4 4) (hKb : ¬ K b₂) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign (lder "q" l) (idx "p" 0 l)) tI .rvalue l)) k A stk M, log))
    (h : ∀ m₀' M₁, FrB heap L (VerifiedCC.Logic.setMem m₀' b₂ 0 (ib (f₁ 0))) A S
        (VerifiedCC.Logic.setMem M₁ b₂ 0 (ib (f₁ 0))) → HInv M (cells sp.b sq.b b₁ b₂ i) M₁ →
      cellValAt (VerifiedCC.Logic.setMem M₁ b₂ 0 (ib (f₁ 0))) b₂ 0 4 true 4 = some (wrapInt true 4 (f₁ 0)) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem M₁ b₂ 0 (ib (f₁ 0))), log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk (VerifiedCC.Logic.setMem M₁ b₂ 0 (ib (f₁ 0))), log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr (.mk (.assign (lder "q" l) (idx "p" 0 l)) tI .rvalue l)) k A stk M, log) := by
  obtain ⟨blk₂, hb₂, hok, hw⟩ := hs
  have ha₂ : M.aliveB b₂ = true := by simp only [Mem.aliveB, hb₂]; exact hok.2.1
  have hs₂ : 0 < M.blockSize b₂ := by simp only [Mem.blockSize, hb₂]; have := hok.2.2.2.1; omega
  obtain ⟨hE, hqv, hv⟩ := storeView (l := l) hF hlp hlq hspq hlo hacc hp hq hne hch hA₁ h₁ ha₂ hs₂
  have hloc : locVal ⟨L, A⟩ (hview M (cells sp.b sq.b b₁ b₂ i)) (lder "q" l) = some (.blk b₂ 0 .whole) := by
    rw [locVal_deref]; exact hqv
  refine reach_vcg_assignHHeapInt hIK hF hE (hfrag_lder "q" l) hloc rfl
    (by simp [volFree, namedObj, ptrObj]) hacc rfl ⟨blk₂, hb₂, hok, hw⟩ hh (hfrag_idx "p" 0 l) hv hKb hK hI
    fun m₀' M₁ _ _ _ hI₁ _ hF₁ _ hI' => h m₀' M₁ hF₁ hI₁ ?_ hI'
  exact cellValAt_setMem_self ⟨blk₂, by rw [hI₁.blocks]; exact hb₂, hok⟩ _

/-- **`*r = 7;`, `r` a pointer local holding an ambiguity already
committed to its upper block**, with no cell (`E = []`): the view locates
`*r` at the pointer itself, whose literal (`litC`) is the start of
`b₂`; the store commits nothing more, and every recorded raw entry of the
frame's entry memory is kept (the rule's exported table). -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {l : SrcPos} {sr : Slot}
    (hlr : look S "r" = some sr) (hlo : LayOK L A tP .ptr)
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4)) {b₁ b₂ : BlockId} {i : Nat}
    (hr : ptrCellAt M sr.b 0 8 = some (.amb b₁ b₂ i .whole)) (hch : M.choiceOf i = some true)
    (hh : HeapBlock M b₂) (hs : SlotAt M b₂ 0 4 4) (hKb : ¬ K b₂) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign (lder "r" l) (.mk (.intConst 7) tI .rvalue l)) tI .rvalue l)) k A stk M, log))
    (h : ∀ m₀' M₁, FrB heap L (VerifiedCC.Logic.setMem m₀' b₂ 0 (ib 7)) A S (VerifiedCC.Logic.setMem M₁ b₂ 0 (ib 7)) →
      (∀ j, (VerifiedCC.Logic.setMem M₁ b₂ 0 (ib 7)).choiceOf j = M.choiceOf j) →
      (∀ j v, m₀.ambChoice j = some v → (VerifiedCC.Logic.setMem M₁ b₂ 0 (ib 7)).ambChoice j = some v) →
      cellValAt (VerifiedCC.Logic.setMem M₁ b₂ 0 (ib 7)) b₂ 0 4 true 4 = some (wrapInt true 4 7) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem M₁ b₂ 0 (ib 7)), log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk (VerifiedCC.Logic.setMem M₁ b₂ 0 (ib 7)), log)) :
    Reach (openLTS L E') I W Q
      (.stmt (.expr (.mk (.assign (lder "r" l) (.mk (.intConst 7) tI .rvalue l)) tI .rvalue l)) k A stk M, log) := by
  have hE : HCells M [] := fun _ hc => by cases hc
  have hloc : locVal ⟨L, A⟩ (hview M []) (lder "r" l) = some (.amb b₁ b₂ i .whole) := by
    rw [locVal_deref]; exact hF.ptrVal_at hlr hlo hr
  have hlit : litC (hview M []) (.amb b₁ b₂ i .whole) = .blk b₂ 0 .whole := by
    simp [litC, hview, writeAll, hch]
  refine reach_vcg_assignHHeapInt hIK hF hE (hfrag_lder "r" l) hloc hlit
    (by simp [volFree, namedObj, ptrObj]) hacc rfl hs hh .intConst rfl hKb hK hI
    fun m₀' M₁ _ _ _ hI₁ hx hF₁ _ hI' => h m₀' M₁ hF₁ (fun j => ?_) (fun j v hv => ?_) ?_ hI'
  · rw [VerifiedCC.Logic.setMem_choiceOf]
    rcases hI₁.choices j with hj | ⟨c, hc, -⟩
    · exact hj
    · cases hc
  · obtain ⟨f, hM₁, -, hf⟩ := hx
    have e : (VerifiedCC.Logic.setMem M₁ b₂ 0 (ib 7)).ambChoice = M₁.ambChoice := by
      unfold VerifiedCC.Logic.setMem; split <;> rfl
    rw [e, hM₁]; exact hf j v hv
  · obtain ⟨blk₂, hb₂, hok, -⟩ := hs
    exact cellValAt_setMem_self ⟨blk₂, by rw [hI₁.blocks]; exact hb₂, hok⟩ _

/-! The two points where the real run commits `q`'s class. -/

/-- **`q + 1` commits `q`'s class**: the pointer step (`Red.ptrAdd`) by a
positive offset, both blocks live and no choice made, returns the block
pointer into the upper block (`Mem.PtrAdd.ambUp`), and its memory
(`Mem.commitAdd`) records the choice. So `q[1] = p[0];` reaches its
store with a literal location, and the store makes no choice. -/
theorem ptrAdd_amb_commits {L : Linked} {A : Act} {M : Mem} {b₁ b₂ : BlockId} {i : Nat}
    (hch : M.choiceOf i = none) (ha₁ : M.aliveB b₁ = true) (ha₂ : M.aliveB b₂ = true) {e j : Ast.Expr}
    {ty : QualType} {f₁ f₂ : Footprint} {r : RExpr} {M' : Mem}
    (hred : Red ⟨L, A⟩ (.op (.ptrAdd e j 4 false) ty [.val (.ptr (.amb b₁ b₂ i .whole)) f₁, .val (.int 1) f₂]) M r M') :
    r = .val (.ptr (.blk b₂ 4 .whole)) (f₁ ++ f₂) ∧ M'.choiceOf i = some true := by
  have hc := PtrTo.choiceOf_commit_self (m := M) (b₁ := b₁) (b₂ := b₂) (s := .whole) hch
  cases hred
  case ptrAdd p' hpa =>
    have hn : M.norm (.amb b₁ b₂ i .whole) = .amb b₁ b₂ i .whole := by simp [Mem.norm, hch, ha₁, ha₂]
    rw [hn] at hpa
    cases hpa with
    | ambUp => exact ⟨rfl, by simpa [Mem.commitAdd] using hc⟩
    | ambDown => simp_all
  case pendLift i' _ _ _ hk =>
    match i', hk with
    | 0, hk => simp at hk
    | 1, hk => simp at hk
  all_goals simp_all [vmStride]

/-- **`*q = p[0];`'s store commits `q`'s class**: the store through the
still-uncommitted ambiguity records the choice (`Mem.Store`, at
`m.commit q true`), and the store cannot be deferred while the choice is
unmade (`Red.defer` asks the location to commit nothing). -/
theorem store_amb_commits {M : Mem} {b₁ b₂ : BlockId} {i : Nat} (hch : M.choiceOf i = none)
    (hne : b₁ ≠ b₂) (hs : SlotAt M b₂ 0 4 4) {w : Val} {b : BlockId} {off : Nat} {M' : Mem}
    (hst : M.Store (.int 4 true) 4 (.amb b₁ b₂ i .whole) w b off M') :
    b = b₂ ∧ off = 0 ∧ M'.choiceOf i = some true := by
  have hP : PtrTo M (.amb b₁ b₂ i .whole) b₂ 0 := .inr ⟨rfl, b₁, i, hne, rfl, hch⟩
  obtain ⟨blk, hb, hok, -⟩ := hs
  have hc := PtrTo.choiceOf_commit_self (b₁ := b₁) (b₂ := b₂) (s := .whole) hch
  obtain ⟨hb', ho', blk', bs, -, -, -, hM⟩ := hP.store_inv (by simp [Mem.aliveB, hb, hok.2.1]) hst
  refine ⟨hb', ho', ?_⟩
  subst hM
  simpa [Mem.choiceOf, Mem.update] using hc

theorem store_amb_not_deferred {L : Linked} {A : Act} {l : SrcPos} {M : Mem} {b₁ b₂ : BlockId} {i : Nat}
    (hch : M.choiceOf i = none) {f₁ f₂ : Footprint} {w : Val} {st : PendStore} {r' : RExpr} {M' : Mem} :
    ¬ Red ⟨L, A⟩ (.op (.assign (lder "q" l) (idx "p" 0 l)) tI [.loc (.amb b₁ b₂ i .whole) f₁, .val w f₂]) M
      (.pend st r') M' := by
  intro h
  cases h with
  | defer _ _ _ _ _ _ _ hc =>
    have := congrArg (fun m : Mem => m.choiceOf i) hc
    simp [Mem.commit, Mem.choiceOf] at this hch
    simp [hch] at this
  | pendLift _ hi =>
    rename_i j _ _
    match j, hi with
    | 0, hi => simp at hi
    | 1, hi => simp at hi

end

/-! ### Across a call: the cells kept (`HCells.call`)

The callee's postcondition on the choices, in the shape of nauty's
callee-post conjunct: each ambiguous pointer argument's identifier is
left undecided or decided up in the return memory `M`, and every
identifier `j` below the entry memory's counter (`j < m.ambNext`) has its
choice in `M` as in `m`, or shares, in `m` (`m.ambRep`), the class of an
argument's identifier. Each cell's `ChoiceOK` at the return memory then
comes from one of two places. A cell whose pointer is passed gets it from
the first conjunct. A cell whose identifier shares no argument
identifier's class in `m` gets it through the frame (the second
conjunct, from the cells' `ChoiceOK` before the call, `HCells.choiceOK`;
its identifier is below the counter, `AmbFresh.below`). A cell sharing
the class of a distinct argument identifier is neither case. -/

/-- The callee's postcondition on the choices. -/
def TcChoices (args : List Val) (m M : Mem) : Prop :=
  (∀ v ∈ args, ∀ b₁ b₂ i s, v = .ptr (.amb b₁ b₂ i s) → M.choiceOf i = none ∨ M.choiceOf i = some true) ∧
  (∀ j, j < m.ambNext → M.choiceOf j = m.choiceOf j ∨
    ∃ v ∈ args, ∃ b₁ b₂ i s, v = .ptr (.amb b₁ b₂ i s) ∧ m.ambRep j = m.ambRep i)

/-- **(a) A passed cell**: its pointer is an argument. -/
example {m M' : Mem} {E : List HCell} {bs : List BlockId} {cs : List PlaceCon} {args : List Val}
    (hE : HCells m E) (hf : VerifiedCC.Logic.Mem.Fresh m) (hK : KeepsOn m M' bs cs)
    (hd : ∀ c ∈ E, c.sb ∉ bs ∧ c.b ∉ bs) (hT : TcChoices args m M') (hpass : ∀ c ∈ E, .ptr c.q ∈ args) :
    HCells M' E :=
  hE.call hf hK hd fun c hc b₁ b₂ i s hq => hT.1 _ (hpass c hc) b₁ b₂ i s (by rw [hq])

/-- **(b) A cell no argument shares a class with**, through the frame. -/
example {m M' : Mem} {E : List HCell} {bs : List BlockId} {cs : List PlaceCon} {args : List Val}
    (hE : HCells m E) (hf : VerifiedCC.Logic.Mem.Fresh m) (hK : KeepsOn m M' bs cs)
    (hd : ∀ c ∈ E, c.sb ∉ bs ∧ c.b ∉ bs) (hT : TcChoices args m M')
    (hA : VerifiedCC.Logic.AmbFresh m)
    (hapart : ∀ c ∈ E, ∀ b₁ b₂ i s, c.q = .amb b₁ b₂ i s → ∀ v ∈ args, ∀ b₁' b₂' i' s',
      v = .ptr (.amb b₁' b₂' i' s') → m.ambRep i ≠ m.ambRep i') :
    HCells M' E := by
  refine hE.call hf hK hd fun c hc b₁ b₂ i s hq => ?_
  have hlt : i < m.ambNext := hA.below b₁ b₂ i (ptrCellAt_held (hE c hc).1 b₁ b₂ i s hq)
  rcases hT.2 i hlt with he | ⟨v, hv, b₁', b₂', i', s', hv', hr⟩
  · rw [he]; exact hE.choiceOK hc b₁ b₂ i s hq
  · exact absurd hr (hapart c hc b₁ b₂ i s hq v hv b₁' b₂' i' s' hv')


/-! ### `*(O + I) = R;` through an uncommitted ambiguity (`reach_vcg_asgIncHDest`) -/

section
variable {L : Linked} {E' : EnvSpec} {I : State × List Event → Prop} {K : BlockId → Prop} {W Q : State × List Event → Prop}
  {log : List Event} {heap : Bool} {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`workperm[nnt++] = i;` with `workperm` an uncommitted ambiguity of
`malloc`'s and a positive step**: after the statement, the ambiguity's
class is committed to its upper block in the memory the frame continues
with (the pointer addition's commit, kept by the store's and by the
writes). -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A Sc M) {S : VerifiedCC.Logic.VCG.IASH} (hS : S.OK L A M)
    {x : String} {s : Slot} (hl : look Sc x = some s) (hlay : s.lay = .int S.n S.s S.al) (hbx : S.bx = s.b)
    (hd : HeapDest m₀ M S.bo) {xs : List (BitVec 8)} (hbs : S.bs = xs.map AByte.int) (hKo : ¬ K S.bo)
    (hK : ∀ b, K b → b < m₀.next) {b₁ b₂ : BlockId} {j : Nat} (hp0 : S.p0 = .amb b₁ b₂ j .whole)
    (hj : M.choiceOf j = none) (hk0 : 0 < S.kk L.target)
    (hI : I (.stmt (.expr S.A) k A stk M, log))
    (h : ∀ M', M'.choiceOf j = some true → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr S.A) k A stk M, log) :=
  reach_vcg_asgIncHDest hIK hF hS hl hlay hbx hd hbs hKo hK hI fun _ _ hI' => h _ (by
    have hC : (S.mC L.target M).choiceOf j = some true := by
      have e : S.mC L.target M = M.commit (.amb b₁ b₂ j .whole) true := by
        simp only [VerifiedCC.Logic.VCG.IASH.mC, Mem.commitAdd, hp0, (show ¬ S.kk L.target = 0 by omega), ↓reduceIte,
          decide_eq_true hk0]
      rw [e]; exact PtrTo.choiceOf_commit_self hj
    have hFc := (HeapFrame.commit (S.mC L.target M) S.r0).choice_some hC
    simp only [VerifiedCC.Logic.setMem_choiceOf, IAS.mS, VerifiedCC.Logic.storeMem_eq_setMem]
    exact hFc) hI'

end

end VerifiedCC.Logic.VCG.Examples.HeapAmbEx
