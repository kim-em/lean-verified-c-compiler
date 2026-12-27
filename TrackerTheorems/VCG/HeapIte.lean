/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapStep
import TrackerTheorems.VCG.FrameObs

/-!
# Statement rules whose condition reads through heap pointers

A condition of the fragment (`HFrag`) reading through the pointer cells
`E` (recover's `if (ptn[i] > level)`) runs to the value the pure layer
gives it in the view (`reach_heap_pureI`), in a real memory that only
commits choices of the cells' classes (`HInv`): the memory with other
choices, `{M with ambChoice := f}`.

The frame `FrB heap L m₀ A S M` holds of it with the entry memory given the
same choices (`Fr.setChoice`), as `Fr.observed` gives the entry memory a
condition's constraints: the chain of scopes asks both ends to have the
same choices (`Keeps.rest`, `Pushed.rest`), and `MemOK` reads choices
only in `AmbFresh.choice`: no identifier not yet issued has one, which a
choice made in the classes of issued identifiers keeps
(`MemOK.choice_fresh`; `HCells.issued`, `FrB.commit`'s premise). The
entry memory has the same blocks and `next`, and its choices are framed
as the memory's are (`HeapFrame m₀ m₀' []`).

* `Keeps.setChoice`, `Pushed.setChoice`, `Chain.setChoice`, `Chain.choice`,
  `MemOK.setChoice`, `Fr.setChoice`, `Fr.commit`, `Fr.heapInv`.
* `reach_heap_test`, and the statement rules `reach_vcg_iteTo`,
  `reach_vcg_whileTo`, `reach_vcg_forTo`.

Not covered yet (`HFrag`): member access and `&` (the next widening),
the decay of an array designated through a dereference (`p[1][0]` with
`int (*p)[2]`), and a pointer loaded through a dereference (`p[0][1]`
with `int **p`). Reads of `malloc`'s blocks are covered: they record
alignment 1 and an aligned address (`BlkAligned`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### The frame with other choices -/

theorem Keeps.setChoice {m M : Mem} (h : Keeps m M) (f : Nat → Option Bool) :
    Keeps { m with ambChoice := f } { M with ambChoice := f } where
  next_le := h.next_le
  old := h.old
  dead := h.dead
  priv := h.priv
  fresh := h.fresh
  clock_le := h.clock_le
  rest := by
    have e := h.rest
    conv => rhs; rw [← e]
  ext := h.ext

theorem Pushed.setChoice {m M : Mem} {k : Nat} (h : Pushed m M k) (f : Nat → Option Bool) :
    Pushed { m with ambChoice := f } { M with ambChoice := f } k where
  next := h.next
  clock := h.clock
  old := h.old
  new := h.new
  rest := by
    have e := h.rest
    conv => rhs; rw [← e]
  ext := h.ext

theorem Keeps.choice {m M : Mem} (h : Keeps m M) : M.ambChoice = m.ambChoice ∧ M.ambRep = m.ambRep :=
  ⟨by rw [← h.rest], by rw [← h.rest]⟩

/-- The same choices at both ends keep a frame's link (`Keeps.setChoice`,
`KeepsH.setChoice`). -/
theorem KeepsB.setChoice : ∀ {heap : Bool} {m M : Mem}, KeepsB heap m M → ∀ (f : Nat → Option Bool),
    KeepsB heap { m with ambChoice := f } { M with ambChoice := f }
  | false, _, _, h, f => Keeps.setChoice h f
  | true, _, _, h, f => KeepsH.setChoice h f

/-- A frame's link keeps the choices and classes. -/
theorem KeepsB.choice : ∀ {heap : Bool} {m M : Mem}, KeepsB heap m M →
    M.ambChoice = m.ambChoice ∧ M.ambRep = m.ambRep
  | false, _, _, h => Keeps.choice h
  | true, _, _, h => KeepsH.choice h

/-- **The same choices at both ends keep a chain of scopes.** -/
theorem ChainB.setChoice {heap : Bool} {m M : Mem} {sc : List (BlockId × Nat)} (h : ChainB heap m sc M) (f : Nat → Option Bool) :
    ChainB heap { m with ambChoice := f } sc { M with ambChoice := f } := by
  induction h with
  | top hk => exact .top (KeepsB.setChoice hk f)
  | @push _ P _ _ _ _ hk hp ha _ ih =>
    exact ChainB.push (P := { P with ambChoice := f }) (KeepsB.setChoice hk f) (Pushed.setChoice hp f) ha ih

/-- The ends of a chain of scopes have the same choices and classes. -/
theorem ChainB.choice {heap : Bool} {m M : Mem} {sc : List (BlockId × Nat)} (h : ChainB heap m sc M) :
    M.ambChoice = m.ambChoice ∧ M.ambRep = m.ambRep := by
  induction h with
  | top hk => exact KeepsB.choice hk
  | push hk hp _ _ ih =>
    obtain ⟨h₁, h₂⟩ := KeepsB.choice hk
    exact ⟨by rw [ih.1, ← h₁, ← hp.rest], by rw [ih.2, ← h₂, ← hp.rest]⟩

/-- Nothing in `MemOK` reads choices but `AmbFresh.choice`: no
identifier not yet issued has one (`hf`). -/
theorem _root_.VerifiedCC.Logic.MemOK.setChoice {M : Mem} (h : MemOK M) (f : Nat → Option Bool)
    (hf : ∀ k, M.ambNext ≤ k → f (M.ambRep k) = none) : MemOK { M with ambChoice := f } :=
  ⟨⟨h.minv.bounded, h.minv.died, h.minv.consistent⟩, h.clocked, h.cons, h.exposed, h.words, h.frags,
    ⟨h.ambFresh.rep, h.ambFresh.below, h.ambFresh.pairs, hf⟩, h.ambAdj, h.noEmptyExposed⟩

/-- A choice made only in the classes of issued identifiers leaves the
later ones without one (`AmbFresh.rep`, `AmbFresh.choice`). -/
theorem _root_.VerifiedCC.Logic.MemOK.choice_fresh {M : Mem} (h : MemOK M) {f : Nat → Option Bool}
    (hf : ∀ k, f (M.ambRep k) = M.choiceOf k ∨ ∃ i, i < M.ambNext ∧ M.ambRep k = M.ambRep i) :
    ∀ k, M.ambNext ≤ k → f (M.ambRep k) = none := by
  intro k hk
  rcases hf k with e | ⟨i, hi, hr⟩
  · rw [e]; exact h.ambFresh.choice k hk
  · exact absurd hr.symm (h.ambFresh.rep k hk i (by omega))

/-- A cell of a heap view that holds an ambiguity holds an issued
identifier (`ptrCellAt_held`, `AmbFresh.below`). -/
theorem HCells.issued {M : Mem} {E : List HCell} (h : MemOK M) (hE : HCells M E) {c : HCell} (hc : c ∈ E)
    {b₁ b₂ : BlockId} {i : Nat} {s : PtrSub} (hq : c.q = .amb b₁ b₂ i s) : i < M.ambNext :=
  h.ambFresh.below _ _ _ (ptrCellAt_held (hE c hc).1 _ _ _ _ hq)

section
variable {L : Linked} {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- **The frame with other choices** (module documentation), for an `f`
that chooses for no identifier not yet issued (`hf`, `AmbFresh.choice`):
nothing else in `MemOK` or `Fr` reads choices; if `MInv` ever ties
choices to constraints, this is the lemma that breaks. -/
theorem FrB.setChoice (hF : FrB heap L m₀ A S M) (f : Nat → Option Bool)
    (hf : ∀ k, M.ambNext ≤ k → f (M.ambRep k) = none) :
    FrB heap L { m₀ with ambChoice := f } A S { M with ambChoice := f } :=
  ⟨⟨hF.base.ok.setChoice f hf, hF.base.chain.setChoice f, fun s hs => by
      have h := hF.base.slots s hs
      exact ⟨h.loc, h.vol, h.val.of_blocks rfl⟩, hF.base.live, hF.base.nodup⟩, hF.within⟩

/-- The entry memory and the memory have the same choices and classes. -/
theorem FrB.choice (hF : FrB heap L m₀ A S M) : M.ambChoice = m₀.ambChoice ∧ M.ambRep = m₀.ambRep :=
  hF.base.chain.choice

/-- **The frame after a commit**, made at both ends, of a pointer that,
if it is an ambiguity, has an issued identifier (`hiss`; a block or
address pointer, null included, commits nothing). -/
theorem FrB.commit (hF : FrB heap L m₀ A S M) (q : Ptr) (s : Bool)
    (hiss : ∀ b₁ b₂ i sb, q = .amb b₁ b₂ i sb → i < M.ambNext) : FrB heap L (m₀.commit q s) A S (M.commit q s) := by
  obtain ⟨hc, hr⟩ := hF.choice
  have e₀ := commit_eq m₀ q s
  have e := commit_eq M q s
  have hq : (M.commit q s).ambChoice = (m₀.commit q s).ambChoice := by
    clear hiss
    cases q
    all_goals try simp only [Mem.commit, Mem.choiceOf, hc, hr]
    all_goals first | exact hc | (simp only [apply_ite Mem.ambChoice]; split <;> simp_all)
  have hf : ∀ k, M.ambNext ≤ k → (M.commit q s).ambChoice (M.ambRep k) = none := by
    clear hq e e₀
    refine hF.base.ok.choice_fresh fun k => ?_
    cases q with
    | amb b₁ b₂ i sb =>
      by_cases hk : M.ambRep k = M.ambRep i
      · exact .inr ⟨i, hiss b₁ b₂ i sb rfl, hk⟩
      · refine .inl ?_
        simp only [Mem.choiceOf]
        by_cases hn : M.ambChoice (M.ambRep i) = none
        · simp only [Mem.commit, Mem.choiceOf, hn, if_true, hk, if_false]
        · simp only [Mem.commit, Mem.choiceOf, hn, if_false]
    | _ => exact .inl rfl
  rw [e₀, e, hq]
  exact hF.setChoice _ (hq ▸ hf)

/-- **The frame after a heap condition**: in a real memory of the run
(the memory with its choices replaced by some `f`), the entry memory with
its choices replaced by the same `f`, framed as the memory is; both
equations are returned, so every other field of the entry memory (its
counter, its call record) is as it was. -/
theorem FrB.heapInv (hF : FrB heap L m₀ A S M) {E : List HCell} (hE : HCells M E) {M' : Mem} (hI : HInv M E M') :
    ∃ m₀', FrB heap L m₀' A S M' ∧ HeapFrame m₀ m₀' [] ∧ m₀'.next = m₀.next ∧
      ∃ f, M' = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f } := by
  have hch := hI.choices
  obtain ⟨f, rfl⟩ := hI.eq
  obtain ⟨hc, hr⟩ := hF.choice
  have hfr := hI.frame
  have hf : ∀ k, M.ambNext ≤ k → f (M.ambRep k) = none := hF.base.ok.choice_fresh fun k => by
    rcases hch k with e | ⟨c, hc', b₁, b₂, i, sb, hq, hk⟩
    · exact .inl e
    · exact .inr ⟨i, HCells.issued hF.base.ok hE hc' hq, hk⟩
  refine ⟨_, hF.setChoice f hf, ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun i => ?_⟩, rfl, f, rfl, rfl⟩
  have h := hfr.choice i
  simp only [Mem.choiceOf, hc, hr] at h
  simpa [Mem.choiceOf] using h

end

/-! ### Reads of the view, forward -/

/-- **Cells that overlap are one**: same place, same literal. -/
def HDisj (E : List HCell) : Prop :=
  ∀ c ∈ E, ∀ d ∈ E, c.sb = d.sb → c.so < d.so + 8 → d.so < c.so + 8 → c.so = d.so ∧ c.lit = d.lit

/-- The bytes of a pointer cell. -/
theorem cell_byte {m : Mem} {b : BlockId} {o al : Nat} {p : Ptr} (h : ptrCellAt m b o al = some p)
    {blk : Block} (hb : m.blocks b = some blk) {k : Nat} (hk : k < 8) : blk.contents (o + k) = .frag p k := by
  obtain ⟨blk₂, hb₂, -, hw⟩ := ptrCellAt_some h
  rw [hb] at hb₂; cases hb₂
  have := congrArg (fun l => l[k]?) (wholePtr_eq hw)
  simpa [Mem.getBytes, hk] using this

/-- **An integer read of `m` is the same read in the view**: the view
rewrites only bytes of the cells, which hold pointer fragments. -/
theorem cellValAt_to_hview {m : Mem} {E : List HCell} (hE : ∀ c ∈ E, ptrCellAt m c.sb c.so 8 = some c.q)
    {x : BlockId} {o n : Nat} {s : Bool} {al : Nat} {v : Int}
    (h : cellValAt m x o n s al = some v) : cellValAt (hview m E) x o n s al = some v := by
  obtain ⟨blk, ints, hb, hok, hints, rfl⟩ := cellValAt_some h
  have heq : Mem.getBytes (wblk E x blk) o n = Mem.getBytes blk o n := by
    rw [getBytes_wblk]
    apply List.map_congr_left
    intro i hi
    rcases wb_cases E x (o + i) (blk.contents (o + i)) with ⟨-, he⟩ | ⟨c, hc, ⟨rfl, h1, h2⟩, -⟩
    · exact he
    · exfalso
      have hbyte := cell_byte (hE c hc) hb (k := o + i - c.so) (by omega)
      rw [Nat.add_sub_cancel' h1] at hbyte
      obtain ⟨y, hy⟩ := intsOf_mem hints (blk.contents (o + i))
        (List.mem_map.mpr ⟨i, by simpa using hi, rfl⟩)
      rw [hbyte] at hy; cases hy
  simp only [cellValAt, hview_blocks, hb, Option.map_some, readOK_wblk.mpr hok, ↓reduceIte, heq, hints]

theorem hview_next (m : Mem) (E : List HCell) : (hview m E).next = m.next := by
  unfold hview; rw [writeAll_eq]; obtain ⟨f, hf⟩ := commitAll_eq m E; rw [hf]

theorem cellOK_wblk {E : List HCell} {x : BlockId} {blk : Block} {n al : Nat} :
    CellOK (wblk E x blk) n al ↔ CellOK blk n al := by
  simp [CellOK, VerifiedCC.Logic.BlkAligned, wblk, blockVolFree, blockConstFree]

/-- **An offset-0 integer read is the same in the view.** -/
theorem cellVal_to_hview {m : Mem} {E : List HCell} (hE : ∀ c ∈ E, ptrCellAt m c.sb c.so 8 = some c.q)
    {x : BlockId} {n : Nat} {s : Bool} {al : Nat} {v : Int}
    (h : cellVal m x n s al = some v) : cellVal (hview m E) x n s al = some v := by
  have h' := cellValAt_to_hview hE (cellValAt_of_cellVal h)
  obtain ⟨blk, -, hb, hok, -⟩ := cellVal_some h
  unfold cellValAt at h'
  unfold cellVal
  rw [hview_blocks, hb] at h' ⊢
  dsimp only [Option.map] at h' ⊢
  have hr : ReadOK (wblk E x blk) 0 n al := by
    by_cases hr : ReadOK (wblk E x blk) 0 n al
    · exact hr
    · simp [hr] at h'
  have hok' : CellOK (wblk E x blk) n al := cellOK_wblk.mpr hok
  simp only [hr, hok', ↓reduceIte] at h' ⊢
  exact h'

/-- **A variable's integer read is the same in the view.** -/
theorem readVal_to_hview {m : Mem} {E : List HCell} (hE : ∀ c ∈ E, ptrCellAt m c.sb c.so 8 = some c.q)
    {X : Ctx} {r : VarRef} {t : QualType} {v : Int} (h : readVal X m r t = some v) :
    readVal X (hview m E) r t = some v := by
  unfold readVal at h ⊢
  split at h
  · rename_i hc
    simp only [hc, ↓reduceIte]
    split at h
    · exact cellVal_to_hview hE h
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- **A cell reads its literal in the view.** -/
theorem ptrCellAt_hview_lit {m : Mem} {E : List HCell} (hD : HDisj E) {c : HCell} (hc : c ∈ E) {al : Nat}
    (h : ptrCellAt m c.sb c.so al = some c.q) : ptrCellAt (hview m E) c.sb c.so al = some c.lit := by
  obtain ⟨blk, hb, hok, -⟩ := ptrCellAt_some h
  have hbs : Mem.getBytes (wblk E c.sb blk) c.so 8 = (List.range 8).map (fun i => (.frag c.lit i : AByte)) := by
    rw [getBytes_wblk]
    apply List.map_congr_left
    intro i hi
    have hi8 : i < 8 := by simpa using hi
    rcases wb_cases E c.sb (c.so + i) (blk.contents (c.so + i)) with ⟨hn, -⟩ | ⟨d, hd, ⟨hsb, h1, h2⟩, he⟩
    · exact absurd ⟨rfl, by omega, by omega⟩ (hn c hc)
    · obtain ⟨hso, hlit⟩ := hD c hc d hd hsb (by omega) (by omega)
      rw [he, ← hlit, ← hso]; simp
  simp only [ptrCellAt, hview_blocks, hb, Option.map_some, readOK_wblk.mpr hok, ↓reduceIte, hbs]
  simp [Mem.wholePtr, List.range_succ]

section
variable {L : Linked} {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- **A pointer slot's variable reads, in any memory, the pointer its
cell holds there** (as `Fr.ptrVal`, for the view). -/
theorem FrB.ptrVal_at (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) {t t' : QualType}
    (hlo : LayOK L A t .ptr) {l₁ l₂ : SrcPos} {f₁ f₂ : Bool} {rp : List ConvKind} {c : ValueCat}
    {V : Mem} {p : Ptr} (hp : ptrCellAt V s.b 0 8 = some p) :
    VerifiedCC.Logic.ptrVal ⟨L, A⟩ V (.mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l₁) f₁ f₂ rp) t' c l₂) =
      some p := by
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have h := hF.base.slots s hs
  simp [VerifiedCC.Logic.ptrVal, readPtr, hlo.1, h.vol, refBlock, h.loc, hlo.2, hp]

end

/-! ### Tests and statement rules -/

section
variable {L : Linked} {heap : Bool} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}

/-- **A heap condition's test**: from a state whose only successor
evaluates `e`, to the value's only successor `s' M'`, in a real memory of
the run. -/
theorem reach_heap_test (hIK : IKeep I K) {e : Ast.Expr} {cn : ExprCont} {k : Cont} {a : Act} {stk : List Frame}
    {M : Mem} {s : State} {s' : Mem → State} {x : Int} (hc : NotAsm cn) {E : List HCell} (hE : HCells M E)
    (hf : HFrag e) (hv : pureVal ⟨L, a⟩ (hview M E) e = some x)
    (h₀ : Only L E' log s (.expr (.src e) cn k a stk M)) (hs : memOf s = some M)
    (hV : ∀ fp M', Only L E' log (.expr (.val (.int x) fp) cn k a stk M') (s' M'))
    (h₁ : ∀ M', memOf (s' M') = some M') (hI : I (s, log))
    (hk : ∀ M', HInv M E M' → I (s' M', log) → Reach (openLTS L E') I W Q (s' M', log)) :
    Reach (openLTS L E') I W Q (s, log) := by
  refine Only.reachSame hIK h₀ hs rfl hI fun hI₀ => reach_heap_pureI hIK hc hE hf hv hI₀ ?_
  intro M' fp hI' _ hI₁
  exact Only.reachSame hIK (hV fp M') rfl (h₁ M') hI₁ (hk M' hI')

variable {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`if (c) t else f`** with `c` reading through the heap pointer cells
`E` (recover's `if (ptn[i] > level)`): the frame, the memory's frame and
the cells carried to the branch taken. -/
theorem reach_vcg_iteTo (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {cnd : Ast.Expr} {t f : Stmt} {E : List HCell}
    (hE : HCells M E) (hf : HFrag cnd) {x : Int} (hv : pureVal ⟨L, A⟩ (hview M E) cnd = some x)
    (hI : I (.stmt (.ite cnd t f) k A stk M, log))
    (h : ∀ m₀' M', FrB heap L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f }) → ChoicesFromL M M' E → HCells M' E →
      I (.stmt (if x ≠ 0 then t else f) k A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt (if x ≠ 0 then t else f) k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite cnd t f) k A stk M, log) := by
  refine reach_heap_test hIK (s' := fun M' => .stmt (if x ≠ 0 then t else f) k A stk M') notAsm_ite hE hf hv
    ⟨.iteS, by intro l s hs; cases hs <;> simp_all⟩ rfl (fun _ _ => only_iteV) (fun _ => rfl) hI ?_
  intro M' hI' hI''
  obtain ⟨m₀', hF', hm, hn, hq⟩ := hF.heapInv hE hI'
  exact h m₀' M' hF' hm hn hI'.frame hI'.blocks hq hI'.choices (hI'.cells hE) hI''

/-- **A `while` loop's test** with the condition reading through the heap
pointer cells `E`. -/
theorem reach_vcg_whileTo (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {cnd : Ast.Expr} {body : Stmt} {E : List HCell}
    (hE : HCells M E) (hf : HFrag cnd) {x : Int} (hv : pureVal ⟨L, A⟩ (hview M E) cnd = some x)
    (hI : I (.stmt (.while cnd body) k A stk M, log))
    (ht : ∀ m₀' M', FrB heap L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f }) → ChoicesFromL M M' E → HCells M' E → x ≠ 0 →
      I (.stmt body (.loopWhile cnd body k) A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt body (.loopWhile cnd body k) A stk M', log))
    (hf' : ∀ m₀' M', FrB heap L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f }) → ChoicesFromL M M' E → HCells M' E → x = 0 →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E') I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.while cnd body) k A stk M, log) := by
  refine reach_heap_test hIK
    (s' := fun M' => if x ≠ 0 then .stmt body (.loopWhile cnd body k) A stk M' else .stmt .null k A stk M')
    notAsm_whileCond hE hf hv only_whileS rfl (fun _ _ => only_whileV) (fun _ => by split <;> rfl) hI ?_
  intro M' hI' hI''
  obtain ⟨m₀', hF', hm, hn, hq⟩ := hF.heapInv hE hI'
  by_cases hx : x = 0
  · simp only [hx, ne_eq, not_true_eq_false, ↓reduceIte] at hI'' ⊢
    exact hf' m₀' M' hF' hm hn hI'.frame hI'.blocks hq hI'.choices (hI'.cells hE) hx hI''
  · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte] at hI'' ⊢
    exact ht m₀' M' hF' hm hn hI'.frame hI'.blocks hq hI'.choices (hI'.cells hE) hx hI''

/-- **A `for` loop's test** with the condition reading through the heap
pointer cells `E`. -/
theorem reach_vcg_forTo (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {cnd : Ast.Expr} {st : Option Ast.Expr}
    {body : Stmt} {i : ForInit} {E : List HCell}
    (hE : HCells M E) (hf : HFrag cnd) {x : Int} (hv : pureVal ⟨L, A⟩ (hview M E) cnd = some x)
    (hI : I (.stmt (.for (some cnd) st body i) k A stk M, log))
    (ht : ∀ m₀' M', FrB heap L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f }) → ChoicesFromL M M' E → HCells M' E → x ≠ 0 →
      I (.stmt body (.loopFor (some cnd) st body i k) A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt body (.loopFor (some cnd) st body i k) A stk M', log))
    (hf' : ∀ m₀' M', FrB heap L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f }) → ChoicesFromL M M' E → HCells M' E → x = 0 →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E') I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.for (some cnd) st body i) k A stk M, log) := by
  refine reach_heap_test hIK
    (s' := fun M' => if x ≠ 0 then .stmt body (.loopFor (some cnd) st body i k) A stk M' else .stmt .null k A stk M')
    notAsm_forCond hE hf hv only_forS rfl (fun _ _ => only_forV) (fun _ => by split <;> rfl) hI ?_
  intro M' hI' hI''
  obtain ⟨m₀', hF', hm, hn, hq⟩ := hF.heapInv hE hI'
  by_cases hx : x = 0
  · simp only [hx, ne_eq, not_true_eq_false, ↓reduceIte] at hI'' ⊢
    exact hf' m₀' M' hF' hm hn hI'.frame hI'.blocks hq hI'.choices (hI'.cells hE) hx hI''
  · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte] at hI'' ⊢
    exact ht m₀' M' hF' hm hn hI'.frame hI'.blocks hq hI'.choices (hI'.cells hE) hx hI''

end

end VerifiedCC.Logic.VCG
