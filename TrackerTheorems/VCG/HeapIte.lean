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

The frame `Fr L m₀ A S M` holds of it with the entry memory given the
same choices (`Fr.setChoice`), as `Fr.observed` gives the entry memory a
condition's constraints: the chain of scopes asks both ends to have the
same choices (`Keeps.rest`, `Pushed.rest`), and nothing in `MemOK` reads
choices. The entry memory has the same blocks and `next`, and its
choices are framed as the memory's are (`HeapFrame m₀ m₀' []`).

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

/-- **The same choices at both ends keep a chain of scopes.** -/
theorem Chain.setChoice {m M : Mem} {sc : List (BlockId × Nat)} (h : Chain m sc M) (f : Nat → Option Bool) :
    Chain { m with ambChoice := f } sc { M with ambChoice := f } := by
  induction h with
  | top hk => exact .top (Keeps.setChoice hk f)
  | @push _ P _ _ _ _ hk hp ha _ ih =>
    exact Chain.push (P := { P with ambChoice := f }) (Keeps.setChoice hk f) (Pushed.setChoice hp f) ha ih

/-- The ends of a chain of scopes have the same choices and classes. -/
theorem Chain.choice {m M : Mem} {sc : List (BlockId × Nat)} (h : Chain m sc M) :
    M.ambChoice = m.ambChoice ∧ M.ambRep = m.ambRep := by
  induction h with
  | top hk => exact ⟨by rw [← hk.rest], by rw [← hk.rest]⟩
  | push hk hp _ _ ih => exact ⟨by rw [ih.1, ← hk.rest, ← hp.rest], by rw [ih.2, ← hk.rest, ← hp.rest]⟩

/-- Nothing in `MemOK` reads choices. -/
theorem _root_.VerifiedCC.Logic.MemOK.setChoice {M : Mem} (h : MemOK M) (f : Nat → Option Bool) : MemOK { M with ambChoice := f } :=
  ⟨⟨h.minv.bounded, h.minv.died, h.minv.consistent⟩, h.clocked, h.cons, h.exposed, h.words, h.frags⟩

section
variable {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- **The frame with other choices** (module documentation). It holds for
any `f` only because nothing in `MemOK` or `Fr` reads choices; if `MInv`
ever ties choices to constraints, this is the lemma that breaks. -/
theorem Fr.setChoice (hF : Fr L m₀ A S M) (f : Nat → Option Bool) :
    Fr L { m₀ with ambChoice := f } A S { M with ambChoice := f } :=
  ⟨⟨hF.base.ok.setChoice f, hF.base.chain.setChoice f, fun s hs => by
      have h := hF.base.slots s hs
      exact ⟨h.loc, h.vol, h.val.of_blocks rfl⟩, hF.base.live, hF.base.nodup⟩, hF.within⟩

/-- The entry memory and the memory have the same choices and classes. -/
theorem Fr.choice (hF : Fr L m₀ A S M) : M.ambChoice = m₀.ambChoice ∧ M.ambRep = m₀.ambRep :=
  hF.base.chain.choice

/-- **The frame after a commit**, made at both ends. -/
theorem Fr.commit (hF : Fr L m₀ A S M) (q : Ptr) (s : Bool) : Fr L (m₀.commit q s) A S (M.commit q s) := by
  obtain ⟨hc, hr⟩ := hF.choice
  have e₀ := commit_eq m₀ q s
  have e := commit_eq M q s
  have hq : (M.commit q s).ambChoice = (m₀.commit q s).ambChoice := by
    cases q
    all_goals try simp only [Mem.commit, Mem.choiceOf, hc, hr]
    all_goals first | exact hc | (simp only [apply_ite Mem.ambChoice]; split <;> simp_all)
  rw [e₀, e, hq]
  exact hF.setChoice _

/-- **The frame after a heap condition**: in a real memory of the run,
the entry memory with the same choices, framed as the memory is. -/
theorem Fr.heapInv (hF : Fr L m₀ A S M) {E : List HCell} {M' : Mem} (hI : HInv M E M') :
    ∃ m₀', Fr L m₀' A S M' ∧ HeapFrame m₀ m₀' [] ∧ m₀'.next = m₀.next := by
  obtain ⟨f, rfl⟩ := hI.eq
  obtain ⟨hc, hr⟩ := hF.choice
  have hfr := hI.frame
  refine ⟨_, hF.setChoice f, ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun i => ?_⟩, rfl⟩
  have h := hfr.choice i
  simp only [Mem.choiceOf, hc, hr] at h
  simpa [Mem.choiceOf] using h

end

/-! ### Tests and statement rules -/

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}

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
theorem reach_vcg_iteTo (hIK : IKeep I K) (hF : Fr L m₀ A S M) {cnd : Ast.Expr} {t f : Stmt} {E : List HCell}
    (hE : HCells M E) (hf : HFrag cnd) {x : Int} (hv : pureVal ⟨L, A⟩ (hview M E) cnd = some x)
    (hI : I (.stmt (.ite cnd t f) k A stk M, log))
    (h : ∀ m₀' M', Fr L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f }) → ChoicesFromL M M' E → HCells M' E →
      I (.stmt (if x ≠ 0 then t else f) k A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt (if x ≠ 0 then t else f) k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite cnd t f) k A stk M, log) := by
  refine reach_heap_test hIK (s' := fun M' => .stmt (if x ≠ 0 then t else f) k A stk M') notAsm_ite hE hf hv
    ⟨.iteS, by intro l s hs; cases hs <;> simp_all⟩ rfl (fun _ _ => only_iteV) (fun _ => rfl) hI ?_
  intro M' hI' hI''
  obtain ⟨m₀', hF', hm, hn⟩ := hF.heapInv hI'
  exact h m₀' M' hF' hm hn hI'.frame hI'.blocks hI'.eq hI'.choices (hI'.cells hE) hI''

/-- **A `while` loop's test** with the condition reading through the heap
pointer cells `E`. -/
theorem reach_vcg_whileTo (hIK : IKeep I K) (hF : Fr L m₀ A S M) {cnd : Ast.Expr} {body : Stmt} {E : List HCell}
    (hE : HCells M E) (hf : HFrag cnd) {x : Int} (hv : pureVal ⟨L, A⟩ (hview M E) cnd = some x)
    (hI : I (.stmt (.while cnd body) k A stk M, log))
    (ht : ∀ m₀' M', Fr L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f }) → ChoicesFromL M M' E → HCells M' E → x ≠ 0 →
      I (.stmt body (.loopWhile cnd body k) A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt body (.loopWhile cnd body k) A stk M', log))
    (hf' : ∀ m₀' M', Fr L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f }) → ChoicesFromL M M' E → HCells M' E → x = 0 →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E') I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.while cnd body) k A stk M, log) := by
  refine reach_heap_test hIK
    (s' := fun M' => if x ≠ 0 then .stmt body (.loopWhile cnd body k) A stk M' else .stmt .null k A stk M')
    notAsm_whileCond hE hf hv only_whileS rfl (fun _ _ => only_whileV) (fun _ => by split <;> rfl) hI ?_
  intro M' hI' hI''
  obtain ⟨m₀', hF', hm, hn⟩ := hF.heapInv hI'
  by_cases hx : x = 0
  · simp only [hx, ne_eq, not_true_eq_false, ↓reduceIte] at hI'' ⊢
    exact hf' m₀' M' hF' hm hn hI'.frame hI'.blocks hI'.eq hI'.choices (hI'.cells hE) hx hI''
  · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte] at hI'' ⊢
    exact ht m₀' M' hF' hm hn hI'.frame hI'.blocks hI'.eq hI'.choices (hI'.cells hE) hx hI''

/-- **A `for` loop's test** with the condition reading through the heap
pointer cells `E`. -/
theorem reach_vcg_forTo (hIK : IKeep I K) (hF : Fr L m₀ A S M) {cnd : Ast.Expr} {st : Option Ast.Expr}
    {body : Stmt} {i : ForInit} {E : List HCell}
    (hE : HCells M E) (hf : HFrag cnd) {x : Int} (hv : pureVal ⟨L, A⟩ (hview M E) cnd = some x)
    (hI : I (.stmt (.for (some cnd) st body i) k A stk M, log))
    (ht : ∀ m₀' M', Fr L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f }) → ChoicesFromL M M' E → HCells M' E → x ≠ 0 →
      I (.stmt body (.loopFor (some cnd) st body i k) A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt body (.loopFor (some cnd) st body i k) A stk M', log))
    (hf' : ∀ m₀' M', Fr L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f }) → ChoicesFromL M M' E → HCells M' E → x = 0 →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E') I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.for (some cnd) st body i) k A stk M, log) := by
  refine reach_heap_test hIK
    (s' := fun M' => if x ≠ 0 then .stmt body (.loopFor (some cnd) st body i k) A stk M' else .stmt .null k A stk M')
    notAsm_forCond hE hf hv only_forS rfl (fun _ _ => only_forV) (fun _ => by split <;> rfl) hI ?_
  intro M' hI' hI''
  obtain ⟨m₀', hF', hm, hn⟩ := hF.heapInv hI'
  by_cases hx : x = 0
  · simp only [hx, ne_eq, not_true_eq_false, ↓reduceIte] at hI'' ⊢
    exact hf' m₀' M' hF' hm hn hI'.frame hI'.blocks hI'.eq hI'.choices (hI'.cells hE) hx hI''
  · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte] at hI'' ⊢
    exact ht m₀' M' hF' hm hn hI'.frame hI'.blocks hI'.eq hI'.choices (hI'.cells hE) hx hI''

end

end VerifiedCC.Logic.VCG
