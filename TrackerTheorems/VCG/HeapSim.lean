/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapView
import TrackerTheorems.Logic.KeepsOn

/-!
# The real run against the view's

A real run of an expression of the fragment (`HFrag`) against the run of
the pure layer in the view (`hview`): related trees (`RRel`), and the
invariant of the real memories along it (`HInv`): the entry memory with
another choice table, whose choices read through the classes differ only
by new `true` choices in the cells' classes, and whose recorded raw
entries are kept. (The commit steps themselves are `MStep`'s.) Across a
call, the cells are kept by `HCells.call`.
-/
open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

namespace VerifiedCC.Logic.VCG

/-- **The cells of `E` in `m`**: each holds its pointer, which points
to its live block, short of one past the end. -/
def HCells (m : Mem) (E : List HCell) : Prop :=
  ∀ c ∈ E, ptrCellAt m c.sb c.so 8 = some c.q ∧ PtrTo m c.q c.b c.off ∧ m.aliveB c.b = true ∧
    c.off < m.blockSize c.b

/-- **The choices `M` changed are all in the classes of `E`'s pointers.** -/
def ChoicesFromL (m M : Mem) (E : List HCell) : Prop :=
  ∀ j, M.choiceOf j = m.choiceOf j ∨ ∃ c ∈ E, ∃ b₁ b₂ i s, c.q = .amb b₁ b₂ i s ∧ m.ambRep j = m.ambRep i

/-- **No choice of `m` is undone in `m'`**: index by index of the raw
table `ambChoice` (not through the classes, `choiceOf`), a recorded
choice stays. -/
def ChoiceMono (m m' : Mem) : Prop := ∀ i v, m.ambChoice i = some v → m'.ambChoice i = some v

theorem ChoiceMono.refl (m : Mem) : ChoiceMono m m := fun _ _ h => h

theorem ChoiceMono.trans {m₁ m₂ m₃ : Mem} (h₁ : ChoiceMono m₁ m₂) (h₂ : ChoiceMono m₂ m₃) : ChoiceMono m₁ m₃ :=
  fun i v h => h₂ i v (h₁ i v h)

/-- A commit records a choice only in a class with none. -/
theorem ChoiceMono.commit (m : Mem) (q : Ptr) (s : Bool) : ChoiceMono m (m.commit q s) := by
  intro j v h
  cases q with
  | amb b₁ b₂ i t =>
    simp only [Mem.commit]
    split
    · rename_i hn
      simp only [Mem.choiceOf] at hn
      have hj : j ≠ m.ambRep i := by rintro rfl; rw [hn] at h; cases h
      simp [hj, h]
    · exact h
  | _ => exact h

/-- **A real memory of the run**: the invariant the run of an expression
of the fragment keeps from its entry memory `m₀` (each step commits at
most a cell's pointer, `MStep`). It does not say the memory was reached
by such commits; it guarantees: `m` is `m₀` with another choice table;
the choices seen through the classes (`choiceOf`) differ from `m₀`'s
only by new `true` choices (`frame`), all in `E`'s classes (`choices`);
and no raw entry of `m₀`'s table is changed (`mono`). -/
structure HInv (m₀ : Mem) (E : List HCell) (m : Mem) : Prop where
  eq : ∃ f, m = { m₀ with ambChoice := f }
  frame : HeapFrame m₀ m []
  choices : ChoicesFromL m₀ m E
  mono : ChoiceMono m₀ m

namespace HInv
variable {m₀ m : Mem} {E : List HCell}

theorem refl (m₀ : Mem) (E : List HCell) : HInv m₀ E m₀ :=
  ⟨⟨m₀.ambChoice, rfl⟩, .refl _, fun _ => .inl rfl, .refl m₀⟩

theorem blocks (h : HInv m₀ E m) : m.blocks = m₀.blocks := by
  obtain ⟨f, rfl⟩ := h.eq; rfl

theorem next (h : HInv m₀ E m) : m.next = m₀.next := by
  obtain ⟨f, rfl⟩ := h.eq; rfl

theorem rep (h : HInv m₀ E m) : m.ambRep = m₀.ambRep := by
  obtain ⟨f, rfl⟩ := h.eq; rfl

theorem cells (h : HInv m₀ E m) (hE : HCells m₀ E) : HCells m E := by
  intro c hc
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hE c hc
  refine ⟨?_, h₂.heapFrame h.frame h₄, by rw [h.frame.alive]; exact h₃, by rw [h.frame.size]; exact h₄⟩
  simp only [ptrCellAt, h.blocks]; exact h₁

theorem commit (h : HInv m₀ E m) {c : HCell} (hc : c ∈ E) : HInv m₀ E (m.commit c.q true) := by
  refine ⟨?_, ?_, ?_, h.mono.trans (.commit m c.q true)⟩
  · obtain ⟨f, rfl⟩ := h.eq
    exact ⟨_, commit_eq _ _ _⟩
  · exact h.frame.trans (.commit m c.q)
  · intro j
    rcases ChoicesFrom.commit m c.q true j with e | ⟨b₁, b₂, i, s, hq, hj⟩
    · rcases h.choices j with e' | h'
      · exact .inl (e.trans e')
      · exact .inr h'
    · exact .inr ⟨c, hc, b₁, b₂, i, s, hq, by rw [h.rep] at hj; exact hj⟩

end HInv

/-! ### Across a call -/

/-- **A cell's class is undecided or decided up** in `M`: the choice a
cell's ambiguous pointer needs for the cell to keep pointing at its
upper block. -/
def ChoiceOK (M : Mem) (c : HCell) : Prop :=
  ∀ b₁ b₂ i s, c.q = .amb b₁ b₂ i s → M.choiceOf i = none ∨ M.choiceOf i = some true

/-- An ambiguity that points at a block short of its end
(`off < m.blockSize b`) points at its upper block, at offset `0`, and is
uncommitted only if its blocks differ. (Committed down, it reads as one
past the end of its lower block, which `PtrTo` allows and `hoff`
excludes.) -/
theorem PtrTo.amb_up {m : Mem} {b₁ b₂ : BlockId} {i : Nat} {s : PtrSub} {b : BlockId} {off : Nat}
    (h : PtrTo m (.amb b₁ b₂ i s) b off) (hoff : off < m.blockSize b) :
    s = .whole ∧ b = b₂ ∧ off = 0 ∧ (m.choiceOf i = some true ∨ b₁ ≠ b₂) := by
  rcases h with h | ⟨rfl, b₁', i', hne, he, hn⟩
  · simp only [Mem.norm] at h
    split at h
    · cases h; omega
    · cases h; exact ⟨rfl, rfl, rfl, .inl ‹_›⟩
    · rename_i hn
      split at h
      · rename_i ha₂
        split at h
        · cases h
        · rename_i ha₁
          cases h
          refine ⟨rfl, rfl, rfl, .inr fun he => ?_⟩
          subst he; exact ha₁ ha₂
      · cases h; omega
  · cases he; exact ⟨rfl, rfl, rfl, .inr hne⟩

/-- **A cell's class is undecided or decided up** where the cells hold. -/
theorem HCells.choiceOK {m : Mem} {E : List HCell} (hE : HCells m E) {c : HCell} (hc : c ∈ E) : ChoiceOK m c := by
  intro b₁ b₂ i s hq
  obtain ⟨-, h₂, -, h₄⟩ := hE c hc
  rw [hq] at h₂
  obtain ⟨-, -, -, hup⟩ := PtrTo.amb_up h₂ h₄
  rcases hup with ht | hne
  · exact .inr ht
  · rcases h₂ with h | ⟨-, _, _, -, he, hn⟩
    · cases hi : m.choiceOf i with
      | none => exact .inl rfl
      | some v =>
        cases v
        · simp only [Mem.norm, hi, Ptr.blk.injEq] at h
          obtain ⟨hb, ho, -⟩ := h; rw [← hb, ← ho] at h₄; omega
        · exact .inr rfl
    · cases he; exact .inl hn

/-- **The cells after a call** that frames each cell's slot and target
block (neither among the blocks `bs` the callee may write) and leaves
each cell's class undecided or decided up (`ChoiceOK`): the call keeps
every choice made, as read through the classes (`KeepsOn.choiceKept`,
which holds through class merges), and the blocks outside `bs`
(`KeepsOn.old`). -/
theorem HCells.call {m M' : Mem} {E : List HCell} {bs : List BlockId} {cs : List PlaceCon} (hE : HCells m E)
    (hf : Mem.Fresh m) (hK : KeepsOn m M' bs cs) (hd : ∀ c ∈ E, c.sb ∉ bs ∧ c.b ∉ bs)
    (hok : ∀ c ∈ E, ChoiceOK M' c) : HCells M' E := by
  intro c hc
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hE c hc
  have hlt : ∀ x, (∃ blk, m.blocks x = some blk) → x < m.next := by
    intro x ⟨blk, hx⟩
    refine Nat.lt_of_not_le fun hle => ?_
    rw [hf x hle] at hx; cases hx
  have hsb : M'.blocks c.sb = m.blocks c.sb := by
    refine hK.old _ (hlt _ ?_) (hd c hc).1
    cases hx : m.blocks c.sb with
    | some blk => exact ⟨blk, rfl⟩
    | none => simp [ptrCellAt, hx] at h₁
  have hb : M'.blocks c.b = m.blocks c.b := by
    refine hK.old _ (hlt _ ?_) (hd c hc).2
    cases hx : m.blocks c.b with
    | some blk => exact ⟨blk, rfl⟩
    | none => simp [Mem.aliveB, hx] at h₃
  have hal : M'.aliveB c.b = m.aliveB c.b := by simp only [Mem.aliveB, hb]
  have hsz : M'.blockSize c.b = m.blockSize c.b := by simp only [Mem.blockSize, hb]
  refine ⟨by rw [ptrCellAt_eqB hsb]; exact h₁, ?_, by rw [hal]; exact h₃, by rw [hsz]; exact h₄⟩
  cases hq : c.q with
  | amb b₁ b₂ i s =>
    rw [hq] at h₂
    obtain ⟨rfl, hbe, ho, hup⟩ := PtrTo.amb_up h₂ h₄
    rw [hbe, ho]
    rcases hok c hc b₁ b₂ i .whole hq with hn | ht
    · rcases hup with ht | hne
      · rw [hK.choiceKept i true ht] at hn; cases hn
      · exact .inr ⟨rfl, b₁, i, hne, rfl, hn⟩
    · exact .inl (by simp [Mem.norm, ht])
  | _ =>
    rw [hq] at h₂
    rcases h₂ with h | ⟨-, _, _, -, he, -⟩
    · exact .inl h
    · cases he


/-! ### Starting a node -/

theorem HFrag.src_red {X : Ctx} {E : List HCell} {e : Ast.Expr} (hf : HFrag e) {m m' : Mem} {x' : RExpr}
    (hr : Red X (.src e) m x' m') : m' = m ∧ (∀ m₁, Red X (.src e) m₁ x' m₁) ∧ RRel E x' x' := by
  have hn : ∀ n ty cat loc, e = .mk n ty cat loc → HNode n := fun n ty cat loc he => ⟨ty, cat, loc, he ▸ hf⟩
  cases hf <;> cases hr <;> simp_all [kidsOf, vmKids]
  all_goals first
    | exact ⟨fun _ => .intConst, .val (by simp)⟩
    | exact ⟨fun _ => .localVar ‹_›, .loc (.refl _ _)⟩
    | exact ⟨fun _ => .globalVar ‹_›, .loc (.refl _ _)⟩
    | (subst_vars
       refine ⟨fun _ => .unfold rfl, .op (hn _ _ _ _ rfl rfl rfl rfl) ?_⟩
       · simp only [List.map]
         repeat (first | exact .nil | (refine .cons (.src ?_) ?_; assumption)))

/-! ### Reads of the real memory and the view's -/

/-- The real memory's step: none, or a commit of a cell's pointer. -/
def MStep (E : List HCell) (m m' : Mem) : Prop := m' = m ∨ ∃ c ∈ E, m' = m.commit c.q true

section
variable {m₀ m : Mem} {E : List HCell}

theorem memberRepr_hview (hb : m.blocks = m₀.blocks) (b : BlockId) (off : Nat) (e : Ast.Expr) :
    MemberRepr m b off e = MemberRepr (hview m₀ E) b off e := by
  unfold MemberRepr; rw [hview_blocks, hb]; cases m₀.blocks b <;> rfl

theorem sharedBytes_hview (hb : m.blocks = m₀.blocks) (b : BlockId) (off n : Nat) :
    SharedBytes m b off n = SharedBytes (hview m₀ E) b off n := by
  unfold SharedBytes; rw [hview_blocks, hb]; cases m₀.blocks b <;> rfl

theorem touchKindAt_hview (hb : m.blocks = m₀.blocks) (b : BlockId) (off : Nat) (c : Chunk) (e : Ast.Expr) :
    touchKindAt m b off c e = touchKindAt (hview m₀ E) b off c e := by
  unfold touchKindAt; rw [sharedBytes_hview hb]

theorem cellValAt_of_hview (hb : m.blocks = m₀.blocks) {x : BlockId} {o n : Nat} {s : Bool} {al : Nat} {v : Int}
    (h : cellValAt (hview m₀ E) x o n s al = some v) : cellValAt m x o n s al = some v := by
  have := cellValAt_hview h
  simp only [cellValAt, hb]; exact this

/-- **An integer read through a related pointer leaf**: the view's
value; the memory as it was, or with the cell's pointer committed. -/
theorem leaf_loadV_cellAt_inv (hI : HInv m₀ E m) (hE : HCells m₀ E) {p : Ptr} {b off : Nat} {ps : PtrSub}
    (hl : LeafRel E p (.blk b off ps)) {n : Nat} {s : Bool} {al : Nat} {x : Int}
    (hc : cellValAt (hview m₀ E) b off n s al = some x) {b' : BlockId} {off' : Nat} {m' : Mem} {v : Val}
    (hr : m.LoadV (.int n s) al p b' off' m' v) : b' = b ∧ off' = off ∧ MStep E m m' ∧ v = .int x := by
  have hc' := cellValAt_of_hview hI.blocks hc
  rcases hl with rfl | ⟨c, hcE, rfl, he⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := loadV_cellAt_inv hc' hr
    exact ⟨rfl, rfl, .inl rfl, rfl⟩
  · simp only [HCell.lit, Ptr.blk.injEq] at he
    obtain ⟨rfl, rfl, -⟩ := he
    obtain ⟨-, hP, -, -⟩ := hI.cells hE c hcE
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hP.loadV_cellAt_inv hc' hr
    exact ⟨rfl, rfl, .inr ⟨c, hcE, rfl⟩, rfl⟩

/-- **A pointer read through a related pointer leaf**: a pointer
related to the view's. -/
theorem leaf_loadV_ptrCellAt_inv (hI : HInv m₀ E m) (hE : HCells m₀ E) {p : Ptr} {b off : Nat} {ps : PtrSub}
    (hl : LeafRel E p (.blk b off ps)) {c : Chunk} (hch : c = .ptr ∨ c = .fnPtr) {al : Nat} {pv : Ptr}
    (hc : ptrCellAt (hview m₀ E) b off al = some pv) {b' : BlockId} {off' : Nat} {m' : Mem} {v : Val}
    (hr : m.LoadV c al p b' off' m' v) : b' = b ∧ off' = off ∧ MStep E m m' ∧ ∃ p', v = .ptr p' ∧ LeafRel E p' pv := by
  have hc₀ : ∃ p', ptrCellAt m b off al = some p' ∧ LeafRel E p' pv := by
    rcases ptrCellAt_hview (fun c hc => (hE c hc).1) hc with h | ⟨c, hcE, -, -, rfl, h⟩
    · exact ⟨pv, by simp only [ptrCellAt, hI.blocks]; exact h, .inl rfl⟩
    · exact ⟨c.q, by simp only [ptrCellAt, hI.blocks]; exact h, .inr ⟨c, hcE, rfl, rfl⟩⟩
  obtain ⟨p', hc', hl'⟩ := hc₀
  rcases hl with rfl | ⟨c', hcE, rfl, he⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := loadV_ptrCellAt_inv hch hc' hr
    exact ⟨rfl, rfl, .inl rfl, _, rfl, hl'⟩
  · simp only [HCell.lit, Ptr.blk.injEq] at he
    obtain ⟨rfl, rfl, -⟩ := he
    obtain ⟨-, hP, -, -⟩ := hI.cells hE c' hcE
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hP.loadV_ptrCellAt_inv hch hc' hr
    exact ⟨rfl, rfl, .inr ⟨c', hcE, rfl⟩, _, rfl, hl'⟩

/-- An ambiguous pointer short of one past the end points to the start
of its block. -/
theorem PtrTo.amb_off {b₁ b₂ : BlockId} {i : Nat} {s : PtrSub} {b off : Nat}
    (h : PtrTo m (.amb b₁ b₂ i s) b off) (hoff : off < m.blockSize b) : off = 0 := by
  rcases h with h | ⟨rfl, -⟩
  · simp only [Mem.norm] at h
    split at h
    · simp only [Ptr.blk.injEq] at h; obtain ⟨rfl, rfl, -⟩ := h; omega
    · simp only [Ptr.blk.injEq] at h; exact h.2.1.symm
    · split at h
      · split at h
        · cases h
        · simp only [Ptr.blk.injEq] at h; exact h.2.1.symm
      · simp only [Ptr.blk.injEq] at h; obtain ⟨rfl, rfl, -⟩ := h; omega
  · rfl

/-- **Pointer arithmetic through a related leaf**, within the view's
block: a related result; the memory as it was, or with the cell's
pointer committed. -/
theorem leaf_ptrAdd (hI : HInv m₀ E m) (hE : HCells m₀ E) {p : Ptr} {b off : Nat} {ps : PtrSub}
    (hl : LeafRel E p (.blk b off ps)) {k : Int} {pv : Ptr}
    (hadd : addPtr (hview m₀ E) (.blk b off ps) k = some pv) {p' : Ptr} (hr : m.PtrAdd (m.norm p) k p') :
    LeafRel E p' pv ∧ MStep E m (m.commitAdd p k) := by
  obtain ⟨b', off', _, blkV, he, hbV, hal, hob, hoff, h0, h1, rfl⟩ := addPtr_some hadd
  cases he
  rcases hl with rfl | ⟨c, hcE, rfl, he⟩
  · have := ptrAdd_blk_inv (by simpa [Mem.norm] using hr)
    subst this
    exact ⟨.inl rfl, .inl (commitAdd_blk _ _ _ _)⟩
  · simp only [HCell.lit, Ptr.blk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨-, hP, hA, hS⟩ := hI.cells hE c hcE
    rw [hview_blocks, ← hI.blocks] at hbV
    obtain ⟨blk, hb, rfl⟩ := Option.map_eq_some_iff.mp hbV
    obtain ⟨hres, -⟩ := hP.ptrAdd hb hal h0 h1 hr
    refine ⟨?_, ?_⟩
    · rcases hres with rfl | ⟨rfl, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨c, hcE, rfl, by simp [HCell.lit]⟩
    · unfold Mem.commitAdd
      split
      · exact .inl rfl
      · rename_i hk0
        by_cases hpos : 0 < k
        · simp only [hpos, decide_true]; exact .inr ⟨c, hcE, rfl⟩
        · cases hq : c.q with
          | amb b₁ b₂ i s =>
            rw [hq] at hP
            have := hP.amb_off hS
            omega
          | _ => simp [Mem.commit]; exact .inl rfl

theorem RRels.not_pend {ks kv : List RExpr} (h : RRels E ks kv) {i : Nat} {st : PendStore} {r : RExpr}
    (hi : ks[i]? = some (.pend st r)) : False := by
  obtain ⟨k', -, hk⟩ := h.get hi
  cases hk

end

/-! ### The steps of the fragment's redexes, real to view -/

section
variable {L : Linked} {a : Act} {m₀ m : Mem} {E : List HCell}

theorem hred_dload (hE : HCells m₀ E) (hI : HInv m₀ E m) {p : Ast.Expr} {sb : Bool} {t : QualType} {l : SrcPos}
    {cst fe : Bool} {rp} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {kv k : RExpr}
    (hv : (pureVal ⟨L, a⟩ (hview m₀ E) (.mk (.conv .lvalue (.mk (.deref p sb) t .lvalue l) cst fe rp) ty cat loc)).isSome)
    (hk : PE ⟨L, a⟩ (hview m₀ E) (.mk (.deref p sb) t .lvalue l) kv) (hrel : RRel E k kv) {x' : RExpr} {m' : Mem}
    (hr : Red ⟨L, a⟩ (.op (.conv .lvalue (.mk (.deref p sb) t .lvalue l) cst fe rp) ty [k]) m x' m') :
    ∃ xv', Red ⟨L, a⟩ (.op (.conv .lvalue (.mk (.deref p sb) t .lvalue l) cst fe rp) ty [kv]) (hview m₀ E) xv'
      (hview m₀ E) ∧ RRel E x' xv' ∧ MStep E m m' := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hv
  obtain ⟨hit, hvf, b, off, ps, n, s, al, hp, ha, hc⟩ := pureVal_dload_inv hv
  obtain ⟨ik, htk, -, htv⟩ := intTy_ty hit
  have hs := RRels.cons hrel .nil
  rcases hk.deref_cases with rfl | ⟨kp, rfl, hkp⟩ | ⟨q, fp, hq, hf, rfl⟩
  · cases hrel; cases hr <;> simp_all [liftThrough]
    all_goals exact (hs.not_pend ‹_›).elim
  · cases hrel; cases hr <;> simp_all [liftThrough]
    all_goals exact (hs.not_pend ‹_›).elim
  · rw [hp] at hq; cases hq
    cases hrel with | loc hl =>
    cases hr
    case load =>
      have ha'' : accessOf L.target (L.enums a.unit) t = _ := ‹accessOf _ _ _ = some _›
      rw [ha] at ha''; cases ha''
      obtain ⟨rfl, rfl, hms, rfl⟩ := leaf_loadV_cellAt_inv hI hE hl hc ‹m.LoadV _ _ _ _ _ _ _›
      refine ⟨_, .load htv ha (loadV_cellAt hc) (not_writeClash_reads hf _), ?_, hms⟩
      rw [memberRepr_hview hI.blocks, touchKindAt_hview hI.blocks]
      exact RRel.val (by simp)
    all_goals simp_all [storeLhs, liftThrough, Ast.Expr.ty]
    all_goals exact (hs.not_pend ‹_›).elim

theorem hred_load (hE : HCells m₀ E) (hI : HInv m₀ E m) {r : VarRef} {t : QualType} {l : SrcPos}
    {cst fe : Bool} {rp} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {kv k : RExpr}
    (hv : (pureVal ⟨L, a⟩ (hview m₀ E) (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty cat loc)).isSome)
    (hk : PE ⟨L, a⟩ (hview m₀ E) (.mk (.var r) t .lvalue l) kv) (hrel : RRel E k kv) {x' : RExpr} {m' : Mem}
    (hr : Red ⟨L, a⟩ (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty [k]) m x' m') :
    ∃ xv', Red ⟨L, a⟩ (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty [kv]) (hview m₀ E) xv'
      (hview m₀ E) ∧ RRel E x' xv' ∧ MStep E m m' := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hv
  have hrv : readVal _ _ _ _ = some v := hv
  obtain ⟨hit, -, b', n, s, al, hb', ha, hc⟩ := readVal_some hrv
  obtain ⟨ik, htk, -, htv⟩ := intTy_ty hit
  have hs := RRels.cons hrel .nil
  rcases hk.var_cases with rfl | ⟨b, hb, rfl⟩
  · cases hrel; cases hr <;> simp_all [liftThrough]
    all_goals exact (hs.not_pend ‹_›).elim
  · rw [hb] at hb'; cases hb'
    cases hrel with | loc hl =>
    cases hr
    case load =>
      have ha'' : accessOf L.target (L.enums a.unit) t = _ := ‹accessOf _ _ _ = some _›
      rw [ha] at ha''; cases ha''
      obtain ⟨rfl, rfl, hms, rfl⟩ := leaf_loadV_cellAt_inv hI hE hl (cellValAt_of_cellVal hc) ‹m.LoadV _ _ _ _ _ _ _›
      refine ⟨_, .load htv ha (loadV_cell hc) (not_writeClash_reads reads_nil _), ?_, hms⟩
      rw [memberRepr_hview hI.blocks, touchKindAt_hview hI.blocks]
      exact RRel.val (by simp)
    all_goals simp_all [storeLhs, liftThrough, Ast.Expr.ty]
    all_goals exact (hs.not_pend ‹_›).elim

theorem hred_pload (hE : HCells m₀ E) (hI : HInv m₀ E m) {r : VarRef} {t : QualType} {l : SrcPos}
    {cst fe : Bool} {rp} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {kv k : RExpr}
    (hv : (ptrVal ⟨L, a⟩ (hview m₀ E) (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty cat loc)).isSome)
    (hk : PE ⟨L, a⟩ (hview m₀ E) (.mk (.var r) t .lvalue l) kv) (hrel : RRel E k kv) {x' : RExpr} {m' : Mem}
    (hr : Red ⟨L, a⟩ (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty [k]) m x' m') :
    ∃ xv', Red ⟨L, a⟩ (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty [kv]) (hview m₀ E) xv'
      (hview m₀ E) ∧ RRel E x' xv' ∧ MStep E m m' := by
  obtain ⟨p, hp⟩ := isSome_iff'.mp hv
  obtain ⟨hpt, -, b', al, _, hb', hch, ha, hc⟩ := readPtr_some (ptrVal_pload_inv hp)
  obtain ⟨q, htq, htv⟩ := ptrTy_ty hpt
  have hs := RRels.cons hrel .nil
  rcases hk.var_cases with rfl | ⟨b, hb, rfl⟩
  · cases hrel; cases hr <;> simp_all [liftThrough]
    all_goals exact (hs.not_pend ‹_›).elim
  · rw [hb] at hb'; cases hb'
    cases hrel with | loc hl =>
    cases hr
    case load =>
      have ha'' : accessOf L.target (L.enums a.unit) t = _ := ‹accessOf _ _ _ = some _›
      rw [ha] at ha''; cases ha''
      obtain ⟨rfl, rfl, hms, p', rfl, hl'⟩ := leaf_loadV_ptrCellAt_inv hI hE hl hch hc ‹m.LoadV _ _ _ _ _ _ _›
      refine ⟨_, .load htv ha (loadV_ptrCellAt hch hc) (not_writeClash_reads reads_nil _), ?_, hms⟩
      rw [memberRepr_hview hI.blocks, touchKindAt_hview hI.blocks]
      exact RRel.ptr hl'
    all_goals simp_all [storeLhs, liftThrough, Ast.Expr.ty]
    all_goals exact (hs.not_pend ‹_›).elim

theorem hred_arith {o : ArithOp} {k : ArithKind} {a₁ b₁ : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {ka kb : RExpr} {ks : List RExpr}
    (hv : (pureVal ⟨L, a⟩ (hview m₀ E) (.mk (.arith o k a₁ b₁ fe) ty cat loc)).isSome)
    (ha : PE ⟨L, a⟩ (hview m₀ E) a₁ ka) (hb : PE ⟨L, a⟩ (hview m₀ E) b₁ kb) (hs : RRels E ks [ka, kb])
    {x' : RExpr} {m' : Mem} (hr : Red ⟨L, a⟩ (.op (.arith o k a₁ b₁ fe) ty ks) m x' m') :
    ∃ xv', Red ⟨L, a⟩ (.op (.arith o k a₁ b₁ fe) ty [ka, kb]) (hview m₀ E) xv' (hview m₀ E) ∧ RRel E x' xv' ∧
      MStep E m m' := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hv
  obtain ⟨hta, htb, s, w, x, y, hk, hx, hy, hxy⟩ := pureVal_arith_inv hv
  have hs' := hs
  cases hs with | cons h₁ hs => cases hs with | cons h₂ hs =>
  cases hs
  cases hr
  case arith =>
    have e := hk.symm.trans (‹arithIntOf k = some _› : arithIntOf k = some _)
    cases e
    cases h₁; cases h₂
    exact ⟨_, .arith hk ‹_› ‹_›, .val (by simp), .inl rfl⟩
  case farith => cases k <;> simp_all [arithIntOf, arithFltOf]
  case carith => cases k <;> simp_all [arithIntOf, cplxArithOf]
  all_goals simp_all [storeLhs, compoundLhs, liftThrough, vmStride, Ast.Expr.ty]
  all_goals exact (hs'.not_pend ‹_›).elim

theorem hred_cmp {o : CmpOp} {k : CmpKind} {a₁ b₁ : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {ka kb : RExpr} {ks : List RExpr}
    (hv : (pureVal ⟨L, a⟩ (hview m₀ E) (.mk (.cmp o k a₁ b₁ fe) ty cat loc)).isSome)
    (ha : PE ⟨L, a⟩ (hview m₀ E) a₁ ka) (hb : PE ⟨L, a⟩ (hview m₀ E) b₁ kb) (hs : RRels E ks [ka, kb])
    {x' : RExpr} {m' : Mem} (hr : Red ⟨L, a⟩ (.op (.cmp o k a₁ b₁ fe) ty ks) m x' m') :
    ∃ xv', Red ⟨L, a⟩ (.op (.cmp o k a₁ b₁ fe) ty [ka, kb]) (hview m₀ E) xv' (hview m₀ E) ∧ RRel E x' xv' ∧
      MStep E m m' := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hv
  obtain ⟨hk, hta, htb, x, y, hx, hy, hxy⟩ := pureVal_cmp_inv hv
  have hs' := hs
  cases hs with | cons h₁ hs => cases hs with | cons h₂ hs =>
  cases hs
  cases hr
  case cmpInt =>
    cases h₁; cases h₂
    exact ⟨_, .cmpInt hk ‹_›, .val (by simp), .inl rfl⟩
  case cmpFlt => cases k <;> simp_all [cmpIsInt, cmpFltOf]
  case cmpCplx => cases k <;> simp_all [cmpIsInt, cmpCplxOf]
  all_goals simp_all [storeLhs, compoundLhs, liftThrough, vmStride, Ast.Expr.ty, cmpIsInt]
  all_goals exact (hs'.not_pend ‹_›).elim

theorem hred_unary {op : UnaryArith} {k : ArithKind} {a₁ : Ast.Expr} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {ka : RExpr} {ks : List RExpr}
    (hv : (pureVal ⟨L, a⟩ (hview m₀ E) (.mk (.unary op k a₁) ty cat loc)).isSome)
    (ha : PE ⟨L, a⟩ (hview m₀ E) a₁ ka) (hs : RRels E ks [ka])
    {x' : RExpr} {m' : Mem} (hr : Red ⟨L, a⟩ (.op (.unary op k a₁) ty ks) m x' m') :
    ∃ xv', Red ⟨L, a⟩ (.op (.unary op k a₁) ty [ka]) (hview m₀ E) xv' (hview m₀ E) ∧ RRel E x' xv' ∧
      MStep E m m' := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hv
  obtain ⟨hta, s, w, x, hk', hx, hxv⟩ := pureVal_unary_inv hv
  have hs' := hs
  cases hs with | cons h₁ hs =>
  cases hs
  cases hr
  case unary =>
    have e := hk'.symm.trans (‹arithIntOf k = some _› : arithIntOf k = some _)
    cases e
    cases h₁
    exact ⟨_, .unary hk' ‹_›, .val (by simp), .inl rfl⟩
  case fneg => cases k <;> simp_all [arithIntOf, arithFltOf]
  case cneg => cases k <;> simp_all [arithIntOf, cplxArithOf]
  all_goals simp_all [storeLhs, liftThrough, Ast.Expr.ty]
  all_goals exact (hs'.not_pend ‹_›).elim

theorem hred_logNot {a₁ : Ast.Expr} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {ka : RExpr} {ks : List RExpr}
    (hv : (pureVal ⟨L, a⟩ (hview m₀ E) (.mk (.logNot a₁) ty cat loc)).isSome)
    (ha : PE ⟨L, a⟩ (hview m₀ E) a₁ ka) (hs : RRels E ks [ka])
    {x' : RExpr} {m' : Mem} (hr : Red ⟨L, a⟩ (.op (.logNot a₁) ty ks) m x' m') :
    ∃ xv', Red ⟨L, a⟩ (.op (.logNot a₁) ty [ka]) (hview m₀ E) xv' (hview m₀ E) ∧ RRel E x' xv' ∧
      MStep E m m' := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hv
  obtain ⟨hta, x, hx, hxv⟩ := pureVal_logNot_inv hv
  have hs' := hs
  cases hs with | cons h₁ hs =>
  cases hs
  cases hr
  case logNot =>
    rename_i ht
    cases h₁ with
    | ptr hl => exact (pureVal_ptrVal hx ha.ptr_inv.1).elim
    | val hnp =>
      refine ⟨_, .logNot (m := hview m₀ E) ?_, .val (by simp), .inl rfl⟩
      cases ha with
      | ptr hp => exact (pureVal_ptrVal hx hp).elim
      | val _ _ => simpa [truth] using ht
  all_goals simp_all [storeLhs, liftThrough, Ast.Expr.ty]
  all_goals exact (hs'.not_pend ‹_›).elim

theorem hred_conv {k : ConvKind} {e₁ : Ast.Expr} {cst fe : Bool} {rp} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {ke : RExpr} {ks : List RExpr} (hk₁ : intConvKind k = true)
    (hv : (pureVal ⟨L, a⟩ (hview m₀ E) (.mk (.conv k e₁ cst fe rp) ty cat loc)).isSome)
    (hke : PE ⟨L, a⟩ (hview m₀ E) e₁ ke) (hs : RRels E ks [ke])
    {x' : RExpr} {m' : Mem} (hr : Red ⟨L, a⟩ (.op (.conv k e₁ cst fe rp) ty ks) m x' m') :
    ∃ xv', Red ⟨L, a⟩ (.op (.conv k e₁ cst fe rp) ty [ke]) (hview m₀ E) xv' (hview m₀ E) ∧ RRel E x' xv' ∧
      MStep E m m' := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hv
  obtain ⟨hte, k₂, x, htk, hx, hvx⟩ := pureVal_conv_inv hk₁ hv
  obtain ⟨ie, hie, -, -⟩ := intTy_ty hte
  have hs' := hs
  cases hs with | cons h₁ hs =>
  cases hs
  cases hr
  case conv =>
    rename_i hc
    cases h₁ with
    | ptr hl => exact (pureVal_ptrVal hx hke.ptr_inv.1).elim
    | val hnp =>
      cases hc
      case int => exact ⟨_, .conv (.int ‹_› ‹_› ‹_›), .val (by simp), .inl rfl⟩
      all_goals simp_all [Ast.Expr.ty, intConvKind]
  all_goals simp_all [Ast.Expr.ty, intConvKind]
  all_goals first
    | exact (hs'.not_pend ‹_›).elim
    | (cases h₁; exact (hke.not_loc (by simp [hx])).elim)

theorem hred_ptrAdd (hE : HCells m₀ E) (hI : HInv m₀ E m) {a₁ i₁ : Ast.Expr} {sz : Nat} {sub : Bool}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {ka ki : RExpr} {ks : List RExpr}
    (hv : (ptrVal ⟨L, a⟩ (hview m₀ E) (.mk (.ptrAdd a₁ i₁ sz sub) ty cat loc)).isSome)
    (ha : PE ⟨L, a⟩ (hview m₀ E) a₁ ka) (hi : PE ⟨L, a⟩ (hview m₀ E) i₁ ki) (hs : RRels E ks [ka, ki])
    {x' : RExpr} {m' : Mem} (hr : Red ⟨L, a⟩ (.op (.ptrAdd a₁ i₁ sz sub) ty ks) m x' m') :
    ∃ xv', Red ⟨L, a⟩ (.op (.ptrAdd a₁ i₁ sz sub) ty [ka, ki]) (hview m₀ E) xv' (hview m₀ E) ∧ RRel E x' xv' ∧
      MStep E m m' := by
  obtain ⟨p, hp⟩ := isSome_iff'.mp hv
  obtain ⟨q, n, hq, hn, hadd⟩ := ptrVal_add_inv hp
  obtain ⟨b, off, ps, blk, hlit, -, -, -, -, -, -, rfl⟩ := addPtr_some hadd
  obtain ⟨hpaV, hcaV⟩ := ptrAdd_norm_of_addPtr hadd
  have hs' := hs
  cases hs with | cons h₁ hs => cases hs with | cons h₂ hs =>
  cases hs
  cases hr
  case ptrAdd =>
    rename_i hpa
    cases h₁ with
    | val hnp => exact absurd rfl (hnp _)
    | ptr hl =>
    cases h₂
    obtain ⟨hq', hf₁⟩ := ha.ptr_inv
    obtain ⟨hn', hf₂⟩ := hi.int_inv
    rw [hq] at hq'; cases hq'
    rw [hn] at hn'; cases hn'
    have hrv := Red.ptrAdd (X := ⟨L, a⟩) (a := a₁) (i := i₁) (ty := ty) ‹_› hpaV
    rw [hcaV] at hrv
    rcases litC_eq_blk hlit with rfl | ⟨b₁, j, rfl, rfl, hcj⟩
    · obtain ⟨hl', hms⟩ := leaf_ptrAdd hI hE hl hadd hpa
      exact ⟨_, hrv, .ptr hl', hms⟩
    · -- the view's pointer is an ambiguity committed to its upper block: so is the real one
      have hp : _ := hl
      rcases hp with rfl | ⟨c, -, -, hc⟩
      · have hcm : m.choiceOf j = some true := hI.frame.choice_some (by rwa [hview_choiceOf] at hcj)
        have hlm : litC m (.amb b₁ b j ps) = .blk b 0 ps := by simp [litC, hcm]
        rw [norm_of_litC hlm] at hpa
        obtain rfl := ptrAdd_blk_inv hpa
        exact ⟨_, hrv, .ptr (.inl rfl), .inl (commitAdd_of_litC hlm _)⟩
      · simp [HCell.lit] at hc
  all_goals simp_all [storeLhs, compoundLhs, liftThrough, vmStride]
  all_goals exact (hs'.not_pend ‹_›).elim

theorem hred_deref {p₁ : Ast.Expr} {sb : Bool} {t : QualType} {kp : RExpr} {ks : List RExpr}
    (hk : PE ⟨L, a⟩ (hview m₀ E) p₁ kp) (hs : RRels E ks [kp])
    {x' : RExpr} {m' : Mem} (hr : Red ⟨L, a⟩ (.op (.deref p₁ sb) t ks) m x' m') :
    ∃ xv', Red ⟨L, a⟩ (.op (.deref p₁ sb) t [kp]) (hview m₀ E) xv' (hview m₀ E) ∧ RRel E x' xv' ∧
      MStep E m m' := by
  have hs' := hs
  cases hs with | cons h₁ hs =>
  cases hs
  cases hr
  case deref =>
    cases h₁ with
    | val hnp => exact absurd rfl (hnp _)
    | ptr hl => exact ⟨_, .deref, .loc hl, .inl rfl⟩
  all_goals simp_all [storeLhs, liftThrough]
  all_goals exact (hs'.not_pend ‹_›).elim

theorem hred_decay {a₁ : Ast.Expr} {cst fe : Bool} {rp} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {ka : RExpr} {ks : List RExpr} (hf : HFrag a₁)
    (hv : (ptrVal ⟨L, a⟩ (hview m₀ E) (.mk (.conv .arrayDecay a₁ cst fe rp) ty cat loc)).isSome)
    (hk : PE ⟨L, a⟩ (hview m₀ E) a₁ ka) (hs : RRels E ks [ka])
    {x' : RExpr} {m' : Mem} (hr : Red ⟨L, a⟩ (.op (.conv .arrayDecay a₁ cst fe rp) ty ks) m x' m') :
    ∃ xv', Red ⟨L, a⟩ (.op (.conv .arrayDecay a₁ cst fe rp) ty [ka]) (hview m₀ E) xv' (hview m₀ E) ∧
      RRel E x' xv' ∧ MStep E m m' := by
  obtain ⟨p, hp⟩ := isSome_iff'.mp hv
  have hd : decayPtr ⟨L, a⟩ (hview m₀ E) a₁ = some p := by simpa [ptrVal] using hp
  have hs' := hs
  cases hs with | cons h₁ hs =>
  cases hs
  rcases decayPtr_some hd with ⟨r, t, l, b, blk, rfl, -, hb, hbk, hok, rfl⟩ |
    ⟨r, tv, lv, c, i, t, l, b, blk, rfl, -, hb, hmp, hbk, hok, rfl⟩ | ⟨s, t, l, b, blk, rfl, -⟩
  · rcases hk.var_cases with rfl | ⟨b', hb', rfl⟩
    · cases h₁; cases hr <;> simp_all [liftThrough]
      all_goals exact (hs'.not_pend ‹_›).elim
    · rw [hb] at hb'; cases hb'
      cases h₁ with | loc hl =>
      cases hr
      case arrayDecay =>
        exact ⟨_, .arrayDecay rfl (resolve_decay (ShapeLE.refl _ _) hbk hok), .ptr hl, .inl rfl⟩
      all_goals simp_all [storeLhs, liftThrough]
      all_goals exact (hs'.not_pend ‹_›).elim
  · rcases hk.member_cases with rfl | ⟨ka', rfl, -⟩ | ⟨q, fp, hq, -, rfl⟩
    · cases h₁; cases hr <;> simp_all [liftThrough]
      all_goals exact (hs'.not_pend ‹_›).elim
    · cases h₁; cases hr <;> simp_all [liftThrough]
      all_goals exact (hs'.not_pend ‹_›).elim
    · rw [locVal_member, locVal_var hb] at hq
      simp only [Option.bind_some, hmp, Option.some.injEq] at hq
      subst hq
      cases h₁ with | loc hl =>
      cases hr
      case arrayDecay =>
        exact ⟨_, .arrayDecay rfl (resolve_decay (ShapeLE.refl _ _) hbk hok), .ptr hl, .inl rfl⟩
      all_goals simp_all [storeLhs, liftThrough]
      all_goals exact (hs'.not_pend ‹_›).elim
  · cases hf

/-! ### Members and `&` -/

/-- **A member's designation through a related leaf** (`Red.member`): the
view's twin steps to a related location; the real memory commits at most
the cell's pointer (`leaf_ptrAdd`, once for the whole structure, once for
the member's offset). -/
theorem hred_member (hE : HCells m₀ E) (hI : HInv m₀ E m) {a₁ : Ast.Expr} {c : CompositeId} {i : Nat}
    {t : QualType} {l : SrcPos} {ka : RExpr} {ks : List RExpr}
    (hv : (locVal ⟨L, a⟩ (hview m₀ E) (.mk (.member a₁ c i) t .lvalue l)).isSome)
    (hk : PE ⟨L, a⟩ (hview m₀ E) a₁ ka) (hs : RRels E ks [ka])
    {x' : RExpr} {m' : Mem} (hr : Red ⟨L, a⟩ (.op (.member a₁ c i) t ks) m x' m') :
    ∃ xv', Red ⟨L, a⟩ (.op (.member a₁ c i) t [ka]) (hview m₀ E) xv' (hview m₀ E) ∧ RRel E x' xv' ∧
      MStep E m m' := by
  obtain ⟨q, hq⟩ := isSome_iff'.mp hv
  obtain ⟨q₀, hq₀, hm⟩ := locVal_member_inv hq
  obtain ⟨b, off, ps, mb, sz, blk, rfl, hmb, hsz, hle, hb, hal, hob, hin, rfl⟩ := memberPtr_some hm
  have hs' := hs
  cases hs with | cons h₁ hs =>
  cases hs
  cases hr
  case member =>
    rename_i mb' sz' _ hle' hsz' hmb' hpa hpo
    rw [hmb] at hmb'; cases hmb'
    rw [hsz] at hsz'; cases hsz'
    cases h₁ with | loc hl =>
    obtain ⟨hl', -⟩ := hk.loc_inv (locVal_not_slit hq₀)
    rw [hq₀] at hl'; cases hl'
    have haddO : addPtr (hview m₀ E) (.blk b off ps) (mb.offset : Int) = some (.blk b (off + mb.offset) ps) :=
      addPtr_of_le hb hal hob (by omega)
    have haddS : addPtr (hview m₀ E) (.blk b off ps) (sz : Int) = some (.blk b (off + sz) ps) :=
      addPtr_of_le hb hal hob hin
    obtain ⟨hlO, -⟩ := leaf_ptrAdd hI hE hl haddO hpo
    obtain ⟨-, hms⟩ := leaf_ptrAdd hI hE hl haddS hpa
    have hpS : (hview m₀ E).PtrAdd ((hview m₀ E).norm (.blk b off ps)) (sz : Int) _ :=
      ptrAdd_of_addPtr (m₁ := hview m₀ E) (ShapeLE.refl _ _) haddS
    have hpO : (hview m₀ E).PtrAdd ((hview m₀ E).norm (.blk b off ps)) (mb.offset : Int) _ :=
      ptrAdd_of_addPtr (m₁ := hview m₀ E) (ShapeLE.refl _ _) haddO
    refine ⟨_, ?_, .loc hlO, hms⟩
    have hrv := Red.member (X := ⟨L, a⟩) (e := a₁) (ty := t) (fp := ‹Footprint›) hmb hsz hpS hle hpO
    rwa [commitAdd_blk] at hrv
  case memberVal => cases h₁ <;> cases hk <;> simp_all
  case memberValAgg => cases h₁ <;> cases hk <;> simp_all
  all_goals simp_all [storeLhs, liftThrough]
  all_goals exact (hs'.not_pend ‹_›).elim

/-- **An integer read of a member through a related location.** -/
theorem hred_mload (hE : HCells m₀ E) (hI : HInv m₀ E m) {a₁ : Ast.Expr} {c : CompositeId} {i : Nat}
    {t : QualType} {l : SrcPos} {cst fe : Bool} {rp} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {kv k : RExpr}
    (hv : (pureVal ⟨L, a⟩ (hview m₀ E) (.mk (.conv .lvalue (.mk (.member a₁ c i) t .lvalue l) cst fe rp) ty cat loc)).isSome)
    (hk : PE ⟨L, a⟩ (hview m₀ E) (.mk (.member a₁ c i) t .lvalue l) kv) (hrel : RRel E k kv) {x' : RExpr} {m' : Mem}
    (hr : Red ⟨L, a⟩ (.op (.conv .lvalue (.mk (.member a₁ c i) t .lvalue l) cst fe rp) ty [k]) m x' m') :
    ∃ xv', Red ⟨L, a⟩ (.op (.conv .lvalue (.mk (.member a₁ c i) t .lvalue l) cst fe rp) ty [kv]) (hview m₀ E) xv'
      (hview m₀ E) ∧ RRel E x' xv' ∧ MStep E m m' := by
  obtain ⟨hit, -, b, off, ps, n, s, al, x, hp, ha, hc⟩ := mload_facts hv
  obtain ⟨ik, htk, -, htv⟩ := intTy_ty hit
  have hs := RRels.cons hrel .nil
  rcases hk.member_cases with rfl | ⟨ka, rfl, -⟩ | ⟨q, fp, hq, hf, rfl⟩
  · cases hrel; cases hr <;> simp_all [liftThrough]
    all_goals exact (hs.not_pend ‹_›).elim
  · cases hrel; cases hr <;> simp_all [liftThrough]
    all_goals exact (hs.not_pend ‹_›).elim
  · rw [hp] at hq; cases hq
    cases hrel with | loc hl =>
    cases hr
    case load =>
      have ha'' : accessOf L.target (L.enums a.unit) t = _ := ‹accessOf _ _ _ = some _›
      rw [ha] at ha''; cases ha''
      obtain ⟨rfl, rfl, hms, rfl⟩ := leaf_loadV_cellAt_inv hI hE hl hc ‹m.LoadV _ _ _ _ _ _ _›
      refine ⟨_, .load htv ha (loadV_cellAt hc) (not_writeClash_reads hf _), ?_, hms⟩
      rw [memberRepr_hview hI.blocks, touchKindAt_hview hI.blocks]
      exact RRel.val (by simp)
    all_goals simp_all [storeLhs, liftThrough, Ast.Expr.ty]
    all_goals exact (hs.not_pend ‹_›).elim

/-- **A pointer read of a member through a related location**: a pointer
related to the view's. -/
theorem hred_mpload (hE : HCells m₀ E) (hI : HInv m₀ E m) {a₁ : Ast.Expr} {c : CompositeId} {i : Nat}
    {t : QualType} {l : SrcPos} {cst fe : Bool} {rp} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {kv k : RExpr}
    (hv : (ptrVal ⟨L, a⟩ (hview m₀ E) (.mk (.conv .lvalue (.mk (.member a₁ c i) t .lvalue l) cst fe rp) ty cat loc)).isSome)
    (hk : PE ⟨L, a⟩ (hview m₀ E) (.mk (.member a₁ c i) t .lvalue l) kv) (hrel : RRel E k kv) {x' : RExpr} {m' : Mem}
    (hr : Red ⟨L, a⟩ (.op (.conv .lvalue (.mk (.member a₁ c i) t .lvalue l) cst fe rp) ty [k]) m x' m') :
    ∃ xv', Red ⟨L, a⟩ (.op (.conv .lvalue (.mk (.member a₁ c i) t .lvalue l) cst fe rp) ty [kv]) (hview m₀ E) xv'
      (hview m₀ E) ∧ RRel E x' xv' ∧ MStep E m m' := by
  obtain ⟨hpt, -, b, off, ps, al, ch, pv, hp, hch, ha, hc⟩ := mpload_facts hv
  obtain ⟨q', htq, htv⟩ := ptrTy_ty hpt
  have hs := RRels.cons hrel .nil
  rcases hk.member_cases with rfl | ⟨ka, rfl, -⟩ | ⟨q, fp, hq, hf, rfl⟩
  · cases hrel; cases hr <;> simp_all [liftThrough]
    all_goals exact (hs.not_pend ‹_›).elim
  · cases hrel; cases hr <;> simp_all [liftThrough]
    all_goals exact (hs.not_pend ‹_›).elim
  · rw [hp] at hq; cases hq
    cases hrel with | loc hl =>
    cases hr
    case load =>
      have ha'' : accessOf L.target (L.enums a.unit) t = _ := ‹accessOf _ _ _ = some _›
      rw [ha] at ha''; cases ha''
      obtain ⟨rfl, rfl, hms, p', rfl, hl'⟩ := leaf_loadV_ptrCellAt_inv hI hE hl hch hc ‹m.LoadV _ _ _ _ _ _ _›
      refine ⟨_, .load htv ha (loadV_ptrCellAt hch hc) (not_writeClash_reads hf _), ?_, hms⟩
      rw [memberRepr_hview hI.blocks, touchKindAt_hview hI.blocks]
      exact RRel.ptr hl'
    all_goals simp_all [storeLhs, liftThrough, Ast.Expr.ty]
    all_goals exact (hs.not_pend ‹_›).elim

/-- **`&a` of a related location**: the related pointer. -/
theorem hred_addrOf {a₁ : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {ka : RExpr} {ks : List RExpr}
    (hv : (ptrVal ⟨L, a⟩ (hview m₀ E) (.mk (.addrOf a₁) ty cat loc)).isSome)
    (hk : PE ⟨L, a⟩ (hview m₀ E) a₁ ka) (hs : RRels E ks [ka])
    {x' : RExpr} {m' : Mem} (hr : Red ⟨L, a⟩ (.op (.addrOf a₁) ty ks) m x' m') :
    ∃ xv', Red ⟨L, a⟩ (.op (.addrOf a₁) ty [ka]) (hview m₀ E) xv' (hview m₀ E) ∧ RRel E x' xv' ∧
      MStep E m m' := by
  obtain ⟨p, hp⟩ := isSome_iff'.mp hv
  have hl : locVal ⟨L, a⟩ (hview m₀ E) a₁ = some p := by simpa [ptrVal] using hp
  have hs' := hs
  cases hs with | cons h₁ hs =>
  cases hs
  cases hr
  case addrOf =>
    cases h₁ with
    | loc hl' => exact ⟨_, .addrOf, .ptr hl', .inl rfl⟩
  all_goals simp_all [storeLhs, liftThrough]
  all_goals exact (hs'.not_pend ‹_›).elim

/-- **A step of a redex of the fragment, real to view**: the view's
redex steps, in the view and leaving it, to a related result; the real
memory steps by `MStep`. -/
theorem hred (hE : HCells m₀ E) (hI : HInv m₀ E m) {e₀ : Ast.Expr} {x xv : RExpr}
    (hpe : PE ⟨L, a⟩ (hview m₀ E) e₀ xv) (hrel : RRel E x xv) {x' : RExpr} {m' : Mem}
    (hr : Red ⟨L, a⟩ x m x' m') :
    ∃ xv', Red ⟨L, a⟩ xv (hview m₀ E) xv' (hview m₀ E) ∧ RRel E x' xv' ∧ MStep E m m' := by
  cases hpe with
  | src _ =>
    cases hrel with | src hf =>
    obtain ⟨rfl, hall, hrr⟩ := hf.src_red (E := E) hr
    exact ⟨x', hall _, hrr, .inl rfl⟩
  | val => cases hrel <;> cases hr
  | ptr => cases hrel <;> cases hr
  | loc => cases hrel <;> cases hr
  | dloc => cases hrel <;> cases hr
  | mloc => cases hrel <;> cases hr
  | sloc => cases hrel <;> cases hr
  | load hv hk =>
    cases hrel with | op _ hs => cases hs with | cons h hs => cases hs; exact hred_load hE hI hv hk h hr
  | pload hv hk =>
    cases hrel with | op _ hs => cases hs with | cons h hs => cases hs; exact hred_pload hE hI hv hk h hr
  | dload hv hk =>
    cases hrel with | op _ hs => cases hs with | cons h hs => cases hs; exact hred_dload hE hI hv hk h hr
  | arith hv ha hb => cases hrel with | op _ hs => exact hred_arith hv ha hb hs hr
  | cmp hv ha hb => cases hrel with | op _ hs => exact hred_cmp hv ha hb hs hr
  | conv hk hv he => cases hrel with | op _ hs => exact hred_conv hk hv he hs hr
  | unary hv hk => cases hrel with | op _ hs => exact hred_unary hv hk hs hr
  | logNot hv hk => cases hrel with | op _ hs => exact hred_logNot hv hk hs hr
  | ptrAdd hv ha hi => cases hrel with | op _ hs => exact hred_ptrAdd hE hI hv ha hi hs hr
  | deref _ hk => cases hrel with | op _ hs => exact hred_deref hk hs hr
  | decay hv hk =>
    cases hrel with | op hn hs =>
    obtain ⟨_, _, _, hf⟩ := hn
    cases hf with | conv _ hf => exact hred_decay hf hv hk hs hr
  | ptrDiff => cases hrel with | op hn _ => obtain ⟨_, _, _, hf⟩ := hn; cases hf
  | member hv hk => cases hrel with | op _ hs => exact hred_member hE hI hv hk hs hr
  | mload hv hk =>
    cases hrel with | op _ hs => cases hs with | cons h hs => cases hs; exact hred_mload hE hI hv hk h hr
  | mpload hv hk =>
    cases hrel with | op _ hs => cases hs with | cons h hs => cases hs; exact hred_mpload hE hI hv hk h hr
  | addrOf hv hk => cases hrel with | op _ hs => exact hred_addrOf hv hk hs hr
  | pconv => cases hrel with | op hn _ => obtain ⟨_, _, _, hf⟩ := hn; cases hf with | conv hc _ => simp [HConv, intConvKind] at hc
  | pnull => cases hrel with | op hn _ => obtain ⟨_, _, _, hf⟩ := hn; cases hf with | conv hc _ => simp [HConv, intConvKind] at hc
  | pcast hv _ =>
    cases hrel with | op hn _ =>
    obtain ⟨_, _, _, hf⟩ := hn
    cases hf with
    | conv hc _ =>
      obtain ⟨p, hp⟩ := isSome_iff'.mp hv
      obtain ⟨-, hcs⟩ := ptrVal_cast_inv hp
      obtain ⟨q₀, hq₀, -⟩ := castSameB_iff hcs
      rcases hc with hc | hc | ⟨-, ik, hik⟩
      · cases hc
      · cases hc
      · rw [hik] at hq₀; cases hq₀

end

end VerifiedCC.Logic.VCG
