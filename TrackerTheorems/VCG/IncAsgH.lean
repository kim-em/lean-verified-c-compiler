/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.IncAsg
import TrackerTheorems.VCG.HeapDest

/-!
# `*(O + I) = R` through a pointer that may be an ambiguous `malloc` result

The twin of `VerifiedCCLogic/IncAsg.lean`'s `exec_asgInc` for an `O`
whose value `p0` points to offset `o0` of block `bo` (`PtrTo`, which
admits the literal block pointer `.blk bo o0 .whole` as well as an
ambiguity of `malloc`'s, `.amb`, whose choice may be unrecorded). The
evaluation runs in the real memory. The pointer addition by `k` (`I`'s
value, negated if `S.sub`, times the element size) gives `r0`
(`Mem.PtrAdd` on `m.norm p0`). For `k ≠ 0` it records the choice of an
unrecorded ambiguity (`Mem.commitAdd`, memory `mC`); `r0` is a block
pointer. For `k = 0` it records nothing, and `r0` is `m.norm p0`: still
an ambiguity if neither candidate is ruled out, whose choice the store
then records (`Mem.Store` commits its location, memory `mF`, `mC`
committed at `r0`). Every other step and order is `IncAsg.lean`'s: `I`'s
store made at once or pending past the pointer addition, the indirection
and the assignment. The assignment's own store is made, or deferred only
when committing its location leaves memory unchanged (`Red.defer`).
`O` is evaluated before the pointer addition and `R` before the store,
each before or after `I`'s store. The agreement premises (`agO`, `agR`)
ask more: that their values agree with `m`'s in every memory of `InMH`.

This is a parallel copy of `IncAsg.lean`'s forms (`PFH`, `DFH`, `AFH`)
over the location `r0` (`IncAsg.lean`'s literal `q`). Folding `IAS` into
it (`q` being the case `p0 = .blk bo o0`) is a follow-up.
-/

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

namespace VerifiedCC.Logic.VCG

/-! ### Memories -/

theorem setMem_commit (m : Mem) (p : Ptr) (c : Bool) (b : BlockId) (off : Nat) (bs : List AByte) :
    setMem (m.commit p c) b off bs = (setMem m b off bs).commit p c := by
  unfold setMem
  rw [PtrTo.commit_blocks]
  split
  · cases p with
    | amb b₁ b₂ i s =>
      simp only [Mem.commit, Mem.choiceOf, Mem.update]
      by_cases hc : m.ambChoice (m.ambRep i) = none <;> simp [hc] <;> rfl
    | _ => rfl
  · rfl

theorem setMem_commitAdd (m : Mem) (p : Ptr) (k : Int) (b : BlockId) (off : Nat) (bs : List AByte) :
    setMem (m.commitAdd p k) b off bs = (setMem m b off bs).commitAdd p k := by
  unfold Mem.commitAdd; split
  · rfl
  · exact setMem_commit _ _ _ _ _ _

theorem blockSize_setMem (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) (x : BlockId) :
    (setMem m b off bs).blockSize x = m.blockSize x := by
  unfold setMem; split
  · by_cases e : x = b
    · subst e; simp_all [Mem.blockSize, Mem.update, Mem.setBytes]
    · simp [Mem.blockSize, Mem.update, e]
  · rfl

/-- A write of bytes keeps the normalization of a pointer value already
obtained (`Mem.norm`): it changes no choice, liveness or size. (A
pointer cell's bytes, and so a load, may change.) -/
theorem norm_setMem (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) (p : Ptr) :
    (setMem m b off bs).norm p = m.norm p := by
  have hA : ∀ x, (setMem m b off bs).aliveB x = m.aliveB x := by
    intro x; unfold setMem; split
    · by_cases e : x = b
      · subst e; simp_all [Mem.aliveB, Mem.update, Mem.setBytes]
      · simp [Mem.aliveB, Mem.update, e]
    · rfl
  have hS : ∀ x, (setMem m b off bs).blockSize x = m.blockSize x := by
    intro x; unfold setMem; split
    · by_cases e : x = b
      · subst e; simp_all [Mem.blockSize, Mem.update, Mem.setBytes]
      · simp [Mem.blockSize, Mem.update, e]
    · rfl
  cases p <;> simp [Mem.norm, hA, hS]

theorem PtrTo.setMem {m : Mem} {q : Ptr} {b : BlockId} {off : Nat} (h : PtrTo m q b off) (x : BlockId) (o : Nat)
    (bs : List AByte) : PtrTo (VerifiedCC.Logic.setMem m x o bs) q b off := by
  unfold VerifiedCC.Logic.setMem; split
  · rename_i blk hx; exact h.update hx rfl rfl
  · exact h

/-- **Pointer arithmetic is a function** of the pointer and the amount,
in two memories that agree on block sizes. -/
theorem ptrAdd_det {m m' : Mem} (hsz : ∀ x, m'.blockSize x = m.blockSize x) {p : Ptr} {k : Int} {r r' : Ptr}
    (h : m.PtrAdd p k r) (h' : m'.PtrAdd p k r') : r = r' := by
  cases h <;> cases h' <;> first | rfl | omega | skip
  rename_i b₁ _ _ _ blk hb _ _ _ blk' _ hb' _ _
  have e := hsz b₁
  simp only [Mem.blockSize, hb, hb'] at e
  rw [e]

theorem cellVal_commit (m : Mem) (p : Ptr) (c : Bool) (b n : Nat) (s : Bool) (al : Nat) :
    cellVal (m.commit p c) b n s al = cellVal m b n s al := by
  simp [cellVal, PtrTo.commit_blocks]

theorem cellVal_commitAdd (m : Mem) (p : Ptr) (k : Int) (b n : Nat) (s : Bool) (al : Nat) :
    cellVal (m.commitAdd p k) b n s al = cellVal m b n s al := by
  unfold Mem.commitAdd; split
  · rfl
  · exact cellVal_commit _ _ _ _ _ _ _

/-! ### The shape of the evaluation -/

/-- `IncAsg.lean`'s numbers, with `O`'s value `p0` and the location
`r0` the pointer addition gives. -/
structure IASH extends IAS where
  p0 : Ptr
  r0 : Ptr

namespace IASH
variable (S : IASH)

/-- The pointer addition's amount. -/
abbrev kk (T : Target) : Int := (if S.sub then -S.vI T else S.vI T) * S.sz
/-- The memory after the pointer addition. -/
abbrev mC (T : Target) (m : Mem) : Mem := m.commitAdd S.p0 (S.kk T)
/-- The memory after the assignment's store commits its location. -/
abbrev mF (T : Target) (m : Mem) : Mem := (S.mC T m).commit S.r0 true

end IASH

/-- The memories of the run's commit stages: before the pointer
addition, after its commit (`mC`), or after the assignment's store
commits its location (`mF`, the commit only, before the bytes are
written), each with or without `I`'s store. -/
def IASH.InMH (T : Target) (m M : Mem) (S : IASH) : Prop :=
  ∃ B, (B = m ∨ B = S.mC T m ∨ B = S.mF T m) ∧ (M = B ∨ M = S.mS T B)

/-- **The premises of `*(O + I) = R`**, `O` pointing to `bo` at `o0`. -/
structure IASH.OK (L : Linked) (a : Act) (m : Mem) (S : IASH) : Prop where
  inc : Inc ⟨L, a⟩ m S.lv S.inc S.k S.ct S.bx S.n S.s S.al S.x S.r S.kl
  ptr : ptrVal ⟨L, a⟩ m S.O = some S.p0
  to : PtrTo m S.p0 S.bo S.o0
  o0le : S.o0 ≤ m.blockSize S.bo
  add : m.PtrAdd (m.norm S.p0) (S.kk L.target) S.r0
  off : (S.o0 : Int) + S.kk L.target = S.off
  ne : S.bo ≠ S.bx
  vol : volFree ⟨L, a⟩ S.Lx = true
  acc : accessOf L.target (L.enums a.unit) S.tL = some (S.c, S.alA)
  slot : SlotAt m S.bo S.off S.c.size S.alA
  enc : Mem.encode S.c S.w = some S.bs
  val : AsgVal ⟨L, a⟩ m S.Lx S.R S.c S.w
  agO : ∀ M, S.InMH L.target m M → ∀ e₀, Sub e₀ S.O → ValsAgree ⟨L, a⟩ M m e₀
  agR : ∀ M, S.InMH L.target m M → ∀ e₀, Sub e₀ S.R → ValsAgree ⟨L, a⟩ M m e₀
  avO : LoadsAvoid ⟨L, a⟩ m S.bx S.O
  avR : LoadsAvoid ⟨L, a⟩ m S.bx S.R

/-! ### The forms -/

section
variable (L : Linked) (a : Act) (m : Mem) (S : IASH)

/-- The forms of `O + I` with `I`'s value known, in the memory before
`I`'s store (`PFH` adds it): the node before the pointer addition, the
pointer value `r0` after it (possibly an ambiguity). -/
inductive PVH : RExpr → Mem → Prop
  | node {kO fp} : PE ⟨L, a⟩ m S.O kO → TAvoid S.bx kO → WAt S.bx fp →
      PVH (.op (.ptrAdd S.O S.I S.sz S.sub) S.tP [kO, .val (.int (S.vI L.target)) fp]) m
  | val {fp} : WAt S.bx fp → PVH (.val (.ptr S.r0) fp) (S.mC L.target m)

/-- The forms of `O + I`. -/
inductive PFH : RExpr → Mem → Prop
  | src : PFH (.src S.P) m
  | node {kO kI} : PE ⟨L, a⟩ m S.O kO → TAvoid S.bx kO → IF L a m S.toIAS kI →
      PFH (.op (.ptrAdd S.O S.I S.sz S.sub) S.tP [kO, kI]) m
  | vd {k B} : PVH L a m S k B → PFH k (S.mS L.target B)
  | vp {k B} : PVH L a m S k B → PFH (.pend (S.iP L.target) k) B

/-- The forms of `*(O + I)` with `I`'s value known. -/
inductive LVH : RExpr → Mem → Prop
  | node {k B} : PVH L a m S k B → LVH (.op (.deref S.P S.sb) S.tL [k]) B
  | loc {fp} : WAt S.bx fp → LVH (.loc S.r0 fp) (S.mC L.target m)

/-- The forms of `*(O + I)`. -/
inductive DFH : RExpr → Mem → Prop
  | src : DFH (.src S.Lx) m
  | node {k M} : PFH L a m S k M → DFH (.op (.deref S.P S.sb) S.tL [k]) M
  | vd {k B} : LVH L a m S k B → DFH k (S.mS L.target B)
  | vp {k B} : LVH L a m S k B → DFH (.pend (S.iP L.target) k) B

/-- The forms of `*(O + I) = R`. -/
inductive AFH : RExpr → Mem → Prop
  | src : AFH (.src S.A) m
  | node {kL kR M} : DFH L a m S kL M → PE ⟨L, a⟩ m S.R kR → TAvoid S.bx kR →
      AFH (.op (.assign S.Lx S.R) S.ty [kL, kR]) M
  | vp {kL kR B} : LVH L a m S kL B → PE ⟨L, a⟩ m S.R kR → TAvoid S.bx kR →
      AFH (.pend (S.iP L.target) (.op (.assign S.Lx S.R) S.ty [kL, kR])) B
  | done {fp} : AFH (.val S.w fp) (setMem (S.mS L.target (S.mF L.target m)) S.bo S.off S.bs)
  | pA {fp} : AFH (.pend S.aP (.val S.w fp)) (S.mS L.target (S.mF L.target m))
  | pI {fp} : AFH (.pend (S.iP L.target) (.val S.w fp)) (setMem (S.mF L.target m) S.bo S.off S.bs)
  | pIA {fp} : AFH (.pend (S.iP L.target) (.pend S.aP (.val S.w fp))) (S.mF L.target m)

end

/-! ### The memories of the run -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : IASH}

theorem IASH.blocks_mC (T : Target) (m : Mem) : (S.mC T m).blocks = m.blocks := by
  unfold IASH.mC Mem.commitAdd; split
  · rfl
  · exact PtrTo.commit_blocks _ _ _

theorem IASH.blocks_mF (T : Target) (m : Mem) : (S.mF T m).blocks = m.blocks := by
  unfold IASH.mF; rw [PtrTo.commit_blocks]; exact S.blocks_mC T m

theorem IASH.InMH.blocks_bo (hS : S.OK L a m) {M : Mem} (hM : S.InMH L.target m M) : M.blocks S.bo = m.blocks S.bo := by
  obtain ⟨B, hB, rfl | rfl⟩ := hM
  · rcases hB with rfl | rfl | rfl
    · rfl
    · rw [S.blocks_mC]
    · rw [S.blocks_mF]
  · rw [storeMem_blocks_ne hS.ne]
    rcases hB with rfl | rfl | rfl
    · rfl
    · rw [S.blocks_mC]
    · rw [S.blocks_mF]

theorem IASH.OK.slotM (hS : S.OK L a m) {M : Mem} (hM : S.InMH L.target m M) : SlotAt M S.bo S.off S.c.size S.alA := by
  obtain ⟨blk, hb, hok, hw⟩ := hS.slot
  exact ⟨blk, by rw [IASH.InMH.blocks_bo hS hM]; exact hb, hok, hw⟩

theorem IASH.OK.shape (hS : S.OK L a m) {M : Mem} (hM : S.InMH L.target m M) : shapeOf M S.bo = shapeOf m S.bo :=
  shapeOf_of_blocks (IASH.InMH.blocks_bo hS hM)

theorem IASH.inM_m : S.InMH L.target m m := ⟨m, .inl rfl, .inl rfl⟩
theorem IASH.inM_mS : S.InMH L.target m (S.mS L.target m) := ⟨m, .inl rfl, .inr rfl⟩
theorem IASH.inM_mC : S.InMH L.target m (S.mC L.target m) := ⟨_, .inr (.inl rfl), .inl rfl⟩
theorem IASH.inM_mSC : S.InMH L.target m (S.mS L.target (S.mC L.target m)) := ⟨_, .inr (.inl rfl), .inr rfl⟩
theorem IASH.inM_mF : S.InMH L.target m (S.mF L.target m) := ⟨_, .inr (.inr rfl), .inl rfl⟩
theorem IASH.inM_mSF : S.InMH L.target m (S.mS L.target (S.mF L.target m)) := ⟨_, .inr (.inr rfl), .inr rfl⟩

/-- `I`'s variable in the memories the pointer addition and the store
commit: they change no block. -/
theorem IASH.OK.incC (hS : S.OK L a m) :
    Inc ⟨L, a⟩ (S.mC L.target m) S.lv S.inc S.k S.ct S.bx S.n S.s S.al S.x S.r S.kl :=
  ⟨hS.inc.var, by rw [cellVal_commitAdd]; exact hS.inc.cell, hS.inc.arith⟩

theorem IASH.OK.incF (hS : S.OK L a m) :
    Inc ⟨L, a⟩ (S.mF L.target m) S.lv S.inc S.k S.ct S.bx S.n S.s S.al S.x S.r S.kl :=
  ⟨hS.inc.var, by rw [cellVal_commit, cellVal_commitAdd]; exact hS.inc.cell, hS.inc.arith⟩

/-- `I`'s variable after the assignment's store. -/
theorem IASH.OK.incA (hS : S.OK L a m) :
    Inc ⟨L, a⟩ (setMem (S.mF L.target m) S.bo S.off S.bs) S.lv S.inc S.k S.ct S.bx S.n S.s S.al S.x S.r S.kl :=
  ⟨hS.inc.var, by rw [cellVal_setMem_ne hS.ne.symm]; exact hS.incF.cell, hS.inc.arith⟩

theorem IASH.OK.stores (hS : S.OK L a m) :
    storeMem (setMem (S.mF L.target m) S.bo S.off S.bs) S.bx S.n (S.wI L.target) =
      setMem (S.mS L.target (S.mF L.target m)) S.bo S.off S.bs := by
  simp only [IAS.mS, storeMem_eq_setMem]
  exact setMem_comm hS.ne

theorem IASH.mS_commitAdd (T : Target) (M : Mem) :
    (S.mS T M).commitAdd S.p0 (S.kk T) = S.mS T (M.commitAdd S.p0 (S.kk T)) := by
  simp only [IAS.mS, storeMem_eq_setMem]; exact (setMem_commitAdd _ _ _ _ _ _).symm

theorem IASH.mS_commit (T : Target) (M : Mem) (p : Ptr) :
    (S.mS T M).commit p true = S.mS T (M.commit p true) := by
  simp only [IAS.mS, storeMem_eq_setMem]; exact (setMem_commit _ _ _ _ _ _).symm

/-- `O`'s value points to `bo` before the pointer addition, either side
of `I`'s store. -/
theorem IASH.OK.toM (hS : S.OK L a m) {s : Bool} :
    PtrTo (if s then S.mS L.target m else m) S.p0 S.bo S.o0 := by
  cases s
  · exact hS.to
  · simp only [IAS.mS, storeMem_eq_setMem, ite_true]; exact hS.to.setMem _ _ _

/-- **The location** points to the object after the pointer addition,
either side of `I`'s store. -/
theorem IASH.OK.r0To (hS : S.OK L a m) {s : Bool} :
    PtrTo (if s then S.mS L.target (S.mC L.target m) else S.mC L.target m) S.r0 S.bo S.off := by
  obtain ⟨blk, hb, hok, -⟩ := hS.slot
  have h0 : 0 ≤ (S.o0 : Int) + S.kk L.target := by rw [hS.off]; omega
  have hle : (S.o0 : Int) + S.kk L.target ≤ blk.size := by rw [hS.off]; have := hok.2.2.2.1; omega
  have h := (hS.to.ptrAdd hb hok.2.1 h0 hle hS.add).2
  rw [hS.off, Int.toNat_natCast] at h
  cases s
  · exact h
  · simp only [IAS.mS, storeMem_eq_setMem, ite_true]; exact h.setMem _ _ _

end


/-! ### `I`, from its premises alone

`IncAsg.lean`'s `IF` lemmas, taking `I`'s premises (`Inc`) rather than
`IAS.PtrOK`'s, whose `O` is a block pointer. -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : IAS}
variable (hi : Inc ⟨L, a⟩ m S.lv S.inc S.k S.ct S.bx S.n S.s S.al S.x S.r S.kl)
include hi

theorem _root_.VerifiedCC.Logic.IF.inertH {k r₀ x k' : RExpr} (h : IF L a m S k) (hp : Plug k r₀ x k') : Inert L a m r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hl =>
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · exact hi.inert_node hl
    · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; exact he₀.inert
  | pend =>
    cases hp with
    | here => exact hi.inert_pend
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val

theorem _root_.VerifiedCC.Logic.IF.inertRetH {k r₀ x k' : RExpr} (h : IF L a m S k) (hp : PlugRet k r₀ x k') : Inert L a m r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hl =>
    rcases plugRet_single hp with rfl | ⟨_, hp'⟩
    · exact hi.inert_node hl
    · obtain ⟨_, he₀⟩ := plugRet_PE hp' hl; exact he₀.inert
  | pend =>
    cases hp with
    | here => exact hi.inert_pend
    | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val

/-- **The steps of `I`**: to another of its forms, with less work left,
or to its value, the store made. -/
theorem _root_.VerifiedCC.Logic.IF.stepH {k r₀ x k' : RExpr} {m' : Mem} (h : IF L a m S k) (hp : Plug k r₀ x k')
    (hred : Red ⟨L, a⟩ r₀ m x m') :
    (m' = m ∧ IF L a m S k' ∧ incW S.lv k' < incW S.lv k) ∨
      (∃ fp, k' = .val (.int (S.vI L.target)) fp ∧ WAt S.bx fp ∧ m' = S.mS L.target m) := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      have hl : Good ⟨L, a⟩ m S.lv := by
        obtain ⟨rr, t, l, he, hb, -⟩ := hi.var
        rw [he]; exact .inr (.inl ⟨rr, t, l, rfl, by simp [hb]⟩)
      exact .inl ⟨rfl, .node (.src hl), by simp [incW, Wl, W]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node kk hl =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨kk', hp'', rfl⟩
    · rcases hi.red_node_wat hl hred with ⟨fp, hf, rfl, rfl⟩ | ⟨fp, hf, rfl, rfl⟩
      · exact .inr ⟨fp, rfl, hf, rfl⟩
      · exact .inl ⟨rfl, .pend hf, by simp [incW]⟩
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp'' hl
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp'' hw
      exact .inl ⟨rfl, .node (back hx), by simp [incW, Wl]; omega⟩
  | @pend fp hf =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hi.red_pend hred
      exact .inr ⟨fp, rfl, hf, rfl⟩
    | pend hp'' => obtain ⟨rfl, -⟩ := plug_val hp''; cases hred

/-- `I` has a step. -/
theorem _root_.VerifiedCC.Logic.IF.existsH {k : RExpr} (h : IF L a m S k) :
    ∃ r₀ x k' m', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ m x m' ∧ r₀.isBuiltin = false := by
  obtain ⟨blk, hb, hok⟩ := cellAt_of_cellVal hi.cell
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node kk hl =>
    cases hdl : kk.done with
    | none =>
      obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, he₀.not_builtin⟩
    | some _ =>
      obtain ⟨r', m'', hred⟩ := hi.red_exists (pre := S.pre) (fe := S.fe) (ty := S.tyI) hl (by simp [hdl])
        hi.cell
      exact ⟨_, _, _, _, .here, hred, rfl⟩
  | pend => exact ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb) hok.2.1, rfl⟩


end

/-! ### `O + I` -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : IASH}

theorem IASH.OK.o_done (hS : S.OK L a m) {kO : RExpr} (hO : PE ⟨L, a⟩ m S.O kO) (hd : kO.done.isSome) :
    ∃ fp, Reads fp ∧ kO = .val (.ptr S.p0) fp := by
  obtain ⟨q, fp, hq, hf, rfl⟩ := hO.done_ptr hd (by simp [hS.ptr])
  rw [hS.ptr] at hq; cases hq; exact ⟨fp, hf, rfl⟩

/-- **The pointer addition is inert** before it, either side of `I`'s
store. -/
theorem IASH.OK.inert_ptrAdd (hS : S.OK L a m) {s : Bool} {kO kI : RExpr}
    (hO : PE ⟨L, a⟩ m S.O kO) (htO : TAvoid S.bx kO)
    (hI : kI.done.isSome → ∃ fp, kI = .val (.int (S.vI L.target)) fp ∧ WAt S.bx fp) :
    Inert L a (if s then S.mS L.target m else m) (.op (.ptrAdd S.O S.I S.sz S.sub) S.tP [kO, kI]) := by
  have hM : S.InMH L.target m (if s then S.mS L.target m else m) := by
    cases s
    · exact IASH.inM_m
    · exact IASH.inM_mS
  have hex : ∀ M₁, Shape (if s then S.mS L.target m else m) M₁ → SlotAt M₁ S.bo S.off S.c.size S.alA →
      (∀ k ∈ [kO, kI], k.done.isSome) →
      ∃ r' m', Red ⟨L, a⟩ (.op (.ptrAdd S.O S.I S.sz S.sub) S.tP [kO, kI]) M₁ r' m' := by
    intro M₁ hsh hsl hd
    obtain ⟨f₁, hf₁, rfl⟩ := hS.o_done hO (hd kO (by simp))
    obtain ⟨f₂, rfl, hf₂⟩ := hI (hd kI (by simp))
    have hc := not_conflict_avoid hf₁ (fun t ht => htO t (by simpa [RExpr.touched] using ht)) hf₂
    obtain ⟨blk, hb, hok, -⟩ := hsl
    have hP := (hS.toM (s := s)).shape hsh
    have hsz : S.o0 ≤ blk.size := by
      have h1 := hsh.size S.bo
      have h2 : M₁.blockSize S.bo = blk.size := by simp [Mem.blockSize, hb]
      have h3 : (if s then S.mS L.target m else m).blockSize S.bo = m.blockSize S.bo := by
        simp only [Mem.blockSize, IASH.InMH.blocks_bo hS hM]
      have := hS.o0le; omega
    obtain ⟨r, hr⟩ := hP.ptrAdd_exists hb hok.2.1 hok.2.2.1 hsz (by rw [hS.off]; omega)
      (by rw [hS.off]; have := hok.2.2.2.1; omega)
    exact ⟨_, _, .ptrAdd (noConflict_pair hc.1 hc.2) hr⟩
  have hsl := hS.slotM hM
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by intro _ _ _ he hagg; cases he; simp [AggNodeIn] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu with
      | placed hrm hs hn => exact hn (hex _ (Shape.revealMore hrm) (slotAt_revealMore hrm hsl) hs.1)
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
      | earlyRead hl => simp [compoundLhs] at hl
      | earlyVolObj hl => simp [compoundLhs] at hl
    slice := fun hs => hex _ (.refl _) hsl hs.1 }

/-- The pointer addition's step, its operands evaluated: `r0`, in the
memory with its commit (`Mem.commitAdd`). -/
theorem IASH.OK.red_ptrAdd (hS : S.OK L a m) {s : Bool} {kO kI : RExpr} (hO : PE ⟨L, a⟩ m S.O kO)
    {fp : Footprint} (hf : WAt S.bx fp) (hkI : kI = .val (.int (S.vI L.target)) fp) {r' : RExpr} {M' : Mem}
    (hred : Red ⟨L, a⟩ (.op (.ptrAdd S.O S.I S.sz S.sub) S.tP [kO, kI]) (if s then S.mS L.target m else m) r' M') :
    M' = (if s then S.mS L.target (S.mC L.target m) else S.mC L.target m) ∧
      ∃ fp', r' = .val (.ptr S.r0) fp' ∧ WAt S.bx fp' := by
  subst hkI
  cases hred
  case ptrAdd p' hpa =>
    obtain ⟨hq', hf₁⟩ := hO.ptr_inv
    rw [hS.ptr] at hq'; cases hq'
    have hn : (if s then S.mS L.target m else m).norm S.p0 = m.norm S.p0 := by
      cases s
      · rfl
      · simp only [ite_true, IAS.mS, storeMem_eq_setMem, norm_setMem]
    rw [hn] at hpa
    have := ptrAdd_det (fun x => by
      cases s
      · rfl
      · simp only [ite_true, IAS.mS, storeMem_eq_setMem, blockSize_setMem]) hS.add hpa
    have := this.symm
    subst this
    refine ⟨?_, _, rfl, wat_append (wat_reads hf₁) hf⟩
    cases s
    · rfl
    · simp only [ite_true]; exact S.mS_commitAdd _ _
  case pendLift i _ _ _ hk =>
    match i, hk with
    | 0, hk => simp at hk; subst hk; exact hO.not_pend.elim
    | 1, hk => simp at hk
  all_goals simp_all [storeLhs, compoundLhs, vmStride]

end

/-! #### `O + I` with `I`'s value known -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : IASH}

/-- The memory of a form at stage `B`, before (`false`) or after
(`true`) `I`'s store. -/
abbrev IASH.at (T : Target) (s : Bool) (B : Mem) (S : IASH) : Mem := if s then S.mS T B else B

theorem PVH.stage {k : RExpr} {B : Mem} (h : PVH L a m S k B) : B = m ∨ B = S.mC L.target m := by
  cases h
  · exact .inl rfl
  · exact .inr rfl

theorem PVH.inM {k : RExpr} {B : Mem} (h : PVH L a m S k B) (s : Bool) : S.InMH L.target m (S.at L.target s B) := by
  rcases h.stage with rfl | rfl <;> cases s
  · exact IASH.inM_m
  · exact IASH.inM_mS
  · exact IASH.inM_mC
  · exact IASH.inM_mSC

theorem PVH.wat {k : RExpr} {B : Mem} (h : PVH L a m S k B) : WAt S.bx k.touched := by
  cases h with
  | node hO _ hf => simpa [RExpr.touched, touchedList] using wat_append (wat_reads (bx := S.bx) hO.reads) hf
  | val hf => simpa [RExpr.touched] using hf

theorem PVH.nc {k : RExpr} {B : Mem} (h : PVH L a m S k B) : ¬ ExprConflict k := by
  cases h with
  | node hO ht hf =>
    have hc := hO.not_conflict ht (show WAt S.bx (RExpr.val (.int (S.vI L.target)) _).touched from hf)
    exact not_exprConflict_two hO.not_exprConflict not_exprConflict_val (not_kidsConflict_pair hc.1 hc.2)
  | val => exact not_exprConflict_val

theorem PVH.not_pend {k : RExpr} {B : Mem} (h : PVH L a m S k B) {st : PendStore} {e : RExpr} : k ≠ .pend st e := by
  cases h <;> simp

theorem PVH.done_r {k : RExpr} {B : Mem} (h : PVH L a m S k B) (hd : k.done.isSome) :
    ∃ fp, k = .val (.ptr S.r0) fp ∧ WAt S.bx fp ∧ B = S.mC L.target m := by
  cases h with
  | node => simp [RExpr.done] at hd
  | val hf => exact ⟨_, rfl, hf, rfl⟩

variable (hS : S.OK L a m)
include hS

theorem PVH.inert {s : Bool} {k r₀ x k' : RExpr} {B : Mem} (h : PVH L a m S k B)
    (hp : Plug k r₀ x k') : Inert L a (S.at L.target s B) r₀ := by
  cases h with
  | node hO ht hf =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact hS.inert_ptrAdd hO ht (fun _ => ⟨_, rfl, hf⟩)
    · exact hO.inert_agree (hS.agO _ ((PVH.node hO ht hf).inM s)) hp'
    · obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
  | val => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val

theorem PVH.inertRet {s : Bool} {k r₀ x k' : RExpr} {B : Mem} (h : PVH L a m S k B)
    (hp : PlugRet k r₀ x k') : Inert L a (S.at L.target s B) r₀ := by
  cases h with
  | node hO ht hf =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact hS.inert_ptrAdd hO ht (fun _ => ⟨_, rfl, hf⟩)
    · exact hO.inertRet_agree (hS.agO _ ((PVH.node hO ht hf).inM s)) hp'
    · obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
  | val => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val

/-- **The steps of `O + I` with `I`'s value known**: `O`'s keep the
memory, the pointer addition commits (`mC`). -/
theorem PVH.step {s : Bool} {k r₀ x k' : RExpr} {B M' : Mem} (h : PVH L a m S k B)
    (hp : Plug k r₀ x k') (hred : Red ⟨L, a⟩ r₀ (S.at L.target s B) x M') :
    ∃ B', M' = S.at L.target s B' ∧ PVH L a m S k' B' ∧ pW S.O S.lv k' < pW S.O S.lv k := by
  cases h with
  | node hO ht hf =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kO', hp', rfl⟩ | ⟨_, hp', rfl⟩
    · obtain ⟨rfl, fp', rfl, hf'⟩ := hS.red_ptrAdd (s := s) hO hf rfl hred
      exact ⟨_, by cases s <;> rfl, .val hf', by simp [pW]⟩
    · obtain ⟨rfl, hO', ht', hw⟩ := hO.step_agree (hS.agO _ ((PVH.node hO ht hf).inM s)) hS.avO ht hp' hred
      exact ⟨m, rfl, .node hO' ht' hf, by simp [pW, incW]; omega⟩
    · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | val => obtain ⟨rfl, -⟩ := plug_val hp; cases hred

theorem PVH.exists {s : Bool} {k : RExpr} {B : Mem} (h : PVH L a m S k B) (hd : k.done = none) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ (S.at L.target s B) x M' ∧ r₀.isBuiltin = false := by
  cases h with
  | val => simp [RExpr.done] at hd
  | @node kO fp hO ht hf =>
    have hO' := hO.agree (hS.agO _ ((PVH.node hO ht hf).inM s))
    cases hdO : kO.done with
    | none =>
      obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hO' hdO
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, he₀.not_builtin⟩
    | some _ =>
      obtain ⟨r', M', hred⟩ := (hS.inert_ptrAdd (s := s) hO ht (fun _ => ⟨_, rfl, hf⟩)).slice
        ⟨by intro k hk; simp at hk; rcases hk with rfl | rfl; · rw [hdO]; rfl
            · rfl, by simp [NodeInSlice]⟩
      exact ⟨_, _, _, _, .here, hred, rfl⟩

end

/-! #### `O + I` -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : IASH}

theorem PFH.inM {k : RExpr} {M : Mem} (h : PFH L a m S k M) : S.InMH L.target m M := by
  cases h with
  | src => exact IASH.inM_m
  | node => exact IASH.inM_m
  | vd hv => exact hv.inM true
  | vp hv => exact hv.inM false

theorem PFH.wat {k : RExpr} {M : Mem} (h : PFH L a m S k M) : WAt S.bx k.touched := by
  cases h with
  | src => exact wat_nil
  | node hO _ hI => simpa [RExpr.touched, touchedList] using wat_append (wat_reads (bx := S.bx) hO.reads) hI.wat
  | vd hv => exact hv.wat
  | vp hv => simpa [RExpr.touched] using hv.wat

theorem PFH.nc {k : RExpr} {M : Mem} (h : PFH L a m S k M) : ¬ ExprConflict k := by
  cases h with
  | src => exact not_exprConflict_src
  | node hO ht hI =>
    have hc := hO.not_conflict ht hI.wat
    exact not_exprConflict_two hO.not_exprConflict hI.nc (not_kidsConflict_pair hc.1 hc.2)
  | vd hv => exact hv.nc
  | vp hv => exact not_exprConflict_pend' hv.nc

theorem PFH.done_r {k : RExpr} {M : Mem} (h : PFH L a m S k M) (hd : k.done.isSome) :
    ∃ fp, k = .val (.ptr S.r0) fp ∧ WAt S.bx fp ∧ M = S.mS L.target (S.mC L.target m) := by
  cases h with
  | src => simp [RExpr.done] at hd
  | node => simp [RExpr.done] at hd
  | vd hv => obtain ⟨fp, rfl, hf, rfl⟩ := hv.done_r hd; exact ⟨fp, rfl, hf, rfl⟩
  | vp => simp [RExpr.done] at hd

variable (hS : S.OK L a m)
include hS

/-- `I`'s premises (`Inc`) hold before and after the pointer addition's
commit (`mC`), for its pending store's later firing. -/
theorem IASH.OK.incAt {B : Mem} (hB : B = m ∨ B = S.mC L.target m) :
    Inc ⟨L, a⟩ B S.lv S.inc S.k S.ct S.bx S.n S.s S.al S.x S.r S.kl := by
  rcases hB with rfl | rfl
  · exact hS.inc
  · exact hS.incC

theorem PFH.inert {k r₀ x k' : RExpr} {M : Mem} (h : PFH L a m S k M) (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hO ht hI =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact hS.inert_ptrAdd (s := false) hO ht (fun hd => by rw [hI.not_done] at hd; cases hd)
    · obtain ⟨_, he₀, -⟩ := plug_PE hp' hO; exact he₀.inert
    · exact hI.inertH hS.inc hp'
  | vd hv => exact hv.inert hS (s := true) hp
  | vp hv =>
    cases hp with
    | here => exact (hS.incAt hv.stage).inert_pend
    | pend hp' => exact hv.inert hS (s := false) hp'

theorem PFH.inertRet {k r₀ x k' : RExpr} {M : Mem} (h : PFH L a m S k M) (hp : PlugRet k r₀ x k') :
    Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hO ht hI =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact hS.inert_ptrAdd (s := false) hO ht (fun hd => by rw [hI.not_done] at hd; cases hd)
    · obtain ⟨_, he₀⟩ := plugRet_PE hp' hO; exact he₀.inert
    · exact hI.inertRetH hS.inc hp'
  | vd hv => exact hv.inertRet hS (s := true) hp
  | vp hv =>
    cases hp with
    | here => exact (hS.incAt hv.stage).inert_pend
    | pend hp' => exact hv.inertRet hS (s := false) hp'

/-- **The steps of `O + I`.** -/
theorem PFH.step {k r₀ x k' : RExpr} {M M' : Mem} (h : PFH L a m S k M) (hp : Plug k r₀ x k')
    (hred : Red ⟨L, a⟩ r₀ M x M') : PFH L a m S k' M' ∧ pW S.O S.lv k' < pW S.O S.lv k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨.node (.src (good_of_ptrVal hS.ptr)) TAvoid.src .src, by simp [pW, W, incW] <;> omega⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node kO kI hO ht hI =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kO', hp', rfl⟩ | ⟨kI', hp', rfl⟩
    · cases hred
      case pendLift i _ _ _ hk =>
        match i, hk with
        | 0, hk => simp at hk; subst hk; exact hO.not_pend.elim
        | 1, hk =>
          simp at hk; subst hk
          obtain ⟨rfl, fp, rfl, hf⟩ := hI.not_pendLift rfl
          exact ⟨by simpa using PFH.vp (.node hO ht hf), by simp [pW, incW]⟩
      all_goals first
        | (simp_all [storeLhs, compoundLhs, vmStride]; done)
        | (cases hI; done)
        | skip
    · obtain ⟨rfl, hO', ht', hw⟩ := hO.step_agree (fun e₀ _ => valsAgree_refl e₀) hS.avO ht hp' hred
      exact ⟨.node hO' ht' hI, by simp [pW]; omega⟩
    · rcases hI.stepH hS.inc hp' hred with ⟨rfl, hI', hw⟩ | ⟨fp, rfl, hf, rfl⟩
      · exact ⟨.node hO ht hI', by simp [pW]; omega⟩
      · refine ⟨.vd (.node hO ht hf), ?_⟩
        cases hI <;> simp [pW, incW]
  | @vd k B hv =>
    obtain ⟨B', rfl, hv', hw⟩ := hv.step hS (s := true) hp hred
    exact ⟨.vd hv', hw⟩
  | @vp k B hv =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := (hS.incAt hv.stage).red_pend hred
      exact ⟨.vd hv, by simp [pW]⟩
    | pend hp' =>
      obtain ⟨B', rfl, hv', hw⟩ := hv.step hS (s := false) hp' hred
      exact ⟨.vp hv', by simp [pW]; omega⟩

theorem PFH.exists {k : RExpr} {M : Mem} (h : PFH L a m S k M) (hd : k.done = none) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node kO kI hO ht hI =>
    cases hdO : kO.done with
    | none =>
      obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hO hdO
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, he₀.not_builtin⟩
    | some _ =>
      obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := hI.existsH hS.inc
      exact ⟨_, _, _, _, .kid (i := 1) rfl hp, hred, hb⟩
  | vd hv => exact hv.exists hS (s := true) hd
  | vp hv =>
    obtain ⟨blk, hb, hok⟩ := cellAt_of_cellVal (hS.incAt hv.stage).cell
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb) hok.2.1, rfl⟩

end

/-! ### `*(O + I)` -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : IASH}

/-- **The indirection is inert** when its operand, once a value, is `r0`. -/
theorem inert_derefR {M : Mem} {k : RExpr} (hk : k.done.isSome → ∃ fp, k = .val (.ptr S.r0) fp) :
    Inert L a M (.op (.deref S.P S.sb) S.tL [k]) := by
  have hex : ∀ M₁, (∀ k' ∈ [k], k'.done.isSome) → ∃ r' m', Red ⟨L, a⟩ (.op (.deref S.P S.sb) S.tL [k]) M₁ r' m' := by
    intro M₁ hd
    obtain ⟨fp, rfl⟩ := hk (hd k (by simp))
    exact ⟨_, _, .deref⟩
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by intro _ _ _ he hagg; cases he; simp [AggNodeIn] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu with
      | placed hrm hs hn => exact hn (hex _ hs.1)
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
    slice := fun hs => hex _ hs.1 }

/-- The indirection's step, its operand a value: it forms the location
`r0` (C17 6.5.3.2p4); the later access checks the object there. -/
theorem red_derefR {M M' : Mem} {k r' : RExpr} (hk : ∀ st e, k ≠ .pend st e)
    (hq : k.done.isSome → ∃ fp, k = .val (.ptr S.r0) fp ∧ WAt S.bx fp)
    (hred : Red ⟨L, a⟩ (.op (.deref S.P S.sb) S.tL [k]) M r' M') :
    M' = M ∧ ∃ fp, k = .val (.ptr S.r0) fp ∧ r' = .loc S.r0 fp ∧ WAt S.bx fp := by
  cases hred
  case deref => obtain ⟨_, he, hf⟩ := hq rfl; cases he; exact ⟨rfl, _, rfl, rfl, hf⟩
  case pendLift i _ _ _ hk' =>
    match i, hk' with
    | 0, hk' => simp at hk'; exact (hk _ _ hk').elim
  all_goals simp_all [storeLhs]

theorem LVH.stage {k : RExpr} {B : Mem} (h : LVH L a m S k B) : B = m ∨ B = S.mC L.target m := by
  cases h with
  | node hv => exact hv.stage
  | loc => exact .inr rfl

theorem LVH.inM {k : RExpr} {B : Mem} (h : LVH L a m S k B) (s : Bool) : S.InMH L.target m (S.at L.target s B) := by
  rcases h.stage with rfl | rfl <;> cases s
  · exact IASH.inM_m
  · exact IASH.inM_mS
  · exact IASH.inM_mC
  · exact IASH.inM_mSC

theorem LVH.wat {k : RExpr} {B : Mem} (h : LVH L a m S k B) : WAt S.bx k.touched := by
  cases h with
  | node hv => simpa [RExpr.touched, touchedList] using hv.wat
  | loc hf => simpa [RExpr.touched] using hf

theorem LVH.nc {k : RExpr} {B : Mem} (h : LVH L a m S k B) : ¬ ExprConflict k := by
  cases h with
  | node hv => exact not_exprConflict_one hv.nc
  | loc => exact not_exprConflict_loc

theorem LVH.not_pend {k : RExpr} {B : Mem} (h : LVH L a m S k B) {st : PendStore} {e : RExpr} : k ≠ .pend st e := by
  cases h <;> simp

theorem LVH.done_r {k : RExpr} {B : Mem} (h : LVH L a m S k B) (hd : k.done.isSome) :
    ∃ fp, k = .loc S.r0 fp ∧ WAt S.bx fp ∧ B = S.mC L.target m := by
  cases h with
  | node => simp [RExpr.done] at hd
  | loc hf => exact ⟨_, rfl, hf, rfl⟩

theorem LVH.not_bitField {k : RExpr} {B : Mem} (h : LVH L a m S k B) :
    ∀ x c i t ks, k ≠ .op (.bitField x c i) t ks := by
  intro x c i t ks he; cases h <;> cases he

theorem DFH.inM {k : RExpr} {M : Mem} (h : DFH L a m S k M) : S.InMH L.target m M := by
  cases h with
  | src => exact IASH.inM_m
  | node hk => exact hk.inM
  | vd hv => exact hv.inM true
  | vp hv => exact hv.inM false

theorem DFH.wat {k : RExpr} {M : Mem} (h : DFH L a m S k M) : WAt S.bx k.touched := by
  cases h with
  | src => exact wat_nil
  | node hk => simpa [RExpr.touched, touchedList] using hk.wat
  | vd hv => exact hv.wat
  | vp hv => simpa [RExpr.touched] using hv.wat

theorem DFH.nc {k : RExpr} {M : Mem} (h : DFH L a m S k M) : ¬ ExprConflict k := by
  cases h with
  | src => exact not_exprConflict_src
  | node hk => exact not_exprConflict_one hk.nc
  | vd hv => exact hv.nc
  | vp hv => exact not_exprConflict_pend' hv.nc

theorem DFH.done_r {k : RExpr} {M : Mem} (h : DFH L a m S k M) (hd : k.done.isSome) :
    ∃ fp, k = .loc S.r0 fp ∧ WAt S.bx fp ∧ M = S.mS L.target (S.mC L.target m) := by
  cases h with
  | src => simp [RExpr.done] at hd
  | node => simp [RExpr.done] at hd
  | vd hv => obtain ⟨fp, rfl, hf, rfl⟩ := hv.done_r hd; exact ⟨fp, rfl, hf, rfl⟩
  | vp => simp [RExpr.done] at hd

theorem DFH.not_bitField {k : RExpr} {M : Mem} (h : DFH L a m S k M) :
    ∀ x c i t ks, k ≠ .op (.bitField x c i) t ks := by
  intro x c i t ks he
  cases h with
  | src => cases he
  | node => cases he
  | vd hv => exact hv.not_bitField _ _ _ _ _ he
  | vp => cases he

variable (hS : S.OK L a m)
include hS

theorem LVH.inert {s : Bool} {k r₀ x k' : RExpr} {B : Mem} (h : LVH L a m S k B)
    (hp : Plug k r₀ x k') : Inert L a (S.at L.target s B) r₀ := by
  cases h with
  | node hv =>
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · exact inert_derefR fun hd => (hv.done_r hd).imp fun _ h => h.1
    · exact hv.inert hS hp'
  | loc => obtain ⟨rfl, -⟩ := plug_loc hp; exact inert_loc

theorem LVH.inertRet {s : Bool} {k r₀ x k' : RExpr} {B : Mem} (h : LVH L a m S k B)
    (hp : PlugRet k r₀ x k') : Inert L a (S.at L.target s B) r₀ := by
  cases h with
  | node hv =>
    rcases plugRet_single hp with rfl | ⟨_, hp'⟩
    · exact inert_derefR fun hd => (hv.done_r hd).imp fun _ h => h.1
    · exact hv.inertRet hS hp'
  | loc => obtain ⟨rfl, -⟩ := plugRet_loc hp; exact inert_loc

theorem LVH.step {s : Bool} {k r₀ x k' : RExpr} {B M' : Mem} (h : LVH L a m S k B)
    (hp : Plug k r₀ x k') (hred : Red ⟨L, a⟩ r₀ (S.at L.target s B) x M') :
    ∃ B', M' = S.at L.target s B' ∧ LVH L a m S k' B' ∧ dW S.O S.lv k' < dW S.O S.lv k := by
  cases h with
  | node hv =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₁, hp', rfl⟩
    · obtain ⟨rfl, fp, rfl, rfl, hf⟩ := red_derefR (fun _ _ => hv.not_pend)
        (fun hd => (hv.done_r hd).imp fun _ h => ⟨h.1, h.2.1⟩) hred
      obtain ⟨-, -, -, rfl⟩ := hv.done_r rfl
      exact ⟨_, rfl, .loc hf, by simp [dW]⟩
    · obtain ⟨B', rfl, hv', hw⟩ := hv.step hS hp' hred
      exact ⟨B', rfl, .node hv', by simp [dW]; omega⟩
  | loc => obtain ⟨rfl, -⟩ := plug_loc hp; cases hred

theorem LVH.exists {s : Bool} {k : RExpr} {B : Mem} (h : LVH L a m S k B) (hd : k.done = none) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ (S.at L.target s B) x M' ∧ r₀.isBuiltin = false := by
  cases h with
  | @node k₁ B hv =>
    cases hd₁ : k₁.done with
    | none =>
      obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := hv.exists hS (s := s) hd₁
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
    | some _ =>
      obtain ⟨fp, rfl, -⟩ := hv.done_r (by simp [hd₁])
      exact ⟨_, _, _, _, .here, .deref, rfl⟩
  | loc => simp [RExpr.done] at hd

theorem DFH.inert {k r₀ x k' : RExpr} {M : Mem} (h : DFH L a m S k M) (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hk =>
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · exact inert_derefR fun hd => (hk.done_r hd).imp fun _ h => h.1
    · exact hk.inert hS hp'
  | vd hv => exact hv.inert hS (s := true) hp
  | vp hv =>
    cases hp with
    | here => exact (hS.incAt hv.stage).inert_pend
    | pend hp' => exact hv.inert hS (s := false) hp'

theorem DFH.inertRet {k r₀ x k' : RExpr} {M : Mem} (h : DFH L a m S k M) (hp : PlugRet k r₀ x k') :
    Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hk =>
    rcases plugRet_single hp with rfl | ⟨_, hp'⟩
    · exact inert_derefR fun hd => (hk.done_r hd).imp fun _ h => h.1
    · exact hk.inertRet hS hp'
  | vd hv => exact hv.inertRet hS (s := true) hp
  | vp hv =>
    cases hp with
    | here => exact (hS.incAt hv.stage).inert_pend
    | pend hp' => exact hv.inertRet hS (s := false) hp'

/-- **The steps of `*(O + I)`.** -/
theorem DFH.step {k r₀ x k' : RExpr} {M M' : Mem} (h : DFH L a m S k M) (hp : Plug k r₀ x k')
    (hred : Red ⟨L, a⟩ r₀ M x M') : DFH L a m S k' M' ∧ dW S.O S.lv k' < dW S.O S.lv k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨.node .src, by simp [dW, pW]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node k₁ M₁ hk =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₂, hp', rfl⟩
    · by_cases hpe : ∃ st e, k₁ = .pend st e
      · obtain ⟨st, e, rfl⟩ := hpe
        cases hk with
        | vp hv =>
          cases hred
          case pendLift i _ _ _ hk' =>
            match i, hk' with
            | 0, hk' =>
              simp at hk'; obtain ⟨rfl, rfl⟩ := hk'
              exact ⟨by simpa using DFH.vp (.node hv), by simp [dW, pW]; omega⟩
          all_goals simp_all [storeLhs, compoundLhs, vmStride]
        | vd hv => exact (hv.not_pend rfl).elim
      · obtain ⟨rfl, fp, rfl, rfl, hf⟩ := red_derefR (fun st e he => hpe ⟨st, e, he⟩)
          (fun hd => (hk.done_r hd).imp fun _ h => ⟨h.1, h.2.1⟩) hred
        obtain ⟨-, -, -, rfl⟩ := hk.done_r rfl
        exact ⟨.vd (.loc hf), by simp [dW]⟩
    · obtain ⟨hk', hw⟩ := hk.step hS hp' hred
      exact ⟨.node hk', by simp [dW]; omega⟩
  | vd hv =>
    obtain ⟨B', rfl, hv', hw⟩ := hv.step hS (s := true) hp hred
    exact ⟨.vd hv', hw⟩
  | vp hv =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := (hS.incAt hv.stage).red_pend hred
      exact ⟨.vd hv, by simp [dW]⟩
    | pend hp' =>
      obtain ⟨B', rfl, hv', hw⟩ := hv.step hS (s := false) hp' hred
      exact ⟨.vp hv', by simp [dW]; omega⟩

theorem DFH.exists {k : RExpr} {M : Mem} (h : DFH L a m S k M) (hd : k.done = none) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node k₁ M₁ hk =>
    cases hd₁ : k₁.done with
    | none =>
      obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := hk.exists hS hd₁
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
    | some _ =>
      obtain ⟨fp, rfl, -⟩ := hk.done_r (by simp [hd₁])
      exact ⟨_, _, _, _, .here, .deref, rfl⟩
  | vd hv => exact hv.exists hS (s := true) hd
  | vp hv =>
    obtain ⟨blk, hb, hok⟩ := cellAt_of_cellVal (hS.incAt hv.stage).cell
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb) hok.2.1, rfl⟩

end

/-! ### The assignment -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : IASH}

theorem IASH.OK.ty (hS : S.OK L a m) :
    S.tL.quals.volatile = false ∧ ((∃ k, S.tL.ty = .int k ∧ k ≠ .bool) ∨ ∃ q, S.tL.ty = .pointer q) := by
  rcases hS.val with ⟨n, s, v, -, -, ht, -⟩ | ⟨q, -, -, ht, -⟩
  · obtain ⟨k, hk, hb, hv⟩ := intTy_ty ht; exact ⟨hv, .inl ⟨k, hk, hb⟩⟩
  · obtain ⟨q', hq, hv⟩ := ptrTy_ty ht; exact ⟨hv, .inr ⟨q', hq⟩⟩

theorem IASH.OK.len (hS : S.OK L a m) : S.bs.length = S.c.size := by
  have he := hS.enc
  rcases hS.val with ⟨n, s, v, hc, hw, -⟩ | ⟨q, hc, hw, -⟩
  · rw [hc] at he ⊢; rw [hw] at he; exact encode_length he (.inl ⟨n, s, v, rfl, rfl⟩)
  · rw [hw] at he; exact encode_length he (.inr ⟨q, hc, rfl⟩)

theorem IASH.OK.rhs_good (hS : S.OK L a m) : Good ⟨L, a⟩ m S.R := by
  rcases hS.val with ⟨n, s, v, -, -, -, hr⟩ | ⟨q, -, -, -, hr⟩
  · exact .inl (by simp [hr])
  · exact .inr (.inr (.inl (by simp [hr])))

theorem IASH.OK.rhs_done (hS : S.OK L a m) {kr : RExpr} (hk : PE ⟨L, a⟩ m S.R kr) (hd : kr.done.isSome) :
    ∃ fp, Reads fp ∧ kr = .val S.w fp := by
  rcases hS.val with ⟨n, s, v, -, hw, -, hr⟩ | ⟨q, -, hw, -, hr⟩
  · obtain ⟨x, fp, hx, hf, rfl⟩ := hk.done_val hd (by simp [hr])
    rw [hr] at hx; cases hx; exact ⟨fp, hf, by rw [hw]⟩
  · obtain ⟨x, fp, hx, hf, rfl⟩ := hk.done_ptr hd (by simp [hr])
    rw [hr] at hx; cases hx; exact ⟨fp, hf, by rw [hw]⟩

theorem IASH.OK.red_asgVal (hS : S.OK L a m) {M : Mem} (hsl : SlotAt M S.bo S.off S.c.size S.alA)
    {w : Val} (hw : S.w = w) {r : Ptr} (_hr : S.r0 = r) (hP : PtrTo M r S.bo S.off) {R : Ast.Expr}
    {f₁ f₂ : Footprint} {v' : Val} {fp' : Footprint} {M' : Mem}
    (hred : Red ⟨L, a⟩ (.op (.assign S.Lx R) S.ty [.loc r f₁, .val w f₂]) M (.val v' fp') M') :
    v' = w ∧ M' = setMem (M.commit r true) S.bo S.off S.bs ∧
      fp'.getLast? = some (asgLTouch M S.Lx S.bo S.off S.c) := by
  obtain ⟨htv, hty⟩ := hS.ty
  have ha := hS.acc
  cases hred
  all_goals first
    | (rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp_all [Ast.Expr.ty]; done)
    | skip
  have hacc := ‹accessOf L.target (L.enums a.unit) _ = some _›
  have hst := ‹M.Store _ _ _ _ _ _ _›
  simp only [Ast.Expr.ty] at hacc
  rw [ha] at hacc
  simp only [Option.some.injEq, Prod.mk.injEq] at hacc
  obtain ⟨rfl, rfl⟩ := hacc
  obtain ⟨rfl, rfl, rfl⟩ := store_ptrTo_inv hsl hP (hw ▸ hS.enc) hst
  exact ⟨rfl, rfl, by simp [asgLTouch]⟩

/-- **The assignment's steps**, its operands evaluated, through a
location pointing to the object: the store, made with the location
committed, or deferred when the commit changes nothing (`Red.defer`). -/
theorem IASH.OK.red_asg (hS : S.OK L a m) {M : Mem} (hsl : SlotAt M S.bo S.off S.c.size S.alA)
    {w : Val} (hw : S.w = w) {r : Ptr} (hr : S.r0 = r) (hP : PtrTo M r S.bo S.off) {R : Ast.Expr}
    {f₁ f₂ : Footprint} {r' : RExpr} {M' : Mem}
    (hred : Red ⟨L, a⟩ (.op (.assign S.Lx R) S.ty [.loc r f₁, .val w f₂]) M r' M') :
    (∃ fp, r' = .val w fp ∧ M' = setMem (M.commit r true) S.bo S.off S.bs) ∨
      (∃ fp, r' = .pend S.aP (.val w fp) ∧ M' = M ∧ M.commit r true = M) := by
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨rfl, rfl, -⟩ := hS.red_asgVal hsl hw hr hP hred
    exact .inl ⟨fp', rfl, rfl⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f ks m₀ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl' hnc hin hlast hww hb₁ hb₂ hcm =>
      obtain ⟨rfl, rfl, hl'⟩ := hS.red_asgVal hsl hw hr hP hin
      rw [hl'] at hlast
      cases hlast
      have hcm' : M.commit r true = M := ‹_›
      rw [hcm'] at hb₂ ⊢
      obtain ⟨blk, hb, -⟩ := hsl
      have hlen := hS.len
      simp only [asgLTouch] at hb₁ hb₂ ⊢
      rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
      rw [setMem_blocks_self hb] at hb₂
      have hbe := Option.some.inj hb₂; subst hbe
      refine .inr ⟨fp₀, ?_, ?_, ?_⟩
      · have := getBytes_setBytes_at blk S.off S.bs
        rw [hlen] at this
        simp [asgLPend, this, rmwNode]
      · rw [← hlen]; exact setMem_revert hb rfl
      · first | trivial | exact hcm'
    | pendLift _ hk =>
      rename_i i _ _
      match i, hk with
      | 0, hk => simp at hk
      | 1, hk => simp at hk
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> simp_all [compoundLhs, vmStride]
  | .op _ _ _, hred => cases hred <;> simp_all [compoundLhs]
  | .seqd _ _ _ _, hred => cases hred
  | .hole _, hred => cases hred

/-- **The assignment is inert** in a memory where its object is a slot
the location, once evaluated, points to. -/
theorem IASH.OK.inert_asg (hS : S.OK L a m) {M : Mem} (hsl : SlotAt M S.bo S.off S.c.size S.alA)
    {kL kR : RExpr} (hL : kL.done.isSome → ∃ fp, kL = .loc S.r0 fp ∧ WAt S.bx fp ∧ PtrTo M S.r0 S.bo S.off)
    (hLb : ∀ x c i t ks, kL ≠ .op (.bitField x c i) t ks)
    (hR : PE ⟨L, a⟩ m S.R kR) (htR : TAvoid S.bx kR) :
    Inert L a M (.op (.assign S.Lx S.R) S.ty [kL, kR]) := by
  obtain ⟨htv, hty⟩ := hS.ty
  have hex : ∀ M₁, SlotAt M₁ S.bo S.off S.c.size S.alA → (∀ k ∈ [kL, kR], k.done.isSome) →
      (PtrTo M S.r0 S.bo S.off → PtrTo M₁ S.r0 S.bo S.off) →
      ∃ r' m', Red ⟨L, a⟩ (.op (.assign S.Lx S.R) S.ty [kL, kR]) M₁ r' m' := by
    intro M₁ hs hd hPM
    obtain ⟨f₁, rfl, hf₁, hP⟩ := hL (hd kL (by simp))
    obtain ⟨f₂, hf₂, rfl⟩ := hS.rhs_done hR (hd kR (by simp))
    have hc := not_conflict_avoid hf₂ (fun t ht => htR t (by simpa [RExpr.touched] using ht)) hf₁
    refine ⟨_, _, .assign htv hS.acc (noConflict_pair hc.2 hc.1) (store_ptrTo hs (hPM hP) hS.enc) ?_⟩
    exact not_writeClash_wat (wat_append hf₁ (wat_reads hf₂)) hS.ne
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by
      intro _ _ _ _ hv
      cases hv with
      | store hvol => simp [htv, Ast.Expr.ty] at hvol
    notVolRedex := by cases kL <;> cases kR <;> simp [VolRedex, htv, Ast.Expr.ty]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp [AggNodeIn, Ast.Expr.ty, *] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu with
      | placed hrm hs hn =>
        exact hn (hex _ (slotAt_revealMore hrm hsl) hs.1 fun hP => hP.shape (Shape.revealMore hrm))
      | picked _ hrc =>
        obtain ⟨_, _, _, _, hrt, -⟩ := hrc
        simp [readTarget] at hrt
      | volObj hacc htv' hen hva hres hb₁ hvt hs =>
        obtain ⟨p, f₁, v₀, f₂, rfl, rfl, he⟩ := accessed_assign hacc
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        obtain ⟨f₁', hkl, -, hP⟩ := hL (by simp [RExpr.done])
        cases hkl
        obtain ⟨blk, hb, hok, hwb⟩ := hsl
        obtain ⟨rfl, rfl⟩ := hP.resolve_inv (by simp [Mem.aliveB, hb, hok.2.1]) hres
        exact not_volTouch (by simpa using namedObj_volFree hS.vol) (SlotAt.nonvol ⟨blk, hb, hok, hwb⟩ hb₁) hvt
      | volCplxStore hvol => simp [htv, Ast.Expr.ty] at hvol
      | nullptrAccess hn =>
        cases kL <;> cases kR <;> simp only [NullptrRedex] at hn <;>
          (rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp_all [IAS.Lx, Ast.Expr.ty])
      | bitField _ hbf => cases hbf; exact hLb _ _ _ _ _ rfl
      | volBitField hba =>
        obtain ⟨x, c, i, t, ks, rfl⟩ := bfAccessed_assign hba
        exact hLb _ _ _ _ _ rfl
      | volAgg hacc _ _ htc =>
        obtain ⟨p, f₁, v₀, f₂, rfl, rfl, he⟩ := accessed_assign hacc
        simp only [Prod.mk.injEq] at he
        obtain ⟨-, rfl, -⟩ := he
        rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp_all [IAS.Lx, Ast.Expr.ty]
      | earlyRead hl' => simp [compoundLhs] at hl'
      | earlyVolObj hl' => simp [compoundLhs] at hl'
      | volVa hva => simp [vaAccessed] at hva
    slice := fun hs => hex _ hsl hs.1 id }

/-- A pending store of the assignment over its value is inert, in a
memory where its object is a slot. -/
theorem inert_pendAH {M : Mem} (hsl : SlotAt M S.bo S.off S.c.size S.alA) {fp : Footprint} :
    Inert L a M (.pend S.aP (.val S.w fp)) := inert_pendA (S := S.toIAS) hsl

end

/-! ### `*(O + I) = R` -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : IASH}

theorem AFH.nc {k : RExpr} {M : Mem} (h : AFH L a m S k M) : ¬ ExprConflict k := by
  cases h with
  | src => exact not_exprConflict_src
  | node hL hR htR =>
    have hc := not_conflict_avoid (bx := S.bx) hR.reads htR hL.wat
    exact not_exprConflict_two hL.nc hR.not_exprConflict (not_kidsConflict_pair hc.2 hc.1)
  | vp hL hR htR =>
    have hc := not_conflict_avoid (bx := S.bx) hR.reads htR hL.wat
    exact not_exprConflict_pend' (not_exprConflict_two hL.nc hR.not_exprConflict (not_kidsConflict_pair hc.2 hc.1))
  | done => exact not_exprConflict_val
  | pA => exact not_exprConflict_pend
  | pI => exact not_exprConflict_pend
  | pIA => exact not_exprConflict_pend' not_exprConflict_pend

variable (hS : S.OK L a m)
include hS

/-- The location, once evaluated by `*(O + I)`, points to the object. -/
theorem DFH.done_to {k : RExpr} {M : Mem} (h : DFH L a m S k M) :
    k.done.isSome → ∃ fp, k = .loc S.r0 fp ∧ WAt S.bx fp ∧ PtrTo M S.r0 S.bo S.off := by
  intro hd
  obtain ⟨fp, rfl, hf, rfl⟩ := h.done_r hd
  exact ⟨fp, rfl, hf, hS.r0To (s := true)⟩

theorem LVH.done_to {k : RExpr} {B : Mem} (h : LVH L a m S k B) :
    k.done.isSome → ∃ fp, k = .loc S.r0 fp ∧ WAt S.bx fp ∧ PtrTo B S.r0 S.bo S.off := by
  intro hd
  obtain ⟨fp, rfl, hf, rfl⟩ := h.done_r hd
  exact ⟨fp, rfl, hf, hS.r0To (s := false)⟩

theorem AFH.inert {k r₀ x k' : RExpr} {M : Mem} (h : AFH L a m S k M) (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hL hR htR =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact hS.inert_asg (hS.slotM hL.inM) (hL.done_to hS) hL.not_bitField hR htR
    · exact hL.inert hS hp'
    · exact hR.inert_agree (hS.agR _ hL.inM) hp'
  | vp hL hR htR =>
    cases hp with
    | here => exact (hS.incAt hL.stage).inert_pend
    | pend hp =>
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact hS.inert_asg (hS.slotM (hL.inM false)) (hL.done_to hS) hL.not_bitField hR htR
      · exact hL.inert hS (s := false) hp'
      · exact hR.inert_agree (hS.agR _ (hL.inM false)) hp'
  | done => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val
  | pA =>
    cases hp with
    | here => exact inert_pendAH (hS.slotM IASH.inM_mSF)
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
  | pI =>
    cases hp with
    | here => exact hS.incA.inert_pend
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
  | pIA =>
    cases hp with
    | here => exact hS.incF.inert_pend
    | pend hp' =>
      cases hp' with
      | here => exact inert_pendAH (hS.slotM IASH.inM_mF)
      | pend hp'' => obtain ⟨rfl, -⟩ := plug_val hp''; exact inert_val

theorem AFH.inertRet {k r₀ x k' : RExpr} {M : Mem} (h : AFH L a m S k M) (hp : PlugRet k r₀ x k') :
    Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hL hR htR =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact hS.inert_asg (hS.slotM hL.inM) (hL.done_to hS) hL.not_bitField hR htR
    · exact hL.inertRet hS hp'
    · exact hR.inertRet_agree (hS.agR _ hL.inM) hp'
  | vp hL hR htR =>
    cases hp with
    | here => exact (hS.incAt hL.stage).inert_pend
    | pend hp =>
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact hS.inert_asg (hS.slotM (hL.inM false)) (hL.done_to hS) hL.not_bitField hR htR
      · exact hL.inertRet hS (s := false) hp'
      · exact hR.inertRet_agree (hS.agR _ (hL.inM false)) hp'
  | done => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val
  | pA =>
    cases hp with
    | here => exact inert_pendAH (hS.slotM IASH.inM_mSF)
    | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
  | pI =>
    cases hp with
    | here => exact hS.incA.inert_pend
    | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
  | pIA =>
    cases hp with
    | here => exact hS.incF.inert_pend
    | pend hp' =>
      cases hp' with
      | here => exact inert_pendAH (hS.slotM IASH.inM_mF)
      | pend hp'' => obtain ⟨rfl, -⟩ := plugRet_val hp''; exact inert_val

/-- **The steps of `*(O + I) = R`.** -/
theorem AFH.step {k r₀ x k' : RExpr} {M M' : Mem} (h : AFH L a m S k M) (hp : Plug k r₀ x k')
    (hred : Red ⟨L, a⟩ r₀ M x M') : AFH L a m S k' M' ∧ aW S.O S.lv S.R k' < aW S.O S.lv S.R k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨.node .src (.src hS.rhs_good) TAvoid.src, by simp [aW, dW, W]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node kL kR M₁ hL hR htR =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kL', hp', rfl⟩ | ⟨kR', hp', rfl⟩
    · by_cases hdone : kL.done.isSome ∧ kR.done.isSome
      · obtain ⟨f₁, rfl, hf₁, rfl⟩ := hL.done_r hdone.1
        obtain ⟨f₂, hf₂, rfl⟩ := hS.rhs_done hR hdone.2
        rcases hS.red_asg (hS.slotM IASH.inM_mSC) rfl rfl (hS.r0To (s := true)) hred with
          ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl, hcm⟩
        · rw [S.mS_commit]; exact ⟨.done, by simp [aW]⟩
        · have : S.mS L.target (S.mF L.target m) = S.mS L.target (S.mC L.target m) := by
            rw [IASH.mF, ← S.mS_commit, hcm]
          rw [← this]; exact ⟨.pA, by simp [aW]⟩
      · cases hred
        case pendLift i _ _ _ hk =>
          match i, hk with
          | 0, hk =>
            simp at hk; subst hk
            cases hL with
            | vp hv => exact ⟨by simpa using AFH.vp hv hR htR, by simp [aW, dW]; omega⟩
            | vd hv => exact (hv.not_pend rfl).elim
          | 1, hk => simp at hk; subst hk; exact hR.not_pend.elim
        all_goals first
          | (simp_all [RExpr.done, compoundLhs]; done)
          | (exact (hL.not_bitField _ _ _ _ _ rfl).elim)
          | (cases ‹Red _ (.op _ _ _) _ (.val _ _) _› <;> simp_all [RExpr.done]; done)
    · obtain ⟨hL', hw⟩ := hL.step hS hp' hred
      exact ⟨.node hL' hR htR, by simp [aW]; omega⟩
    · obtain ⟨rfl, hR', htR', hw⟩ := hR.step_agree (hS.agR _ hL.inM) hS.avR htR hp' hred
      exact ⟨.node hL hR' htR', by simp [aW]; omega⟩
  | @vp kL kR B hL hR htR =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := (hS.incAt hL.stage).red_pend hred
      exact ⟨.node (.vd hL) hR htR, by simp [aW]⟩
    | pend hp =>
      rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kL', hp', rfl⟩ | ⟨kR', hp', rfl⟩
      · by_cases hdone : kL.done.isSome ∧ kR.done.isSome
        · obtain ⟨f₁, rfl, hf₁, rfl⟩ := hL.done_r hdone.1
          obtain ⟨f₂, hf₂, rfl⟩ := hS.rhs_done hR hdone.2
          rcases hS.red_asg (hS.slotM IASH.inM_mC) rfl rfl (hS.r0To (s := false)) hred with
            ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl, hcm⟩
          · exact ⟨.pI, by simp [aW]⟩
          · have : S.mF L.target m = S.mC L.target m := hcm
            rw [← this]; exact ⟨.pIA, by simp [aW]⟩
        · cases hred
          case pendLift i _ _ _ hk =>
            match i, hk with
            | 0, hk => simp at hk; subst hk; exact (hL.not_pend rfl).elim
            | 1, hk => simp at hk; subst hk; exact hR.not_pend.elim
          all_goals first
            | (simp_all [RExpr.done, compoundLhs]; done)
            | (exact (hL.not_bitField _ _ _ _ _ rfl).elim)
            | (cases ‹Red _ (.op _ _ _) _ (.val _ _) _› <;> simp_all [RExpr.done]; done)
      · obtain ⟨B', rfl, hL', hw⟩ := hL.step hS (s := false) hp' hred
        exact ⟨.vp hL' hR htR, by simp [aW]; omega⟩
      · obtain ⟨rfl, hR', htR', hw⟩ := hR.step_agree (hS.agR _ (hL.inM false)) hS.avR htR hp' hred
        exact ⟨.vp hL hR' htR', by simp [aW]; omega⟩
  | done => obtain ⟨rfl, -⟩ := plug_val hp; cases hred
  | pA =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_pendA (S := S.toIAS) (hS.slotM IASH.inM_mSF) hred
      exact ⟨.done, by simp [aW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | pI =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hS.incA.red_pend hred
      rw [hS.stores]
      exact ⟨.done, by simp [aW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | pIA =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hS.incF.red_pend hred
      exact ⟨.pA, by simp [aW]⟩
    | pend hp' =>
      cases hp' with
      | here =>
        obtain ⟨rfl, rfl⟩ := red_pendA (S := S.toIAS) (hS.slotM IASH.inM_mF) hred
        exact ⟨.pI, by simp [aW]⟩
      | pend hp'' => obtain ⟨rfl, -⟩ := plug_val hp''; cases hred

theorem AFH.exists {k : RExpr} {M : Mem} (h : AFH L a m S k M) (hd : k.done = none) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node kL kR M₁ hL hR htR =>
    cases hdL : kL.done with
    | none =>
      obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := hL.exists hS hdL
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
    | some _ =>
      cases hdR : kR.done with
      | none =>
        obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red (hR.agree (hS.agR _ hL.inM)) hdR
        exact ⟨_, _, _, _, .kid (i := 1) rfl hp, hred, he₀.not_builtin⟩
      | some _ =>
        have hin : Inert L a M (.op (.assign S.Lx S.R) S.ty [kL, kR]) :=
          hS.inert_asg (hS.slotM hL.inM) (hL.done_to hS) hL.not_bitField hR htR
        obtain ⟨r', M', hred⟩ := hin.slice
          ⟨by
            intro k hk; simp at hk
            rcases hk with rfl | rfl
            · rw [hdL]; rfl
            · rw [hdR]; rfl, by simp [NodeInSlice, Ast.Expr.ty, hS.ty.1, hS.acc]⟩
        exact ⟨_, _, _, _, .here, hred, rfl⟩
  | vp hL =>
    obtain ⟨blk, hb, hok⟩ := cellAt_of_cellVal (hS.incAt hL.stage).cell
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb) hok.2.1, rfl⟩
  | done => simp [RExpr.done] at hd
  | pA =>
    obtain ⟨blk', hb', hok', -⟩ := hS.slotM IASH.inM_mSF
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [asgLPend] using hb') hok'.2.1, rfl⟩
  | pI =>
    obtain ⟨blk', hb', hok'⟩ := cellAt_of_cellVal hS.incA.cell
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb') hok'.2.1, rfl⟩
  | pIA =>
    obtain ⟨blk, hb, hok⟩ := cellAt_of_cellVal hS.incF.cell
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb) hok.2.1, rfl⟩

end

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {S : IASH}

/-- **`*(O + I) = R` evaluates silently** to `R`'s value `w`, with `I`'s
store made, the location committed and `w`'s bytes written at the
object (module documentation). -/
theorem exec_asgIncH (hS : S.OK L a m) {ec : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm ec) :
    Exec L E log (fun st => ∃ fp, st = .expr (.val S.w fp) ec k a stk
      (setMem (S.mS L.target (S.mF L.target m)) S.bo S.off S.bs)) (.expr (.src S.A) ec k a stk m) := by
  suffices key : ∀ r M, AFH L a m S r M →
      Exec L E log (fun st => ∃ fp, st = .expr (.val S.w fp) ec k a stk
        (setMem (S.mS L.target (S.mF L.target m)) S.bo S.off S.bs)) (.expr r ec k a stk M) from key _ _ .src
  intro r
  induction hw : aW S.O S.lv S.R r using Nat.strongRecOn generalizing r with
  | ind n ih =>
    intro M h
    cases hd : r.done with
    | some _ =>
      cases h with
      | done => exact .done ⟨_, rfl⟩
      | _ => simp [RExpr.done] at hd
    | none =>
      have hstep : ∀ {l st}, Step L E log (.expr r ec k a stk M) l st →
          l = none ∧ ∃ r' M', st = .expr r' ec k a stk M' ∧ AFH L a m S r' M' ∧
            aW S.O S.lv S.R r' < aW S.O S.lv S.R r := by
        intro l st hs
        obtain ⟨rfl, r₀, x, r', M', hp, hred, rfl⟩ := step_inert (fun _ _ _ hp => h.inert hS hp)
          (fun _ _ _ hp => h.inertRet hS hp) h.nc hd hc hs
        obtain ⟨h', hw'⟩ := h.step hS hp hred
        exact ⟨rfl, r', M', rfl, h', hw'⟩
      obtain ⟨r₀, x, k', M', hp, hred, hb⟩ := h.exists hS hd
      refine .step (step_of_red h.nc hb hp hred) (fun l st hs => (hstep hs).1) ?_
      intro st hs
      obtain ⟨-, r', M', rfl, h', hw'⟩ := hstep hs
      exact ih _ (hw ▸ hw') r' rfl M' h'

variable {Q : State → Prop}

/-- **The statement `*(O + I) = R;`**, `O` possibly an ambiguous
`malloc` result (`workperm[nnt++] = i;`). -/
theorem exec_asgIncHStmt {k : Cont} {stk : List Frame} (hS : S.OK L a m)
    (h : Exec L E log Q (.stmt .null k a stk (setMem (S.mS L.target (S.mF L.target m)) S.bo S.off S.bs))) :
    Exec L E log Q (.stmt (.expr S.A) k a stk m) :=
  only_exprS.exec <| (exec_asgIncH hS notAsm_discard).bind fun _ ⟨_, he⟩ => he ▸ only_discardV.exec h

end


/-! ### Over `Reach` -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {m : Mem} {S : IASH}

theorem IASH.next_mC (T : Target) (m : Mem) : (S.mC T m).next = m.next := by
  unfold IASH.mC Mem.commitAdd; split
  · rfl
  · cases S.p0 <;> simp only [Mem.commit] <;> (try split) <;> rfl

theorem IASH.next_mF (T : Target) (m : Mem) : (S.mF T m).next = m.next := by
  unfold IASH.mF
  rw [← S.next_mC T m]
  generalize S.mC T m = M
  cases S.r0 <;> simp only [Mem.commit] <;> (try split) <;> rfl

/-- The memories before or after a commit keep `K`. -/
theorem IASH.kept_B {B : Mem} (hB : B = m ∨ B = S.mC L.target m ∨ B = S.mF L.target m) : Kept K m B := by
  rcases hB with rfl | rfl | rfl
  · exact Kept.refl _
  · exact Kept.of_blocks (S.blocks_mC _ _) (Nat.le_of_eq (S.next_mC _ _).symm)
  · exact Kept.of_blocks (S.blocks_mF _ _) (Nat.le_of_eq (S.next_mF _ _).symm)

/-- Every memory of `InMH` keeps `K`, `I`'s variable not protected. -/
theorem IASH.InMH.kept (hx : ¬ K S.bx) {M : Mem} (h : S.InMH L.target m M) : Kept K m M := by
  obtain ⟨B, hB, rfl | rfl⟩ := h
  · exact IASH.kept_B hB
  · exact (IASH.kept_B hB).trans (Kept.storeMem hx _ _)

/-- Every memory of the evaluation keeps `K` of the start's. -/
theorem AFH.kept (hx : ¬ K S.bx) (ho : ¬ K S.bo) {r : RExpr} {M : Mem} (h : AFH L a m S r M) : Kept K m M := by
  cases h with
  | src => exact Kept.refl _
  | node hL => exact hL.inM.kept hx
  | vp hL => exact (hL.inM false).kept hx
  | done => exact (IASH.inM_mSF.kept hx).trans (Kept.setMem ho _ _)
  | pA => exact IASH.inM_mSF.kept hx
  | pI => exact (IASH.inM_mF.kept hx).trans (Kept.setMem ho _ _)
  | pIA => exact IASH.inM_mF.kept hx

/-- **`*(O + I) = R` evaluates silently** to `R`'s value, `I`'s store made,
the location committed and the bytes written, neither block protected
(`exec_asgIncH`). -/
theorem reach_asgIncH (hIK : IKeep I K) (hS : S.OK L a m) {ec : ExprCont} {k : Cont} {stk : List Frame}
    (hc : NotAsm ec) (hx : ¬ K S.bx) (ho : ¬ K S.bo) (hI : I (.expr (.src S.A) ec k a stk m, log))
    (hk : ∀ fp, I (.expr (.val S.w fp) ec k a stk (setMem (S.mS L.target (S.mF L.target m)) S.bo S.off S.bs), log) →
      Reach (openLTS L E) I W Q
        (.expr (.val S.w fp) ec k a stk (setMem (S.mS L.target (S.mF L.target m)) S.bo S.off S.bs), log)) :
    Reach (openLTS L E) I W Q (.expr (.src S.A) ec k a stk m, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src S.A) ec k a stk m) rfl (AFH L a m S) (aW S.O S.lv S.R) ?_ ?_ ?_ hI ?_
    _ _ .src
  · intro r M h; exact AFH.kept hx ho h
  · intro r M h hd
    obtain ⟨r₀, x, k', M', hp, hred, hb⟩ := h.exists hS hd
    exact step_of_red h.nc hb hp hred
  · intro r M h hd l st hs
    obtain ⟨rfl, r₀, x, r', M', hp, hred, rfl⟩ := step_inert (fun _ _ _ hp => h.inert hS hp)
      (fun _ _ _ hp => h.inertRet hS hp) h.nc hd hc hs
    obtain ⟨h', hw'⟩ := h.step hS hp hred
    exact ⟨rfl, r', M', rfl, h', hw'⟩
  · intro r M h hd hI'
    cases h with
    | done => exact hk _ hI'
    | _ => simp [RExpr.done] at hd

/-- **The statement `*(O + I) = R;`**, `O` possibly an ambiguous `malloc`
result (`reach_asgIncH`). -/
theorem reach_asgIncHStmt (hIK : IKeep I K) (hS : S.OK L a m) {k : Cont} {stk : List Frame} (hx : ¬ K S.bx)
    (ho : ¬ K S.bo) (hI : I (.stmt (.expr S.A) k a stk m, log))
    (h : I (.stmt .null k a stk (setMem (S.mS L.target (S.mF L.target m)) S.bo S.off S.bs), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (setMem (S.mS L.target (S.mF L.target m)) S.bo S.off S.bs), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr S.A) k a stk m, log) :=
  Only.reachSame hIK only_exprS rfl rfl hI fun hI₀ =>
    reach_asgIncH hIK hS notAsm_discard hx ho hI₀ fun _ hI₁ => Only.reachSame hIK only_discardV rfl rfl hI₁ h

end


/-! ### Over the frame -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **The frame after the pointer addition's commit**, made at both ends. -/
theorem FrB.commitAdd (hF : FrB heap L m₀ A Sc M) (q : Ptr) (k : Int) :
    FrB heap L (m₀.commitAdd q k) A Sc (M.commitAdd q k) := by
  unfold Mem.commitAdd; split
  · exact hF
  · exact hF.commit q _

/-- **`*(O ± I) = R;` into a heap destination, `O` possibly an ambiguous
`malloc` result** (`workperm[nnt++] = i;`, `lab[i++] = prev;`). `I` is a
`++`/`--` on the variable `x`, an integer slot of the frame (`S.bx` its
block), and the element, of integer bytes, is in `S.bo`, a destination
(`HeapDest`: a block of the environment's heap, or one below the entry
memory's `next`). The frame holds after the statement: the commits of the
pointer addition and of the store (`S.mF`) made at both its ends, `x`'s
slot holding the stored value wrapped to its cell, and the element's
bytes written into both the memory and the entry memory (a no-op on the
entry memory when the block is not there, as when it was allocated after
the frame's entry). -/
theorem reach_vcg_asgIncHDest (hIK : IKeep I K) (hF : FrB heap L m₀ A Sc M) {S : IASH} (hS : S.OK L A M)
    {x : String} {s : Slot} (hl : look Sc x = some s) (hlay : s.lay = .int S.n S.s S.al) (hbx : S.bx = s.b)
    (hd : HeapDest m₀ M S.bo) {xs : List (BitVec 8)} (hbs : S.bs = xs.map AByte.int) (hKo : ¬ K S.bo)
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr S.A) k A stk M, log))
    (h : FrB heap L (VerifiedCC.Logic.setMem (S.mF L.target m₀) S.bo S.off S.bs) A
        (upd Sc x (.int (wrapInt S.s S.n (S.wI L.target))))
        (VerifiedCC.Logic.setMem (S.mS L.target (S.mF L.target M)) S.bo S.off S.bs) →
      (∀ b', K b' → b' < (VerifiedCC.Logic.setMem (S.mF L.target m₀) S.bo S.off S.bs).next) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem (S.mS L.target (S.mF L.target M)) S.bo S.off S.bs), log) →
      Reach (openLTS L E) I W Q
        (.stmt .null k A stk (VerifiedCC.Logic.setMem (S.mS L.target (S.mF L.target M)) S.bo S.off S.bs), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr S.A) k A stk M, log) := by
  have hF₂ : FrB heap L (S.mF L.target m₀) A Sc (S.mF L.target M) :=
    (hF.commitAdd S.p0 (S.kk L.target)).commit S.r0 true
  have hF₃ : FrB heap L (S.mF L.target m₀) A (upd Sc x (.int (wrapInt S.s S.n (S.wI L.target))))
      (S.mS L.target (S.mF L.target M)) := by
    simpa [IAS.mS, hbx] using hF₂.store hl hlay (S.wI L.target)
  have hd₃ : HeapDest (S.mF L.target m₀) (S.mS L.target (S.mF L.target M)) S.bo := by
    rcases hd with ⟨blk, hb, hk⟩ | hb
    · exact .inl ⟨blk, by rw [IAS.mS, storeMem_blocks_ne hS.ne, S.blocks_mF]; exact hb, hk⟩
    · exact .inr (by rw [S.next_mF]; exact hb)
  have hx : ¬ K S.bx := hbx ▸ hF.notK hK hl
  refine reach_asgIncHStmt hIK hS hx hKo hI fun hI' => h ?_ ?_ hI'
  · rw [hbs]; exact hF₃.setMemDest hd₃ xs S.off
  · intro b' hb'; rw [setMem_next, S.next_mF]; exact hK b' hb'

end

end VerifiedCC.Logic.VCG
