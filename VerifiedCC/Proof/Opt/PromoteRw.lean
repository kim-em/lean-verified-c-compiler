/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Opt.PromoteRw
import VerifiedCC.Proof.Opt.PromoteSel
import VerifiedCC.Proof.Opt.DynOkKeep
import VerifiedCC.Proof.Ssa.Facts

/-!
# Slot promotion's rewrite: its syntactic facts (M3-c-2)

`Compile/Opt/PromoteRw.lean`'s rewrite (`rwFuncWith`), for any choice:

* **fresh temporaries** (`promT_fresh`, `promT_inj`): every candidate's
  temporary has an index above every temporary of the input, its
  blocks' and its temp entry parameter's (`Func.resParam`), and two
  candidates' temporaries of distinct indices are distinct;
* **`det` only from writes that pass `detE`** (`det_write_fail`,
  `det_stepC_of_testBit`): a write of a value `detE` does not certify
  clears its slot's `det` bit, and the bit is set after an instruction
  only if it was set before or the instruction is a write of the slot
  passing `detE`. These are local facts of one instruction, true of
  any choice whose candidates' indices are distinct (`Inj`); that a load the rewrite replaces (`replaceable`, which
  asks for the bit) reads a temporary its last write certified also
  needs the checked selection's block states at entries and edges
  (`selOk`): a hand-made choice may assert the bit at a block's start;
* **SSA construction's premises** (`funcOk_rwFuncWith`,
  `params_rwFuncWith`): the rewrite keeps `Cfg.FuncOk` and every block's
  parameters, the premises of `Opt.correct_sel` and `Opt.ssaInt_ssaSel`
  on its output;
* the header and labels kept (`rwFuncWith_name`, `block_rwFuncWith`);
  the position table is rewritten (`rwPosWith`), which no semantics
  reads.
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile.Opt

/-! ### Fresh temporaries -/

/-- **Every candidate's temporary is above every temporary of `f`**: its
blocks' (`Func.vars`) and its temp entry parameter. -/
theorem promT_fresh {f : Func} {x : ATemp} (h : x ∈ f.vars ∨ f.resParam = some x) (c : Cand) (t : Sty) :
    x.2.idx < (promT (Compile.Ssa.modulus f) c t).idx :=
  Nat.lt_of_lt_of_le (Ssa.lt_modulus_of h) (Nat.le_add_right _ _)

/-- No candidate's temporary is a temporary of `f`. -/
theorem promT_ne {f : Func} {x : ATemp} (h : x ∈ f.vars ∨ f.resParam = some x) (c : Cand) (t : Sty) :
    x ≠ ⟨t, promT (Compile.Ssa.modulus f) c t⟩ := by
  intro e; subst e; exact Nat.lt_irrefl _ (promT_fresh h c t)

/-- Two candidates' temporaries are one only for one index. -/
theorem promT_inj {N : Nat} {c c' : Cand} {t : Sty} (h : promT N c t = promT N c' t) : c.idx = c'.idx := by
  simp only [promT, Temp.mk.injEq] at h; omega

/-! ### `det` only from writes passing `detE` -/

section
variable {C : Std.HashMap SlotId Cand} {D : Claims} {s : SlotId} {c : Cand}

/-- **A write of a value `detE` does not certify clears the slot's `det`
bit.** -/
theorem det_write_fail (hI : Inj C s c) (st : St) {t : Sty} (v : Expr t) (al : Nat) (hv : detE D v = false) :
    (stepC C D st (.op (.store (.slot s) v al))).det.testBit c.idx = false ∧
      (stepC C D st (.op (.init (.slot s) v al))).det.testBit c.idx = false := by
  have h1 := congrArg SState.det (proj_stepC (D := D) hI st (.op (.store (.slot s) v al)))
  have h2 := congrArg SState.det (proj_stepC (D := D) hI st (.op (.init (.slot s) v al)))
  simp only [proj, step1, ite_true, hv, Bool.and_false] at h1 h2
  exact ⟨h1, h2⟩

/-- A write instruction of slot `s` with a value `detE` certifies. -/
def CertWrite (D : Claims) (s : SlotId) (i : Inst) : Prop :=
  ∃ (t : Sty) (v : Expr t) (al : Nat), detE D v = true ∧
    (i = .op (.store (.slot s) v al) ∨ i = .op (.init (.slot s) v al))

/-- **The `det` bit is set after an instruction only if it was set
before or the instruction is a write of the slot that `detE`
certifies.** -/
theorem det_stepC_of_testBit (hI : Inj C s c) (st : St) (i : Inst)
    (h : (stepC C D st i).det.testBit c.idx = true) :
    st.det.testBit c.idx = true ∨ CertWrite D s i := by
  have hp := congrArg SState.det (proj_stepC (D := D) hI st i)
  simp only [proj] at hp
  rw [hp] at h
  unfold step1 at h
  split at h
  · split at h <;> simp_all
  · split at h <;> simp_all [SState.zero]
  · next s' v al =>
    split at h
    · next e =>
      subst e
      cases hv : detE D v
      · simp [hv] at h
      · exact .inr ⟨_, v, al, hv, .inl rfl⟩
    · exact .inl h
  · next s' v al =>
    split at h
    · next e =>
      subst e
      cases hv : detE D v
      · simp [hv] at h
      · exact .inr ⟨_, v, al, hv, .inr rfl⟩
    · exact .inl h
  · exact .inl h

/-- A load `replaceable` accepts is of a slot whose `det` bit is set. -/
theorem replaceable_det (hI : Inj C s c) {st : St} (h : replaceable C st s = true) :
    st.det.testBit c.idx = true ∧ st.set.testBit c.idx = true := by
  simp only [replaceable, hI.1, Bool.and_eq_true] at h
  exact ⟨h.2, h.1⟩

end

/-! ### The rewrite's shape -/

/-- The rewrite as a map of each block (`mapBlocks`): the prologue
(`prologueAt`, at the entry only) and the rewritten body. -/
def rwBlk (f : Func) (σ : Sel) (l : IR.Label) (b : Block) : Block :=
  { b with body := prologueAt f σ.cands l ++ rwBodyP (candTab σ.cands) σ.claims (Compile.Ssa.modulus f) (σ.st l) b.body }

theorem rwFuncWith_eq (f : Func) (σ : Sel) :
    rwFuncWith f σ = { mapBlocks (rwBlk f σ) f with pos := rwPosWith f σ } := rfl

@[simp] theorem rwFuncWith_name (f : Func) (σ : Sel) : (rwFuncWith f σ).name = f.name := rfl
@[simp] theorem rwFuncWith_entry (f : Func) (σ : Sel) : (rwFuncWith f σ).entry = f.entry := rfl
@[simp] theorem rwFuncWith_params (f : Func) (σ : Sel) : (rwFuncWith f σ).params = f.params := rfl
@[simp] theorem rwFuncWith_resParam (f : Func) (σ : Sel) : (rwFuncWith f σ).resParam = f.resParam := rfl
@[simp] theorem rwFuncWith_slots (f : Func) (σ : Sel) : (rwFuncWith f σ).slots = f.slots := rfl
@[simp] theorem rwFuncWith_dyns (f : Func) (σ : Sel) : (rwFuncWith f σ).dyns = f.dyns := rfl
@[simp] theorem rwFuncWith_sig (f : Func) (σ : Sel) : (rwFuncWith f σ).sig = f.sig := rfl
@[simp] theorem rwFuncWith_va (f : Func) (σ : Sel) : (rwFuncWith f σ).va = f.va := rfl
@[simp] theorem rwFuncWith_tables (f : Func) (σ : Sel) : (rwFuncWith f σ).tables = f.tables := rfl

theorem block_rwFuncWith (f : Func) (σ : Sel) (l : IR.Label) :
    (rwFuncWith f σ).block l =
      (f.block l).map (rwBlk f σ l) := by
  rw [rwFuncWith_eq]; exact block_mapBlocks _ f l

theorem labels_rwFuncWith (f : Func) (σ : Sel) : (rwFuncWith f σ).blocks.map (·.1) = f.blocks.map (·.1) := by
  simp [rwFuncWith, Function.comp_def]

theorem mem_rwFuncWith_blocks {f : Func} {σ : Sel} {l : IR.Label} {b' : Block} (h : (l, b') ∈ (rwFuncWith f σ).blocks) :
    ∃ b, (l, b) ∈ f.blocks ∧ b' = rwBlk f σ l b := by
  simp only [rwFuncWith, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨⟨l₀, b₀⟩, hm, rfl, rfl⟩ := h
  exact ⟨b₀, hm, rfl⟩

/-- An instruction of the rewrite is an input instruction or an `op`. -/
theorem mem_rwInstP {C : Std.HashMap SlotId Cand} {D : Claims} {N : Nat} {st : St} {i j : Inst}
    (h : j ∈ rwInstP C D N st i) : j = i ∨ ∃ o, j = .op o := by
  unfold rwInstP at h
  split at h
  · split at h
    · split at h
      · simp only [List.mem_singleton] at h; exact .inr ⟨_, h⟩
      · simp only [List.mem_singleton] at h; exact .inl h
    · simp only [List.mem_singleton] at h; exact .inl h
  all_goals first
    | (simp only [List.mem_singleton] at h; exact .inl h)
    | (unfold rwWrite at h
       split at h
       · split at h
         · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
           rcases h with h | h
           · exact .inl h
           · exact .inr ⟨_, h⟩
         · simp only [List.mem_singleton] at h; exact .inl h
       · simp only [List.mem_singleton] at h; exact .inl h)

theorem mem_rwBodyP {C : Std.HashMap SlotId Cand} {D : Claims} {N : Nat} :
    ∀ {st : St} {body : List Inst} {j : Inst}, j ∈ rwBodyP C D N st body → j ∈ body ∨ ∃ o, j = .op o
  | _, [], _, h => by simp [rwBodyP] at h
  | st, i :: is, j, h => by
    simp only [rwBodyP, List.mem_append] at h
    rcases h with h | h
    · rcases mem_rwInstP h with rfl | h
      · exact .inl (List.mem_cons_self ..)
      · exact .inr h
    · rcases mem_rwBodyP h with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr h

/-- An instruction of the prologue is an `op`, a load. -/
theorem mem_prologueAt {f : Func} {cs : List Cand} {l : IR.Label} {j : Inst} (h : j ∈ prologueAt f cs l) :
    ∃ o, j = .op o := by
  unfold prologueAt at h
  split at h
  · simp only [prologue, List.mem_filterMap] at h
    obtain ⟨c, -, hc⟩ := h
    split at hc
    · cases hc; exact ⟨_, rfl⟩
    · cases hc
  · simp at h

/-- An instruction of the prologue loads a parameter candidate's slot. -/
theorem mem_prologueAt_load {f : Func} {cs : List Cand} {l : IR.Label} {j : Inst} (h : j ∈ prologueAt f cs l) :
    ∃ c ∈ cs, c.par = true ∧ ∃ (x : Temp c.ty) (a : Nat), j = .op (.load x (.slot c.slot) a .plain) := by
  unfold prologueAt at h
  split at h
  · simp only [prologue, List.mem_filterMap] at h
    obtain ⟨c, hc, hj⟩ := h
    split at hj
    · next hp => cases hj; exact ⟨c, hc, hp, _, _, rfl⟩
    · cases hj
  · simp at h

/-- An instruction of a rewritten block is an input instruction or an `op`. -/
theorem mem_rwBlk {f : Func} {σ : Sel} {l : IR.Label} {b : Block} {j : Inst} (h : j ∈ (rwBlk f σ l b).body) :
    j ∈ b.body ∨ ∃ o, j = .op o := by
  simp only [rwBlk, List.mem_append] at h
  rcases h with h | h
  · exact .inr (mem_prologueAt h)
  · exact mem_rwBodyP h

/-! ### SSA construction's premises on the output -/

theorem edgeOk_rwFuncWith {f : Func} {σ : Sel} {e : Edge} : EdgeOk (rwFuncWith f σ) e ↔ EdgeOk f e := by
  unfold EdgeOk
  rw [block_rwFuncWith]
  constructor
  · rintro ⟨blk', hb, hp⟩
    obtain ⟨blk, hb', rfl⟩ := Option.map_eq_some_iff.mp hb
    exact ⟨blk, hb', hp⟩
  · rintro ⟨blk, hb, hp⟩
    exact ⟨rwBlk f σ e.target blk, by rw [hb]; rfl, hp⟩

/-- **The rewrite keeps `Cfg.FuncOk`**, a premise of SSA construction on
its output (`Opt.correct_sel`, `Opt.ssaInt_ssaSel`). -/
theorem funcOk_rwFuncWith {f : Func} (σ : Sel) (h : FuncOk f) : FuncOk (rwFuncWith f σ) where
  labels := by rw [labels_rwFuncWith]; exact h.labels
  entry := by
    obtain ⟨blk, hb, hp⟩ := h.entry
    exact ⟨rwBlk f σ f.entry blk,
      by rw [rwFuncWith_entry, block_rwFuncWith, hb]; rfl, hp⟩
  edges := by
    intro l blk' hm e he
    obtain ⟨blk, hm', rfl⟩ := mem_rwFuncWith_blocks hm
    exact edgeOk_rwFuncWith.mpr (h.edges l blk hm' e he)
  slotIds := h.slotIds
  dynIds := h.dynIds
  disjoint := h.disjoint
  slots := by
    intro l blk' hm i hi s hs
    obtain ⟨blk, hm', rfl⟩ := mem_rwFuncWith_blocks hm
    rcases mem_rwBlk hi with hi | ⟨o, rfl⟩
    · exact h.slots l blk hm' i hi s hs
    · simp [Inst.slots] at hs
  allocs := by
    intro l blk' hm i hi s hs
    obtain ⟨blk, hm', rfl⟩ := mem_rwFuncWith_blocks hm
    rcases mem_rwBlk hi with hi | ⟨o, rfl⟩
    · exact h.allocs l blk hm' i hi s hs
    · simp [Inst.allocSlots] at hs
  dynAllocs := by
    intro l blk' hm i hi s hs
    obtain ⟨blk, hm', rfl⟩ := mem_rwFuncWith_blocks hm
    rcases mem_rwBlk hi with hi | ⟨o, rfl⟩
    · exact h.dynAllocs l blk hm' i hi s hs
    · simp [Inst.dynSlots] at hs
  firsts := by
    intro l blk' hm s hs
    obtain ⟨blk, hm', rfl⟩ := mem_rwFuncWith_blocks hm
    exact h.firsts l blk hm' s hs
  params := h.params
  paramsNodup := h.paramsNodup
  sig := h.sig
  resVa := h.resVa

/-- **The rewrite keeps every block's parameters**, so their
distinctness, the other premise of SSA construction. -/
theorem params_rwFuncWith {f : Func} {σ : Sel} (h : ∀ lb ∈ f.blocks, lb.2.params.Nodup) :
    ∀ lb ∈ (rwFuncWith f σ).blocks, lb.2.params.Nodup := by
  rintro ⟨l, b'⟩ hm
  obtain ⟨b, hm', rfl⟩ := mem_rwFuncWith_blocks hm
  exact h (l, b) hm'

/-- **The body the pass reports is the rewrite in SSA form**
(`promoteBody`), and it never falls back. -/
theorem promote_changed {u : Compile.Opt.UnitCtx} {f h : Func} {ne : h ≠ f}
    (e : promote.run u f = .changed h ne) : h = promoteBody f := by
  simp only [promote] at e
  split at e
  · split at e
    · cases e; rfl
    · cases e
  · cases e

theorem promote_not_fallback (u : Compile.Opt.UnitCtx) (f : Func) : promote.run u f ≠ .fallback := by
  simp only [promote]
  split
  · split <;> nofun
  · nofun

end VerifiedCC.Proof.Opt
