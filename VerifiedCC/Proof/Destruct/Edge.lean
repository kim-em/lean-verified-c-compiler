/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Destruct.Rel

/-!
# Self-moves, instructions and edges, step by step

docs/design/SSA.md, section 4: the original runs over erased self-moves
silently (`star_selfs`); a destructed instruction computes what the
original computes, except at the scratch colour (`exec_agree`); the
destructed edge's moves run one by one with no original step, and its
last step, the jump to the target, is matched by the original's edge
transfer, by the sequentialisation lemma (`edge_done`).
-/

namespace VerifiedCC.Proof.Destruct

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Backend.X64 VerifiedCC.Backend.X64.Mx VerifiedCC.Backend.X64.Destruct
open VerifiedCC.Proof.Alloc (Same ExecRel VExecRel Upd exec_rename vexec_rename aexec_rename atomHit_rename)
open VerifiedCC.Bridge.Flat (frameBase FrameMem heapAfter)

variable (P : List Mx.Unit) (FL : Bridge.FlatLayout)

theorem set_self (ρ : Regs) (d : VReg) : ρ.set d (ρ d) = ρ := by
  funext r; simp only [Regs.set]; split <;> simp_all

theorem act_regs (a : Act) : { a with regs := a.regs } = a := rfl

/-- **The original runs over self-moves silently.** -/
theorem star_selfs {a : Act} {term : Term} {stk : List Frame} {m : FMem} :
    ∀ {sl rest : List Mx.Instr}, (∀ i ∈ sl, isSelf i = true) →
      Star (Mx.lts P FL (.windows FL)) (.run a (sl ++ rest) term stk m) [] (.run a rest term stk m)
  | [], _, _ => Star.refl _
  | i :: sl, rest, h => by
    obtain ⟨d, rfl⟩ := isSelf_eq (h i List.mem_cons_self)
    have hs : Step P FL (.windows FL) (.run a (mv d d :: (sl ++ rest)) term stk m) none (.run a (sl ++ rest) term stk m) := by
      have := Step.exec (P := P) (FL := FL) (O := .windows FL) (is := sl ++ rest) (t := term) (stk := stk)
        (exec_mv P FL (ordReserved FL a stk) a m d d)
      rw [set_self] at this; exact this
    exact Star.step (l := none) hs (star_selfs (fun j hj => h j (List.mem_cons_of_mem _ hj)))

/-! ### Instructions -/

theorem agree_upd {f : Func} {ds : List VReg} {ρ₀' ρ₀ ρ' ρ : Regs} (h0 : Agree f ρ₀' ρ₀) (h : Upd id ds ρ₀' ρ₀ ρ' ρ) :
    Agree f ρ' ρ := by
  intro r hr
  by_cases hd : r ∈ ds
  · exact h.defs r hd
  · rw [h.keep' r (fun d hdm he => hd (he ▸ hdm)), h.keep r hd]
    exact h0 r hr

/-- **A destructed instruction computes what the original computes**, on
registers that agree on the instruction's uses. -/
theorem exec_agree {R : Nat → Bool} {a' a : Act} (hs : Same a' a) (m : FMem)
    {i : Mx.Instr} (hu : ∀ v ∈ i.uses, a'.regs v = a.regs v) :
    ExecRel id i.defs a'.regs a.regs (exec P FL R a' m i) (exec P FL R a m i) := by
  have := exec_rename (σ := id) P FL R hs m i (fun v hv => hu v hv) (fun _ _ _ _ hne he => hne he.symm)
  rwa [rename_id_instr] at this

theorem vexec_agree {R Ro : Nat → Bool} {a' a : Act} (hs : Same a' a) (m : FMem)
    {i : Mx.Instr} (hu : ∀ v ∈ i.uses, a'.regs v = a.regs v) :
    VExecRel id i.defs a'.regs a.regs (vexec P FL R Ro a' m i) (vexec P FL R Ro a m i) := by
  have := vexec_rename (σ := id) P FL R Ro hs m i (fun v hv => hu v hv)
  rwa [rename_id_instr] at this

theorem aexec_agree {R : Nat → Bool} {a' a : Act} (hs : Same a' a) (m : FMem)
    {i : Mx.Instr} (hu : ∀ v ∈ i.uses, a'.regs v = a.regs v) :
    VExecRel id i.defs a'.regs a.regs (aexec P FL R a' m i) (aexec P FL R a m i) := by
  have := aexec_rename (σ := id) P FL R hs m i (fun v hv => hu v hv)
  rwa [rename_id_instr] at this

theorem atomHit_agree {a' a : Act} (hs : Same a' a) {stk' stk : List Frame}
    (hv : volByte FL a' stk' = volByte FL a stk)
    {i : Mx.Instr} (hu : ∀ v ∈ i.uses, a'.regs v = a.regs v) :
    atomHit FL a' stk' i = atomHit FL a stk i := by
  have := atomHit_rename (σ := id) FL hs hv i (fun v hv => hu v hv)
  rwa [rename_id_instr] at this

/-! ### Edges -/

theorem takes_mem {a : Act} {stk : List Frame} {m : FMem} {term : Term} {e : Edge} (h : Takes FL a stk m term e) :
    e ∈ term.edges := by
  cases term with
  | jmp e' => cases h; simp [Mx.Term.edges]
  | br w c x y e₁ e₂ =>
    obtain ⟨v, _, rfl⟩ := h
    split <;> simp [Mx.Term.edges]
  | ret v => exact h.elim
  | trap => exact h.elim

theorem takes_step {a : Act} {stk : List Frame} {m : FMem} {term : Term} {e : Edge} (h : Takes FL a stk m term e)
    {ρ : Regs} {b : Block} (ht : takeEdge a e = some (ρ, b)) :
    Step P FL (.windows FL) (.run a [] term stk m) none (.run { a with regs := ρ } b.body b.term stk m) := by
  cases term with
  | jmp e' => cases h; exact Step.jmp ht
  | br w c x y e₁ e₂ =>
    obtain ⟨v, hv, rfl⟩ := h
    exact Step.br hv ht
  | ret v => exact h.elim
  | trap => exact h.elim

theorem takeEdge_of {a : Act} {e : Edge} {b : Block} (hb : a.fn.block e.target = some b)
    (hl : b.params.length = e.args.length) :
    takeEdge a e = some (assignParams a.regs b.params.reverse (e.args.map a.regs).reverse, b) := by
  unfold takeEdge
  rw [hb]
  simp [hl]

theorem seqF_eq (f : Func) {e : Edge} {bt : Block} (hbt : f.block e.target = some bt) :
    seqF f e = seq (scratch f) (copies bt.params e) := by
  unfold seqF; rw [paramsOf_eq hbt]

/-- After the whole of an edge's moves, the registers are the original's
after its transfer, except at the scratch colour. -/
theorem agree_edge {f : Func} (hok : f.Ok) {l : IR.Label} {b : Block} {term : Term} (hpos : Pos f [] term l b)
    {e : Edge} (he : e ∈ term.edges) {bt : Block} (hbt : f.block e.target = some bt)
    (hl : bt.params.length = e.args.length) {ρ₀ ρ : Regs} (h0 : Agree f ρ₀ ρ) :
    Agree f (runMoves ρ₀ (seqF f e)) (assignParams ρ bt.params.reverse (e.args.map ρ).reverse) := by
  intro r hr
  have hn : bt.params.Nodup := hok.blockParams (e.target, bt) (Func.block_mem hbt)
  rw [seqF_eq f hbt, seq_spec _ _ ρ₀ (copies_nodup hn hl)
    (fun h => vregs_block hbt (params_vregs (copies_dst h)) rfl) r hr]
  exact par_copies hn hl h0 (fun h => hpos.treg (edge_args_vregs he h) rfl) r hr

/-- **The last step of an edge**: the destructed function's jump to the
target, matched by the original's edge transfer. -/
theorem edge_done {a' a : Act} {term : Term} {l : IR.Label} {b : Block} {e : Edge} {ρ₀ : Regs} {stk' stk : List Frame}
    {m : FMem} (hs : Same a' a) (hfn : a'.fn = func a.fn) (hok : a.fn.Ok) (hpos : Pos a.fn [] term l b)
    (htk : Takes FL a stk m term e) (h0 : Agree a.fn ρ₀ a.regs) (hregs : a'.regs = runMoves ρ₀ (seqF a.fn e))
    (hstk : StkRel stk' stk) {ρ' : Regs} {b' : Block} (ht : takeEdge a' ⟨e.target, []⟩ = some (ρ', b')) :
    ∃ i s1, Step P FL (.windows FL) (.run a [] term stk m) none s1 ∧ SR FL i (.run { a' with regs := ρ' } b'.body b'.term stk' m) s1 := by
  have he := takes_mem FL htk
  obtain ⟨bt, hbt, hl⟩ := edge_target hok hpos.blk (hpos.eterm ▸ he)
  rw [takeEdge_func hfn, block_dB hbt] at ht
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at ht
  obtain ⟨rfl, rfl⟩ := ht
  simp only [dB_eq]
  refine ⟨_, _, takes_step P FL htk (takeEdge_of hbt hl), .run (RunRel.body (same_with hs _ (assignParams a.regs bt.params.reverse (e.args.map a.regs).reverse)) hfn hok ?_
    (Pos.start hbt)) hstk⟩
  rw [hregs]
  exact agree_edge hok hpos he hbt hl h0

theorem exec_mov {R : Nat → Bool} (a : Act) (m : FMem) (d s : VReg) :
    exec P FL R a m (.mov .b64 d (.reg s)) = .ok (a.regs.set d (a.regs s), m) :=
  exec_mv P FL R a m d s

theorem emF_drop {f : Func} {e : Edge} {k : Nat} (hk : k < (seqF f e).length) :
    (emF f e).drop k = mv ((seqF f e)[k]).1 ((seqF f e)[k]).2 :: (emF f e).drop (k + 1) := by
  unfold emF
  rw [← List.map_drop, ← List.map_drop, List.drop_eq_getElem_cons hk]
  rfl

theorem emF_length (f : Func) (e : Edge) : (emF f e).length = (seqF f e).length := by
  simp [emF]

theorem runMoves_take_succ {ρ : Regs} {ms : List (VReg × VReg)} {k : Nat} (hk : k < ms.length) :
    runMoves ρ (ms.take (k + 1)) = (runMoves ρ (ms.take k)).set (ms[k]).1 ((runMoves ρ (ms.take k)) (ms[k]).2) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, runMoves_append]
  rfl

/-- **The moves of an edge, and its last step.** -/
theorem edge_step {a' a : Act} {term : Term} {l : IR.Label} {b : Block} {e : Edge} {k : Nat} {ρ₀ : Regs}
    {stk' stk : List Frame} {m : FMem} (hs : Same a' a) (hfn : a'.fn = func a.fn) (hok : a.fn.Ok)
    (hpos : Pos a.fn [] term l b) (htk : Takes FL a stk m term e) (h0 : Agree a.fn ρ₀ a.regs)
    (hk : k ≤ (seqF a.fn e).length) (hregs : a'.regs = runMoves ρ₀ ((seqF a.fn e).take k)) (hstk : StkRel stk' stk)
    {lb : Option C.Event} {t1 : State}
    (ht : Step (P.map Destruct.unit) FL (.windows FL) (.run a' ((emF a.fn e).drop k) (.jmp ⟨e.target, []⟩) stk' m) lb t1) :
    ∃ i s1, SR FL i t1 s1 ∧ (Plus (Mx.lts P FL (.windows FL)) (.run a [] term stk m) lb.toList s1 ∨
      (Star (Mx.lts P FL (.windows FL)) (.run a [] term stk m) lb.toList s1 ∧ i < (seqF a.fn e).length - k)) := by
  rcases Nat.lt_or_ge k (seqF a.fn e).length with hlt | hge
  · rw [emF_drop hlt] at ht
    simp only [mv] at ht
    cases ht with
    | exec h =>
      rw [exec_mov] at h
      cases h
      refine ⟨_, _, .run (RunRel.edge (k := k + 1) (same_with hs _ _) hfn hok hpos htk h0 hlt ?_) hstk, .inr ⟨Star.refl _, by omega⟩⟩
      · rw [runMoves_take_succ hlt, ← hregs]
    | execWrong _ h => rw [exec_mov] at h; cases h
    | atomVol hh _ | atomVolWrong hh _ => simp [atomHit] at hh
    | vol h => simp [vexec] at h
    | volWrong h => simp [vexec] at h
    | dynFault h | dynWrong h => simp [Instr.dynSizeReg] at h
  · have hk' : k = (seqF a.fn e).length := by omega
    subst hk'
    rw [List.drop_eq_nil_of_le (by rw [emF_length]; exact Nat.le_refl _)] at ht
    rw [List.take_of_length_le (Nat.le_refl _)] at hregs
    cases ht with
    | jmp h =>
      obtain ⟨i, s1, hst, hr⟩ := edge_done P FL hs hfn hok hpos htk h0 hregs hstk h
      exact ⟨i, s1, hr, .inl (by simpa using Plus.step (L := Mx.lts P FL (.windows FL)) hst (Star.refl s1))⟩

end VerifiedCC.Proof.Destruct
