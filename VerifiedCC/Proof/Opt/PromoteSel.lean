/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Opt.PromoteSel
import VerifiedCC.Proof.Opt.PromoteCheck
import VerifiedCC.IR.Instr.Sem

/-!
# What slot promotion's selection guarantees (M3-c-1)

docs/design/OPT.md, section 3.3 (M3). A choice that passes `selOk`
(`Compile/Opt/PromoteSel.lean`) gives, of every candidate `c` (slot
`c.slot`, bit `c.idx`) found in the candidates' table, which holds
every listed candidate (`cand_mem`):

* its declaration facts (`cand_specP`): `f.slotDecl c.slot = some c.decl`,
  not dynamic, `promotableType`, `accessTy`, and not a parameter's
  unless it is a parameter candidate (`c.par`, M3-d), which needs
  parameters admitted and `parOk`; with parameters not admitted (the
  pass until M3-d-3) no candidate is a parameter's (`cand_spec`,
  `cand_par_false`);
* the candidates' bits are distinct (`cand_idx_inj`);
* every instruction either has no `Expr.slot c.slot` occurrence or is an
  access of it at `c.ty`, at a positive alignment dividing the
  declaration's, and no terminator has one (`occ_spec`);
* the analysis's invariant, per candidate (`flow_specP`): the projection
  of the start states on `c.idx` (`proj`) at the entry is `entrySt`'s
  (`proj_entrySt`: live, set and determinate for a parameter candidate,
  `SState.zero` for any other; `flow_spec` without parameters),
  and each body's per-slot transfer (`step1`) from it ends in a state that
  gives each successor's;
* the claims' justification (`claims_spec`, from `selOk_blocks` and
  `bodyC_defOk`): each instruction's definition justifies its claim in
  the state before it (`defOk`), and each edge's arguments its target's
  parameter claims (`edgeDetOk`);
* the claims' temporaries (`claims_temps`): non-floating, with a
  definition site in a block, not the temp entry parameter.

And of the determinacy the claims stand for (`Determ`, `eval_determ`):
an expression with `detE` evaluates, under temporaries whose claimed ones
are determinate, to a determinate value; and the pointer instructions'
results are determinate (`ptrInstr_determ`), `intToPtr` included: an
address that no live, exposed object covers (`Mem.Cand`, its end
included) converts to a pointer of empty provenance
(`Mem.IntToPtr.none`; the model's mapping, C17 6.3.2.3p5), not to an
indeterminate value (`intToPtr_unexposed`), and an `.undef` operand has
no step (`intToPtr_undef`; a `.mixed` one has none either, the
instruction asking for an integer).

What a replaced load reads, and that the claims hold on every execution,
is M3-c-2's, from these facts.
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile.Opt

/-! ### Slot occurrences -/

theorem slotCount_eq (s : SlotId) : ∀ {t : Sty} (e : Expr t), slotCount s e = (slotsOf e).count s
  | _, .temp _ | _, .const _ | _, .sym _ | _, .null | _, .fconst _ => by simp [slotCount, slotsOf]
  | _, .slot s' => by
    by_cases h : s' = s
    · subst h; simp [slotCount, slotsOf]
    · simp [slotCount, slotsOf, h]
  | _, .bin _ a b | _, .shift _ a b | _, .cmp _ a b | _, .fcmp _ a b => by
    simp [slotCount, slotsOf, slotCount_eq s a, slotCount_eq s b, List.count_append]
  | _, .un _ a | _, .lnot a | _, .conv a | _, .fneg a | _, .ftruth a | _, .itof a | _, .ftoi a => by
    simp [slotCount, slotsOf, slotCount_eq s a]

theorem argsCount_eq (s : SlotId) (args : List AExpr) : argsCount s args = (argsSlots args).count s := by
  induction args with
  | nil => simp [argsCount, argsSlots]
  | cons a as ih =>
    simp only [argsCount, argsSlots, List.map_cons, List.sum_cons, List.flatMap_cons, List.count_append] at ih ⊢
    rw [slotCount_eq, ih]

theorem instrCount_eq (s : SlotId) (i : Instr) : instrCount s i = (instrSlots i).count s := by
  cases i <;>
    first
    | (simp only [instrCount, instrSlots, slotCount_eq, List.count_append]; done)
    | (rename_i f _ args
       simp only [instrCount, instrSlots, List.count_append, argsCount_eq]
       cases f <;> simp [calleeCount, calleeSlots, slotCount_eq])
    | simp [instrCount, instrSlots]

theorem instCount_eq (s : SlotId) (i : Inst) : instCount s i = (instSlots i).count s := by
  cases i with
  | op i => exact instrCount_eq s i
  | alloc _ | free _ => simp [instCount, instSlots]
  | dynAlloc _ n dims =>
    simp only [instCount, instSlots, List.count_append, slotCount_eq, List.count_flatMap]
    congr 1
    induction dims with
    | nil => rfl
    | cons d ds ih => simp [slotCount_eq, ih]
  | alloca _ n => simp [instCount, instSlots, slotCount_eq]
  | callMem _ f _ _ _ args =>
    simp only [instCount, instSlots, List.count_append, argsCount_eq]
    cases f <;> simp [calleeCount, calleeSlots, slotCount_eq]
  | endFull => simp [instCount, instSlots]

theorem termCount_eq (s : SlotId) (t : Term) : termCount s t = (termSlots t).count s := by
  cases t with
  | jump e => simp [termCount, termSlots, argsCount_eq]
  | branch c t f => simp [termCount, termSlots, argsCount_eq, slotCount_eq, List.count_append, Nat.add_assoc]
  | ret v _ => cases v <;> simp [termCount, termSlots, slotCount_eq]
  | trap => simp [termCount, termSlots]

theorem count_eq_zero_of_all {C : Std.HashMap SlotId Cand} {l : List SlotId} {s : SlotId}
    (h : (l.all fun m => !C.contains m) = true) (hs : C.contains s = true) : l.count s = 0 := by
  rw [List.count_eq_zero]
  intro hm
  have := List.all_eq_true.mp h s hm
  simp [hs] at this

/-- An access's shape: its slot first among the instruction's
occurrences, the stored value's after it; it is an `access` of its slot
when the value does not name the slot. -/
theorem accessOf_spec {i : Instr} {s0 : SlotId} {t : Sty} {al : Nat} {rest : List SlotId}
    (h : accessOf i = some (s0, t, al, rest)) :
    instrSlots i = s0 :: rest ∧ (rest.count s0 = 0 → access s0 i = some (t, al)) := by
  unfold accessOf at h
  split at h
  · split at h
    · cases h; simp_all [instrSlots, slotsOf, access]
    · cases h
  · cases h; simp_all [instrSlots, slotsOf, access, slotCount_eq]
  · cases h; simp_all [instrSlots, slotsOf, access, slotCount_eq]
  · cases h

/-- **The occurrences of a candidate in an instruction**: none, or one
access of it at its type and an alignment dividing its declaration's. -/
theorem instOkC_spec {C : Std.HashMap SlotId Cand} {i : Inst} (h : instOkC C i = true) {s : SlotId} {c : Cand}
    (hc : C[s]? = some c) :
    instCount s i = 0 ∨ ∃ ins al, i = .op ins ∧ access s ins = some (c.ty, al) ∧ al ≠ 0 ∧ c.decl.align % al = 0 := by
  have hs : C.contains s = true := by
    rw [Std.HashMap.contains_eq_isSome_getElem?, hc]; rfl
  cases i with
  | op ins =>
    simp only [instOkC] at h
    rw [instCount_eq]
    cases ha : accessOf ins with
    | none =>
      rw [ha] at h
      exact .inl (by simpa [instSlots] using count_eq_zero_of_all h hs)
    | some a =>
      obtain ⟨s0, t, al, rest⟩ := a
      rw [ha] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨hsl, hacc⟩ := accessOf_spec ha
      have hr : rest.count s = 0 := count_eq_zero_of_all h2 hs
      by_cases e : s0 = s
      · subst e
        rw [hc] at h1
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h1
        obtain ⟨⟨rfl, hal⟩, hdiv⟩ := h1
        exact .inr ⟨ins, al, rfl, hacc hr, hal, by simpa using hdiv⟩
      · left
        simp [instSlots, hsl, e, hr]
  | _ =>
    simp only [instOkC] at h
    exact .inl (by rw [instCount_eq]; exact count_eq_zero_of_all h hs)

theorem termOkC_spec {C : Std.HashMap SlotId Cand} {t : Term} (h : termOkC C t = true) {s : SlotId} {c : Cand}
    (hc : C[s]? = some c) : termCount s t = 0 := by
  have hs : C.contains s = true := by
    rw [Std.HashMap.contains_eq_isSome_getElem?, hc]; rfl
  rw [termCount_eq]; exact count_eq_zero_of_all h hs

/-! ### The candidates -/

theorem candTab_get {cs : List Cand} {s : SlotId} {c : Cand} (h : (candTab cs)[s]? = some c) :
    c ∈ cs ∧ c.slot = s := by
  induction cs with
  | nil => simp [candTab] at h
  | cons c' cs ih =>
    simp only [candTab, List.foldr_cons, Std.HashMap.getElem?_insert] at h
    split at h
    · next he => cases h; exact ⟨List.mem_cons_self, by simpa using he⟩
    · exact (ih h).imp (List.mem_cons_of_mem _) id

theorem declTab_get (f : Func) (s : SlotId) : (declTab f)[s]? = f.slotDecl s := by
  unfold declTab Func.slotDecl
  induction f.slots with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldr_cons, Std.HashMap.getElem?_insert, ih, List.find?_cons]
    by_cases h : d.id = s
    · simp [h]
    · have : (d.id == s) = false := by simpa using h
      simp [this]

theorem idxOk_get : ∀ {n : Nat} {cs : List Cand}, idxOk n cs = true → ∀ (j : Nat) (hj : j < cs.length), cs[j].idx = n + j
  | _, [], _, _, hj => absurd hj (by simp)
  | n, c :: cs, h, j, hj => by
    simp only [idxOk, Bool.and_eq_true, beq_iff_eq] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have := idxOk_get h.2 j (by simpa using hj)
      simp only [List.getElem_cons_succ, this]; omega

/-- The facts `selOk` checks of a choice's candidates' table. -/
theorem selOk_cands {f : Func} {σ : Sel} {pm : Bool} (h : selOk f σ pm = true) :
    idxOk 0 σ.cands = true ∧
      ∀ c ∈ σ.cands, candOk pm f (declTab f) (Std.HashSet.ofList f.dynIds) (Std.HashSet.ofList (f.params.map (·.1)))
        (allocFreeSet f) (entryFree f) (refSlotSet f) c = true := by
  unfold selOk at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2⟩

theorem selOk_tab {f : Func} {σ : Sel} {pm : Bool} (h : selOk f σ pm = true) :
    candsTabOk σ.cands = true ∧ claimsOk f σ.claims = true := by
  unfold selOk at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.2, h.1.1.2⟩

/-- **A candidate's declaration facts**, parameters admitted or not: a
parameter's slot only as a parameter candidate (`c.par`), with parameters
admitted and `parOk`. -/
theorem cand_specP {f : Func} {σ : Sel} {pm : Bool} (h : selOk f σ pm = true) {s : SlotId} {c : Cand}
    (hc : (candTab σ.cands)[s]? = some c) :
    c.slot = s ∧ f.slotDecl s = some c.decl ∧ s ∉ f.dynIds ∧
      (c.par = false → s ∉ f.params.map (·.1)) ∧ (c.par = true → pm = true ∧ parOk f (allocFreeSet f) (entryFree f) (refSlotSet f) c = true) ∧
      promotableType c.decl.type = true ∧ accessTy c.decl c.ty = true := by
  obtain ⟨hm, rfl⟩ := candTab_get hc
  have := (selOk_cands h).2 c hm
  simp only [candOk, Bool.and_eq_true, Bool.not_eq_true', Std.HashSet.contains_ofList, declTab_get] at this
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := this
  refine ⟨rfl, ?_, by simpa using h2, fun hp => ?_, fun hp => ?_, h4, h5⟩
  · revert h1
    cases f.slotDecl c.slot <;> simp [Option.isEqSome]
  · simp only [hp] at h3; simpa using h3
  · simp only [hp, if_true, Bool.and_eq_true] at h3; exact h3

/-- **A candidate's declaration facts**, parameters not admitted (the
pass until M3-d-3): no candidate is a parameter's. -/
theorem cand_spec {f : Func} {σ : Sel} (h : selOk f σ = true) {s : SlotId} {c : Cand}
    (hc : (candTab σ.cands)[s]? = some c) :
    c.slot = s ∧ f.slotDecl s = some c.decl ∧ s ∉ f.dynIds ∧ s ∉ f.params.map (·.1) ∧
      promotableType c.decl.type = true ∧ accessTy c.decl c.ty = true := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := cand_specP h hc
  refine ⟨h1, h2, h3, h4 ?_, h6, h7⟩
  cases hp : c.par
  · rfl
  · exact absurd (h5 hp).1 (by simp)

/-- **No candidate is a parameter's** with parameters not admitted. -/
theorem cand_par_false {f : Func} {σ : Sel} (h : selOk f σ = true) {c : Cand} (hc : c ∈ σ.cands) :
    c.par = false := by
  have := (selOk_cands h).2 c hc
  simp only [candOk, Bool.and_eq_true] at this
  cases hp : c.par
  · rfl
  · simp [hp] at this

/-- **The candidates' bits are distinct.** -/
theorem cand_idx_inj {f : Func} {σ : Sel} {pm : Bool} (h : selOk f σ pm = true) {s s' : SlotId} {c c' : Cand}
    (hc : (candTab σ.cands)[s]? = some c) (hc' : (candTab σ.cands)[s']? = some c') (he : c.idx = c'.idx) : s = s' := by
  obtain ⟨hm, rfl⟩ := candTab_get hc
  obtain ⟨hm', rfl⟩ := candTab_get hc'
  have hi := idxOk_get (selOk_cands h).1
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
  obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hm'
  have : j = j' := by have := hi j hj; have := hi j' hj'; omega
  subst this; rfl

/-- **Every listed candidate is its slot's table entry** (no slot is
listed twice). -/
theorem cand_mem {f : Func} {σ : Sel} {pm : Bool} (h : selOk f σ pm = true) {c : Cand} (hc : c ∈ σ.cands) :
    (candTab σ.cands)[c.slot]? = some c := by
  have ht := (selOk_tab h).1
  simp only [candsTabOk, List.all_eq_true, beq_iff_eq] at ht
  have hl := ht c hc
  obtain ⟨c', hc', hi⟩ := Option.map_eq_some_iff.mp hl
  obtain ⟨hm', -⟩ := candTab_get hc'
  have hix := idxOk_get (selOk_cands h).1
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hm'
  have : j' = j := by have := hix j hj; have := hix j' hj'; omega
  subst this; exact hc'

/-- **The occurrences of every candidate** (`instOkC_spec`, `termOkC_spec`
over every block). -/
theorem occ_spec {f : Func} {σ : Sel} {pm : Bool} (h : selOk f σ pm = true) {s : SlotId} {c : Cand}
    (hc : (candTab σ.cands)[s]? = some c) :
    ∀ lb ∈ f.blocks, termCount s lb.2.term = 0 ∧ ∀ i ∈ lb.2.body,
      instCount s i = 0 ∨ ∃ ins al, i = .op ins ∧ access s ins = some (c.ty, al) ∧ al ≠ 0 ∧ c.decl.align % al = 0 := by
  intro lb hlb
  simp only [selOk, Bool.and_eq_true, List.all_eq_true] at h
  have hb := h.2 lb hlb
  exact ⟨termOkC_spec hb.1.1.2 hc, fun i hi => instOkC_spec (hb.1.1.1 i hi) hc⟩

/-! ### One candidate's state -/

/-- One candidate's state: its bits. -/
structure SState where
  live : Bool
  set : Bool
  det : Bool
  deriving DecidableEq, Repr

def SState.zero : SState := ⟨false, false, false⟩
/-- `a` says at least what `b` does. -/
def SState.imp (a b : SState) : Bool := (!b.live || a.live) && (!b.set || a.set) && (!b.det || a.det)

/-- Candidate `k`'s bits. -/
def proj (k : Nat) (st : St) : SState := ⟨st.live.testBit k, st.set.testBit k, st.det.testBit k⟩

/-- The transfer of one slot `s`'s state (`stepC` on its bits). -/
def step1 (s : SlotId) (dE : ∀ {t : Sty}, Expr t → Bool) (p : SState) : Inst → SState
  | .alloc ss => if s ∈ ss then ⟨true, false, false⟩ else p
  | .free ss => if s ∈ ss then .zero else p
  | .op (.store (.slot s') v _) => if s' = s then ⟨p.live, p.live, p.live && dE v⟩ else p
  | .op (.init (.slot s') v _) => if s' = s then ⟨p.live, p.live, p.live && dE v⟩ else p
  | _ => p

theorem testBit_bitOn (n j k : Nat) : (bitOn n j).testBit k = (decide (j = k) || n.testBit k) := by
  simp [bitOn, Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_comm]

theorem testBit_bitOff (n j k : Nat) : (bitOff n j).testBit k = (!decide (j = k) && n.testBit k) := by
  unfold bitOff
  split
  · next hj =>
    rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases e : j = k
    · subst e; simp [hj]
    · simp [e]
  · next hj =>
    by_cases e : j = k
    · subst e; simp [hj]
    · simp [e]

theorem testBit_bitTo (n j k : Nat) (b : Bool) :
    (bitTo n j b).testBit k = if j = k then b else n.testBit k := by
  unfold bitTo
  cases b <;> by_cases e : j = k <;> simp [testBit_bitOn, testBit_bitOff, e]

section
variable {C : Std.HashMap SlotId Cand} {D : Claims} {s : SlotId} {c : Cand}

/-- The candidates' table's slots and bits match (`cand_idx_inj`). -/
def Inj (C : Std.HashMap SlotId Cand) (s : SlotId) (c : Cand) : Prop :=
  C[s]? = some c ∧ ∀ s' c', C[s']? = some c' → c'.idx = c.idx → s' = s

theorem proj_alloc (hI : Inj C s c) :
    ∀ (ss : List SlotId) (st : St), proj c.idx (ss.foldl (allocF C) st) =
      if s ∈ ss then ⟨true, false, false⟩ else proj c.idx st
  | [], _ => by simp
  | s₀ :: ss, st => by
    rw [List.foldl_cons, proj_alloc hI ss]
    by_cases hm : s ∈ ss
    · simp [hm]
    · simp only [hm, ite_false, List.mem_cons, or_false]
      simp only [allocF]
      cases h0 : C[s₀]? with
      | none =>
        have : s ≠ s₀ := fun e => by subst e; rw [hI.1] at h0; cases h0
        simp [this]
      | some c₀ =>
        by_cases e : c₀.idx = c.idx
        · have := hI.2 s₀ c₀ h0 e; subst this
          simp [proj, testBit_bitOn, testBit_bitOff, e]
        · have : s ≠ s₀ := fun e' => by subst e'; rw [hI.1] at h0; cases h0; exact e rfl
          simp [proj, testBit_bitOn, testBit_bitOff, e, this]

theorem proj_free (hI : Inj C s c) :
    ∀ (ss : List SlotId) (st : St), proj c.idx (ss.foldl (freeF C) st) =
      if s ∈ ss then .zero else proj c.idx st
  | [], _ => by simp
  | s₀ :: ss, st => by
    rw [List.foldl_cons, proj_free hI ss]
    by_cases hm : s ∈ ss
    · simp [hm]
    · simp only [hm, ite_false, List.mem_cons, or_false]
      simp only [freeF]
      cases h0 : C[s₀]? with
      | none =>
        have : s ≠ s₀ := fun e => by subst e; rw [hI.1] at h0; cases h0
        simp [this]
      | some c₀ =>
        by_cases e : c₀.idx = c.idx
        · have := hI.2 s₀ c₀ h0 e; subst this
          simp [proj, testBit_bitOff, e, SState.zero]
        · have : s ≠ s₀ := fun e' => by subst e'; rw [hI.1] at h0; cases h0; exact e rfl
          simp [proj, testBit_bitOff, e, this]

theorem proj_write (hI : Inj C s c) {s' : SlotId} (st : St) (d : Bool) :
    proj c.idx (writeF C st s' d) =
      if s' = s then ⟨(proj c.idx st).live, (proj c.idx st).live, (proj c.idx st).live && d⟩ else proj c.idx st := by
  unfold writeF
  cases h0 : C[s']? with
  | none =>
    have : s' ≠ s := fun e => by subst e; rw [hI.1] at h0; cases h0
    simp [this]
  | some c₀ =>
    by_cases e : c₀.idx = c.idx
    · have := hI.2 s' c₀ h0 e; subst this
      simp [proj, St.write, testBit_bitTo, e]
    · have : s' ≠ s := fun e' => by subst e'; rw [hI.1] at h0; cases h0; exact e rfl
      simp [proj, St.write, testBit_bitTo, e, this]

/-- **The bits of one candidate follow its own transfer.** -/
theorem proj_stepC (hI : Inj C s c) (st : St) (i : Inst) :
    proj c.idx (stepC C D st i) = step1 s (detE D) (proj c.idx st) i := by
  unfold stepC
  split
  · rw [proj_alloc hI]; rfl
  · rw [proj_free hI]; rfl
  · rw [proj_write hI]; rfl
  · rw [proj_write hI]; rfl
  · next hs hf hst hin =>
    unfold step1
    split
    all_goals first
      | rfl
      | (exfalso; apply hst <;> first | rfl | exact HEq.rfl)
      | (exfalso; apply hin <;> first | rfl | exact HEq.rfl)
      | (exfalso; simp_all)

theorem proj_foldl (hI : Inj C s c) : ∀ (body : List Inst) (st : St),
    proj c.idx (body.foldl (stepC C D) st) = body.foldl (step1 s (detE D)) (proj c.idx st)
  | [], _ => rfl
  | i :: is, st => by rw [List.foldl_cons, List.foldl_cons, proj_foldl hI is, proj_stepC hI]

end

theorem bodyC_eq {C : Std.HashMap SlotId Cand} {D : Claims} :
    ∀ {st : St} {body : List Inst} {o : St}, bodyC C D st body = some o → o = body.foldl (stepC C D) st
  | _, [], _, h => by simp [bodyC] at h; exact h.symm
  | st, i :: is, o, h => by
    simp only [bodyC] at h
    split at h
    · rw [List.foldl_cons]; exact bodyC_eq h
    · cases h

/-- **Each claim is justified in the state before its definition.** -/
theorem bodyC_defOk {C : Std.HashMap SlotId Cand} {D : Claims} :
    ∀ {st : St} (pre : List Inst) {i : Inst} {post : List Inst} {o : St},
      bodyC C D st (pre ++ i :: post) = some o → defOk C D (pre.foldl (stepC C D) st) i = true
  | st, [], i, post, o, h => by
    simp only [List.nil_append, bodyC] at h
    split at h
    · assumption
    · cases h
  | st, j :: pre, i, post, o, h => by
    simp only [List.cons_append, bodyC] at h
    split at h
    · exact bodyC_defOk pre h
    · cases h

theorem imp_proj {a b : St} (h : a.imp b = true) (k : Nat) : (proj k a).imp (proj k b) = true := by
  simp only [St.imp, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have t1 := congrArg (Nat.testBit · k) h1
  have t2 := congrArg (Nat.testBit · k) h2
  have t3 := congrArg (Nat.testBit · k) h3
  simp only [Nat.testBit_and] at t1 t2 t3
  simp only [SState.imp, proj, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
    (revert t1 t2 t3; cases a.live.testBit k <;> cases b.live.testBit k <;> cases a.set.testBit k <;>
      cases b.set.testBit k <;> cases a.det.testBit k <;> cases b.det.testBit k <;> simp)

/-- The check's facts of the blocks. -/
theorem selOk_blocks {f : Func} {σ : Sel} {pm : Bool} (h : selOk f σ pm = true) :
    σ.st f.entry = entrySt σ.cands ∧ ∀ lb ∈ f.blocks, (∀ e ∈ lb.2.term.edges, edgeDetOk f.index σ.claims e = true) ∧
      ∃ o, bodyC (candTab σ.cands) σ.claims (σ.st lb.1) lb.2.body = some o ∧
        ∀ l' ∈ lb.2.term.edges.map (·.target), o.imp (σ.st l') = true := by
  unfold selOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  refine ⟨h.1.2, fun lb hlb => ?_⟩
  have hb := h.2 lb hlb
  refine ⟨hb.1.2, ?_⟩
  obtain ⟨-, hm⟩ := hb
  split at hm
  · cases hm
  · next o ho => exact ⟨o, ho, fun l' hl => List.all_eq_true.mp hm l' hl⟩

/-- The entry state's bits: candidate `k`'s are set exactly when a
parameter candidate has bit `k`. -/
theorem entrySt_testBit (cs : List Cand) (k : Nat) :
    (entrySt cs).live.testBit k = cs.any (fun c => c.par && c.idx == k) ∧
      (entrySt cs).set.testBit k = cs.any (fun c => c.par && c.idx == k) ∧
      (entrySt cs).det.testBit k = cs.any (fun c => c.par && c.idx == k) := by
  suffices ∀ (cs : List Cand) (st : St),
      (cs.foldl (fun st c => if c.par then ⟨bitOn st.live c.idx, bitOn st.set c.idx, bitOn st.det c.idx⟩ else st)
          st).live.testBit k = (st.live.testBit k || cs.any (fun c => c.par && c.idx == k)) ∧
        (cs.foldl (fun st c => if c.par then ⟨bitOn st.live c.idx, bitOn st.set c.idx, bitOn st.det c.idx⟩ else st)
          st).set.testBit k = (st.set.testBit k || cs.any (fun c => c.par && c.idx == k)) ∧
        (cs.foldl (fun st c => if c.par then ⟨bitOn st.live c.idx, bitOn st.set c.idx, bitOn st.det c.idx⟩ else st)
          st).det.testBit k = (st.det.testBit k || cs.any (fun c => c.par && c.idx == k)) by
    have := this cs St.zero
    simpa [entrySt, St.zero] using this
  intro cs
  induction cs with
  | nil => intro st; simp
  | cons c cs ih =>
    intro st
    rw [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih (if c.par then ⟨bitOn st.live c.idx, bitOn st.set c.idx, bitOn st.det c.idx⟩ else st)
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]; cases hp : c.par <;> simp [hp, testBit_bitOn, Bool.or_assoc, Bool.or_left_comm, Nat.beq_eq_true_eq, beq_iff_eq, decide_eq_true_eq] <;> rfl
    · rw [h2]; cases hp : c.par <;> simp [hp, testBit_bitOn, Bool.or_assoc, Bool.or_left_comm, Nat.beq_eq_true_eq, beq_iff_eq, decide_eq_true_eq] <;> rfl
    · rw [h3]; cases hp : c.par <;> simp [hp, testBit_bitOn, Bool.or_assoc, Bool.or_left_comm, Nat.beq_eq_true_eq, beq_iff_eq, decide_eq_true_eq] <;> rfl

/-- **The entry state of one candidate**, a fact of the certificate's
bits: a parameter candidate's three bits are set (for the binding's
value, which M3-d-2 relates to the slot's bytes), any other candidate's
clear. -/
theorem proj_entrySt {f : Func} {σ : Sel} {pm : Bool} (h : selOk f σ pm = true) {s : SlotId} {c : Cand}
    (hc : (candTab σ.cands)[s]? = some c) :
    proj c.idx (entrySt σ.cands) = if c.par then ⟨true, true, true⟩ else .zero := by
  have hany : σ.cands.any (fun c' => c'.par && c'.idx == c.idx) = c.par := by
    cases hp : c.par
    · simp only [List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]
      intro c' hc' hp' he
      have := cand_idx_inj h (cand_mem h hc') hc he
      obtain ⟨-, rfl⟩ := candTab_get hc
      have hc'' := cand_mem h hc'
      rw [this] at hc''
      rw [hc] at hc''
      cases hc''
      simp [hp] at hp'
    · obtain ⟨hm, -⟩ := candTab_get hc
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact ⟨c, hm, hp, rfl⟩
  obtain ⟨h1, h2, h3⟩ := entrySt_testBit σ.cands c.idx
  simp only [proj, h1, h2, h3, hany]
  cases c.par <;> rfl

/-- **The analysis's invariant, of one candidate**, parameters admitted
or not. The start states' bits of `c` at the entry are those of
`entrySt`: all three for a parameter candidate, none for any other; and
each body's transfer of them gives each successor's. -/
theorem flow_specP {f : Func} {σ : Sel} {pm : Bool} (h : selOk f σ pm = true) {s : SlotId} {c : Cand}
    (hc : (candTab σ.cands)[s]? = some c) :
    proj c.idx (σ.st f.entry) = (if c.par then ⟨true, true, true⟩ else .zero) ∧
      ∀ lb ∈ f.blocks, ∀ l' ∈ lb.2.term.edges.map (·.target),
        (lb.2.body.foldl (step1 s (detE σ.claims)) (proj c.idx (σ.st lb.1))).imp (proj c.idx (σ.st l')) = true := by
  have hI : Inj (candTab σ.cands) s c := ⟨hc, fun s' c' h' e => cand_idx_inj h h' hc e⟩
  obtain ⟨he, hb⟩ := selOk_blocks h
  refine ⟨by rw [he]; exact proj_entrySt h hc, fun lb hlb l' hl => ?_⟩
  obtain ⟨-, o, ho, hs⟩ := hb lb hlb
  rw [← proj_foldl hI, ← bodyC_eq ho]
  exact imp_proj (hs l' hl) _

/-- **The analysis's invariant, of one candidate**, parameters not
admitted (the pass until M3-d-3). The start states' bits of `c` are zero
at the entry, and each body's transfer of them gives each successor's. -/
theorem flow_spec {f : Func} {σ : Sel} (h : selOk f σ = true) {s : SlotId} {c : Cand}
    (hc : (candTab σ.cands)[s]? = some c) :
    proj c.idx (σ.st f.entry) = .zero ∧
      ∀ lb ∈ f.blocks, ∀ l' ∈ lb.2.term.edges.map (·.target),
        (lb.2.body.foldl (step1 s (detE σ.claims)) (proj c.idx (σ.st lb.1))).imp (proj c.idx (σ.st l')) = true := by
  obtain ⟨h1, h2⟩ := flow_specP h hc
  refine ⟨?_, h2⟩
  rw [h1, cand_par_false h (candTab_get hc).1]
  rfl

/-- **The claims' justification**, in each block: each instruction's in
the state the check reaches before it, each edge's of its target's
parameters. Its use (M3-c-2) is the invariant, by induction on the
number of steps executed, that every claimed temporary whose definition
site is in scope at the point holds a determinate value (`Determ`;
`Proof/Opt/PromoteInv.lean`, `ClaimsAt`), with these premises: a
claimed temporary read at a reachable point has its definition in
scope (`claims_temps`:
its one definition site is in a block, and `Cfg.SsaIntF` makes it
dominate the read, the temporary being non-floating; the entry
parameter is never claimed), and the values of the source's other
definitions are its own. So a cycle of claims (a loop header's parameter
`x`, fed by `y := x` on the back edge, as in `copyLoop`) only carries values an earlier step established. -/
theorem claims_spec {f : Func} {σ : Sel} {pm : Bool} (h : selOk f σ pm = true) :
    ∀ lb ∈ f.blocks, (∀ e ∈ lb.2.term.edges, edgeDetOk f.index σ.claims e = true) ∧
      ∀ pre i post, lb.2.body = pre ++ i :: post →
        defOk (candTab σ.cands) σ.claims (pre.foldl (stepC (candTab σ.cands) σ.claims) (σ.st lb.1)) i = true := by
  intro lb hlb
  obtain ⟨-, hb⟩ := selOk_blocks h
  obtain ⟨he, o, ho, -⟩ := hb lb hlb
  exact ⟨he, fun pre i post hp => bodyC_defOk pre (hp ▸ ho)⟩

theorem tkey_inj {x y : ATemp} (h : tkey x = tkey y) : x = y := by
  obtain ⟨t, ⟨i⟩⟩ := x
  obtain ⟨t', ⟨i'⟩⟩ := y
  simp only [tkey, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem foldl_insert_contains {α β : Type} [BEq β] [Hashable β] [LawfulBEq β] (g : α → β) :
    ∀ (l : List α) (D : Std.HashSet β) (k : β), (l.foldl (fun D a => D.insert (g a)) D).contains k = true →
      D.contains k = true ∨ ∃ a ∈ l, g a = k
  | [], _, _, h => .inl h
  | a :: l, D, k, h => by
    rw [List.foldl_cons] at h
    rcases foldl_insert_contains g l _ k h with h | ⟨a', ha', he⟩
    · rw [Std.HashSet.contains_insert] at h
      rcases Bool.or_eq_true _ _ ▸ h with h | h
      · exact .inr ⟨a, List.mem_cons_self, by simpa using h⟩
      · exact .inl h
    · exact .inr ⟨a', List.mem_cons_of_mem _ ha', he⟩

theorem body_keys_contains : ∀ (body : List Inst) (D : Std.HashSet (Sty × Nat)) (k : Sty × Nat),
    (body.foldl (fun D i => i.defs.foldl (fun D x => D.insert (tkey x)) D) D).contains k = true →
      D.contains k = true ∨ ∃ i ∈ body, ∃ x ∈ i.defs, tkey x = k
  | [], _, _, h => .inl h
  | i :: is, D, k, h => by
    rw [List.foldl_cons] at h
    rcases body_keys_contains is _ k h with h | ⟨i', hi', hx⟩
    · rcases foldl_insert_contains tkey i.defs D k h with h | hx
      · exact .inl h
      · exact .inr ⟨i, List.mem_cons_self, hx⟩
    · exact .inr ⟨i', List.mem_cons_of_mem _ hi', hx⟩

theorem blocks_keys_contains : ∀ (bs : List (Label × Block)) (D : Std.HashSet (Sty × Nat)) (k : Sty × Nat),
    (bs.foldl (fun D lb =>
      let D := lb.2.params.foldl (fun D p => D.insert (tkey p)) D
      lb.2.body.foldl (fun D i => i.defs.foldl (fun D x => D.insert (tkey x)) D) D) D).contains k = true →
      D.contains k = true ∨ ∃ lb ∈ bs, (∃ p ∈ lb.2.params, tkey p = k) ∨ ∃ i ∈ lb.2.body, ∃ x ∈ i.defs, tkey x = k
  | [], _, _, h => .inl h
  | lb :: bs, D, k, h => by
    rw [List.foldl_cons] at h
    rcases blocks_keys_contains bs _ k h with h | ⟨lb', hl', hx⟩
    · rcases body_keys_contains lb.2.body _ k h with h | hx
      · rcases foldl_insert_contains tkey lb.2.params D k h with h | hx
        · exact .inl h
        · exact .inr ⟨lb, List.mem_cons_self, .inl hx⟩
      · exact .inr ⟨lb, List.mem_cons_self, .inr hx⟩
    · exact .inr ⟨lb', List.mem_cons_of_mem _ hl', hx⟩

/-- **The claims' temporaries**: each claimed temporary is non-floating,
has a definition site in a block (a block parameter or an instruction's
destination), and is not the temp entry parameter. With `Cfg.SsaIntF`,
that site is its only one and dominates every reachable use, so a
claimed temporary read at a reachable point has been assigned there. -/
theorem claims_temps {f : Func} {σ : Sel} {pm : Bool} (h : selOk f σ pm = true) {x : ATemp} (hx : claimed σ.claims x = true) :
    x.1.isFlt = false ∧ (∃ lb ∈ f.blocks, x ∈ lb.2.params ∨ ∃ i ∈ lb.2.body, x ∈ i.defs) ∧ f.resParam ≠ some x := by
  have hc := (selOk_tab h).2
  simp only [claimsOk, List.all_eq_true] at hc
  have hm : tkey x ∈ σ.claims.toList := Std.HashSet.mem_toList.mpr (Std.HashSet.mem_iff_contains.mpr hx)
  have := hc _ hm
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.all_eq_true_iff_get, bne_iff_ne, ne_eq] at this
  obtain ⟨⟨hf, hk⟩, hr⟩ := this
  refine ⟨hf, ?_, ?_⟩
  · rcases blocks_keys_contains f.blocks {} _ hk with h0 | ⟨lb, hl, hp | ⟨i, hi, y, hy, he⟩⟩
    · simp at h0
    · obtain ⟨p, hp, he⟩ := hp
      exact ⟨lb, hl, .inl (tkey_inj he ▸ hp)⟩
    · exact ⟨lb, hl, .inr ⟨i, hi, tkey_inj he ▸ hy⟩⟩
  · intro hr'
    rw [hr'] at hr
    exact hr rfl rfl

/-! ### Determinacy -/

/-- A determinate value, by the IR value's constructor: `.int`, `.ptr`,
`.f32` or `.f64` (not `.undef`, `.mixed` or `.void`). A `.ptr` whose
pointee has died is included: the operation that uses the pointer checks
its liveness. -/
def Determ (v : C.Val) : Prop :=
  (∃ n, v = .int n) ∨ (∃ p, v = .ptr p) ∨ (∃ b, v = .f32 b) ∨ (∃ b, v = .f64 b)

theorem determ_fltVal (f : C.FFmt) (b : BitVec f.bits) : Determ (fltVal f b) := by
  cases f <;> simp [fltVal, Determ]

theorem determ_intToFltS (s : Bool) (f : C.FFmt) (x : Int) : Determ (intToFltS s f x) := by
  cases f <;> simp [intToFltS, Determ]

/-- **An expression `detE` claims determinate is**, given only that the
temporary it is, if it is a bare claimed one, holds a determinate
value. -/
theorem eval_determ {D : Claims} {X : Cfg.Ctx} {ρ : Cfg.Temps} :
    ∀ {t : Sty} (e : Expr t) {v : C.Val}, (∀ x : Temp t, e = .temp x → claimed D ⟨t, x⟩ = true → Determ (ρ ⟨t, x⟩)) →
      detE D e = true → e.eval X ρ = some v → Determ v
  | _, .temp x, v, hρ, hd, he => by simp only [Expr.eval, Option.some.injEq] at he; subst he; exact hρ x rfl hd
  | _, .const _, v, _, _, he => by simp only [Expr.eval, Option.some.injEq] at he; subst he; exact .inl ⟨_, rfl⟩
  | _, .sym _, v, _, _, he | _, .slot _, v, _, _, he => by
    simp only [Expr.eval, Option.map_eq_some_iff] at he
    obtain ⟨_, -, rfl⟩ := he; exact .inr (.inl ⟨_, rfl⟩)
  | _, .null, v, _, _, he => by simp only [Expr.eval, Option.some.injEq] at he; subst he; exact .inr (.inl ⟨_, rfl⟩)
  | _, .fconst _, v, _, _, he => by simp only [Expr.eval, Option.some.injEq] at he; subst he; exact determ_fltVal _ _
  | _, .bin .., v, _, _, he | _, .shift .., v, _, _, he => by
    simp only [Expr.eval] at he
    split at he
    · simp only [Option.map_eq_some_iff] at he; obtain ⟨_, -, rfl⟩ := he; exact .inl ⟨_, rfl⟩
    · cases he
  | _, .un .., v, _, _, he => by
    simp only [Expr.eval] at he
    split at he
    · simp only [Option.map_eq_some_iff] at he; obtain ⟨_, -, rfl⟩ := he; exact .inl ⟨_, rfl⟩
    · cases he
  | _, .cmp .., v, _, _, he => by
    simp only [Expr.eval] at he
    split at he
    · cases he; exact .inl ⟨_, rfl⟩
    · cases he
  | _, .lnot _, v, _, _, he | _, .conv _, v, _, _, he => by
    simp only [Expr.eval] at he
    split at he
    · cases he; exact .inl ⟨_, rfl⟩
    · cases he
  | _, .fneg (f := f) a, v, _, _, he => by
    simp only [Expr.eval, Option.bind_eq_some_iff] at he
    obtain ⟨x, -, hx⟩ := he
    cases f <;> cases x <;> simp [C.fltNeg] at hx <;> (subst hx; simp [Determ])
  | _, .fcmp .., v, _, _, he => by
    simp only [Expr.eval] at he
    split at he
    · simp only [Option.map_eq_some_iff] at he; obtain ⟨_, -, rfl⟩ := he; exact .inl ⟨_, rfl⟩
    · cases he
  | _, .ftruth _, v, _, _, he => by
    simp only [Expr.eval] at he
    split at he
    · split at he
      · simp only [Option.map_eq_some_iff] at he; obtain ⟨_, -, rfl⟩ := he; exact .inl ⟨_, rfl⟩
      · cases he
    · cases he
  | _, .itof _, v, _, _, he => by
    simp only [Expr.eval] at he
    split at he
    · cases he; exact determ_intToFltS _ _ _
    · cases he
  | _, .ftoi _, v, _, _, he => by
    simp only [Expr.eval] at he
    split at he
    · simp only [Option.map_eq_some_iff] at he; obtain ⟨_, -, rfl⟩ := he; exact .inl ⟨_, rfl⟩
    · cases he

/-- **The pointer instructions' results are determinate**: each writes
its destination with a pointer or an integer. -/
theorem ptrInstr_determ {X : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {i : Instr} {m m' : C.Mem}
    (hi : match i with
      | .ptrAdd .. | .ptrCmp .. | .ptrDiff .. | .ptrToInt .. | .intToPtr .. | .ptrTruth .. | .ptrAddDyn ..
      | .ptrDiffDyn .. => True
      | _ => False)
    (h : InstrStep X ρ i m ρ' m') : ∃ x v, ρ' = ρ.set x v ∧ Determ v := by
  cases h <;> simp at hi <;> exact ⟨_, _, rfl, by simp [Determ]⟩

/-- **`intToPtr` of an address no live, exposed object covers**
(`Mem.Cand`: alive, an object, exposed, the address from its start to
its end inclusive) converts to a
pointer of empty provenance (`Mem.IntToPtr.none`), a determinate value:
the instruction has a step, and its result is that pointer. -/
theorem intToPtr_unexposed {X : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {w : Bits} {sg : Bool} {x : Temp .ptr}
    {e : Expr (.int w sg)} {v : Int} (he : e.eval X ρ = some (.int v))
    (hn : ∀ b blk a, ¬ C.Mem.Cand m (BitVec.ofInt 64 v).toNat b blk a) :
    InstrStep X ρ (.intToPtr x e) m (ρ.set ⟨_, x⟩ (.ptr (.addr (BitVec.ofInt 64 v)))) m.bumpAmb ∧
      Determ (.ptr (.addr (BitVec.ofInt 64 v))) :=
  ⟨.intToPtr he (.none hn), .inr (.inl ⟨_, rfl⟩)⟩

/-- **`intToPtr` of an `.undef` operand has no step.** -/
theorem intToPtr_undef {X : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {m m' : C.Mem} {w : Bits} {sg : Bool} {x : Temp .ptr}
    {e : Expr (.int w sg)} (he : e.eval X ρ = some .undef) : ¬ InstrStep X ρ (.intToPtr x e) m ρ' m' := by
  intro h
  cases h with
  | intToPtr he' _ => rw [he] at he'; cases he'

end VerifiedCC.Proof.Opt
