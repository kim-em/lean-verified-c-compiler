/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Sound

/-!
# The baseline rules' register discipline and references

`Rule.ScratchSsa` and `Rule.RefsOk` for the code of each baseline rule
(`Backend/X64/Rules/Code.lean`), and that an instruction rule's code is
never empty. They are properties of the code's shape: for every match of
the pattern (`Pat.Binds`: its holes and metadata are the pattern's
kinds), every scratch index and every operands of the tiler's shape.

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Rules

open VerifiedCC.IR VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx Select

/-! ### Operands by kind -/

/-- An operand of the tiler's shape for a hole of kind `p`. -/
def KindShaped (k : Nat) : Pat → Oper → Prop
  | .expr, o => ∃ x, o = .opnd x ∧ ResOK k x
  | .reg, o => ∃ r, o = .opnd (.reg r) ∧ ResOK k (.reg r)
  | .addr, o => ∃ ad, o = .addr ad ∧ ∃ p, AddrShaped k p ad
  | .temp t, o => ∃ x : Temp t, o = .opnd (.reg (tempReg x))
  | .const w _, o => ∃ v : BitVec w.n, o = .opnd (.imm (v.setWidth 64))
  | _, _ => False

theorem holeShaped_kind {k : Nat} {b : Bound} {o : Oper} (h : HoleShaped k b o) : KindShaped k b.kind o := by
  cases b with
  | expr t e r =>
    cases r
    · obtain ⟨x, rfl, hx⟩ := holeShaped_expr.1 h; exact ⟨x, rfl, hx⟩
    · obtain ⟨x, rfl, hx⟩ := holeShaped_reg.1 h; exact ⟨x, rfl, hx⟩
  | addr p => obtain ⟨ad, rfl, hx⟩ := holeShaped_addr.1 h; exact ⟨ad, rfl, p, hx⟩
  | temp t x => exact ⟨x, holeShaped_temp.1 h⟩
  | const w s v => exact ⟨v, holeShaped_const.1 h⟩

theorem forall2_map_left {α α' β : Type} {R : α' → β → Prop} {f : α → α'} :
    ∀ {l : List α} {l' : List β}, Forall2 (fun a b => R (f a) b) l l' → Forall2 R (l.map f) l'
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, hs⟩ => ⟨h, forall2_map_left hs⟩

theorem forall2_imp {α β : Type} {R S : α → β → Prop} (hRS : ∀ a b, R a b → S a b) :
    ∀ {l : List α} {l' : List β}, Forall2 R l l' → Forall2 S l l'
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, hs⟩ => ⟨hRS _ _ h, forall2_imp hRS hs⟩

/-- The operands of a match of `pat`, by the pattern's hole kinds. -/
theorem binds_shaped {pat : Pat} {m : Match} {k : Nat} {os : Operands} (hb : pat.Binds m) (hs : Shaped m k os) :
    Forall2 (KindShaped k) pat.holeKinds os := by
  rw [← hb.1]
  exact forall2_map_left (forall2_imp (fun _ _ h => holeShaped_kind h) hs)

theorem metas_kinds {m : Match} {ks : List MetaK} (h : m.metas.map MetaV.kind = ks) :
    m.metas.map MetaV.kind = ks := h

/-! ### Register discipline helpers -/

@[simp] theorem Oper.vregs_opnd (o : Opnd) : (Oper.opnd o).vregs = o.vregs := rfl
@[simp] theorem Oper.vregs_addr (a : Addr) : (Oper.addr a).vregs = a.vregs := rfl

theorem tmpReg_eq_iff {i j : Nat} : tmpReg i = tmpReg j ↔ i = j := ⟨tmpReg_inj, fun h => h ▸ rfl⟩

theorem inScratch_tmp {k k' j : Nat} (h1 : k ≤ j) (h2 : j < k') : InScratch k k' (tmpReg j) := ⟨j, h1, h2, rfl⟩

theorem mem_vregs_reg {os : Operands} {r : VReg} (h : Oper.opnd (.reg r) ∈ os) : r ∈ os.flatMap Oper.vregs :=
  List.mem_flatMap.2 ⟨_, h, by simp [Oper.vregs, Opnd.vregs]⟩

theorem mem_vregs_opnd {os : Operands} {o : Opnd} (h : Oper.opnd o ∈ os) {r : VReg} (hr : r ∈ o.vregs) :
    r ∈ os.flatMap Oper.vregs :=
  List.mem_flatMap.2 ⟨_, h, by simpa [Oper.vregs] using hr⟩

theorem mem_vregs_addr {os : Operands} {ad : Addr} (h : Oper.addr ad ∈ os) {r : VReg} (hr : r ∈ ad.vregs) :
    r ∈ os.flatMap Oper.vregs :=
  List.mem_flatMap.2 ⟨_, h, by simpa [Oper.vregs] using hr⟩

theorem readsOK_mono {H H' : List VReg} (hH : ∀ r ∈ H, r ∈ H') : ∀ {is : List Mx.Instr}, ReadsOK H is → ReadsOK H' is
  | [], _ => trivial
  | _ :: _, ⟨h, hs⟩ => ⟨fun r hr => hH r (h r hr), readsOK_mono (fun r hr => by
      simp only [List.mem_append] at hr ⊢; rcases hr with hr | hr; exact .inl hr; exact .inr (hH r hr)) hs⟩

theorem readsOK_append {H : List VReg} : ∀ {a b : List Mx.Instr}, ReadsOK H a → ReadsOK H b → ReadsOK H (a ++ b)
  | [], _, _, hb => hb
  | _ :: _, _, ⟨h, ha⟩, hb => ⟨h, readsOK_append ha (readsOK_mono (fun _ hr => List.mem_append_right _ hr) hb)⟩

/-- Writes of scratch registers only, with no destination. -/
theorem writesOK_none {k k' : Nat} : ∀ {is : List Mx.Instr}, (∀ i ∈ is, ∀ r ∈ Mx.Instr.defs i, InScratch k k' r) →
    WritesOK k k' .none is
  | [], _ => trivial
  | [i], h => fun r hr => .inl (h i (List.mem_singleton_self _) r hr)
  | i :: _ :: _, h => ⟨h i (List.mem_cons_self ..), writesOK_none fun i' hi' => h i' (List.mem_cons_of_mem _ hi')⟩

/-- One instruction writing scratch register `k`, the result. -/
theorem scratch_one_tmp {k : Nat} {os : Operands} {i : Mx.Instr} (hd : i.defs = [tmpReg k])
    (hu : ∀ r ∈ i.uses, r ∈ os.flatMap Oper.vregs) :
    ScratchOK k (k + 1) os .none [i] (.opnd (.reg (tmpReg k))) where
  le := by omega
  writes := fun r hr => by rw [hd] at hr; simp only [List.mem_singleton] at hr; subst hr
                           exact .inl (inScratch_tmp (Nat.le_refl _) (by omega))
  once := by simp [hd]
  reads := ⟨hu, trivial⟩
  out := .inr ⟨inScratch_tmp (Nat.le_refl _) (by omega), by simp [hd]⟩

/-- One instruction writing the destination. -/
theorem scratch_one_dest {k : Nat} {os : Operands} {i : Mx.Instr} {r : VReg} (hd : i.defs = [r])
    (hu : ∀ r ∈ i.uses, r ∈ os.flatMap Oper.vregs) :
    ScratchOK k k os (.reg r) [i] (.dest r) where
  le := Nat.le_refl _
  writes := fun r' hr => by rw [hd] at hr; simp only [List.mem_singleton] at hr; subst hr; exact .inr rfl
  once := by simp [hd]
  reads := ⟨hu, trivial⟩
  out := ⟨rfl, by simp [hd]⟩

/-- One instruction writing nothing. -/
theorem scratch_one_effect {k : Nat} {os : Operands} {i : Mx.Instr} (hd : i.defs = [])
    (hu : ∀ r ∈ i.uses, r ∈ os.flatMap Oper.vregs) :
    ScratchOK k k os .none [i] .none where
  le := Nat.le_refl _
  writes := fun r' hr => by rw [hd] at hr; cases hr
  once := by simp [hd]
  reads := ⟨hu, trivial⟩
  out := rfl

/-- No code: the result is a hole's operand, not a memory read. -/
theorem scratch_none_opnd {k : Nat} {os : Operands} {o : Opnd} (ho : Oper.opnd o ∈ os) (hm : ResOK k o) :
    ScratchOK k k os .none [] (.opnd o) where
  le := Nat.le_refl _
  writes := trivial
  once := List.nodup_nil
  reads := trivial
  out := by
    cases o with
    | imm => trivial
    | reg r => exact .inl ho
    | mem => exact hm.elim

/-! ### The baseline codes -/

theorem holeCode_temp_ssa (t : Sty) : ScratchSsa (.temp t) holeCode := by
  intro m hb k os hs d hd
  have hk := binds_shaped hb hs
  simp only [Pat.holeKinds, forall2_cons_left, forall2_nil_left, KindShaped] at hk
  obtain ⟨_, _, rfl, ⟨x, rfl⟩, rfl⟩ := hk
  simp only [DestFor, Pat.defines, Bool.false_eq_true, ↓reduceIte] at hd; subst hd
  exact scratch_none_opnd (List.mem_singleton_self _) (.inl ⟨_, x, rfl⟩)

theorem holeCode_const_ssa (w : Bits) (s : Bool) : ScratchSsa (.const w s) holeCode := by
  intro m hb k os hs d hd
  have hk := binds_shaped hb hs
  simp only [Pat.holeKinds, forall2_cons_left, forall2_nil_left, KindShaped] at hk
  obtain ⟨_, _, rfl, ⟨v, rfl⟩, rfl⟩ := hk
  simp only [DestFor, Pat.defines, Bool.false_eq_true, ↓reduceIte] at hd; subst hd
  exact scratch_none_opnd (List.mem_singleton_self _) trivial

theorem nullCode_ssa : ScratchSsa .null nullCode := by
  intro m hb k os hs d hd
  simp only [DestFor, Pat.defines, Bool.false_eq_true, ↓reduceIte] at hd; subst hd
  exact { le := Nat.le_refl _, writes := trivial, once := List.nodup_nil, reads := trivial, out := trivial }

theorem symCode_ssa : ScratchSsa .sym symCode := by
  intro m hb k os hs d hd
  simp only [DestFor, Pat.defines, Bool.false_eq_true, ↓reduceIte] at hd; subst hd
  exact scratch_one_tmp rfl (by simp [Instr.uses, Addr.vregs])

theorem slotCode_ssa : ScratchSsa .slot slotCode := by
  intro m hb k os hs d hd
  simp only [DestFor, Pat.defines, Bool.false_eq_true, ↓reduceIte] at hd; subst hd
  exact scratch_one_tmp rfl (by simp [Instr.uses, Addr.vregs])

/-- The operands of the `?r ?e` and `?r ?r` expression patterns. -/
theorem two_shape {k : Nat} {os : Operands} {p₂ : Pat}
    (hk : Forall2 (KindShaped k) [.reg, p₂] os) (h2 : p₂ = .expr ∨ p₂ = .reg) :
    ∃ ra ob, os = [.opnd (.reg ra), .opnd ob] ∧ ResOK k (.reg ra) ∧ ResOK k ob ∧
      (p₂ = .reg → ∃ rb, ob = .reg rb) := by
  simp only [forall2_cons_left, forall2_nil_left] at hk
  obtain ⟨_, _, rfl, ⟨ra, rfl, hra⟩, o₂, _, rfl, h₂, rfl⟩ := hk
  rcases h2 with rfl | rfl
  · obtain ⟨ob, rfl, hob⟩ := h₂; exact ⟨ra, ob, rfl, hra, hob, fun h => nomatch h⟩
  · obtain ⟨rb, rfl, hrb⟩ := h₂; exact ⟨ra, .reg rb, rfl, hra, hrb, fun _ => ⟨rb, rfl⟩⟩

/-- The `?r ?e` expression codes writing scratch register `k`. -/
theorem two_ssa {pat : Pat} {code : Code} {p₂ : Pat} (hkinds : pat.holeKinds = [.reg, p₂])
    (h2 : p₂ = .expr ∨ p₂ = .reg) (hdef : pat.defines = false)
    (hc : ∀ m ra ob k, ∃ i, code m [.opnd (.reg ra), .opnd ob] .none k = ([i], .opnd (.reg (tmpReg k)), k + 1) ∧
      i.val.defs = [tmpReg k] ∧ ∀ r ∈ i.val.uses, r = ra ∨ r ∈ ob.vregs) :
    ScratchSsa pat code := by
  intro m hb k os hs d hd
  simp only [DestFor, hdef, Bool.false_eq_true, ↓reduceIte] at hd; subst hd
  have hk := binds_shaped hb hs
  rw [hkinds] at hk
  obtain ⟨ra, ob, rfl, -, -, -⟩ := two_shape hk h2
  obtain ⟨i, he, hd, hu⟩ := hc m ra ob k
  rw [he]
  refine scratch_one_tmp hd fun r hr => ?_
  rcases hu r hr with rfl | hr
  · exact mem_vregs_reg (by simp)
  · exact mem_vregs_opnd (by simp) hr

/-- The `?r` expression codes writing scratch register `k`. -/
theorem one_ssa {pat : Pat} {code : Code} (hkinds : pat.holeKinds = [.reg]) (hdef : pat.defines = false)
    (hc : ∀ m ra k, ∃ i, code m [.opnd (.reg ra)] .none k = ([i], .opnd (.reg (tmpReg k)), k + 1) ∧
      i.val.defs = [tmpReg k] ∧ ∀ r ∈ i.val.uses, r = ra) :
    ScratchSsa pat code := by
  intro m hb k os hs d hd
  simp only [DestFor, hdef, Bool.false_eq_true, ↓reduceIte] at hd; subst hd
  have hk := binds_shaped hb hs
  rw [hkinds] at hk
  simp only [forall2_cons_left, forall2_nil_left, KindShaped] at hk
  obtain ⟨_, _, rfl, ⟨ra, rfl, -⟩, rfl⟩ := hk
  obtain ⟨i, he, hd, hu⟩ := hc m ra k
  rw [he]
  exact scratch_one_tmp hd fun r hr => (hu r hr) ▸ mem_vregs_reg (by simp)

theorem aluCode_ssa (w : Bits) (s : Bool) (op : IntBin) (alu : Alu) :
    ScratchSsa (.bin w s op .reg .expr) (aluCode alu w) :=
  two_ssa rfl (.inl rfl) rfl fun _ ra ob k => ⟨_, rfl, rfl, by simp [Instr.uses, Operands.reg, Operands.opnd]⟩

theorem divCode_ssa (w : Bits) (s : Bool) (op : IntBin) (_hop : aluOf op = none) :
    ScratchSsa (.bin w s op .reg .reg) (divCode s w op) := by
  intro m hb k os hs d hd
  simp only [DestFor, Pat.defines, Bool.false_eq_true, ↓reduceIte] at hd; subst hd
  have hk := binds_shaped hb hs
  obtain ⟨ra, ob, rfl, -, -, hreg⟩ := two_shape hk (.inr rfl)
  obtain ⟨rb, rfl⟩ := hreg rfl
  have hd : (divCode s w op m [.opnd (.reg ra), .opnd (.reg rb)] .none k).1.map (·.val) =
      [.div s w (if op = .div then some (tmpReg k) else none) (if op = .div then none else some (tmpReg k)) ra rb] := rfl
  simp only [hd]
  refine scratch_one_tmp ?_ (by simp [Instr.uses, Opnd.vregs])
  by_cases h : op = .div <;> simp [Instr.defs, h]

theorem shiftCode_ssa (w : Bits) (s : Bool) (w' : Bits) (s' : Bool) (op : Shift) (sop : ShiftOp) :
    ScratchSsa (.shift w s w' s' op .reg .expr) (shiftCode sop w) :=
  two_ssa rfl (.inl rfl) rfl fun _ ra ob k => ⟨_, rfl, rfl, by simp [Instr.uses, Operands.reg, Operands.opnd]⟩

theorem cmpCode_ssa (w : Bits) (s : Bool) (op : Cmp) (c : Cond) :
    ScratchSsa (.cmp w s op .reg .expr) (cmpCode w c) :=
  two_ssa rfl (.inl rfl) rfl fun _ ra ob k => ⟨_, rfl, rfl, by simp [Instr.uses, Operands.reg, Operands.opnd]⟩

theorem unCode_ssa (w : Bits) (s : Bool) (op : IntUn) : ScratchSsa (.un w s op .reg) (unCode op w) :=
  one_ssa rfl rfl fun _ ra k => ⟨_, rfl, by cases op <;> rfl, by
    cases op <;> simp [Instr.uses, unInstr, Operands.reg, Operands.opnd]⟩

theorem lnotCode_ssa (w : Bits) (s : Bool) : ScratchSsa (.lnot w s .reg) (lnotCode w) :=
  one_ssa rfl rfl fun _ ra k => ⟨_, rfl, rfl, by simp [Instr.uses, Opnd.vregs, Operands.reg, Operands.opnd]⟩

theorem convCode_ssa (w : Bits) (s : Bool) (w' : Bits) (s' : Bool) :
    ScratchSsa (.conv w s w' s' .expr) (convCode w s w') := by
  intro m hb k os hs d hd
  simp only [DestFor, Pat.defines, Bool.false_eq_true, ↓reduceIte] at hd; subst hd
  have hk := binds_shaped hb hs
  simp only [Pat.holeKinds, forall2_cons_left, forall2_nil_left, KindShaped] at hk
  obtain ⟨_, _, rfl, ⟨o, rfl, ho⟩, rfl⟩ := hk
  by_cases hw : w'.n ≤ w.n
  · simp only [convCode, hw, ↓reduceIte, Operands.opnd, List.getElem?_cons_zero, List.map_nil]
    exact scratch_none_opnd (List.mem_singleton_self _) ho
  · simp only [convCode, hw, ↓reduceIte, Operands.opnd, List.getElem?_cons_zero, List.map_cons, List.map_nil, sx]
    exact scratch_one_tmp rfl fun r hr => mem_vregs_opnd (List.mem_singleton_self _) (by simpa [Instr.uses, Operands.opnd] using hr)

/-- The destination of an instruction rule. -/
theorem destFor_defines {pat : Pat} {d : Dest} (h : pat.defines = true) (hd : DestFor pat d) :
    ∃ t, ∃ x : Temp t, d = .reg (tempReg x) := by
  simpa [DestFor, h] using hd

theorem setCode_ssa (t : Sty) : ScratchSsa (.set t .expr) (setCode t) := by
  intro m hb k os hs d hd
  obtain ⟨_, x, rfl⟩ := destFor_defines rfl hd
  have hk := binds_shaped hb hs
  simp only [Pat.holeKinds, forall2_cons_left, forall2_nil_left, KindShaped] at hk
  obtain ⟨_, _, rfl, ⟨o, rfl, ho⟩, rfl⟩ := hk
  exact scratch_one_dest rfl fun r hr => mem_vregs_opnd (List.mem_singleton_self _) (by simpa [Instr.uses, Operands.opnd] using hr)

theorem loadCode_ssa (t : Sty) : ScratchSsa (.load t .addr) (loadCode t) := by
  intro m hb k os hs d hd
  obtain ⟨_, x, rfl⟩ := destFor_defines rfl hd
  have hk := binds_shaped hb hs
  simp only [Pat.holeKinds, forall2_cons_left, forall2_nil_left, KindShaped] at hk
  obtain ⟨_, _, rfl, ⟨ad, rfl, -⟩, rfl⟩ := hk
  exact scratch_one_dest rfl fun r hr =>
    mem_vregs_addr (List.mem_singleton_self _) (by simpa [Instr.uses, Opnd.vregs, Operands.addr] using hr)

theorem storeCode_ssa_of {pat : Pat} (t : Sty) (hk' : pat.holeKinds = [.addr, .expr]) (hdef : pat.defines = false) :
    ScratchSsa pat (storeCode t) := by
  intro m hb k os hs d hd
  simp only [DestFor, hdef, Bool.false_eq_true, ↓reduceIte] at hd; subst hd
  have hk := binds_shaped hb hs
  rw [hk'] at hk
  simp only [forall2_cons_left, forall2_nil_left, KindShaped] at hk
  obtain ⟨_, _, rfl, ⟨ad, rfl, -⟩, _, _, rfl, ⟨o, rfl, -⟩, rfl⟩ := hk
  refine scratch_one_effect rfl fun r hr => ?_
  simp only [Operands.addr, Operands.opnd, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Instr.uses, List.mem_append] at hr
  rcases hr with hr | hr
  · exact mem_vregs_addr (by simp) hr
  · exact mem_vregs_opnd (by simp) hr

theorem ptrToIntCode_ssa (w : Bits) (s : Bool) : ScratchSsa (.ptrToInt w s .expr) (ptrToIntCode w) := by
  intro m hb k os hs d hd
  obtain ⟨_, x, rfl⟩ := destFor_defines rfl hd
  have hk := binds_shaped hb hs
  simp only [Pat.holeKinds, forall2_cons_left, forall2_nil_left, KindShaped] at hk
  obtain ⟨_, _, rfl, ⟨o, rfl, ho⟩, rfl⟩ := hk
  exact scratch_one_dest rfl fun r hr => mem_vregs_opnd (List.mem_singleton_self _) (by simpa [Instr.uses, Operands.opnd] using hr)

theorem intToPtrCode_ssa (w : Bits) (s : Bool) : ScratchSsa (.intToPtr w s .expr) (intToPtrCode w s) := by
  intro m hb k os hs d hd
  obtain ⟨_, x, rfl⟩ := destFor_defines rfl hd
  have hk := binds_shaped hb hs
  simp only [Pat.holeKinds, forall2_cons_left, forall2_nil_left, KindShaped] at hk
  obtain ⟨_, _, rfl, ⟨o, rfl, ho⟩, rfl⟩ := hk
  refine scratch_one_dest (by simp only [intToPtrInstr]; split <;> rfl) fun r hr => ?_
  refine mem_vregs_opnd (List.mem_singleton_self _) ?_
  simp only [intToPtrInstr, Dest.r, Operands.opnd, List.getElem?_cons_zero] at hr
  split at hr <;> simpa [Instr.uses] using hr

theorem ptrTruthCode_ssa : ScratchSsa (.ptrTruth .reg) ptrTruthCode := by
  intro m hb k os hs d hd
  obtain ⟨_, x, rfl⟩ := destFor_defines rfl hd
  have hk := binds_shaped hb hs
  simp only [Pat.holeKinds, forall2_cons_left, forall2_nil_left, KindShaped] at hk
  obtain ⟨_, _, rfl, ⟨ra, rfl, -⟩, rfl⟩ := hk
  exact scratch_one_dest rfl fun r hr => by
    simp [Instr.uses, Opnd.vregs, Operands.reg, Operands.opnd] at hr; subst hr; exact mem_vregs_reg (by simp)

theorem ptrCmpCode_ssa (op : Cmp) : ScratchSsa (.ptrCmp op .reg .expr) (ptrCmpCode op) := by
  intro m hb k os hs d hd
  obtain ⟨_, x, rfl⟩ := destFor_defines rfl hd
  have hk := binds_shaped hb hs
  obtain ⟨ra, ob, rfl, -, -, -⟩ := two_shape hk (.inl rfl)
  refine scratch_one_dest rfl fun r hr => ?_
  simp only [Operands.reg, Operands.opnd, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Instr.uses, List.mem_cons] at hr
  rcases hr with rfl | hr
  · exact mem_vregs_reg (by simp)
  · exact mem_vregs_opnd (by simp) hr

theorem ptrAddCode_ssa : ScratchSsa (.ptrAdd .reg .reg) ptrAddCode := by
  intro m hb k os hs d hd
  obtain ⟨_, x, rfl⟩ := destFor_defines rfl hd
  have hk := binds_shaped hb hs
  obtain ⟨ra, ob, rfl, -, -, hreg⟩ := two_shape hk (.inr rfl)
  obtain ⟨rb, rfl⟩ := hreg rfl
  have hne : tempReg x ≠ tmpReg k := tempReg_ne_tmpReg x k
  exact {
    le := by simp [ptrAddCode]
    writes := ⟨by simp [ptrAddCode, Instr.defs, sx]; exact inScratch_tmp (Nat.le_refl _) (by omega),
      by simp [WritesOK, ptrAddCode, Instr.defs, sx, Dest.r]⟩
    once := by simp [ptrAddCode, Instr.defs, sx, Dest.r, Ne.symm hne]
    reads := by
      simp only [ptrAddCode, List.map_cons, List.map_nil, sx, Dest.r, Operands.reg, Operands.opnd,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine ⟨by simp [Instr.uses, Opnd.vregs], by simp [Instr.uses, Opnd.vregs, Instr.defs], trivial⟩
    out := ⟨rfl, by simp [ptrAddCode, Instr.defs, sx, Dest.r]⟩ }

theorem ptrDiffCode_ssa : ScratchSsa (.ptrDiff .reg .reg) ptrDiffCode := by
  intro m hb k os hs d hd
  obtain ⟨_, x, rfl⟩ := destFor_defines rfl hd
  have hk := binds_shaped hb hs
  obtain ⟨ra, ob, rfl, -, -, hreg⟩ := two_shape hk (.inr rfl)
  obtain ⟨rb, rfl⟩ := hreg rfl
  have hne : ∀ j, tempReg x ≠ tmpReg j := tempReg_ne_tmpReg x
  have hne' : ∀ j, tmpReg j ≠ tempReg x := fun j h => hne j h.symm
  have hin : ∀ j, j < 6 → InScratch k (k + 6) (tmpReg (k + j)) := fun j hj => inScratch_tmp (by omega) (by omega)
  exact {
    le := by simp [ptrDiffCode]
    writes := by
      simp only [ptrDiffCode, List.map_cons, List.map_nil, sx, Dest.r, WritesOK, Instr.defs, Option.toList]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro r hr <;>
        simp only [List.mem_cons, List.not_mem_nil, List.append_nil,
          or_false] at hr <;> subst hr
      all_goals first | exact .inr rfl | exact inScratch_tmp (by omega) (by omega)
    once := by
      simp [ptrDiffCode, Instr.defs, sx, Dest.r, tmpReg_eq_iff, hne']
    reads := by
      simp only [ptrDiffCode, List.map_cons, List.map_nil, sx, Dest.r, Operands.reg, Operands.opnd,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      simp [ReadsOK, Instr.uses, Instr.defs, Opnd.vregs]
    out := ⟨rfl, by simp [ptrDiffCode, Instr.defs, sx, Dest.r]⟩ }

/-! ### Copies -/

theorem copyPieces_defs (w : Bits) (rd rs : VReg) :
    ∀ o j q, ((copyPieces w rd rs o j q).map (·.val)).flatMap Instr.defs = (List.range' j q).map tmpReg
  | _, _, 0 => rfl
  | o, j, q + 1 => by
    simp only [copyPieces, List.map_cons, sx, List.flatMap_cons, Instr.defs, List.singleton_append,
      List.nil_append, copyPieces_defs w rd rs (o + w.bytes) (j + 1) q, List.range'_succ, List.map_cons]

theorem copyPieces_writes (w : Bits) (rd rs : VReg) {k k' : Nat} :
    ∀ o j q, k ≤ j → j + q ≤ k' → ∀ i ∈ (copyPieces w rd rs o j q).map (·.val), ∀ r ∈ i.defs, InScratch k k' r
  | _, _, 0, _, _ => by simp [copyPieces]
  | o, j, q + 1, h1, h2 => by
    intro i hi r hr
    simp only [copyPieces, List.map_cons, sx, List.mem_cons] at hi
    rcases hi with rfl | rfl | hi
    · simp only [Instr.defs, List.mem_singleton] at hr; subst hr; exact inScratch_tmp h1 (by omega)
    · simp [Instr.defs] at hr
    · exact copyPieces_writes w rd rs (o + w.bytes) (j + 1) q (by omega) (by omega) i hi r hr

theorem copyPieces_reads (w : Bits) (rd rs : VReg) {H : List VReg} (hd : rd ∈ H) (hs : rs ∈ H) :
    ∀ o j q, ReadsOK H ((copyPieces w rd rs o j q).map (·.val))
  | _, _, 0 => trivial
  | o, j, q + 1 => by
    simp only [copyPieces, List.map_cons, sx]
    refine ⟨by simp [Instr.uses, Opnd.vregs, Addr.vregs, hs], by simp [Instr.uses, Opnd.vregs, Addr.vregs,
      Instr.defs, hd], ?_⟩
    exact readsOK_mono (fun r hr => by simp [Instr.defs, hr]) (copyPieces_reads w rd rs hd hs (o + w.bytes) (j + 1) q)

/-- The padding's zero stores write no register. -/
theorem zeroTile_defs (rd : VReg) (pad : List Nat) : ∀ i ∈ (zeroTile rd pad).map (·.val), i.defs = [] := by
  intro i hi
  simp only [zeroTile, List.map_map, List.mem_map, Function.comp, sx] at hi
  obtain ⟨o, -, rfl⟩ := hi
  rfl

theorem zeroTile_flatDefs (rd : VReg) (pad : List Nat) : ((zeroTile rd pad).map (·.val)).flatMap Instr.defs = [] :=
  List.flatMap_eq_nil_iff.2 (zeroTile_defs rd pad)

/-- The padding's zero stores read only `rd`. -/
theorem zeroTile_reads {rd : VReg} {H : List VReg} (hd : rd ∈ H) :
    ∀ pad, ReadsOK H ((zeroTile rd pad).map (·.val))
  | [] => trivial
  | o :: os => by
    have h := zeroTile_reads (H := H) hd os
    simp only [zeroTile, List.map_cons, sx] at h ⊢
    exact ⟨by simp [Instr.uses, Opnd.vregs, Addr.vregs, hd],
      readsOK_mono (fun r hr => by simp [Instr.defs, hr]) h⟩

/-- Appending code that writes no register keeps `WritesOK` with no destination. -/
theorem writesOK_append_none {k k' : Nat} {is js : List Mx.Instr}
    (hi : ∀ i ∈ is, ∀ r ∈ Mx.Instr.defs i, InScratch k k' r) (hj : ∀ j ∈ js, Mx.Instr.defs j = []) :
    WritesOK k k' .none (is ++ js) :=
  writesOK_none fun i h r hr => by
    rcases List.mem_append.1 h with h | h
    · exact hi i h r hr
    · rw [hj i h] at hr; cases hr

theorem copyCode_ssa : ScratchSsa (.copy .reg .reg) copyCode := by
  intro m hb k os hs d hd
  simp only [DestFor, Pat.defines, Bool.false_eq_true, ↓reduceIte] at hd; subst hd
  have hk := binds_shaped hb hs
  obtain ⟨ra, ob, rfl, -, -, hreg⟩ := two_shape hk (.inr rfl)
  obtain ⟨rb, rfl⟩ := hreg rfl
  have hd : ra ∈ ([Oper.opnd (.reg ra), .opnd (.reg rb)] : Operands).flatMap Oper.vregs := mem_vregs_reg (by simp)
  have hs' : rb ∈ ([Oper.opnd (.reg ra), .opnd (.reg rb)] : Operands).flatMap Oper.vregs := mem_vregs_reg (by simp)
  simp only [copyCode, Operands.reg, Operands.opnd, List.getElem?_cons_zero, List.getElem?_cons_succ]
  unfold copyTile
  split
  · dsimp only
    exact {
      le := by omega
      writes := by
        rw [List.map_append]
        refine writesOK_append_none (fun i hi r hr => ?_) (zeroTile_defs _ _)
        simp only [List.map_cons, List.map_nil, sx, List.mem_singleton] at hi
        subst hi
        simp only [Instr.defs, List.mem_singleton] at hr
        subst hr
        exact inScratch_tmp (Nat.le_refl _) (by omega)
      once := by
        rw [List.map_append, List.flatMap_append, zeroTile_flatDefs, List.append_nil]
        simp [sx, Instr.defs]
      reads := by
        rw [List.map_append]
        exact readsOK_append ⟨by simp [Instr.uses, Opnd.vregs], trivial⟩ (zeroTile_reads hd _)
      out := rfl }
  · dsimp only
    exact {
      le := by omega
      writes := by
        rw [List.map_append, List.map_append]
        refine writesOK_append_none (fun i hi => ?_) (zeroTile_defs _ _)
        rcases List.mem_append.1 hi with hi | hi
        · exact copyPieces_writes .b64 ra rb 0 k _ (Nat.le_refl _) (by omega) i hi
        · exact copyPieces_writes .b8 ra rb _ _ _ (by omega) (by omega) i hi
      once := by
        rw [List.map_append, List.flatMap_append, zeroTile_flatDefs, List.append_nil,
          List.map_append, List.flatMap_append, copyPieces_defs, copyPieces_defs, ← List.map_append,
          List.range'_append_1]
        exact (List.nodup_range' (step := 1)).map tmpReg fun a b hab he => hab (tmpReg_inj he)
      reads := by
        rw [List.map_append, List.map_append]
        exact readsOK_append (readsOK_append (copyPieces_reads _ _ _ hd hs' _ _ _) (copyPieces_reads _ _ _ hd hs' _ _ _))
          (zeroTile_reads hd _)
      out := rfl }

/-! ### Never empty -/

theorem copyTile_ne_nil (rd rs : VReg) (n k : Nat) : (copyTile rd rs n k).1 ≠ [] := by
  unfold copyTile
  split
  · simp
  · rename_i hn
    rcases Nat.eq_zero_or_pos (n / 8) with h | h
    · have : n % 8 ≠ 0 := by omega
      obtain ⟨q, hq⟩ : ∃ q, n % 8 = q + 1 := ⟨n % 8 - 1, by omega⟩
      simp [hq, copyPieces]
    · obtain ⟨q, hq⟩ : ∃ q, n / 8 = q + 1 := ⟨n / 8 - 1, by omega⟩
      simp [hq, copyPieces]

/-! ### References -/

theorem refs_none {pat : Pat} {code : Code}
    (h : ∀ m os d k, slotsOf (code m os d k).1 = [] ∧ symsOf (code m os d k).1 = []) : RefsOk pat code := by
  intro m _ k os _ d
  rw [(h m os d k).1, (h m os d k).2]
  simp

/-- The tiler's operands are never memory operands. -/
theorem shaped_opnd_noMem {m : Match} {k : Nat} {os : Operands} (hs : Shaped m k os) (i : Nat) (a : Addr) :
    os.opnd i ≠ .mem a := by
  unfold Operands.opnd
  split
  · rename_i o hi
    rintro rfl
    have hmem : Oper.opnd (.mem a) ∈ os := List.mem_of_getElem? hi
    have key : ∀ {l : List Bound} {os : Operands}, Forall2 (HoleShaped k) l os → Oper.opnd (.mem a) ∉ os := by
      intro l os h
      induction l generalizing os with
      | nil => cases os <;> simp_all [Forall2]
      | cons b l ih =>
        cases os with
        | nil => simp [Forall2] at h
        | cons o os =>
          obtain ⟨h1, h2⟩ := h
          simp only [List.mem_cons, not_or]
          refine ⟨fun he => ?_, ih h2⟩
          subst he
          cases b with
          | expr t e r => cases r <;> simp [HoleShaped, ResOK] at h1
          | addr => simp [HoleShaped] at h1
          | temp => simp [HoleShaped] at h1
          | const => simp [HoleShaped] at h1
    exact key hs hmem
  · simp

theorem opnd_slots {os : Operands} (h : ∀ i a, os.opnd i ≠ .mem a) (i : Nat) : (os.opnd i).slots = [] := by
  cases ho : os.opnd i with
  | mem a => exact absurd ho (h i a)
  | _ => rfl

theorem opnd_refSyms {os : Operands} (h : ∀ i a, os.opnd i ≠ .mem a) (i : Nat) : (os.opnd i).refSyms = [] := by
  cases ho : os.opnd i with
  | mem a => exact absurd ho (h i a)
  | _ => rfl

/-- Code naming no slot or symbol, for operands of the tiler's shape. -/
theorem refs_shaped {pat : Pat} {code : Code}
    (h : ∀ m os d k, (∀ i a, os.opnd i ≠ .mem a) → slotsOf (code m os d k).1 = [] ∧ symsOf (code m os d k).1 = []) :
    RefsOk pat code := by
  intro m _ k os hs d
  rw [(h m os d k (shaped_opnd_noMem hs)).1, (h m os d k (shaped_opnd_noMem hs)).2]
  simp

/-- An address hole's operand names what the hole binds. -/
theorem addr_refs {k : Nat} {p : Expr .ptr} {ad : Addr} (h : AddrShaped k p ad) :
    (∀ s ∈ ad.slots, s ∈ (Bound.addr p).slots) ∧ (∀ g ∈ ad.refSyms, g ∈ (Bound.addr p).syms) := by
  unfold AddrShaped at h
  split at h
  · subst h; simp [Addr.slots, Addr.refSyms, Bound.slots, Bound.syms]
  · subst h; simp [Addr.slots, Addr.refSyms, Bound.slots, Bound.syms]
  · obtain ⟨r, rfl, -⟩ := h; simp [Addr.slots, Addr.refSyms]

theorem symCode_refs : RefsOk .sym symCode := by
  intro m hb k os hs d
  have hm := hb.2
  simp only [Pat.metaKinds] at hm
  obtain ⟨g, hg⟩ : ∃ g, m.metas = [.sym g] := by
    match h : m.metas, hm with
    | [.sym g], _ => exact ⟨g, rfl⟩
  refine ⟨by simp [slotsOf, symCode, Instr.slots, Addr.slots, sx], ?_⟩
  simp [symsOf, symCode, Instr.refSyms, Addr.refSyms, sx, Match.sym, hg, Match.syms, MetaV.syms]

theorem slotCode_refs : RefsOk .slot slotCode := by
  intro m hb k os hs d
  have hm := hb.2
  simp only [Pat.metaKinds] at hm
  obtain ⟨s, hsl⟩ : ∃ s, m.metas = [.slot s] := by
    match h : m.metas, hm with
    | [.slot s], _ => exact ⟨s, rfl⟩
  refine ⟨?_, by simp [symsOf, slotCode, Instr.refSyms, Addr.refSyms, sx]⟩
  simp [slotsOf, slotCode, Instr.slots, Addr.slots, sx, Match.slot, hsl, Match.slots, MetaV.slots]

theorem kinds_addr_head {holes : List Bound} {ks : List Pat} (h : holes.map Bound.kind = .addr :: ks) :
    ∃ p rest, holes = .addr p :: rest := by
  match holes, h with
  | b :: rest, h =>
    simp only [List.map_cons, List.cons.injEq] at h
    cases b with
    | expr t e r => cases r <;> simp [Bound.kind] at h
    | addr p => exact ⟨p, rest, rfl⟩
    | temp => simp [Bound.kind] at h
    | const => simp [Bound.kind] at h

theorem ResOK.slots_nil {k : Nat} {o : Opnd} (h : ResOK k o) : o.slots = [] ∧ o.refSyms = [] := by
  cases o with
  | mem => exact h.elim
  | _ => exact ⟨rfl, rfl⟩

theorem loadCode_refs (t : Sty) : RefsOk (.load t .addr) (loadCode t) := by
  intro m hb k os hs d
  obtain ⟨p, rest, hh⟩ := kinds_addr_head hb.1
  unfold Shaped at hs
  rw [hh] at hs
  simp only [forall2_cons_left, holeShaped_addr] at hs
  obtain ⟨_, _, rfl, ⟨ad, rfl, hA⟩, -⟩ := hs
  have ⟨h1, h2⟩ := addr_refs hA
  refine ⟨fun s hs => ?_, fun g hg => ?_⟩
  · simp only [slotsOf, loadCode, sx, List.flatMap_cons, List.flatMap_nil, List.append_nil, Instr.slots,
      Opnd.slots, Operands.addr, List.getElem?_cons_zero] at hs
    simp only [Match.slots, hh, List.flatMap_cons, List.mem_append]
    exact .inr (.inl (h1 s hs))
  · simp only [symsOf, loadCode, sx, List.flatMap_cons, List.flatMap_nil, List.append_nil, Instr.refSyms,
      Opnd.refSyms, Operands.addr, List.getElem?_cons_zero] at hg
    simp only [Match.syms, hh, List.flatMap_cons, List.mem_append]
    exact .inr (.inl (h2 g hg))

theorem storeCode_refs_of {pat : Pat} (t : Sty) (hk : pat.holeKinds = [.addr, .expr]) : RefsOk pat (storeCode t) := by
  intro m hb k os hs d
  obtain ⟨p, rest, hh⟩ := kinds_addr_head (hb.1.trans hk)
  have hk' := binds_shaped hb hs
  rw [hk] at hk'
  simp only [forall2_cons_left, forall2_nil_left, KindShaped] at hk'
  obtain ⟨_, _, rfl, ⟨ad, rfl, -⟩, _, _, rfl, ⟨o, rfl, ho⟩, rfl⟩ := hk'
  unfold Shaped at hs
  rw [hh] at hs
  simp only [forall2_cons_left, holeShaped_addr] at hs
  obtain ⟨_, _, hq, ⟨ad', rfl, hA⟩, -⟩ := hs
  simp only [List.cons.injEq, Oper.addr.injEq] at hq
  obtain ⟨rfl, -⟩ := hq
  have ⟨h1, h2⟩ := addr_refs hA
  have ⟨o1, o2⟩ := ResOK.slots_nil ho
  refine ⟨fun s hs => ?_, fun g hg => ?_⟩
  · simp only [slotsOf, storeCode, sx, List.flatMap_cons, List.flatMap_nil, List.append_nil, Instr.slots,
      Operands.addr, Operands.opnd, List.getElem?_cons_zero, List.getElem?_cons_succ, o1] at hs
    simp only [Match.slots, hh, List.flatMap_cons, List.mem_append]
    exact .inr (.inl (h1 s hs))
  · simp only [symsOf, storeCode, sx, List.flatMap_cons, List.flatMap_nil, List.append_nil, Instr.refSyms,
      Operands.addr, Operands.opnd, List.getElem?_cons_zero, List.getElem?_cons_succ, o2] at hg
    simp only [Match.syms, hh, List.flatMap_cons, List.mem_append]
    exact .inr (.inl (h2 g hg))

/-! ### Floating point -/

theorem fconstCode_ssa (f : C.FFmt) : ScratchSsa (.fconst f) fconstCode := by
  intro m hb k os hs d hd
  simp only [DestFor, Pat.defines, Bool.false_eq_true, ↓reduceIte] at hd; subst hd
  exact { le := Nat.le_refl _, writes := trivial, once := List.nodup_nil, reads := trivial, out := trivial }

theorem fnegCode_ssa (f : C.FFmt) : ScratchSsa (.fneg f .reg) (fnegCode f) :=
  one_ssa rfl rfl fun _ ra k => ⟨_, rfl, rfl, by simp [Instr.uses, Operands.reg, Operands.opnd]⟩

theorem ftruthCode_ssa (f : C.FFmt) : ScratchSsa (.ftruth f .reg) (ftruthCode f) :=
  one_ssa rfl rfl fun _ ra k => ⟨_, rfl, rfl, by simp [Instr.uses, Operands.reg, Operands.opnd]⟩

theorem itofCode_ssa (w : Bits) (s : Bool) (f : C.FFmt) : ScratchSsa (.itof w s f .reg) (itofCode w s f) :=
  one_ssa rfl rfl fun _ ra k => ⟨_, rfl, rfl, by simp [Instr.uses, Operands.reg, Operands.opnd]⟩

theorem ftoiCode_ssa (f : C.FFmt) (w : Bits) (s : Bool) : ScratchSsa (.ftoi f w s .reg) (ftoiCode f w s) :=
  one_ssa rfl rfl fun _ ra k => ⟨_, rfl, rfl, by simp [Instr.uses, Operands.reg, Operands.opnd]⟩

theorem fcmpCode_ssa (f : C.FFmt) (op : Cmp) : ScratchSsa (.fcmp f op .reg .reg) (fcmpCode f op) := by
  intro m hb k os hs d hd
  simp only [DestFor, Pat.defines, Bool.false_eq_true, ↓reduceIte] at hd; subst hd
  have hk := binds_shaped hb hs
  obtain ⟨ra, ob, rfl, -, -, hreg⟩ := two_shape hk (.inr rfl)
  obtain ⟨rb, rfl⟩ := hreg rfl
  exact scratch_one_tmp rfl (by simp [Instr.uses, Operands.reg, Operands.opnd, Oper.vregs, Opnd.vregs])

theorem farithCode_ssa (f : C.FFmt) (op : FBin) : ScratchSsa (.farith f op .reg .reg) (farithCode f op) := by
  intro m hb k os hs d hd
  obtain ⟨_, x, rfl⟩ := destFor_defines rfl hd
  have hk := binds_shaped hb hs
  obtain ⟨ra, ob, rfl, -, -, hreg⟩ := two_shape hk (.inr rfl)
  obtain ⟨rb, rfl⟩ := hreg rfl
  exact scratch_one_dest rfl (by simp [Instr.uses, Operands.reg, Operands.opnd, Oper.vregs, Opnd.vregs])

theorem fconvCode_ssa (f f' : C.FFmt) : ScratchSsa (.fconv f f' .reg) (fconvCode f f') := by
  intro m hb k os hs d hd
  obtain ⟨_, x, rfl⟩ := destFor_defines rfl hd
  have hk := binds_shaped hb hs
  simp only [Pat.holeKinds, forall2_cons_left, forall2_nil_left, KindShaped] at hk
  obtain ⟨_, _, rfl, ⟨r, rfl, -⟩, rfl⟩ := hk
  exact scratch_one_dest rfl (by simp [Instr.uses, Operands.reg, Operands.opnd, Oper.vregs, Opnd.vregs])

end VerifiedCC.Backend.X64.Rules
