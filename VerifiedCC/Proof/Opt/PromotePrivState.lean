/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.PromotePriv
import VerifiedCC.Proof.Opt.PromoteSel
import VerifiedCC.Proof.Opt.StartMem
import VerifiedCC.Proof.Prune.Sim

/-!
# Slot promotion's privacy: the states (M3-c-2)

docs/design/OPT.md, section 3.3 (M3). The state-level part of a
promoted slot's privacy, over the input's executions in the open
semantics over block memory (`Cfg.Step instrSem`).

A block `b` is private in a state for the slot predicate `K`
(`Priv K b`) when the memory keeps `MemOK b`
(`Proof/Opt/PromotePriv.lean`) and every activation, running or
suspended (`actsOf`), has no temporary referring to `b`, no variadic
area at `b`, and maps to `b` only slots `K` allows (`ActOK`). Two
predicates are used: `noSlot` (no slot at all: a block not yet
allocated) and `candSlot` (the candidates `selection` chooses in the
activation's function: a promoted slot's instance).

**The invariant** (`Inv`): for every block `b` above the symbols'
(`n₀`, which every symbol's block is below), `Priv noSlot b` when `b` is
not yet allocated (at or above `next`), and `Priv candSlot b` when some
activation maps a candidate to `b` (`Owned`). It holds at the start
(`inv_start`, from `Opt.NoFuture` and the function blocks' size,
`FunSmall`) and every step keeps it (`inv_step`), so it holds in every
reachable state (`inv_star`).

The step argument (`priv_step`): an instruction reads or writes a
candidate's instance only through an access of it (`instOkC`,
`escSlots`: the selection's check, `selOk`, refuses any other
occurrence of a candidate), so no instruction makes a value referring to
`b` (`instr_ok`); a call's callee and arguments name no candidate
(`instOkC`, `code_op`: a call is an instruction), nor do an edge's
arguments and a return value (`termOkC`), so no other activation or the
environment receives one; and new blocks are fresh (at or above the old
`next`), so
an allocation never maps a slot to an older `b`. A candidate's new
instance is private from the moment of its allocation (`priv_alloc`):
it was not yet allocated, so `Priv noSlot` held of it (no tracked
reference: no object byte in range, temporary, variadic area or slot;
a fragment naming it may still sit in untracked bytes, past an object's
end or in a function block, which no `Cfg` read takes).

Privacy is not exclusive ownership: `Priv candSlot b` lets any
candidate slot of any activation map to `b`. That one slot does is
`Proof/Opt/PromoteInv.lean`'s `slot_owned` (2b).
-/

namespace VerifiedCC.Proof.Opt.Priv

open VerifiedCC.C VerifiedCC.IR VerifiedCC.IR.Cfg
open VerifiedCC.Compile.Opt (selection select selOk candTab Sel Cand instrSlots instSlots termSlots slotsOf
  argsSlots calleeSlots instCount termCount access)
open VerifiedCC.Bridge (frameAct memOf)

/-! ### The candidates in the code -/

/-- The slots promotion chooses in `f`. -/
def candSlots (f : Func) : List SlotId := (selection f).cands.map (·.slot)

theorem selection_cands {f : Func} {c : Cand} (hc : c ∈ (selection f).cands) :
    selOk f (selection f) Compile.Opt.parPm = true := by
  unfold selection at hc ⊢
  simp only at hc ⊢
  split at hc
  · next h => rw [ite_eq_left_iff.mpr (fun h2 => absurd h h2)]; exact h
  · simp at hc

theorem candSlots_tab {f : Func} {s : SlotId} (hs : s ∈ candSlots f) :
    selOk f (selection f) Compile.Opt.parPm = true ∧ ∃ c, (candTab (selection f).cands)[s]? = some c := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
  have h := selection_cands hc
  exact ⟨h, c, Proof.Opt.cand_mem h hc⟩

theorem candSlots_notDyn {f : Func} {s : SlotId} (hs : s ∈ candSlots f) : s ∉ f.dynIds := by
  obtain ⟨h, c, hc⟩ := candSlots_tab hs
  exact (Proof.Opt.cand_specP h hc).2.2.1

theorem escSlots_sub {i : Instr} {s : SlotId} (h : s ∈ escSlots i) : s ∈ instrSlots i := by
  unfold escSlots at h
  split at h
  · next hA =>
    rw [(Proof.Opt.accessOf_spec hA).1]; exact List.mem_cons_of_mem _ h
  · exact h

theorem escSlots_none {i : Instr} (h : Compile.Opt.accessOf i = none) : escSlots i = instrSlots i := by
  simp [escSlots, h]

theorem access_esc {s : SlotId} {i : Instr} {a : Sty × Nat} (h : access s i = some a) : s ∉ escSlots i := by
  unfold access at h
  split at h
  · split at h
    · next hc => obtain ⟨rfl, hk⟩ := hc; simp [escSlots, Compile.Opt.accessOf, hk]
    · cases h
  · split at h
    · next hc =>
      obtain ⟨rfl, h0⟩ := hc
      simp only [escSlots, Compile.Opt.accessOf]
      rw [Proof.Opt.slotCount_eq] at h0
      exact List.count_eq_zero.mp h0
    · cases h
  · split at h
    · next hc =>
      obtain ⟨rfl, h0⟩ := hc
      simp only [escSlots, Compile.Opt.accessOf]
      rw [Proof.Opt.slotCount_eq] at h0
      exact List.count_eq_zero.mp h0
    · cases h
  · cases h

/-- **A candidate escapes through no instruction of its function.** -/
theorem cand_op {f : Func} {l : Label} {blk : Cfg.Block} (hb : (l, blk) ∈ f.blocks) {ins : Instr}
    (hi : Inst.op ins ∈ blk.body) {s : SlotId} (hs : s ∈ candSlots f) : s ∉ escSlots ins := by
  obtain ⟨h, c, hc⟩ := candSlots_tab hs
  rcases ((Proof.Opt.occ_spec h hc) _ hb).2 _ hi with h0 | ⟨ins', al, he, ha, -⟩
  · rw [Proof.Opt.instCount_eq] at h0
    exact fun he => List.count_eq_zero.mp h0 (escSlots_sub he)
  · cases he; exact access_esc ha

theorem cand_inst {f : Func} {l : Label} {blk : Cfg.Block} (hb : (l, blk) ∈ f.blocks) {i : Inst}
    (hi : i ∈ blk.body) (hop : ∀ ins, i ≠ .op ins) {s : SlotId} (hs : s ∈ candSlots f) : s ∉ instSlots i := by
  obtain ⟨h, c, hc⟩ := candSlots_tab hs
  rcases ((Proof.Opt.occ_spec h hc) _ hb).2 _ hi with h0 | ⟨ins', al, he, -⟩
  · rw [Proof.Opt.instCount_eq] at h0
    exact List.count_eq_zero.mp h0
  · exact absurd he (hop _)

theorem cand_term {f : Func} {l : Label} {blk : Cfg.Block} (hb : (l, blk) ∈ f.blocks) {s : SlotId}
    (hs : s ∈ candSlots f) : s ∉ termSlots blk.term := by
  obtain ⟨h, c, hc⟩ := candSlots_tab hs
  have h0 := ((Proof.Opt.occ_spec h hc) _ hb).1
  rw [Proof.Opt.termCount_eq] at h0
  exact List.count_eq_zero.mp h0

/-! ### Activations and states -/

/-- The slot predicate of a block not yet allocated: no slot. -/
def noSlot : Func → SlotId → Prop := fun _ _ => False

/-- The slot predicate of a promoted slot's instance: the candidates. -/
def candSlot : Func → SlotId → Prop := fun f s => s ∈ candSlots f

/-- **An activation keeps `b` private**: no temporary refers to it, no
variadic area is it, and only slots `K` allows have it as instance. -/
structure ActOK (K : Func → SlotId → Prop) (b : BlockId) (a : Cfg.Act) : Prop where
  temps : ∀ x, ¬ ValRef b (a.temps x)
  va : ∀ vf, a.va = some vf → vf.reg ≠ b ∧ vf.ovf ≠ b
  slots : ∀ s, a.slots s = some b → K a.fn s

/-- The activations of a state, running and suspended. -/
def actsOf : Cfg.State → List Cfg.Act
  | .run _ _ a stk _ => a :: stk.map frameAct
  | .wait stk _ => stk.map frameAct
  | _ => []

/-- **`b` is private in a state** for the slot predicate `K`. -/
def Priv (K : Func → SlotId → Prop) (b : BlockId) (S : Cfg.State) : Prop :=
  MemOK (memOf S) b ∧ ∀ a ∈ actsOf S, ActOK K b a

/-- Some activation has a candidate whose instance is `b`. -/
def Owned (b : BlockId) (S : Cfg.State) : Prop :=
  ∃ a ∈ actsOf S, ∃ s, a.slots s = some b ∧ s ∈ candSlots a.fn

theorem memOK_empty (b : BlockId) : MemOK Mem.empty b where
  bytes _ _ _ h := by simp [Mem.empty] at h
  flags _ h := by simp [Mem.empty] at h
  small _ _ h := by simp [Mem.empty] at h

theorem priv_term {K : Func → SlotId → Prop} {b : BlockId} {S : Cfg.State} (h : actsOf S = []) (hm : memOf S = Mem.empty) :
    Priv K b S := ⟨hm ▸ memOK_empty b, by simp [h]⟩

theorem frameAct_recordEv : ∀ (stk : List Cfg.Frame) (ev : Event), (recordEv stk ev).map frameAct = stk.map frameAct
  | [], _ => rfl
  | .internal .. :: stk, ev => by simp [Cfg.recordEv, frameAct_recordEv stk ev]
  | .pending .. :: _, _ => by simp [Cfg.recordEv, frameAct]

theorem noSlot_cand : ∀ f s, noSlot f s → s ∈ candSlots f := fun _ _ h => h.elim
theorem candSlot_cand : ∀ f s, candSlot f s → s ∈ candSlots f := fun _ _ h => h

/-! ### Evaluation in an activation -/

section
variable {gs : List Cfg.Unit} {n₀ : Nat}

/-- The symbols' blocks are below `n₀`. -/
def SymBelow (gs : List Cfg.Unit) (n₀ : Nat) : Prop := ∀ u r bb, resolve gs u r = some bb → bb < n₀

theorem ctxOK {K : Func → SlotId → Prop} {b : BlockId} {a : Cfg.Act} (hS : SymBelow gs n₀) (hb : n₀ ≤ b)
    (hA : ActOK K b a) : CtxOK (a.ctx gs) b where
  sym _ _ h := Nat.ne_of_lt (Nat.lt_of_lt_of_le (hS _ _ _ h) hb)
  va vf h := hA.va vf h

theorem act_eval {K : Func → SlotId → Prop} (hK : ∀ f s, K f s → s ∈ candSlots f) {b : BlockId} {a : Cfg.Act}
    (hS : SymBelow gs n₀) (hb : n₀ ≤ b) (hA : ActOK K b a) {t : Sty} {e : Expr t} {v : Val}
    (hs : ∀ s ∈ slotsOf e, s ∉ candSlots a.fn) (he : e.eval (a.ctx gs) a.temps = some v) : ¬ ValRef b v :=
  eval_unref hA.temps (ctxOK hS hb hA).sym e (fun s bb ht hbb e => by
    subst e
    exact hs s (topSlot_mem ht) (hK _ _ (hA.slots s hbb))) he

theorem act_evalList {K : Func → SlotId → Prop} (hK : ∀ f s, K f s → s ∈ candSlots f) {b : BlockId} {a : Cfg.Act}
    (hS : SymBelow gs n₀) (hb : n₀ ≤ b) (hA : ActOK K b a) {es : List AExpr} {vs : List Val}
    (hs : ∀ s ∈ argsSlots es, s ∉ candSlots a.fn) (he : evalList instrSem (a.ctx gs) a.temps es = some vs) :
    ∀ v ∈ vs, ¬ ValRef b v := by
  intro v hv
  obtain ⟨e, he', hev⟩ := Proof.Opt.mapM_some_mem _ he v hv
  exact act_eval hK hS hb hA (fun s hs' => hs s (List.mem_flatMap.mpr ⟨e, he', hs'⟩)) hev

end

/-! ### Temporaries -/

theorem setAll_unref {b : BlockId} : ∀ {ρ : Cfg.Temps} {xs : List (ATemp × Val)}, (∀ x, ¬ ValRef b (ρ x)) →
    (∀ p ∈ xs, ¬ ValRef b p.2) → ∀ y, ¬ ValRef b (ρ.setAll xs y)
  | _, [], hρ, _ => hρ
  | ρ, (x, v) :: xs, hρ, hv =>
    setAll_unref (ρ := ρ.set x v) (xs := xs) (Temps.set_unref hρ x (hv _ List.mem_cons_self)) fun p hp => hv p (List.mem_cons_of_mem _ hp)

theorem zip_unref {α : Type} {b : BlockId} {xs : List α} {vs : List Val} (hv : ∀ v ∈ vs, ¬ ValRef b v) :
    ∀ p ∈ xs.zip vs, ¬ ValRef b p.2 := fun _ hp => hv _ (List.of_mem_zip hp).2

theorem init_unref (b : BlockId) : ∀ x, ¬ ValRef b (Cfg.Temps.init x) := fun _ h => h

theorem start_unref {b : BlockId} (r : Option ATemp) {vs : List Val} (hv : ∀ v ∈ vs, ¬ ValRef b v) :
    ∀ x, ¬ ValRef b (Cfg.Temps.start r vs x) :=
  setAll_unref (init_unref b) (zip_unref hv)

theorem slotArgs_mem {α : Type} {f : Func} {vs : List α} {v : α} (h : v ∈ f.slotArgs vs) : v ∈ vs :=
  List.mem_of_mem_drop h

theorem namedArgs_mem {α : Type} {va : Option (Nat × Nat × Nat)} {n : Nat} {vs : List α} {v : α}
    (h : v ∈ namedArgs va n vs) : v ∈ vs := by
  unfold namedArgs at h; split at h
  · exact List.mem_of_mem_take h
  · exact h

/-! ### Allocation: fresh blocks -/

open VerifiedCC.Bridge.LiveOwner (OwnK)

theorem alloc_next (m : Mem) (n al : Nat) (ty : DeclTy) (k : BlockKind) (o : Owner) (rl : Bool) :
    (m.alloc n al ty k o rl).1.next = m.next + 1 ∧ (m.alloc n al ty k o rl).2 = m.next := ⟨rfl, rfl⟩

theorem setSlot_some {σ : SlotId → Option BlockId} {s s' : SlotId} {b bb : BlockId} (h : setSlot σ s b s' = some bb) :
    (s' = s ∧ bb = b) ∨ (s' ≠ s ∧ σ s' = some bb) := by
  unfold setSlot at h
  split at h
  · cases h; exact .inl ⟨‹_›, rfl⟩
  · exact .inr ⟨‹_›, h⟩

/-- **An allocation of slots maps them to fresh blocks**: `next` grows,
every slot's image is its old one or in `[m.next, m'.next)`, and a block
at or above `m.next` no slot mapped to before is the image of at most
one slot after. -/
theorem allocSlots_slots {f : Cfg.Func} {u : Nat} {σ : SlotId → Option BlockId} {m : Mem} {ss : List SlotId}
    {σ' : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId} (h : Cfg.AllocSlots f u σ m ss σ' m' bs) :
    m.next ≤ m'.next ∧ (∀ s bb, σ' s = some bb → σ s = some bb ∨ (m.next ≤ bb ∧ bb < m'.next)) ∧
      ∀ bb, (∀ s, σ s ≠ some bb) → m.next ≤ bb → ∀ s₁ s₂, σ' s₁ = some bb → σ' s₂ = some bb → s₁ = s₂ := by
  induction h with
  | nil => exact ⟨Nat.le_refl _, fun _ _ h => .inl h, fun _ hσ _ s₁ _ h₁ _ => absurd h₁ (hσ s₁)⟩
  | @cons σ m s ss d σ' m' bs _ _ _ ih =>
    obtain ⟨hn, hm, hi⟩ := ih
    simp only [alloc_next] at hn hm hi
    have hn' : m.next < m'.next := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hn
    refine ⟨Nat.le_of_lt hn', fun s' bb h => ?_, fun bb hσ hb s₁ s₂ h₁ h₂ => ?_⟩
    · rcases hm s' bb h with h | ⟨h1, h2⟩
      · rcases setSlot_some h with ⟨-, rfl⟩ | ⟨-, h⟩
        · exact .inr ⟨Nat.le_refl _, hn'⟩
        · exact .inl h
      · exact .inr ⟨Nat.le_of_succ_le h1, h2⟩
    · by_cases e : m.next + 1 ≤ bb
      · refine hi bb (fun s' h => ?_) e s₁ s₂ h₁ h₂
        rcases setSlot_some h with ⟨-, rfl⟩ | ⟨-, h⟩
        · exact Nat.not_succ_le_self _ e
        · exact hσ s' h
      · have hbe : bb = m.next := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_le e)) hb
        subst hbe
        have k : ∀ s', σ' s' = some m.next → s' = s := by
          intro s' h
          rcases hm s' _ h with h | ⟨h1, -⟩
          · rcases setSlot_some h with ⟨h, -⟩ | ⟨-, h⟩
            · exact h
            · exact absurd h (hσ s')
          · exact absurd h1 e
        rw [k _ h₁, k _ h₂]

theorem bindParams_slots {f : Cfg.Func} {u : Nat} {σ : SlotId → Option BlockId} {m : Mem} {ps : List (SlotId × Sty)}
    {vs : List Val} {σ' : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId}
    (h : Cfg.BindParams f u σ m ps vs σ' m' bs) :
    m.next ≤ m'.next ∧ ∀ s bb, σ' s = some bb → σ s = some bb ∨ (s ∈ ps.map (·.1) ∧ m.next ≤ bb ∧ bb < m'.next) := by
  induction h with
  | nil => exact ⟨Nat.le_refl _, fun _ _ h => .inl h⟩
  | @cons σ m s t ps v vs d m₂ σ' m' bs _ _ hI _ ih =>
    obtain ⟨hn, hm⟩ := ih
    have h₂ := (Bridge.LiveOwner.OwnK.initialise hI).next
    simp only [alloc_next] at h₂
    have hn' : m.next < m'.next := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h₂) hn
    refine ⟨Nat.le_of_lt hn', fun s' bb h => ?_⟩
    rcases hm s' bb h with h | ⟨h0, h1, h2⟩
    · rcases setSlot_some h with ⟨rfl, rfl⟩ | ⟨-, h⟩
      · exact .inr ⟨List.mem_cons_self, Nat.le_refl _, hn'⟩
      · exact .inl h
    · exact .inr ⟨List.mem_cons_of_mem _ h0, Nat.le_trans (Nat.le_succ _) (Nat.le_trans h₂ h1), h2⟩

/-- **A binding maps at most one slot to each fresh block**: a block at
or above `m.next` that no slot mapped to before is the image of at most
one slot after. -/
theorem bindParams_inj {f : Cfg.Func} {u : Nat} {σ : SlotId → Option BlockId} {m : Mem} {ps : List (SlotId × Sty)}
    {vs : List Val} {σ' : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId}
    (h : Cfg.BindParams f u σ m ps vs σ' m' bs) :
    ∀ bb, (∀ s, σ s ≠ some bb) → m.next ≤ bb → ∀ s₁ s₂, σ' s₁ = some bb → σ' s₂ = some bb → s₁ = s₂ := by
  induction h with
  | nil => exact fun _ hσ _ s₁ _ h₁ _ => absurd h₁ (hσ s₁)
  | @cons σ m s t ps v vs d m₂ σ' m' bs _ _ hI hB ih =>
    have h₂ := (Bridge.LiveOwner.OwnK.initialise hI).next
    simp only [alloc_next] at h₂
    intro bb hσ hb s₁ s₂ h₁ h₂'
    by_cases e : bb = m.next
    · subst e
      have k : ∀ s', σ' s' = some m.next → s' = s := by
        intro s' h
        rcases (bindParams_slots hB).2 s' _ h with h | ⟨-, h1, -⟩
        · rcases setSlot_some h with ⟨h, -⟩ | ⟨-, h⟩
          · exact h
          · exact absurd h (hσ s')
        · exact absurd (Nat.le_trans h₂ h1) (Nat.not_succ_le_self _)
      rw [k _ h₁, k _ h₂']
    · have hσ' : ∀ s', setSlot σ s (m.alloc d.size d.align (f.tables.declTy u d.type) (.object true) .unit false).2 s' ≠
          some bb := by
        intro s' h
        rcases setSlot_some h with ⟨-, rfl⟩ | ⟨-, h⟩
        · exact e rfl
        · exact hσ s' h
      rcases (bindParams_slots hB).2 s₁ bb h₁ with h | ⟨-, h1, -⟩
      · exact absurd h (hσ' s₁)
      · exact ih bb hσ' h1 s₁ s₂ h₁ h₂'

theorem vaEntry_next {T : LeanCFrontend.Target} {u : Nat} {va : Option (Nat × Nat × Nat)}
    {tys : List LeanCFrontend.Ast.CType} {vs : List Val} {m : Mem} {bs : List BlockId} {vf : Option VaFrame}
    {bs' : List BlockId} {m' : Mem} (h : VaEntry T u va tys vs m bs vf bs' m') :
    m.next ≤ m'.next ∧ ∀ x, vf = some x → m.next ≤ x.reg ∧ x.reg < m'.next ∧ m.next ≤ x.ovf ∧ x.ovf < m'.next := by
  cases h with
  | plain => exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | @va gp fp o tys vs m bs lay osz =>
    have h₃ := (Bridge.LiveOwner.OwnK.vaInstall (vaAlloc m osz).1 (vaAlloc m osz).2.1 (vaAlloc m osz).2.2 lay).next
    have e : (vaAlloc m osz).1.next = m.next + 2 := rfl
    rw [e] at h₃
    refine ⟨Nat.le_trans (Nat.le_add_right _ _) h₃, fun x hx => ?_⟩
    cases hx
    exact ⟨Nat.le_refl m.next, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (k := 2) (by decide)) h₃,
      Nat.le_succ m.next, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.lt_succ_self m.next)) h₃⟩

theorem allocDyn_next (m : Mem) (n : Int) (k : BlockKind) (ty : DeclTy) :
    (IR.allocDyn m n k ty).1.next = m.next + 1 ∧ (IR.allocDyn m n k ty).2 = m.next := ⟨rfl, rfl⟩

theorem not_ptrBlock_blk {bb b : BlockId} {o : Nat} {sp : PtrSub} (h : bb ≠ b) : ¬ Mem.PtrBlock (.blk bb o sp) b := by
  rintro (⟨_, _, e⟩ | ⟨_, _, _, _, e, _⟩) <;> cases e <;> exact h rfl

/-! ### The code a state runs -/

theorem code_op {body : List Inst} {term : Term} {a : Cfg.Act} {stk : List Cfg.Frame} {m : Mem} {ins : Instr}
    (hc : Prune.Inv (.run (.op ins :: body) term a stk m)) {s : SlotId} (hs : s ∈ candSlots a.fn) :
    s ∉ escSlots ins := by
  obtain ⟨l, blk, -, hb, hi⟩ := hc.1.head
  exact cand_op (Func.block_mem hb) hi hs

theorem code_inst {i : Inst} {body : List Inst} {term : Term} {a : Cfg.Act} {stk : List Cfg.Frame} {m : Mem}
    (hc : Prune.Inv (.run (i :: body) term a stk m)) (hop : ∀ ins, i ≠ .op ins) {s : SlotId}
    (hs : s ∈ candSlots a.fn) : s ∉ instSlots i := by
  obtain ⟨l, blk, -, hb, hi⟩ := hc.1.head
  exact cand_inst (Func.block_mem hb) hi hop hs

theorem code_term {term : Term} {a : Cfg.Act} {stk : List Cfg.Frame} {m : Mem}
    (hc : Prune.Inv (.run [] term a stk m)) {s : SlotId} (hs : s ∈ candSlots a.fn) : s ∉ termSlots term := by
  obtain ⟨l, blk, -, hb, rfl, -⟩ := hc.1
  exact cand_term (Func.block_mem hb) hs

theorem isVol_accessOf {i : Instr} (h : isVol i = true) : Compile.Opt.accessOf i = none := by
  cases i <;> simp_all [isVol, Compile.Opt.accessOf]

/-! ### Keeping a block private -/

theorem priv_run {K : Func → SlotId → Prop} {b : BlockId} {body : List Inst} {term : Term} {a : Cfg.Act}
    {stk : List Cfg.Frame} {m : Mem} :
    Priv K b (.run body term a stk m) ↔ MemOK m b ∧ ActOK K b a ∧ ∀ fr ∈ stk, ActOK K b (frameAct fr) := by
  simp [Priv, actsOf, memOf]

theorem priv_wait {K : Func → SlotId → Prop} {b : BlockId} {stk : List Cfg.Frame} {m : Mem} :
    Priv K b (.wait stk m) ↔ MemOK m b ∧ ∀ fr ∈ stk, ActOK K b (frameAct fr) := by
  simp [Priv, actsOf, memOf]

theorem frames_recordEv {K : Func → SlotId → Prop} {b : BlockId} {stk : List Cfg.Frame} (ev : Event)
    (h : ∀ fr ∈ stk, ActOK K b (frameAct fr)) : ∀ fr ∈ recordEv stk ev, ActOK K b (frameAct fr) := by
  intro fr hfr
  have : frameAct fr ∈ (recordEv stk ev).map frameAct := List.mem_map_of_mem hfr
  rw [frameAct_recordEv] at this
  obtain ⟨fr', hfr', e⟩ := List.mem_map.mp this
  exact e ▸ h fr' hfr'

theorem ActOK.setTemps {K : Func → SlotId → Prop} {b : BlockId} {a : Cfg.Act} (h : ActOK K b a) {ρ : Cfg.Temps}
    (hρ : ∀ x, ¬ ValRef b (ρ x)) : ActOK K b { a with temps := ρ } := ⟨hρ, h.va, h.slots⟩

theorem ActOK.setDst {K : Func → SlotId → Prop} {b : BlockId} {a : Cfg.Act} (h : ActOK K b a) (dst : Option ATemp)
    {v : Val} (hv : ¬ ValRef b v) : ActOK K b (a.setDst dst v) := by
  cases dst with
  | none => exact h
  | some x => exact h.setTemps (Temps.set_unref h.temps x hv)

theorem retVal_unref {gs : List Cfg.Unit} {n₀ : Nat} {K : Func → SlotId → Prop} (hK : ∀ f s, K f s → s ∈ candSlots f)
    {b : BlockId} {a : Cfg.Act} (hS : SymBelow gs n₀) (hb : n₀ ≤ b) (hA : ActOK K b a) {r : Option AExpr}
    {first : List SlotId} (hs : ∀ s ∈ termSlots (.ret r first), s ∉ candSlots a.fn) {v : Val}
    (h : retVal instrSem gs a r = some v) : ¬ ValRef b v := by
  cases r with
  | none => cases h; exact fun h => h
  | some e => exact act_eval hK hS hb hA (fun s hs' => hs s (by simpa [termSlots] using hs')) h

section
variable {gs : List Cfg.Unit} {E : EnvSpec} {n₀ : Nat}

/-- **A step keeps a block private**, for a block that is not one the
step allocates (below the old `next`, or at or above the new). On a
step that keeps the memory this excludes exactly the step's
allocations; a terminal step's state has the empty memory
(`next = 0`), and privacy there is `priv_term`'s. -/
theorem priv_step {K : Func → SlotId → Prop} (hK : ∀ f s, K f s → s ∈ candSlots f) (hS : SymBelow gs n₀)
    {b : BlockId} (hb : n₀ ≤ b) {log : List Event} {s s' : Cfg.State} {l : Option Event}
    (hs : Cfg.Step instrSem gs E log s l s') (hc : Prune.Inv s)
    (hside : b < (memOf s).next ∨ (memOf s').next ≤ b) (h : Priv K b s) : Priv K b s' := by
  cases hs with
  | @op i body term a stk m ρ' m' _ _ hx =>
    obtain ⟨hm, hA, hF⟩ := priv_run.mp h
    have hesc : ∀ s ∈ escSlots i, ∀ bb, (a.ctx gs).slot s = some bb → bb ≠ b := by
      intro s hs bb hbb e; subst e
      exact code_op hc (hK _ _ (hA.slots s hbb)) hs
    obtain ⟨hm', hρ⟩ := instr_ok hx hm hA.temps (ctxOK hS hb hA) hesc
    exact priv_run.mpr ⟨hm', hA.setTemps hρ, hF⟩
  | @vol i body term a stk m ev ρ' m' hv _ hx =>
    obtain ⟨hm, hA, hF⟩ := priv_run.mp h
    have hesc : ∀ s ∈ instrSlots i, ∀ bb, (a.ctx gs).slot s = some bb → bb ≠ b := by
      intro s hs bb hbb e; subst e
      exact code_op hc (hK _ _ (hA.slots s hbb)) (by rw [escSlots_none (isVol_accessOf hv)]; exact hs)
    obtain ⟨hm', hρ⟩ := vinstr_ok hx hm hA.temps (ctxOK hS hb hA) hesc
    exact priv_run.mpr ⟨hm', hA.setTemps hρ, frames_recordEv ev hF⟩
  | @atomVol i body term a stk m ev ρ' m' _ _ hx =>
    obtain ⟨hm, hA, hF⟩ := priv_run.mp h
    have hesc : ∀ s ∈ escSlots i, ∀ bb, (a.ctx gs).slot s = some bb → bb ≠ b := by
      intro s hs bb hbb e; subst e
      exact code_op hc (hK _ _ (hA.slots s hbb)) hs
    obtain ⟨hm', hρ⟩ := avinstr_ok hx hm hA.temps (ctxOK hS hb hA) hesc
    exact priv_run.mpr ⟨hm', hA.setTemps hρ, frames_recordEv ev hF⟩
  | @call dst f sig args body term a stk m l s hcs =>
    obtain ⟨hm, hA, hF⟩ := priv_run.mp h
    have hargs : ∀ s ∈ argsSlots args, s ∉ candSlots a.fn := fun s hs hc' =>
      code_op hc hc' (by rw [escSlots_none rfl]; simp [instrSlots, hs])
    cases hcs with
    | @internal p vs bb blk u sym fn σ m' bs eb va bva m'' _ hev _ _ _ _ _ _ _ hbp hva _ =>
      have hvs := act_evalList hK hS hb hA hargs hev
      obtain ⟨hn₁, hσ⟩ := bindParams_slots hbp
      obtain ⟨hn₂, hvf⟩ := vaEntry_next hva
      have hm₁ := bindParams_ok hbp hm fun v hv => hvs v (slotArgs_mem (namedArgs_mem hv))
      have hm₂ := vaEntry_ok hva hm₁ fun v hv => hvs v (slotArgs_mem (List.mem_of_mem_drop hv))
      have fresh : ∀ x, m.next ≤ x → x < m''.next → x ≠ b := by
        intro x h1 h2 e; subst e
        rcases hside with h' | h'
        · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h' h1)
        · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2 h')
      refine priv_run.mpr ⟨hm₂, ⟨start_unref _ hvs, fun x hx => ?_, fun s hs => ?_⟩, ?_⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hvf x hx
        exact ⟨fresh _ (Nat.le_trans hn₁ h1) h2, fresh _ (Nat.le_trans hn₁ h3) h4⟩
      · rcases hσ s b hs with h' | ⟨-, h1, h2⟩
        · cases h'
        · exact absurd rfl (fresh _ h1 (Nat.lt_of_lt_of_le h2 hn₂))
      · intro fr hfr
        rcases List.mem_cons.mp hfr with rfl | hfr
        · exact hA
        · exact hF fr hfr
    | @external p vs bb blk sym m₁ abis m₂ m₃ w _ hev _ _ _ _ _ hta _ hec hrs =>
      have hvs := act_evalList hK hS hb hA hargs hev
      have h1 := toAbiList_ok hta hm fun tv htv => hvs _ (List.of_mem_zip htv).2
      have h2 := (exposeClosure_same hec h1 hvs).memOK h1
      have h3 := (revealShared_same hrs).memOK h2
      refine priv_wait.mpr ⟨MemOK.of_blocks (m := m₃) (m' := m₃.pushView) rfl h3, ?_⟩
      intro fr hfr
      rcases List.mem_cons.mp hfr with rfl | hfr
      · exact hA
      · exact hF fr hfr
    | placeRefused => exact priv_term rfl rfl
  | @callMem dst f sig n al args body term a stk m l s hcs =>
    obtain ⟨hm, hA, hF⟩ := priv_run.mp h
    have hargs : ∀ s ∈ argsSlots args, s ∉ candSlots a.fn := fun s hs hc' =>
      code_inst hc (fun _ h => by cases h) hc' (by simp [instSlots, hs])
    have hres : ∀ {bt : BlockId}, bt ≠ b → ActOK K b (a.withRes dst bt) := fun hne =>
      ⟨Temps.set_unref hA.temps _ (not_ptrBlock_blk hne), hA.va, hA.slots⟩
    cases hcs with
    | @internal p vs bb blk u sym fn m₀ bt σ m' bs eb _ hev _ _ _ _ _ _ _ _ hal _ hbp _ =>
      have hvs := act_evalList hK hS hb hA hargs hev
      obtain ⟨hn₀, hbt⟩ : m₀.next = m.next + 1 ∧ bt = m.next := by
        have := alloc_next m n al .untyped (.object true) .unit false; rw [hal] at this; exact this
      obtain ⟨hn₁, hσ⟩ := bindParams_slots hbp
      have fresh : ∀ x, m.next ≤ x → x < m'.next → x ≠ b := by
        intro x h1 h2 e; subst e
        rcases hside with h' | h'
        · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h' h1)
        · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2 h')
      have hlt : m.next < m'.next := Nat.lt_of_lt_of_le (by rw [hn₀]; exact Nat.lt_succ_self _) hn₁
      have hle : m.next ≤ m₀.next := by rw [hn₀]; exact Nat.le_succ _
      have hne : bt ≠ b := fresh _ (by rw [hbt]; exact Nat.le_refl _) (by rw [hbt]; exact hlt)
      have hvs' : ∀ v ∈ (Val.ptr (.blk bt 0 .whole) :: vs), ¬ ValRef b v := by
        intro v hv
        rcases List.mem_cons.1 hv with rfl | hv
        · exact not_ptrBlock_blk hne
        · exact hvs v hv
      have hm₀ : MemOK m₀ b := by
        have := alloc_ok hm n al .untyped true .unit false; rw [hal] at this; exact this
      have hm₁ := bindParams_ok hbp hm₀ fun v hv => hvs' v (slotArgs_mem hv)
      refine priv_run.mpr ⟨hm₁, ⟨start_unref _ hvs', (fun x hx => by cases hx), fun s hs => ?_⟩, ?_⟩
      · rcases hσ s b hs with h' | ⟨-, h1, h2⟩
        · cases h'
        · exact absurd rfl (fresh _ (Nat.le_trans hle h1) h2)
      · intro fr hfr
        rcases List.mem_cons.mp hfr with rfl | hfr
        · exact hres hne
        · exact hF fr hfr
    | @external p vs bb blk sym m₁ abis m₂ m₃ m₃' bt m₄ a₀ blkT w _ hev _ _ _ _ _ hta _ hec hrs hal hrv hbt =>
      have hvs := act_evalList hK hS hb hA hargs hev
      have h1 := toAbiList_ok hta hm fun tv htv => hvs _ (List.of_mem_zip htv).2
      have h2 := (exposeClosure_same hec h1 hvs).memOK h1
      have h3 := (revealShared_same hrs).memOK h2
      have hn : m.next ≤ m₃.next := ((OwnK.toAbiList hta).trans (OwnK.ofGrow ((Bridge.exposeClosure_grow hec).trans
        (Bridge.revealShared_grow hrs)))).next
      obtain ⟨hn₀, hbt'⟩ : m₃'.next = m₃.next + 1 ∧ bt = m₃.next := by
        have := alloc_next m₃ n al .untyped (.object true) .unit false; rw [hal] at this; exact this
      have hfin : ((m₄.update bt { blkT with shared := true }).pushView).next = m₃'.next := by
        rw [(Bridge.Grow.pushView _).next]; exact (Bridge.reveal_grow hrv).next
      have hne : bt ≠ b := by
        intro e; subst e
        simp only [memOf, hfin] at hside
        rcases hside with h' | h'
        · rw [hbt'] at h'; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h' hn)
        · rw [hn₀, hbt'] at h'; exact Nat.not_succ_le_self _ h'
      have h4 : MemOK m₃' b := by
        have := alloc_ok h3 n al .untyped true .unit false; rw [hal] at this; exact this
      have h5 := (reveal_same hrv).memOK h4
      have h6 : MemOK (m₄.update bt { blkT with shared := true }) b :=
        memOK_update h5 h5 hbt rfl rfl (fun e => absurd e hne) fun ho i hi => h5.bytes bt blkT i hbt ho hi
      refine priv_wait.mpr ⟨MemOK.of_blocks (m := m₄.update bt { blkT with shared := true }) (m' := (m₄.update bt { blkT with shared := true }).pushView) rfl h6, ?_⟩
      intro fr hfr
      rcases List.mem_cons.mp hfr with rfl | hfr
      · exact hres hne
      · exact hF fr hfr
    | placeRefused => exact priv_term rfl rfl
    | placeMemRefused => exact priv_term rfl rfl
  | endFull =>
    obtain ⟨hm, hA, hF⟩ := priv_run.mp h
    exact priv_run.mpr ⟨freeAll_ok _ hm, ⟨hA.temps, hA.va, hA.slots⟩, hF⟩
  | @alloc ss body term a stk m σ m' bs hal =>
    obtain ⟨hm, hA, hF⟩ := priv_run.mp h
    obtain ⟨hn, hσ, -⟩ := allocSlots_slots hal
    refine priv_run.mpr ⟨allocSlots_ok hal hm, ⟨hA.temps, hA.va, fun s hs => ?_⟩, hF⟩
    rcases hσ s b hs with h' | ⟨h1, h2⟩
    · exact hA.slots s h'
    · exfalso
      rcases hside with h' | h'
      · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h' h1)
      · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2 h')
  | free =>
    obtain ⟨hm, hA, hF⟩ := priv_run.mp h
    exact priv_run.mpr ⟨freeAll_ok _ hm, ⟨hA.temps, hA.va, hA.slots⟩, hF⟩
  | @dynAlloc s₀ n dims body term a stk m sz d ds t _ _ _ _ _ =>
    obtain ⟨hm, hA, hF⟩ := priv_run.mp h
    refine priv_run.mpr ⟨allocDyn_ok hm _ _ _, ⟨hA.temps, hA.va, fun s hs => ?_⟩, hF⟩
    rcases setSlot_some hs with ⟨-, e⟩ | ⟨-, h'⟩
    · exfalso
      simp only [memOf, allocDyn_next] at hside e
      subst e
      rcases hside with h' | h'
      · exact Nat.lt_irrefl _ h'
      · exact Nat.not_succ_le_self _ h'
    · exact hA.slots s h'
  | @alloca x n body term a stk m sz _ _ =>
    obtain ⟨hm, hA, hF⟩ := priv_run.mp h
    have hne : (IR.allocDyn m sz (.object true)).2 ≠ b := by
      intro e
      simp only [memOf, allocDyn_next] at hside e
      subst e
      rcases hside with h' | h'
      · exact Nat.lt_irrefl _ h'
      · exact Nat.not_succ_le_self _ h'
    refine priv_run.mpr ⟨allocDyn_ok hm _ _ _, ⟨Temps.set_unref hA.temps _ (not_ptrBlock_blk hne), hA.va, hA.slots⟩, hF⟩
  | @jump e a stk m blk a' ht =>
    obtain ⟨hm, hA, hF⟩ := priv_run.mp h
    obtain ⟨-, vs, hev, -, rfl⟩ := ht
    have hvs := act_evalList hK hS hb hA (fun s hs hc' => code_term hc hc' (by simpa [termSlots] using hs)) hev
    exact priv_run.mpr ⟨hm, hA.setTemps (setAll_unref hA.temps (zip_unref hvs)), hF⟩
  | @branch w sg c t f a stk m v bv blk a' _ _ ht =>
    obtain ⟨hm, hA, hF⟩ := priv_run.mp h
    obtain ⟨-, vs, hev, -, rfl⟩ := ht
    have hvs := act_evalList hK hS hb hA (fun s hs hc' => code_term hc hc' (by
      cases bv <;> simp_all [termSlots])) hev
    exact priv_run.mpr ⟨hm, hA.setTemps (setAll_unref hA.temps (zip_unref hvs)), hF⟩
  | @retInternal r first a dst body term a' stk m v hr _ =>
    obtain ⟨hm, hA, hF⟩ := priv_run.mp h
    have hv := retVal_unref hK hS hb hA (fun s hs hc' => code_term hc hc' hs) hr
    have hA' : ActOK K b a' := hF _ List.mem_cons_self
    exact priv_run.mpr ⟨freeAll_ok _ hm, hA'.setDst dst hv, fun fr hfr => hF fr (List.mem_cons_of_mem _ hfr)⟩
  | @retOut r first a stk m v m₁ x m₃ m₄ sn _ hr hta hec hrs _ =>
    obtain ⟨hm, hA, hF⟩ := priv_run.mp h
    have hv := retVal_unref hK hS hb hA (fun s hs hc' => code_term hc hc' hs) hr
    have h1 := freeAll_ok (a.retAll first) (retPrep_ok hta hm hv)
    have h2 := (exposeClosure_same hec h1 (by simpa using hv)).memOK h1
    have h3 := (revealShared_same hrs).memOK h2
    exact priv_wait.mpr ⟨MemOK.of_blocks (m := m₄) (m' := m₄.recordRet) rfl h3, frames_recordEv _ hF⟩
  | @extRet f args hist rt dst body term a stk m r ops m₁ m₂ v hops hor _ =>
    obtain ⟨hm, hF⟩ := priv_wait.mp h
    have hn := (Bridge.LiveOwner.OwnK.ofAbiRet hor).next
    have h1 := envOps_ok hops hm (hside.imp_right fun h' => Nat.le_trans hn h')
    obtain ⟨h2, hv⟩ := ofAbiRet_ok hor h1
    have hA : ActOK K b a := hF _ List.mem_cons_self
    exact priv_run.mpr ⟨MemOK.of_blocks (m := m₂) (m' := m₂.popView) rfl h2, hA.setDst dst hv, fun fr hfr => hF fr (List.mem_cons_of_mem _ hfr)⟩
  | @callIn stk m f args ops lo w u fn m₁ m₂ vs σ m₃ bs eb _ _ hops hoa hbp _ _ =>
    obtain ⟨hm, hF⟩ := priv_wait.mp h
    have hn₁ := (Bridge.LiveOwner.OwnK.ofAbiList hoa).next
    obtain ⟨hn₂, hσ⟩ := bindParams_slots hbp
    have h1 := envOps_ok hops hm (hside.imp_right fun h' => Nat.le_trans (Nat.le_trans hn₁ hn₂) h')
    obtain ⟨h2, hvs⟩ := ofAbiList_ok hoa h1
    have h3 := bindParams_ok hbp h2 fun v hv => hvs v (slotArgs_mem hv)
    have hn₀ := (Bridge.LiveOwner.OwnK.envOps hops).next
    refine priv_run.mpr ⟨h3, ⟨start_unref _ hvs, (fun x hx => by cases hx), fun s hs => ?_⟩, frames_recordEv _ hF⟩
    rcases hσ s b hs with h' | ⟨-, h1, h2⟩
    · cases h'
    · exfalso
      rcases hside with h' | h'
      · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h' (Nat.le_trans hn₀ (Nat.le_trans hn₁ h1)))
      · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2 h')
  | envIdle => exact h
  | @envStep f args hist rt dst body term a stk m ops m₁ hops =>
    obtain ⟨hm, hF⟩ := priv_wait.mp h
    refine priv_wait.mpr ⟨envOps_ok hops hm hside, ?_⟩
    intro fr hfr
    rcases List.mem_cons.mp hfr with rfl | hfr
    · exact (hF _ List.mem_cons_self : ActOK K b a)
    · exact hF fr (List.mem_cons_of_mem _ hfr)
  | _ => exact priv_term rfl rfl

end

/-! ### The invariant -/

theorem ActOK.mono {K K' : Func → SlotId → Prop} (hK : ∀ f s, K f s → K' f s) {b : BlockId} {a : Cfg.Act}
    (h : ActOK K b a) : ActOK K' b a := ⟨h.temps, h.va, fun s hs => hK _ _ (h.slots s hs)⟩

theorem owned_noSlot {b : BlockId} {S : Cfg.State} (hO : Owned b S) (h : Priv noSlot b S) : False := by
  obtain ⟨a, ha, s, hs, -⟩ := hO
  exact (h.2 a ha).slots s hs

/-- The states with a memory: running, or waiting for the environment. -/
def Running : Cfg.State → Prop
  | .run .. | .wait .. => True
  | _ => False

/-- **The invariant**: above `n₀`, a block not yet allocated is private
with no slot, a candidate's instance is private; the slots' instances
and `next` are at or above `n₀`. -/
structure Inv (n₀ : Nat) (S : Cfg.State) : Prop where
  fresh : ∀ b, n₀ ≤ b → (memOf S).next ≤ b → Priv noSlot b S
  owned : ∀ b, n₀ ≤ b → Owned b S → Priv candSlot b S
  slots : ∀ a ∈ actsOf S, ∀ s bb, a.slots s = some bb → n₀ ≤ bb
  next : Running S → n₀ ≤ (memOf S).next

theorem dynDecl_dynIds {f : Cfg.Func} {s : SlotId} {d : DynDecl} (h : f.dynDecl s = some d) : s ∈ f.dynIds := by
  unfold Func.dynDecl IR.dynDecl at h
  have hm := List.mem_of_find?_eq_some h
  have he := List.find?_some h
  simp only [beq_iff_eq] at he
  exact List.mem_map.mpr ⟨d, hm, he⟩

section
variable {gs : List Cfg.Unit} {E : EnvSpec}

/-- A step's `next` grows, unless it ends the execution. -/
theorem step_next {log : List Event} {s s' : Cfg.State} {l : Option Event} (hs : Cfg.Step instrSem gs E log s l s') :
    ¬ Running s' ∨ (memOf s).next ≤ (memOf s').next := by
  open Bridge.LiveOwner in
  cases hs with
  | op _ _ hx => exact .inr (OwnK.instr hx).next
  | vol _ _ hx => exact .inr (OwnK.vinstr hx).next
  | atomVol _ _ hx => exact .inr (OwnK.avinstr hx).next
  | call hc =>
    cases hc with
    | internal _ _ _ _ _ _ _ _ _ hbp hva _ =>
      exact .inr (Nat.le_trans (bindParams_slots hbp).1 (vaEntry_next hva).1)
    | external _ _ _ _ _ _ _ hta _ hec hrs =>
      exact .inr ((OwnK.toAbiList hta).trans (OwnK.ofGrow ((Bridge.exposeClosure_grow hec).trans
        (Bridge.revealShared_grow hrs)))).next
    | placeRefused => exact .inl id
  | callMem hc =>
    cases hc with
    | internal _ _ _ _ _ _ _ _ _ _ hal _ hbp _ =>
      exact .inr (Nat.le_trans (OwnK.alloc_eq hal).next (bindParams_slots hbp).1)
    | @external _ _ _ _ _ _ _ _ _ _ _ _ _ blkT _ _ _ _ _ _ _ _ hta _ hec hrs hal hrv hbt =>
      exact .inr ((((((OwnK.toAbiList hta).trans (OwnK.ofGrow ((Bridge.exposeClosure_grow hec).trans
        (Bridge.revealShared_grow hrs)))).trans (OwnK.alloc_eq hal)).trans
        (OwnK.ofGrow (Bridge.reveal_grow hrv))).trans
        (OwnK.update (blk' := { blkT with shared := true }) hbt rfl)).trans (OwnK.ofGrow (Bridge.Grow.pushView _))).next
    | _ => exact .inl id
  | endFull => exact .inr (OwnK.freeAll _ _).next
  | alloc hal => exact .inr (allocSlots_slots hal).1
  | free => exact .inr (OwnK.freeAll _ _).next
  | dynAlloc => exact .inr (Nat.le_succ _)
  | alloca => exact .inr (Nat.le_succ _)
  | jump => exact .inr (Nat.le_refl _)
  | branch => exact .inr (Nat.le_refl _)
  | retInternal => exact .inr (OwnK.freeAll _ _).next
  | retOut _ _ hta hec hrs =>
    exact .inr (((OwnK.retPrep hta).trans (OwnK.freeAll _ _)).trans
      (OwnK.ofGrow ((Bridge.exposeClosure_grow hec).trans (Bridge.revealShared_grow hrs)))).next
  | extRet hops hor => exact .inr ((OwnK.envOps hops).trans (OwnK.ofAbiRet hor)).next
  | callIn _ _ hops hoa hbp _ =>
    exact .inr (Nat.le_trans ((OwnK.envOps hops).trans (OwnK.ofAbiList hoa)).next (bindParams_slots hbp).1)
  | envIdle => exact .inr (Nat.le_refl _)
  | envStep hops => exact .inr (OwnK.envOps hops).next
  | _ => exact .inl id

/-- Every activation after a step is one before it, its function and
unit and slots unchanged. -/
def SameActs (s s' : Cfg.State) : Prop :=
  ∀ a' ∈ actsOf s', ∃ a ∈ actsOf s, a.fn = a'.fn ∧ a.slots = a'.slots ∧ a.unit = a'.unit

theorem sameActs_run {a a₁ : Cfg.Act} {L L' : List Cfg.Act} {s s' : Cfg.State} (hs : actsOf s = a :: L)
    (hs' : actsOf s' = a₁ :: L') (hfn : a.fn = a₁.fn) (hsl : a.slots = a₁.slots) (hu : a.unit = a₁.unit)
    (hL : ∀ x ∈ L', x ∈ L) :
    SameActs s s' := by
  intro a' ha'
  rw [hs'] at ha'
  rw [hs]
  rcases List.mem_cons.mp ha' with rfl | h
  · exact ⟨a, List.mem_cons_self, hfn, hsl, hu⟩
  · exact ⟨a', List.mem_cons_of_mem _ (hL _ h), rfl, rfl, rfl⟩

theorem sameActs_sub {s s' : Cfg.State} (h : ∀ x ∈ actsOf s', x ∈ actsOf s) : SameActs s s' :=
  fun a' ha' => ⟨a', h _ ha', rfl, rfl, rfl⟩

theorem acts_recordEv (stk : List Cfg.Frame) (ev : Event) : ∀ x ∈ (recordEv stk ev).map frameAct, x ∈ stk.map frameAct := by
  rw [frameAct_recordEv]; exact fun _ h => h

theorem setDst_fn' (a : Cfg.Act) (dst : Option ATemp) (v : Val) : (a.setDst dst v).fn = a.fn := by cases dst <;> rfl
theorem setDst_slots (a : Cfg.Act) (dst : Option ATemp) (v : Val) : (a.setDst dst v).slots = a.slots := by
  cases dst <;> rfl
theorem setDst_unit (a : Cfg.Act) (dst : Option ATemp) (v : Val) : (a.setDst dst v).unit = a.unit := by
  cases dst <;> rfl

theorem length_recordEv' : ∀ (stk : List Cfg.Frame) (ev : Event), (recordEv stk ev).length = stk.length
  | [], _ => rfl
  | .internal .. :: stk, ev => by simp [Cfg.recordEv, length_recordEv' stk ev]
  | .pending .. :: _, _ => rfl

/-- **A step enters a function**: an internal call, whose caller is the
pushed first frame, or a call-in from the environment (a callback, or
the top-level entry from an empty stack), the callee running after it. -/
def Enters (s s' : Cfg.State) : Prop :=
  ∃ body term a stk m, s' = .run body term a stk m ∧
    ((∃ dst g sig args body₀ term₀ a₀ stk₀ m₀, s = .run (.op (.call dst g sig args) :: body₀) term₀ a₀ stk₀ m₀ ∧
        stk = .internal dst body₀ term₀ a₀ :: stk₀) ∨
      (∃ dst g sig n al args bt body₀ term₀ a₀ stk₀ m₀,
        s = .run (.callMem dst g sig n al args :: body₀) term₀ a₀ stk₀ m₀ ∧
        stk = .internal none body₀ term₀ (a₀.withRes dst bt) :: stk₀) ∨
      (∃ stk₀ m₀ ev, s = .wait stk₀ m₀ ∧ stk = recordEv stk₀ ev))

/-- Each slot instance after a step is one before it, of an activation
of the same function, or fresh; a fresh candidate's instance is one an
`alloc` makes, or a parameter's that the step entering its function
binds. -/
theorem slots_step {log : List Event} {s s' : Cfg.State} {l : Option Event} (hs : Cfg.Step instrSem gs E log s l s')
    {a' : Cfg.Act} (ha' : a' ∈ actsOf s') {sl : SlotId} {bb : BlockId} (hsl : a'.slots sl = some bb) :
    (∃ a ∈ actsOf s, a.fn = a'.fn ∧ a.slots sl = some bb ∧ a.unit = a'.unit) ∨
      ((memOf s).next ≤ bb ∧ (sl ∈ candSlots a'.fn →
        (∃ ss body term a stk m, s = .run (.alloc ss :: body) term a stk m) ∨ Enters s s')) := by
  have same : SameActs s s' → (∃ a ∈ actsOf s, a.fn = a'.fn ∧ a.slots sl = some bb ∧ a.unit = a'.unit) ∨
      ((memOf s).next ≤ bb ∧ (sl ∈ candSlots a'.fn →
        (∃ ss body term a stk m, s = .run (.alloc ss :: body) term a stk m) ∨ Enters s s')) :=
    fun h => by
      obtain ⟨a, ha, h1, h2, h3⟩ := h a' ha'
      exact Or.inl ⟨a, ha, h1, h2 ▸ hsl, h3⟩
  cases hs with
  | op => exact same (sameActs_run rfl rfl rfl rfl rfl fun _ h => h)
  | vol => exact same (sameActs_run rfl rfl rfl rfl rfl (acts_recordEv _ _))
  | atomVol => exact same (sameActs_run rfl rfl rfl rfl rfl (acts_recordEv _ _))
  | call hc =>
    cases hc with
    | internal _ _ _ _ _ _ _ _ _ hbp _ _ =>
      simp only [actsOf, List.mem_cons] at ha'
      rcases ha' with rfl | ha'
      · rcases (bindParams_slots hbp).2 sl bb hsl with h | ⟨-, h1, -⟩
        · cases h
        · exact .inr ⟨h1, fun _ => .inr ⟨_, _, _, _, _, rfl, .inl ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩⟩⟩
      · exact .inl ⟨a', by simpa [actsOf, frameAct] using ha', rfl, hsl, rfl⟩
    | external => exact same (sameActs_sub fun _ h => h)
    | placeRefused => cases ha'
  | callMem hc =>
    cases hc with
    | internal _ _ _ _ _ _ _ _ _ _ hal _ hbp _ =>
      simp only [actsOf, List.mem_cons] at ha'
      rcases ha' with rfl | ha'
      · rcases (bindParams_slots hbp).2 sl bb hsl with h | ⟨-, h1, -⟩
        · cases h
        · exact .inr ⟨Nat.le_trans (OwnK.alloc_eq hal).next h1,
            fun _ => .inr ⟨_, _, _, _, _, rfl, .inr (.inl ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩)⟩⟩
      · simp only [List.map_cons, List.mem_cons, frameAct] at ha'
        rcases ha' with rfl | ha'
        · exact .inl ⟨_, List.mem_cons_self, rfl, hsl, rfl⟩
        · exact .inl ⟨a', List.mem_cons_of_mem _ ha', rfl, hsl, rfl⟩
    | external => exact same (sameActs_run rfl rfl rfl rfl rfl fun _ h => h)
    | placeRefused => cases ha'
    | placeMemRefused => cases ha'
  | endFull => exact same (sameActs_run rfl rfl rfl rfl rfl fun _ h => h)
  | alloc hal =>
    simp only [actsOf, List.mem_cons] at ha'
    rcases ha' with rfl | ha'
    · rcases (allocSlots_slots hal).2.1 sl bb hsl with h | ⟨h1, -⟩
      · exact .inl ⟨_, List.mem_cons_self, rfl, h, rfl⟩
      · exact .inr ⟨h1, fun _ => .inl ⟨_, _, _, _, _, _, rfl⟩⟩
    · exact .inl ⟨a', List.mem_cons_of_mem _ ha', rfl, hsl, rfl⟩
  | free => exact same (sameActs_run rfl rfl rfl rfl rfl fun _ h => h)
  | @dynAlloc s₀ n dims body term a stk m sz d ds t _ hd _ _ _ =>
    simp only [actsOf, List.mem_cons] at ha'
    rcases ha' with rfl | ha'
    · rcases setSlot_some hsl with ⟨rfl, rfl⟩ | ⟨-, h⟩
      · exact .inr ⟨Nat.le_refl _, fun hc' => absurd (dynDecl_dynIds hd) (candSlots_notDyn hc')⟩
      · exact .inl ⟨_, List.mem_cons_self, rfl, h, rfl⟩
    · exact .inl ⟨a', List.mem_cons_of_mem _ ha', rfl, hsl, rfl⟩
  | alloca => exact same (sameActs_run rfl rfl rfl rfl rfl fun _ h => h)
  | jump ht =>
    exact same (by obtain ⟨-, -, -, -, rfl⟩ := ht; exact sameActs_run rfl rfl rfl rfl rfl fun _ h => h)
  | branch _ _ ht =>
    exact same (by obtain ⟨-, -, -, -, rfl⟩ := ht; exact sameActs_run rfl rfl rfl rfl rfl fun _ h => h)
  | @retInternal r first a dst body term a₁ stk m v _ _ =>
    simp only [actsOf, List.mem_cons] at ha'
    rcases ha' with rfl | ha'
    · exact .inl ⟨a₁, by simp [actsOf, frameAct], (setDst_fn' _ _ _).symm, (setDst_slots a₁ dst v) ▸ hsl,
        (setDst_unit _ _ _).symm⟩
    · exact .inl ⟨a', by simp [actsOf, ha'], rfl, hsl, rfl⟩
  | retOut => exact same (sameActs_sub fun x hx => List.mem_cons_of_mem _ (acts_recordEv _ _ x hx))
  | extRet => exact same (sameActs_run rfl rfl (setDst_fn' _ _ _).symm (setDst_slots _ _ _).symm (setDst_unit _ _ _).symm fun _ h => h)
  | callIn _ _ hops hoa hbp _ _ =>
    simp only [actsOf, List.mem_cons] at ha'
    rcases ha' with rfl | ha'
    · rcases (bindParams_slots hbp).2 sl bb hsl with h | ⟨-, h1, -⟩
      · cases h
      · refine .inr ⟨Nat.le_trans ((Bridge.LiveOwner.OwnK.envOps hops).trans
          (Bridge.LiveOwner.OwnK.ofAbiList hoa)).next h1, fun _ => .inr ⟨_, _, _, _, _, rfl, .inr (.inr ⟨_, _, _, rfl, rfl⟩)⟩⟩
    · exact .inl ⟨a', acts_recordEv _ _ _ ha', rfl, hsl, rfl⟩
  | envIdle => exact same (sameActs_sub fun _ h => h)
  | envStep => exact same (sameActs_sub fun _ h => by simpa [actsOf, frameAct] using h)
  | _ => cases ha'


theorem setDst_tmps' (a : Cfg.Act) (dst : Option ATemp) (v : Val) : (a.setDst dst v).tmps = a.tmps := by
  cases dst <;> rfl

theorem sameTmps_run {a a₁ : Cfg.Act} {L L' : List Cfg.Act} {s s' : Cfg.State} (hs : actsOf s = a :: L)
    (hs' : actsOf s' = a₁ :: L') (ht : a.tmps = a₁.tmps) (hL : ∀ x ∈ L', x ∈ L) :
    ∀ a' ∈ actsOf s', ∃ x ∈ actsOf s, x.tmps = a'.tmps := by
  intro a' ha'
  rw [hs'] at ha'
  rw [hs]
  rcases List.mem_cons.mp ha' with rfl | h
  · exact ⟨a, List.mem_cons_self, ht⟩
  · exact ⟨a', List.mem_cons_of_mem _ (hL _ h), rfl⟩

theorem sameTmps_sub {s s' : Cfg.State} (h : ∀ x ∈ actsOf s', x ∈ actsOf s) :
    ∀ a' ∈ actsOf s', ∃ x ∈ actsOf s, x.tmps = a'.tmps :=
  fun a' ha' => ⟨a', h _ ha', rfl⟩

/-- **Each result object after a step is one before it, or new**: the
one a `callMem` allocates, at or above the old `next` and below the new
one, and below every slot instance the step makes (the result object is
allocated before the callee's parameter slots). -/
theorem tmps_origin {log : List Event} {s s' : Cfg.State} {l : Option Event} (hs : Cfg.Step instrSem gs E log s l s')
    {a' : Cfg.Act} (ha' : a' ∈ actsOf s') {bt : BlockId} (hb : bt ∈ a'.tmps) :
    (∃ a ∈ actsOf s, bt ∈ a.tmps) ∨ ((memOf s).next ≤ bt ∧ bt < (memOf s').next ∧
      ∀ x ∈ actsOf s', ∀ sl bb, x.slots sl = some bb → (∃ y ∈ actsOf s, y.slots sl = some bb) ∨ bt < bb) := by
  have same : (∀ a' ∈ actsOf s', ∃ x ∈ actsOf s, x.tmps = a'.tmps) →
      (∃ a ∈ actsOf s, bt ∈ a.tmps) ∨ ((memOf s).next ≤ bt ∧ bt < (memOf s').next ∧
        ∀ x ∈ actsOf s', ∀ sl bb, x.slots sl = some bb → (∃ y ∈ actsOf s, y.slots sl = some bb) ∨ bt < bb) :=
    fun h => by
      obtain ⟨x, hx, e⟩ := h a' ha'
      exact .inl ⟨x, hx, e ▸ hb⟩
  cases hs with
  | op => exact same (sameTmps_run rfl rfl rfl fun _ h => h)
  | vol => exact same (sameTmps_run rfl rfl rfl (acts_recordEv _ _))
  | atomVol => exact same (sameTmps_run rfl rfl rfl (acts_recordEv _ _))
  | call hc =>
    cases hc with
    | internal =>
      simp only [actsOf, List.mem_cons] at ha'
      rcases ha' with rfl | ha'
      · cases hb
      · exact .inl ⟨a', by simpa [actsOf, frameAct] using ha', hb⟩
    | external => exact same (sameTmps_sub fun _ h => h)
    | placeRefused => cases ha'
  | @callMem dst f sig n al args body term a stk m _ _ hc =>
    cases hc with
    | @internal p vs bb blk u sym fn m₀ bt' σ m' bs eb _ _ _ _ _ _ _ _ _ _ hal _ hbp _ =>
      obtain ⟨hn₀, hbt⟩ : m₀.next = m.next + 1 ∧ bt' = m.next := by
        have := alloc_next m n al .untyped (.object true) .unit false; rw [hal] at this; exact this
      have hn₁ := (bindParams_slots hbp).1
      simp only [actsOf, List.mem_cons] at ha'
      rcases ha' with rfl | ha'
      · cases hb
      · simp only [List.map_cons, List.mem_cons, frameAct] at ha'
        rcases ha' with rfl | ha'
        · simp only [Act.withRes, List.mem_append, List.mem_singleton] at hb
          rcases hb with hb | rfl
          · exact .inl ⟨a, List.mem_cons_self, hb⟩
          · refine .inr ⟨by rw [hbt]; exact Nat.le_refl _,
              by rw [hbt]; exact Nat.lt_of_lt_of_le (by rw [hn₀]; exact Nat.lt_succ_self _) hn₁, ?_⟩
            intro x hx sl bb' hsl
            simp only [actsOf, List.mem_cons, List.map_cons, frameAct] at hx
            rcases hx with rfl | rfl | hx
            · rcases (bindParams_slots hbp).2 sl bb' hsl with h | ⟨-, h1, -⟩
              · cases h
              · exact .inr (Nat.lt_of_lt_of_le (by rw [hn₀, hbt]; exact Nat.lt_succ_self _) h1)
            · exact .inl ⟨_, List.mem_cons_self, hsl⟩
            · exact .inl ⟨x, List.mem_cons_of_mem _ hx, hsl⟩
        · exact .inl ⟨a', List.mem_cons_of_mem _ ha', hb⟩
    | @external p vs bb blk sym m₁ abis m₂ m₃ m₃' bt' m₄ a₀ blkT w _ _ _ _ _ _ _ hta _ hec hrs hal hrv hbt =>
      have hn : m.next ≤ m₃.next := ((OwnK.toAbiList hta).trans (OwnK.ofGrow ((Bridge.exposeClosure_grow hec).trans
        (Bridge.revealShared_grow hrs)))).next
      obtain ⟨hn₀, hbt'⟩ : m₃'.next = m₃.next + 1 ∧ bt' = m₃.next := by
        have := alloc_next m₃ n al .untyped (.object true) .unit false; rw [hal] at this; exact this
      have hfin : ((m₄.update bt' { blkT with shared := true }).pushView).next = m₃'.next := by
        rw [(Bridge.Grow.pushView _).next]; exact (Bridge.reveal_grow hrv).next
      simp only [actsOf, List.map_cons, List.mem_cons, frameAct] at ha'
      rcases ha' with rfl | ha'
      · simp only [Act.withRes, List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · exact .inl ⟨a, List.mem_cons_self, hb⟩
        · refine .inr ⟨by rw [hbt']; exact hn, by
            show _ < ((m₄.update _ { blkT with shared := true }).pushView).next
            rw [hfin, hn₀, hbt']; exact Nat.lt_succ_self _, ?_⟩
          intro x hx sl bb' hsl
          simp only [actsOf, List.mem_cons, List.map_cons, frameAct] at hx
          rcases hx with rfl | hx
          · exact .inl ⟨_, List.mem_cons_self, hsl⟩
          · exact .inl ⟨x, List.mem_cons_of_mem _ hx, hsl⟩
      · exact .inl ⟨a', List.mem_cons_of_mem _ ha', hb⟩
    | placeRefused => cases ha'
    | placeMemRefused => cases ha'
  | endFull =>
    simp only [actsOf, List.mem_cons] at ha'
    rcases ha' with rfl | ha'
    · cases hb
    · exact .inl ⟨a', List.mem_cons_of_mem _ ha', hb⟩
  | alloc => exact same (sameTmps_run rfl rfl rfl fun _ h => h)
  | free => exact same (sameTmps_run rfl rfl rfl fun _ h => h)
  | dynAlloc => exact same (sameTmps_run rfl rfl rfl fun _ h => h)
  | alloca => exact same (sameTmps_run rfl rfl rfl fun _ h => h)
  | jump ht =>
    exact same (by obtain ⟨-, -, -, -, rfl⟩ := ht; exact sameTmps_run rfl rfl rfl fun _ h => h)
  | branch _ _ ht =>
    exact same (by obtain ⟨-, -, -, -, rfl⟩ := ht; exact sameTmps_run rfl rfl rfl fun _ h => h)
  | @retInternal r first a dst body term a₁ stk m v _ _ =>
    simp only [actsOf, List.mem_cons] at ha'
    rcases ha' with rfl | ha'
    · exact .inl ⟨a₁, by simp [actsOf, frameAct], (setDst_tmps' a₁ dst v) ▸ hb⟩
    · exact .inl ⟨a', by simp [actsOf, ha'], hb⟩
  | retOut => exact same (sameTmps_sub fun x hx => List.mem_cons_of_mem _ (acts_recordEv _ _ x hx))
  | extRet => exact same (sameTmps_run rfl rfl (setDst_tmps' _ _ _).symm fun _ h => h)
  | callIn =>
    simp only [actsOf, List.mem_cons] at ha'
    rcases ha' with rfl | ha'
    · cases hb
    · exact .inl ⟨a', acts_recordEv _ _ _ ha', hb⟩
  | envIdle => exact same (sameTmps_sub fun _ h => h)
  | envStep => exact same (sameTmps_sub fun _ h => by simpa [actsOf, frameAct] using h)
  | _ => cases ha'

end

section
variable {gs : List Cfg.Unit} {E : EnvSpec} {n₀ : Nat}

theorem term_of_not_running {S : Cfg.State} (h : ¬ Running S) : actsOf S = [] ∧ memOf S = Mem.empty := by
  cases S <;> simp_all [Running, actsOf, memOf]

theorem running_of_step {log : List Event} {s s' : Cfg.State} {l : Option Event}
    (hs : Cfg.Step instrSem gs E log s l s') : Running s := by
  cases hs <;> trivial

/-- **A candidate's new instance is private**: an `alloc` maps it to a
block not yet allocated, of which `Priv noSlot` held. -/
theorem priv_alloc {log : List Event} {ss : List SlotId} {body : List Inst} {term : Term} {a : Cfg.Act}
    {stk : List Cfg.Frame} {m : Mem} {s' : Cfg.State} {l : Option Event}
    (hs : Cfg.Step instrSem gs E log (.run (.alloc ss :: body) term a stk m) l s') {b : BlockId}
    (hb : m.next ≤ b) (h : Priv noSlot b (.run (.alloc ss :: body) term a stk m)) (hO : Owned b s') :
    Priv candSlot b s' := by
  obtain ⟨hm, hA, hF⟩ := priv_run.mp h
  cases hs with
  | alloc hal =>
    obtain ⟨-, -, hi⟩ := allocSlots_slots hal
    obtain ⟨a'', ha'', sl, hsl, hc⟩ := hO
    simp only [actsOf, List.mem_cons] at ha''
    rcases ha'' with rfl | ha''
    · refine priv_run.mpr ⟨allocSlots_ok hal hm, ⟨hA.temps, hA.va, fun sl' h' => ?_⟩,
        fun fr hfr => (hF fr hfr).mono fun _ _ h => h.elim⟩
      rw [hi b (fun s h => hA.slots s h) hb sl' sl h' hsl]; exact hc
    · obtain ⟨fr, hfr, rfl⟩ := List.mem_map.mp ha''
      exact ((hF fr hfr).slots sl hsl).elim
  | allocUB => obtain ⟨_, h, _⟩ := hO; cases h

/-- **A parameter's new instance is private**: a step entering a
function binds it to a block not yet allocated, of which `Priv noSlot`
held, initialised with an argument that cannot refer to it; the
binding maps no other slot to it (`bindParams_inj`). -/
theorem priv_bind (hS : SymBelow gs n₀) {b : BlockId} (hb0 : n₀ ≤ b) {log : List Event} {s s' : Cfg.State}
    {l : Option Event} (hs : Cfg.Step instrSem gs E log s l s') (hc : Prune.Inv s) (hE : Enters s s')
    (hb : (memOf s).next ≤ b) (h : Priv noSlot b s) (hO : Owned b s') : Priv candSlot b s' := by
  obtain ⟨body, term, a', stk, m', rfl, hE⟩ := hE
  obtain ⟨a'', ha'', sl, hsl, hcand⟩ := hO
  rcases hE with ⟨dst, g, sig, args, body₀, term₀, a₀, stk₀, m₀, rfl, hstk⟩ |
    ⟨dst, g, sig, n, al, args, bt, body₀, term₀, a₀, stk₀, m₀, rfl, hstk⟩ | ⟨stk₀, m₀, ev, rfl, hstk⟩
  · obtain ⟨hm, hA, hF⟩ := priv_run.mp h
    have hargs : ∀ s ∈ argsSlots args, s ∉ candSlots a₀.fn := fun s hs hc' =>
      code_op hc hc' (by rw [escSlots_none rfl]; simp [instrSlots, hs])
    have hoth : ∀ x ∈ actsOf (.run body term a' stk m'), x ≠ a' →
        ∀ s, x.slots s ≠ some b := by
      intro x hx hne s' hs'
      subst hstk
      simp only [actsOf, List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact hne rfl
      · exact (hA.slots s' hs').elim
      · obtain ⟨fr, hfr, rfl⟩ := List.mem_map.mp hx
        exact ((hF fr hfr).slots s' hs').elim
    cases hs with
    | call hcs =>
      cases hcs with
      | @internal p vs bb blk u sym fn σ m₁ bs eb va bva m₂ _ hev _ _ _ _ _ _ _ hbp hva _ =>
        have hvs := act_evalList noSlot_cand hS hb0 hA hargs hev
        obtain ⟨hn₁, hσ⟩ := bindParams_slots hbp
        obtain ⟨hn₂, hvf⟩ := vaEntry_next hva
        have hm₁ := bindParams_ok hbp hm fun v hv => hvs v (slotArgs_mem (namedArgs_mem hv))
        have hm₂ := vaEntry_ok hva hm₁ fun v hv => hvs v (slotArgs_mem (List.mem_of_mem_drop hv))
        have hown : a'' = { Act.start u fn σ bva vs with va } :=
          Classical.byContradiction fun hne => hoth a'' ha'' hne sl hsl
        subst hown
        have hlt : b < m₁.next := by
          rcases hσ sl b hsl with h' | ⟨-, -, h2⟩
          · cases h'
          · exact h2
        refine priv_run.mpr ⟨hm₂, ⟨start_unref _ hvs, fun x hx => ?_, fun s hs => ?_⟩, ?_⟩
        · obtain ⟨h1, -, h3, -⟩ := hvf x hx
          exact ⟨fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt (e ▸ h1)),
            fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt (e ▸ h3))⟩
        · show s ∈ candSlots fn
          rw [bindParams_inj hbp b (fun _ h => by cases h) hb s sl hs hsl]; exact hcand
        · intro fr hfr
          rcases List.mem_cons.mp hfr with rfl | hfr
          · exact hA.mono fun _ _ h => h.elim
          · exact (hF fr hfr).mono fun _ _ h => h.elim
    | op hcl => exact absurd hcl (by simp [VerifiedCC.IR.Cfg.isCall])
    | vol hv => simp [Cfg.isVol] at hv
    | atomVol hv => simp [Instr.isAtomic] at hv
  · obtain ⟨hm, hA, hF⟩ := priv_run.mp h
    have hargs : ∀ s ∈ argsSlots args, s ∉ candSlots a₀.fn := fun s hs hc' =>
      code_inst hc (fun _ h => by cases h) hc' (by simp [instSlots, hs])
    have hoth : ∀ x ∈ actsOf (.run body term a' stk m'), x ≠ a' →
        ∀ s, x.slots s ≠ some b := by
      intro x hx hne s' hs'
      subst hstk
      simp only [actsOf, List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact hne rfl
      · exact (hA.slots s' hs').elim
      · obtain ⟨fr, hfr, rfl⟩ := List.mem_map.mp hx
        exact ((hF fr hfr).slots s' hs').elim
    cases hs with
    | callMem hcs =>
      cases hcs with
      | @internal p vs bb blk u sym fn m₁ bt' σ m₂ bs eb _ hev _ _ _ _ _ _ _ _ hal _ hbp _ =>
        have hvs := act_evalList noSlot_cand hS hb0 hA hargs hev
        obtain ⟨-, hσ⟩ := bindParams_slots hbp
        have hown : a'' = Act.start u fn σ bs (.ptr (.blk bt' 0 .whole) :: vs) :=
          Classical.byContradiction fun hne => hoth a'' ha'' hne sl hsl
        subst hown
        obtain ⟨hn₀, hbt⟩ : m₁.next = m₀.next + 1 ∧ bt' = m₀.next := by
          have := alloc_next m₀ n al .untyped (.object true) .unit false; rw [hal] at this; exact this
        have hb₁ : m₁.next ≤ b := by
          rcases hσ sl b hsl with h' | ⟨-, h1, -⟩
          · cases h'
          · exact h1
        have hne : bt' ≠ b := by
          intro e; rw [← e, hn₀, hbt] at hb₁; exact Nat.not_succ_le_self _ hb₁
        have hvs' : ∀ v ∈ (Val.ptr (.blk bt' 0 .whole) :: vs), ¬ ValRef b v := by
          intro v hv
          rcases List.mem_cons.1 hv with rfl | hv
          · exact not_ptrBlock_blk hne
          · exact hvs v hv
        have hm₁ : MemOK m₁ b := by
          have := alloc_ok hm n al .untyped true .unit false; rw [hal] at this; exact this
        have hm₂ := bindParams_ok hbp hm₁ fun v hv => hvs' v (slotArgs_mem hv)
        refine priv_run.mpr ⟨hm₂, ⟨start_unref _ hvs', (fun x hx => by cases hx), fun s hs => ?_⟩, ?_⟩
        · show s ∈ candSlots fn
          rw [bindParams_inj hbp b (fun _ h => by cases h) hb₁ s sl hs hsl]; exact hcand
        · intro fr hfr
          rcases List.mem_cons.mp hfr with rfl | hfr
          · exact (⟨Temps.set_unref hA.temps _ (not_ptrBlock_blk hne), hA.va, hA.slots⟩ :
              ActOK noSlot b (a₀.withRes dst bt')).mono fun _ _ h => h.elim
          · exact (hF fr hfr).mono fun _ _ h => h.elim
  · obtain ⟨hm, hF⟩ := priv_wait.mp h
    have hoth : ∀ x ∈ actsOf (.run body term a' stk m'), x ≠ a' → ∀ s, x.slots s ≠ some b := by
      intro x hx hne s' hs'
      subst hstk
      simp only [actsOf, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hne rfl
      · rw [frameAct_recordEv] at hx
        obtain ⟨fr, hfr, rfl⟩ := List.mem_map.mp hx
        exact ((hF fr hfr).slots s' hs').elim
    cases hs with
    | @callIn _ _ f args ops lo w u fn m₁ m₂ vs σ m₃ bs eb _ _ hops hoa hbp _ _ =>
      have hn₁ := (Bridge.LiveOwner.OwnK.ofAbiList hoa).next
      have hn₀ := (Bridge.LiveOwner.OwnK.envOps hops).next
      obtain ⟨-, hσ⟩ := bindParams_slots hbp
      have hown : a'' = Act.start u fn σ bs vs :=
        Classical.byContradiction fun hne => hoth a'' ha'' hne sl hsl
      subst hown
      have hb₂ : m₂.next ≤ b := by
        rcases hσ sl b hsl with h' | ⟨-, h1, -⟩
        · cases h'
        · exact h1
      have h1 := envOps_ok hops hm (.inr (Nat.le_trans hn₁ hb₂))
      obtain ⟨h2, hvs⟩ := ofAbiList_ok hoa h1
      have h3 := bindParams_ok hbp h2 fun v hv => hvs v (slotArgs_mem hv)
      refine priv_run.mpr ⟨h3, ⟨start_unref _ hvs, (fun x hx => by cases hx), fun s hs => ?_⟩,
        hstk ▸ frames_recordEv _ fun fr hfr => (hF fr hfr).mono fun _ _ h => h.elim⟩
      show s ∈ candSlots fn
      rw [bindParams_inj hbp b (fun _ h => by cases h) hb₂ s sl hs hsl]; exact hcand
    | extRet =>
      have := congrArg List.length hstk
      simp [length_recordEv'] at this

/-- **Every step keeps the invariant.** -/
theorem inv_step (hS : SymBelow gs n₀) {log : List Event} {s s' : Cfg.State} {l : Option Event}
    (hs : Cfg.Step instrSem gs E log s l s') (hc : Prune.Inv s) (h : Inv n₀ s) : Inv n₀ s' := by
  have hrun := running_of_step hs
  have hn₀ := h.next hrun
  have hnx := step_next hs
  refine ⟨fun b hb hn' => ?_, fun b hb hO => ?_, fun a' ha' sl bb hsl => ?_, fun hr => ?_⟩
  · rcases hnx with hr | hle
    · exact priv_term (term_of_not_running hr).1 (term_of_not_running hr).2
    · exact priv_step noSlot_cand hS hb hs hc (.inr hn') (h.fresh b hb (Nat.le_trans hle hn'))
  · obtain ⟨a', ha', sl, hsl, hcand⟩ := hO
    rcases slots_step hs ha' hsl with ⟨a, ha, hfn, hsl', -⟩ | ⟨hle, hal⟩
    · have hO' : Owned b s := ⟨a, ha, sl, hsl', hfn ▸ hcand⟩
      by_cases hlt : b < (memOf s).next
      · exact priv_step candSlot_cand hS hb hs hc (.inl hlt) (h.owned b hb hO')
      · exact (owned_noSlot hO' (h.fresh b hb (Nat.le_of_not_lt hlt))).elim
    · rcases hal hcand with ⟨ss, body, term, a, stk, m, rfl⟩ | hE
      · exact priv_alloc hs hle (h.fresh b hb hle) ⟨a', ha', sl, hsl, hcand⟩
      · exact priv_bind hS hb hs hc hE hle (h.fresh b hb hle) ⟨a', ha', sl, hsl, hcand⟩
  · rcases slots_step hs ha' hsl with ⟨a, ha, -, hsl', -⟩ | ⟨hle, -⟩
    · exact h.slots a ha sl bb hsl'
    · exact Nat.le_trans hn₀ hle
  · rcases hnx with hr' | hle
    · exact (hr' hr).elim
    · exact Nat.le_trans hn₀ hle

/-- **The invariant at the start**: a startup memory's object bytes in
range refer to no block at or above its `next` (`Opt.NoFuture`), it has
no block there, and its function blocks have size at most 1. -/
theorem inv_start {m₀ : Mem} (hn : n₀ ≤ m₀.next) (hfut : NoFuture m₀) (hno : ∀ b, m₀.next ≤ b → m₀.blocks b = none)
    (hsm : FunSmall m₀) : Inv n₀ (.wait [] m₀) := by
  refine ⟨fun b _ hb => ⟨⟨fun b' blk i h1 ho hi hr => ?_, fun blk h => ?_, hsm⟩, by simp [actsOf]⟩,
    fun b _ hO => ?_, fun a ha => by simp [actsOf] at ha, fun _ => hn⟩
  · simp only [memOf] at hb h1 ⊢
    cases e : blk.contents i with
    | frag p k =>
      rw [e] at hr
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hfut b' blk i p k b h1 ho hi e hr) hb)
    | _ => rw [e] at hr; exact hr
  · simp only [memOf] at hb h
    rw [hno b hb] at h; cases h
  · obtain ⟨a, ha, -⟩ := hO; simp [actsOf] at ha

/-- **The invariant in every reachable state**, with the code invariant
it uses (`Prune.Inv`: every activation runs the rest of a block). -/
theorem inv_star (hS : SymBelow gs n₀) {c c' : Cfg.State × List Event} {tr : List Event}
    (hs : Sem.Star (Cfg.lts gs E) c tr c') (hc : Prune.Inv c.1) (h : Inv n₀ c.1) : Prune.Inv c'.1 ∧ Inv n₀ c'.1 := by
  induction hs with
  | refl => exact ⟨hc, h⟩
  | step h₁ _ ih => exact ih (Prune.step_inv hc h₁.1) (inv_step hS h₁.1 hc h)

/-- **A promoted slot's instance is private** in every reachable state
where an activation has it: its memory facts (`MemOK`), and every
activation's (`ActOK`: no temporary refers to it, only candidates have
it as instance). -/
theorem owned_priv (hS : SymBelow gs n₀) {c c' : Cfg.State × List Event} {tr : List Event}
    (hs : Sem.Star (Cfg.lts gs E) c tr c') (hc : Prune.Inv c.1) (h : Inv n₀ c.1)
    {a : Cfg.Act} (ha : a ∈ actsOf c'.1) {s : SlotId} {b : BlockId} (hsl : a.slots s = some b)
    (hcand : s ∈ candSlots a.fn) : Priv candSlot b c'.1 := by
  obtain ⟨-, hI⟩ := inv_star hS hs hc h
  exact hI.owned b (hI.slots a ha s b hsl) ⟨a, ha, s, hsl, hcand⟩

end

/-! ### From the passes' startup facts -/

theorem symBelow_of_start {gs : List Cfg.Unit} {m₀ : Mem} (h : Proof.Opt.Start gs m₀) : SymBelow gs m₀.next := by
  intro u r bb hr
  rw [Bridge.resolve_eq_genvOf] at hr
  refine (h.sym (symOfRef u r) bb ?_).2
  unfold Bridge.genvOf at hr ⊢
  rw [Proof.Opt.syms_heads]; exact hr

theorem inv_of_start {gs : List Cfg.Unit} {m₀ : Mem} (h : Proof.Opt.Start gs m₀) : Inv m₀.next (.wait [] m₀) :=
  inv_start (Nat.le_refl _) h.noFuture h.noOther h.funSmall

/-- **A promoted slot's instance is private in every reachable state**
of a link started in a memory with the passes' startup facts. -/
theorem owned_priv_start {gs : List Cfg.Unit} {E : EnvSpec} {m₀ : Mem} (h : Proof.Opt.Start gs m₀)
    {c' : Cfg.State × List Event} {tr : List Event} (hs : Sem.Star (Cfg.lts gs E) (.wait [] m₀, []) tr c')
    {a : Cfg.Act} (ha : a ∈ actsOf c'.1) {s : SlotId} {b : BlockId} (hsl : a.slots s = some b)
    (hcand : s ∈ candSlots a.fn) : Priv candSlot b c'.1 :=
  owned_priv (symBelow_of_start h) hs (fun _ h => by cases h) (inv_of_start h) ha hsl hcand

end VerifiedCC.Proof.Opt.Priv
