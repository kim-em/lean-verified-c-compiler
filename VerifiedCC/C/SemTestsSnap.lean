/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step
import VerifiedCCSpec.C.Closed

/-!
# Tests of the snapshot at a return to the environment (#36's snapshot part)

`C.Event.retOut` carries a snapshot of the memory, which `Mem.SnapOK`
relates to the memory after the return's sharing closure
(`Step.retOut`). These tests pin:

* `Mem.SnapOK` byte by byte, on one shared object at 16..19 holding
  `1`, an indeterminate byte, a fragment of a pointer to an object with
  no address, and `4`: a sparse snapshot of just those four bytes is
  one (`snapOK_sparse`), and so is one with other values for the two
  undefined bytes (`snapOK_undef_any`); one with the indeterminate byte
  or the fragment unmapped is not (`not_snapOK_undef_unmapped`,
  `not_snapOK_frag_unmapped`), nor one with the wrong last byte
  (`not_snapOK_last`);
* that the snapshot is of the memory after the sharing closure:
  returning `&x` for an `x` not yet shared, every return's snapshot
  holds `x`'s byte (`return_addr_snapshot`);
* that a callback's return puts its snapshot in the pending call's
  history, with the wait memory the snapshot's memory
  (`callback_snapshot_in_hist`);
* that the closed semantics' return from `main` is no `retOut`
  (`closed_main_no_retOut`).
-/

namespace VerifiedCC.C.SemTestsSnap

open VerifiedCC.C VerifiedCC.C.Mem

/-! ## `Mem.SnapOK` byte by byte -/

/-- A shared object at 16: `1`, an indeterminate byte, the first
fragment of a pointer to block 1, `4`. -/
def sBlk : Block :=
  { size := 4, align := 4, contents := fun i => [.int 1, .undef, .frag (.blk 1 0) 0, .int 4].getD i .undef,
    alive := true, addr := some 16, exposed := true, born := 0, died := none, volatile := [], shared := true,
    kind := .object true, owner := .unit }

/-- An object with no address: a fragment of a pointer to it has no
integer value. -/
def hBlk : Block :=
  { size := 8, align := 8, contents := fun _ => .undef, alive := true, addr := none, exposed := false,
    born := 0, died := none, volatile := [], shared := false, kind := .object true, owner := .unit }

def mS : Mem :=
  { blocks := fun b => if b = 0 then some sBlk else if b = 1 then some hBlk else none, next := 2, clock := 1,
    vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

/-- The four bytes of the object, `0xAA` and `0x55` for the undefined
ones; every other address (20, one past the object, included) unmapped. -/
def snapA : Snapshot := fun y =>
  if y = 16 then some 1 else if y = 17 then some 0xAA else if y = 18 then some 0x55 else if y = 19 then some 4
  else none

/-- As `snapA`, with other bytes for the undefined ones. -/
def snapB : Snapshot := fun y =>
  if y = 16 then some 1 else if y = 17 then some 0x11 else if y = 18 then some 0x22 else if y = 19 then some 4
  else none

/-- `s` with `v` at `x`. -/
def snapWith (s : Snapshot) (x : Nat) (v : Option (BitVec 8)) : Snapshot := fun y => if y = x then v else s y

theorem sharedAt_mS {a b blk base} (h : SharedAt mS a b blk base) :
    b = 0 ∧ blk = sBlk ∧ base = 16 ∧ (a = 16 ∨ a = 17 ∨ a = 18 ∨ a = 19) := by
  obtain ⟨hb, -, -, hsh, had, hge, hlt⟩ := h
  simp only [mS] at hb
  split at hb
  · cases hb
    simp only [sBlk, Option.some.injEq] at had hlt
    subst had
    exact ⟨‹_›, rfl, rfl, by omega⟩
  · split at hb
    · cases hb; simp [hBlk] at hsh
    · cases hb

theorem sharedAt_mS_mk {a} (h1 : 16 ≤ a) (h2 : a < 20) : SharedAt mS a 0 sBlk 16 :=
  ⟨rfl, rfl, rfl, rfl, rfl, h1, h2⟩

/-- **A sparse snapshot of the shared bytes is one**: the address one
past the object may be unmapped. -/
theorem snapOK_sparse : mS.SnapOK snapA := by
  intro a b blk base h
  obtain ⟨rfl, rfl, rfl, ha⟩ := sharedAt_mS h
  rcases ha with rfl | rfl | rfl | rfl <;>
    exact ⟨_, rfl, fun w hw => by
      simp [sBlk, intByte, mS, hBlk, ptrAddr, norm] at hw <;> simp [hw]⟩

/-- **An undefined byte may be any byte**: an indeterminate one, and a
fragment of a pointer to an object with no address. -/
theorem snapOK_undef_any : mS.SnapOK snapB := by
  intro a b blk base h
  obtain ⟨rfl, rfl, rfl, ha⟩ := sharedAt_mS h
  rcases ha with rfl | rfl | rfl | rfl <;>
    exact ⟨_, rfl, fun w hw => by
      simp [sBlk, intByte, mS, hBlk, ptrAddr, norm] at hw <;> simp [hw]⟩

/-- **An indeterminate shared byte is mapped**: some byte, not `none`. -/
theorem not_snapOK_undef_unmapped : ¬ mS.SnapOK (snapWith snapA 17 none) := fun h => by
  obtain ⟨v, hv, -⟩ := h 17 0 sBlk 16 (sharedAt_mS_mk (by decide) (by decide))
  simp [snapWith] at hv

/-- **A shared fragment of a pointer with no address is mapped.** -/
theorem not_snapOK_frag_unmapped : ¬ mS.SnapOK (snapWith snapA 18 none) := fun h => by
  obtain ⟨v, hv, -⟩ := h 18 0 sBlk 16 (sharedAt_mS_mk (by decide) (by decide))
  simp [snapWith] at hv

/-- **The object's last byte is checked.** -/
theorem not_snapOK_last : ¬ mS.SnapOK (snapWith snapA 19 (some 5)) := fun h => by
  obtain ⟨v, hv, hw⟩ := h 19 0 sBlk 16 (sharedAt_mS_mk (by decide) (by decide))
  simp only [snapWith, ite_true, Option.some.injEq] at hv
  subst hv
  have := hw 4 rfl
  revert this; decide

/-! ## The snapshot is taken after the sharing closure

`static int x = 7; int *f(void) { return &x; }`, with `x` (block 0, at
16) not shared before the return. -/

def pBlk : Block :=
  { size := 4, align := 4, contents := fun i => [.int 7, .int 0, .int 0, .int 0].getD i .undef,
    alive := true, addr := some 16, exposed := false, born := 0, died := none, volatile := [], shared := false,
    kind := .object true, owner := .unit }

def mP : Mem :=
  { blocks := fun b => if b = 0 then some pBlk else none, next := 1, clock := 1,
    vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

/-- Block 0 keeps `x`'s bytes, address, life and size. -/
def Keeps (m : Mem) : Prop :=
  ∃ blk, m.blocks 0 = some blk ∧ blk.contents = pBlk.contents ∧ blk.addr = some 16 ∧ blk.alive = true ∧
    blk.isObject = true ∧ blk.size = 4

theorem keeps_mP : Keeps mP := ⟨pBlk, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem keeps_update {m : Mem} (hK : Keeps m) (b : BlockId) (blk' : Block)
    (h0 : b = 0 → ∃ blk, m.blocks 0 = some blk ∧ blk'.contents = blk.contents ∧ blk'.addr = blk.addr ∧
      blk'.alive = blk.alive ∧ blk'.isObject = blk.isObject ∧ blk'.size = blk.size) :
    Keeps (m.update b blk') := by
  obtain ⟨blk, hb, hc, ha, hal, ho, hs⟩ := hK
  by_cases hb0 : b = 0
  · subst hb0
    obtain ⟨blk₀, hb₀, hc', ha', hal', ho', hs'⟩ := h0 rfl
    rw [hb] at hb₀; cases hb₀
    exact ⟨blk', by simp [Mem.update], by rw [hc', hc], by rw [ha', ha], by rw [hal', hal], by rw [ho', ho],
      by rw [hs', hs]⟩
  · exact ⟨blk, by simp [Mem.update, Ne.symm hb0, hb], hc, ha, hal, ho, hs⟩

theorem reveal_keeps {m m' : Mem} {b a} (h : Reveal m b m' a) (hK : Keeps m) : Keeps m' := by
  cases h with
  | known => exact hK
  | fresh hb _ hna _ =>
    refine keeps_update hK _ _ fun h0 => ?_
    subst h0
    obtain ⟨blk, hb', -, ha, -⟩ := hK
    rw [hb] at hb'; cases hb'
    rw [hna] at ha; cases ha

theorem expose_keeps {m m' : Mem} {b a} (h : Expose m b m' a) (hK : Keeps m) : Keeps m' := by
  cases h with
  | mk hr hb =>
    exact keeps_update (reveal_keeps hr hK) _ _ fun h0 => by
      subst h0; exact ⟨_, hb, rfl, rfl, rfl, rfl, rfl⟩

theorem share_keeps {m m' : Mem} {b a} (h : Share m b m' a) (hK : Keeps m) : Keeps m' := by
  cases h with
  | mk hr hb =>
    exact keeps_update (reveal_keeps hr hK) _ _ fun h0 => by
      subst h0; exact ⟨_, hb, rfl, rfl, rfl, rfl, rfl⟩

theorem ptrToInt_keeps {m m' : Mem} {p v} (h : PtrToInt m p m' v) (hK : Keeps m) : Keeps m' := by
  cases h with
  | blk _ _ he => exact expose_keeps he hK
  | addr => exact hK
  | amb he => exact expose_keeps he hK

theorem exposeFrags_keeps {m m' : Mem} {bs} (h : ExposeFrags m bs m') (hK : Keeps m) : Keeps m' := by
  induction h with
  | nil => exact hK
  | fragLive _ hp _ ih => exact ih (ptrToInt_keeps hp hK)
  | fragDead _ _ ih => exact ih hK
  | other _ _ ih => exact ih hK

theorem toAbi_keeps {T cs es} {m m' : Mem} {t v a} (h : ToAbi T cs es m t v m' a) (hK : Keeps m) : Keeps m' := by
  induction h with
  | int => exact hK
  | ptr _ hp => exact ptrToInt_keeps hp hK
  | f32 => exact hK
  | f64 => exact hK
  | agg _ _ he _ => exact exposeFrags_keeps he hK
  | enum _ _ _ ih => exact ih

theorem toAbiRet_keeps {L : Linked} {cs es} {m m' : Mem} {t v r} (h : ToAbiRet L cs es m t v m' r)
    (hK : Keeps m) : Keeps m' := by
  cases h with
  | val ha => exact toAbi_keeps ha hK
  | _ => exact hK

/-- After the sharing closure of `&x`, `x` is shared, with its bytes. -/
theorem closure_keeps {m m' : Mem} (h : ExposeClosure [.ptr (.blk 0 0)] m m') (hK : Keeps m) :
    ∃ blk, m'.blocks 0 = some blk ∧ blk.contents = pBlk.contents ∧ blk.addr = some 16 ∧ blk.alive = true ∧
      blk.isObject = true ∧ blk.size = 4 ∧ blk.shared = true := by
  induction h with
  | done hall =>
    obtain ⟨blk, hb, hc, ha, hal, ho, hs⟩ := hK
    exact ⟨blk, hb, hc, ha, hal, ho, hs,
      hall 0 blk ⟨⟨blk, hb, hal⟩, .inr (.inl ⟨_, List.mem_singleton_self _, .inl ⟨0, rfl⟩⟩)⟩ hb⟩
  | step hs _ ih =>
    cases hs with
    | mk _ _ _ hsh => exact ih (share_keeps hsh hK)

/-- **Returning `&x` shares `x`, and the snapshot holds its bytes**:
every return to the environment of `&x` from a memory where `x` (at 16,
holding `7`) is not shared has `7` at 16 in its snapshot. A snapshot of
the memory before the sharing closure would constrain nothing there. -/
theorem return_addr_snapshot (L : Linked) (E : EnvSpec) (log : List Event) (a : Act) (r : Option AbiVal)
    (sn : Snapshot) (s' : State)
    (h : Step L E log (.ret (.ptr (.blk 0 0)) .stop a [] mP) (some (.retOut r sn)) s') : sn 16 = some 7 := by
  cases h with
  | retOut _ hr hc hsn =>
    obtain ⟨blk, hb, hcont, ha, hal, ho, hs, hsh⟩ := closure_keeps hc (toAbiRet_keeps hr keeps_mP)
    obtain ⟨v, hv, hw⟩ := hsn 16 0 blk 16 ⟨hb, hal, ho, hsh, ha, Nat.le_refl _, by rw [hs]; decide⟩
    rw [hv, hw 7 (by rw [hcont]; rfl)]

/-! ## A callback's return during an external call -/

/-- **A callback's return is recorded, with its snapshot, in the pending
external call's history**, which the call's contract reads (`hist`),
and the snapshot is of the memory the environment then has. -/
theorem callback_snapshot_in_hist (L : Linked) (E : EnvSpec) (log : List Event) {v k a f args hist rt e c k' a'
    stk m r sn s'}
    (h : Step L E log (.ret v k a (.pending f args hist rt e c k' a' :: stk) m) (some (.retOut r sn)) s') :
    ∃ m', s' = .wait (.pending f args (hist ++ [.retOut r sn]) rt e c k' a' :: stk) m' ∧ m'.SnapOK sn := by
  cases h with
  | retOut _ _ _ hsn => exact ⟨_, rfl, hsn⟩

/-! ## The closed return from `main` -/

/-- **The return from `main` is no return event in the closed
semantics** (it calls `exit`, `CStep.mainRet`), whatever its snapshot. -/
theorem closed_main_no_retOut (L : Linked) (E : EnvSpec) (log : List Event) {v k a m₀ r sn s'} :
    ¬ CStep L E (.run (.ret v k a [] m₀) log) (some (.retOut r sn)) s' := by
  intro h
  cases h with
  | step hs _ _ _ hf =>
    cases hs with
    | retOut => exact hf _ _ _ rfl rfl

end VerifiedCC.C.SemTestsSnap
