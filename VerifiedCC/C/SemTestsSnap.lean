/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step
import VerifiedCCSpec.C.Closed
import VerifiedCC.C.RevealSharedFacts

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
* a determinate pointer fragment (its address's byte), a live
  allocation of the environment, and a dead object that was shared:
  `snapOK_frag_env_dead`, `not_snapOK_frag_wrong`,
  `not_snapOK_env_stale`;
* a read-only object of the environment: `snapOK_const`,
  `not_snapOK_const_omitted`, `not_snapOK_const_changed`;
* a snapshot may hold any byte where no live shared object is
  (`snapOK_elsewhere_any`), and the snapshot is taken after the
  activation's objects die, a local shared earlier included
  (`return_after_free`), and a shared fragment of a pointer to that
  local, which has a recorded address, keeps the byte of it
  (`snapOK_mL_freed_other`, `Mem.intByte`, the indeterminate-read fix's C2);
* the return of `&x` itself (`return_addr_step`), and that returning an
  integer leaves the earlier-shared live `x` without an address, so the
  handover places it (`int_return_places`, #1132);
* that a callback's return puts its snapshot in the pending external
  call's history (for a block's, see `SemTestsAsm.asm_callback_return`), with the wait memory the snapshot's memory
  (`callback_snapshot_in_hist`), with a suspended caller's shared
  objects (`callback_return_after_free`,
  `not_snapOK_callback_omits_caller`), and in no enclosing pending
  frame's history (`recordEv`; `nested_call_own_hist`, with two external
  calls), and that the closed semantics forwards
  it, whatever frame it resumes (`closed_callback_retOut`,
  `closed_callback_retOut_any`);
* that the closed semantics' return from `main` is no `retOut`
  (`closed_main_no_retOut`);
* the projected history the contracts see (`Mem.histView`, #699): each
  return's snapshot restricted to the mask that return recorded
  (`histView_restricts`), a past private byte unseen by a contract that
  would read it while a shared one is seen (`private_past_byte_unseen`,
  `shared_past_byte_seen`), a return without a recorded mask seen with
  no bytes (`histView_no_mask`), and no startup memory with a mask
  (`initMem_no_mask`, `initMem_not_mMask`); two returns, each seen through its
  own mask (`histView_two_masks`).
-/

namespace VerifiedCC.C.SemTestsSnap

open VerifiedCC.C VerifiedCC.C.Mem

/-- The declared type `t` of a fixture's object (x86-64, unit 0, no
tables), `unsigned char`, and `t[n]`. -/
def declTy (t : LeanCFrontend.Ast.QualType) : DeclTy :=
  .declared { target := .x86_64_linux, unit := 0, comps := #[], enums := #[], type := t }
def ucQ : LeanCFrontend.Ast.QualType := .mk (.int .uchar) {} none
def arrQ (t : LeanCFrontend.Ast.QualType) (n : Nat) : LeanCFrontend.Ast.QualType := .mk (.array t (.fixed n)) {} none

/-! ## `Mem.SnapOK` byte by byte -/

/-- A shared object at 16: `1`, an indeterminate byte, the first
fragment of a pointer to block 1, `4`. -/
def sBlk : Block :=
  { size := 4, align := 4, contents := fun i => [.int 1, .undef, .frag (.blk 1 0 .whole) 0, .int 4].getD i .undef,
    alive := true, addr := some 16, exposed := true, born := 0, died := none, shared := true,
    kind := .object true, owner := .unit, ty := declTy (arrQ ucQ 4) }

/-- An object with no address: a fragment of a pointer to it has no
integer value. -/
def hBlk : Block :=
  { size := 8, align := 8, contents := fun _ => .undef, alive := true, addr := none, exposed := false,
    born := 0, died := none, shared := false, kind := .object true, owner := .unit, ty := declTy (.mk (.int .long) {} none) }

def mS : Mem :=
  { blocks := fun b => if b = 0 then some sBlk else if b = 1 then some hBlk else none, next := 2, clock := 1, retMasks := [], handoffViews := [],
    vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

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
      simp [sBlk, intByte, mS, hBlk, fragAddr, norm] at hw <;> simp [hw]⟩

/-- **An undefined byte may be any byte**: an indeterminate one, and a
fragment of a pointer to an object with no address. -/
theorem snapOK_undef_any : mS.SnapOK snapB := by
  intro a b blk base h
  obtain ⟨rfl, rfl, rfl, ha⟩ := sharedAt_mS h
  rcases ha with rfl | rfl | rfl | rfl <;>
    exact ⟨_, rfl, fun w hw => by
      simp [sBlk, intByte, mS, hBlk, fragAddr, norm] at hw <;> simp [hw]⟩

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

/-! ## Determinate fragments, foreign allocations and dead objects -/

/-- A shared object at 16 holding the first fragment of a pointer to
block 2, which is at `0x1230`. -/
def fBlk : Block :=
  { size := 1, align := 1, contents := fun _ => .frag (.blk 2 0 .whole) 0, alive := true, addr := some 16,
    exposed := true, born := 0, died := none, shared := true, kind := .object true, owner := .unit, ty := declTy ucQ }

/-- The pointee, placed but not shared. -/
def tBlk : Block :=
  { size := 8, align := 8, contents := fun _ => .undef, alive := true, addr := some 0x1230, exposed := false,
    born := 0, died := none, shared := false, kind := .object true, owner := .unit, ty := declTy (.mk (.int .long) {} none) }

/-- A live allocation of the environment, shared, at 32, holding `5`. -/
def eBlk : Block :=
  { size := 1, align := 1, contents := fun _ => .int 5, alive := true, addr := some 32, exposed := true,
    born := 0, died := none, shared := true, kind := .object true, owner := .envHeap, ty := .unknown }

/-- An object that was shared, now dead, at 48. -/
def dBlk : Block :=
  { size := 1, align := 1, contents := fun _ => .int 6, alive := false, addr := some 48, exposed := true,
    born := 0, died := some 1, shared := true, kind := .object true, owner := .unit, ty := declTy ucQ }

def mD : Mem :=
  { blocks := fun b => if b = 0 then some fBlk else if b = 2 then some tBlk else if b = 3 then some eBlk
      else if b = 4 then some dBlk else none,
    next := 5, clock := 2, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- The fragment's byte `0x30`, the allocation's `5`; nothing at the dead
object's address. -/
def snapD : Snapshot := fun y => if y = 16 then some 0x30 else if y = 32 then some 5 else none

theorem sharedAt_mD {a b blk base} (h : SharedAt mD a b blk base) :
    (b = 0 ∧ blk = fBlk ∧ base = 16 ∧ a = 16) ∨ (b = 3 ∧ blk = eBlk ∧ base = 32 ∧ a = 32) := by
  obtain ⟨hb, hal, -, hsh, had, hge, hlt⟩ := h
  simp only [mD] at hb
  split at hb
  · cases hb; simp only [fBlk, Option.some.injEq] at had hlt; subst had; exact .inl ⟨‹_›, rfl, rfl, by omega⟩
  · split at hb
    · cases hb; simp [tBlk] at hsh
    · split at hb
      · cases hb; simp only [eBlk, Option.some.injEq] at had hlt; subst had
        exact .inr ⟨‹_›, rfl, rfl, by omega⟩
      · split at hb
        · cases hb; simp [dBlk] at hal
        · cases hb

theorem intByte_frag : intByte mD (fBlk.contents 0) = some 0x30 := by decide

/-- **A determinate fragment is its byte of the address, a foreign
allocation's byte is checked like the units' own, and a dead object's
old address is unconstrained**: `snapD` is a snapshot of `mD`. -/
theorem snapOK_frag_env_dead : mD.SnapOK snapD := by
  intro a b blk base h
  rcases sharedAt_mD h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨_, rfl, fun w hw => by rw [Nat.sub_self, intByte_frag] at hw; cases hw; rfl⟩
  · exact ⟨_, rfl, fun w hw => by simp [eBlk, intByte] at hw; simp [hw]⟩

/-- A wrong byte of the fragment is no snapshot. -/
theorem not_snapOK_frag_wrong : ¬ mD.SnapOK (snapWith snapD 16 (some 0x31)) := fun h => by
  obtain ⟨v, hv, hw⟩ := h 16 0 fBlk 16 ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by decide⟩
  simp only [snapWith, ite_true, Option.some.injEq] at hv
  subst hv
  have := hw 0x30 intByte_frag
  revert this; decide

/-- Nor is a stale byte of the environment's allocation. -/
theorem not_snapOK_env_stale : ¬ mD.SnapOK (snapWith snapD 32 (some 4)) := fun h => by
  obtain ⟨v, hv, hw⟩ := h 32 3 eBlk 32 ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by decide⟩
  simp only [snapWith, ite_true, Option.some.injEq] at hv
  subst hv
  have := hw 5 rfl
  revert this; decide

/-- **Elsewhere a snapshot may hold anything**: bytes at the placed
private block (`0x1230`), at the dead block's old address (48) and at an
address no block holds (1000) do not stop `snapD'` from being one: a
machine may have mapped bytes there or not, and `SnapOK` permits
either. -/
def snapD' : Snapshot := fun y =>
  if y = 16 then some 0x30 else if y = 32 then some 5 else if y = 0x1230 then some 0xEE else
  if y = 48 then some 0x66 else if y = 1000 then some 1 else none

theorem snapOK_elsewhere_any : mD.SnapOK snapD' := by
  intro a b blk base h
  rcases sharedAt_mD h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨_, rfl, fun w hw => by rw [Nat.sub_self, intByte_frag] at hw; cases hw; rfl⟩
  · exact ⟨_, rfl, fun w hw => by simp [eBlk, intByte] at hw; simp [hw]⟩

/-! ## A read-only foreign object -/

/-- A shared `const` object of the environment (`const unsigned char
k = 9;` defined in a foreign component, outside the units), at 64. -/
def kBlk : Block :=
  { size := 1, align := 1, contents := fun _ => .int 9, alive := true, addr := some 64, exposed := true,
    born := 0, died := none, shared := true, kind := .object false, owner := .env, ty := .unknown }

def mK : Mem :=
  { blocks := fun b => if b = 0 then some kBlk else none, next := 1, clock := 1, retMasks := [], handoffViews := [],
    vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

theorem sharedAt_mK {a b blk base} (h : SharedAt mK a b blk base) : b = 0 ∧ blk = kBlk ∧ base = 64 ∧ a = 64 := by
  obtain ⟨hb, -, -, -, had, hge, hlt⟩ := h
  simp only [mK] at hb
  split at hb
  · cases hb; simp only [kBlk, Option.some.injEq] at had hlt; subst had; exact ⟨‹_›, rfl, rfl, by omega⟩
  · cases hb

/-- **A read-only object's byte is in the snapshot**, as a writable
one's: `9` at 64 is a snapshot, ... -/
theorem snapOK_const : mK.SnapOK fun y => if y = 64 then some 9 else none := by
  intro a b blk base h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := sharedAt_mK h
  exact ⟨_, rfl, fun w hw => by simp [kBlk, intByte] at hw; simp [hw]⟩

/-- ... one without it is not, ... -/
theorem not_snapOK_const_omitted : ¬ mK.SnapOK fun _ => none := fun h => by
  obtain ⟨v, hv, -⟩ := h 64 0 kBlk 64 ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by decide⟩
  cases hv

/-- ... nor one with another byte. -/
theorem not_snapOK_const_changed : ¬ mK.SnapOK fun y => if y = 64 then some 8 else none := fun h => by
  obtain ⟨v, hv, hw⟩ := h 64 0 kBlk 64 ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by decide⟩
  simp only [ite_true, Option.some.injEq] at hv
  subst hv
  have := hw 9 rfl
  revert this; decide

/-! ## The snapshot is taken after the sharing closure

`static int x = 7; int *f(void) { return &x; }`, with `x` (block 0, at
16) not shared before the return. -/

def pBlk : Block :=
  { size := 4, align := 4, contents := fun i => [.int 7, .int 0, .int 0, .int 0].getD i .undef,
    alive := true, addr := some 16, exposed := false, born := 0, died := none, shared := false,
    kind := .object true, owner := .unit, ty := declTy (.mk (.int .int) {} none) }

def mP : Mem :=
  { blocks := fun b => if b = 0 then some pBlk else none, next := 1, clock := 1, retMasks := [], handoffViews := [],
    vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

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

theorem revealDead_keeps {m m' : Mem} {q : Ptr} (h : RevealDead m q m') (hK : Keeps m) : Keeps m' := by
  cases h with
  | fresh hb _ hna _ =>
    refine keeps_update hK _ _ fun h0 => ?_
    subst h0
    obtain ⟨blk, hb', -, ha, -⟩ := hK
    rw [hb] at hb'; cases hb'
    rw [hna] at ha; cases ha
  | _ => exact hK

theorem ptrToInt_keeps {m m' : Mem} {p v} (h : PtrToInt m p m' v) (hK : Keeps m) : Keeps m' := by
  cases h with
  | blk _ _ he => exact expose_keeps he hK
  | addr => exact hK
  | amb he => exact expose_keeps he hK

theorem exposeFrags_keeps {m m' : Mem} {bs} (h : ExposeFrags m bs m') (hK : Keeps m) : Keeps m' := by
  induction h with
  | nil => exact hK
  | fragLive _ hp _ ih => exact ih (ptrToInt_keeps hp hK)
  | fragDead _ hd _ ih => exact ih (revealDead_keeps hd hK)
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
theorem closure_keeps {m m' : Mem} (h : ExposeClosure [.ptr (.blk 0 0 .whole)] m m') (hK : Keeps m) :
    ∃ blk, m'.blocks 0 = some blk ∧ blk.contents = pBlk.contents ∧ blk.addr = some 16 ∧ blk.alive = true ∧
      blk.isObject = true ∧ blk.size = 4 ∧ blk.shared = true := by
  induction h with
  | done hall =>
    obtain ⟨blk, hb, hc, ha, hal, ho, hs⟩ := hK
    exact ⟨blk, hb, hc, ha, hal, ho, hs,
      hall 0 blk ⟨⟨blk, hb, hal⟩, .inr (.inl ⟨_, List.mem_singleton_self _, .inl ⟨0, _, rfl⟩⟩)⟩ hb⟩
  | step hs _ ih =>
    cases hs with
    | mk _ _ _ hsh => exact ih (share_keeps hsh hK)

/-- **Returning `&x` shares `x`, and the snapshot holds its bytes**:
every return to the environment of `&x` from a memory where `x` (at 16,
holding `7`) is not shared has `7` at 16 in its snapshot. A snapshot of
the memory before the sharing closure would constrain nothing there. -/
theorem return_addr_snapshot (L : Linked) (E : EnvSpec) (log : List Event) (a : Act) (r : Option AbiVal)
    (sn : Snapshot) (s' : State)
    (h : Step L E log (.ret (.ptr (.blk 0 0 .whole)) .stop a [] mP) (some (.retOut r sn)) s') : sn 16 = some 7 := by
  cases h with
  | retOutMem _ _ hv => cases hv
  | retOut _ _ hr hc hrs hsn =>
    obtain ⟨blk, hb, hcont, ha, hal, ho, hs, hsh⟩ := closure_keeps hc (toAbiRet_keeps hr keeps_mP)
    obtain ⟨v, hv, hw⟩ := hsn 16 0 blk 16 ⟨hrs.blocks_live hb hal (by simp [ha]), hal, ho, hsh, ha, Nat.le_refl _, by rw [hs]; decide⟩
    rw [hv, hw 7 (by rw [hcont]; rfl)]

/-- The memory after the return of `&x`: `x` exposed (the conversion to
an address, `ToAbi.ptr`), then shared (the sharing closure). -/
def mP1 : Mem := mP.update 0 { pBlk with exposed := true }

def mP2 : Mem := mP1.update 0 { { pBlk with exposed := true } with exposed := true, shared := true }

/-- `x`'s bytes, and nothing elsewhere. -/
def snapP : Snapshot := fun y => if 16 ≤ y ∧ y < 20 then some (if y = 16 then 7 else 0) else none

theorem snapOK_mP2 : mP2.SnapOK snapP := by
  rintro y b blk base ⟨hb, -, -, -, had, hge, hlt⟩
  by_cases hb0 : b = 0
  · subst hb0
    simp only [mP2, Mem.update, ite_true, Option.some.injEq] at hb
    subst hb
    simp only [pBlk, Option.some.injEq] at had hlt
    subst had
    have : y = 16 ∨ y = 17 ∨ y = 18 ∨ y = 19 := by omega
    rcases this with rfl | rfl | rfl | rfl <;>
      exact ⟨_, rfl, fun w hw => by simp [intByte, pBlk] at hw; simp [hw]⟩
  · simp [mP2, mP1, mP, Mem.update, hb0] at hb

/-- `mP2` has no shared fragment, so its resolution is itself. -/
theorem mP2_resolved : mP2.SharedResolved :=
  Mem.sharedResolved_of_noFrag fun p ⟨a, b, blk, base, i, ⟨hb, _⟩, hc⟩ => by
    have hpc : ∀ j, pBlk.contents j ≠ .frag p i := by
      intro j; rcases j with _ | _ | _ | _ | j <;> simp [pBlk]
    by_cases hb0 : b = 0
    · subst hb0
      simp only [mP2, Mem.update, ite_true, Option.some.injEq] at hb
      subst hb
      exact hpc _ hc
    · simp [mP2, mP1, mP, Mem.update, hb0] at hb

/-- **Returning `&x` is possible, and shares `x`**: with a pointer result
type, the return gives the environment `16`, `x`'s address, and the
snapshot `snapP` of `x`'s bytes, and leaves `x` shared. -/
theorem return_addr_step (L : Linked) (E : EnvSpec) (log : List Event) (a : Act) {q : LeanCFrontend.Ast.QualType}
    (ha : a.fn.type.ret.ty.nonAtomic = .pointer q) (hd : a.resDest = none) :
    Step L E log (.ret (.ptr (.blk 0 0 .whole)) .stop a [] mP) (some (.retOut (some (.mk 64 (BitVec.ofNat 64 (16 + 0)))) snapP))
      (.wait [] mP2.recordRet) := by
  have hT : ToAbiRet L (L.comps a.unit) (L.enums a.unit) mP a.fn.type.ret.ty.nonAtomic (.ptr (.blk 0 0 .whole)) mP1
      (some (.mk 64 (BitVec.ofNat 64 (16 + 0)))) := by
    rw [ha]
    exact .val (.ptr ⟨pBlk, rfl, rfl⟩ (.blk (blk := pBlk) rfl (Nat.zero_le _) (.mk (.known rfl rfl rfl) rfl)))
  have hb1 : mP1.blocks 0 = some { pBlk with exposed := true } := by simp [mP1, Mem.update]
  have hE : (mP1.freeAll Cont.stop.scopes).ExposeClosure [.ptr (.blk 0 0 .whole)] mP2 :=
    .step (.mk ⟨⟨_, hb1, rfl⟩, .inr (.inl ⟨_, List.mem_singleton_self _, .inl ⟨0, _, rfl⟩⟩)⟩ hb1 rfl
      (.mk (.known hb1 rfl rfl) hb1))
      (.done fun b blk _ hb => by
        by_cases hb0 : b = 0
        · subst hb0; simp only [Mem.update, ite_true, Option.some.injEq] at hb; subst hb; rfl
        · simp [mP1, mP, Mem.update, hb0, Cont.scopes, Mem.freeAll] at hb)
  exact .retOut (fun _ _ _ _ _ h => by cases h) hd hT hE (.done mP2_resolved) snapOK_mP2

/-! ## The snapshot is taken after the activation's objects die

`unsigned char g = 3; void f(void) { unsigned char x = 7; remember(&x);
return; }`, as a synthetic return state: `g` (block 0, at 16) shared,
`x` (block 1, at 32) shared by the earlier call, and a shared byte
(block 2, at 48) holding the first fragment of `&x`. -/

def gBlk : Block :=
  { size := 1, align := 1, contents := fun _ => .int 3, alive := true, addr := some 16, exposed := true,
    born := 0, died := none, shared := true, kind := .object true, owner := .unit, ty := declTy ucQ }

def xLBlk : Block :=
  { size := 1, align := 1, contents := fun _ => .int 7, alive := true, addr := some 32, exposed := true,
    born := 1, died := none, shared := true, kind := .object true, owner := .unit, ty := declTy ucQ }

def pfBlk : Block :=
  { size := 1, align := 1, contents := fun _ => .frag (.blk 1 0 .whole) 0, alive := true, addr := some 48,
    exposed := true, born := 0, died := none, shared := true, kind := .object true, owner := .unit, ty := declTy ucQ }

def mL : Mem :=
  { blocks := fun b => if b = 0 then some gBlk else if b = 1 then some xLBlk else if b = 2 then some pfBlk else none,
    next := 3, clock := 2, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- `g`'s byte; nothing at `x`'s old address; for the fragment of the
now dangling `&x`, the byte of `x`'s recorded address, `0x20`
(`Mem.intByte`, `Mem.fragAddr`, the indeterminate-read fix's C2). -/
def snapL : Snapshot := fun y => if y = 16 then some 3 else if y = 48 then some 0x20 else none

/-- As `snapL`, with `0xAB`, not `x`'s address's `0x20`, for the fragment. -/
def snapL' : Snapshot := fun y => if y = 16 then some 3 else if y = 48 then some 0xAB else none

theorem snapOK_mL_freed : (mL.free 1 xLBlk).SnapOK snapL := by
  rintro y b blk base ⟨hb, hal, -, -, had, hge, hlt⟩
  simp only [Mem.free, Mem.update, mL] at hb
  by_cases h1 : b = 1
  · subst h1; simp only [ite_true, Option.some.injEq] at hb; subst hb; simp at hal
  · simp only [h1, ite_false] at hb
    split at hb
    · cases hb; simp only [gBlk, Option.some.injEq] at had hlt; subst had
      obtain rfl : y = 16 := by omega
      exact ⟨_, rfl, fun w hw => by simp [gBlk, intByte] at hw; simp [hw]⟩
    · split at hb
      · cases hb; simp only [pfBlk, Option.some.injEq] at had hlt; subst had
        obtain rfl : y = 48 := by omega
        refine ⟨_, rfl, fun w hw => ?_⟩
        simp [pfBlk, intByte, norm, fragAddr, Mem.free, Mem.update, mL, xLBlk] at hw
        rw [← hw]; decide
      · cases hb

/-- **The snapshot keeps a dead pointee's address byte**: a byte other
than `0x20` for the fragment of `&x` after `x` dies is no snapshot of the
memory (C17 6.2.6.1p4: the shared byte was copied from `&x` while `x`
lived, and keeps its value; the indeterminate-read fix's C2). -/
theorem snapOK_mL_freed_other : ¬ (mL.free 1 xLBlk).SnapOK snapL' := by
  intro h
  obtain ⟨v, hv, hw⟩ := h 48 2 pfBlk 48 ⟨by simp [Mem.free, Mem.update, mL], rfl, rfl, rfl, rfl, by decide, by decide⟩
  simp only [snapL'] at hv
  cases hv
  have := hw 0x20 (by simp [pfBlk, intByte, norm, fragAddr, Mem.free, Mem.update, mL, xLBlk]; decide)
  revert this; decide

/-- Every block of `mL` after `x` dies has an address, so its shared
fragments are resolved. -/
theorem mL_freed_resolved : (mL.free 1 xLBlk).SharedResolved := by
  intro p _ b off _ blk _ hb
  simp only [Mem.free, Mem.update, mL] at hb
  by_cases h1 : b = 1
  · subst h1; simp only [ite_true, Option.some.injEq] at hb; subst hb; rfl
  · simp only [h1, ite_false] at hb
    by_cases h0 : b = 0
    · subst h0; simp only [ite_true, Option.some.injEq] at hb; subst hb; rfl
    · by_cases h2 : b = 2
      · subst h2; simp only [h0, ite_false, ite_true, Option.some.injEq] at hb; subst hb; rfl
      · simp [h0, h2] at hb

theorem mL_free_shared {b blk} (hb : (mL.free 1 xLBlk).blocks b = some blk) : blk.shared = true := by
  simp only [Mem.free, Mem.update, mL] at hb
  by_cases h1 : b = 1
  · subst h1; simp only [ite_true, Option.some.injEq] at hb; subst hb; rfl
  · simp only [h1, ite_false] at hb
    by_cases h0 : b = 0
    · subst h0; simp only [ite_true, Option.some.injEq] at hb; subst hb; rfl
    · by_cases h2 : b = 2
      · subst h2; simp only [h0, ite_false, ite_true, Option.some.injEq] at hb; subst hb; rfl
      · simp [h0, h2] at hb

/-- **A local shared by an earlier call dies before the snapshot**: the
return of `f` (a `void`-typed result here, the point being the scope)
frees `x`, then takes the snapshot, which need not hold `x`'s byte,
while it holds `g`'s, and gives the dangling fragment the byte of `x`'s
recorded address (`snapOK_mL_freed_other`). -/
theorem return_after_free (L : Linked) (E : EnvSpec) (log : List Event) (a : Act)
    (ha : a.fn.type.ret.ty.nonAtomic = .void) (hd : a.resDest = none) :
    Step L E log (.ret .void (.endBlock [1] .stop) a [] mL) (some (.retOut none snapL))
      (.wait [] (mL.free 1 xLBlk).recordRet) := by
  have hT : ToAbiRet L (L.comps a.unit) (L.enums a.unit) mL a.fn.type.ret.ty.nonAtomic .void mL none := by
    rw [ha]; exact .void
  have hfree : mL.freeAll (Cont.endBlock [1] .stop).scopes = mL.free 1 xLBlk := rfl
  have hE : (mL.freeAll (Cont.endBlock [1] .stop).scopes).ExposeClosure [.void] (mL.free 1 xLBlk) := by
    rw [hfree]
    exact .done fun b blk _ hb => mL_free_shared hb
  exact .retOut (fun _ _ _ _ _ h => by cases h) hd hT hE (.done mL_freed_resolved) snapOK_mL_freed

/-- The memory after converting `&x` (already exposed) to an address: the
same as `mL`. -/
theorem mL_expose_x : mL.update 1 { xLBlk with exposed := true } = mL := by
  simp only [Mem.update, mL]
  congr 1
  funext b
  by_cases h : b = 1
  · subst h; rfl
  · simp [h]

/-- **Returning the address of an automatic object converts it before
the object dies, and snapshots after**: `unsigned char *f(void) {
unsigned char x = 7; remember(&x); return &x; }`, as a synthetic return
state over `mL`. The ABI result is `x`'s old address `32` (C17
6.8.6.4p3 evaluates `&x` while `x` is alive), the wait memory has `x`
dead, and the snapshot `snapL` omits `x`'s old byte (6.2.4p2: the
pointer's value is then indeterminate). -/
theorem return_local_addr (L : Linked) (E : EnvSpec) (log : List Event) (a : Act) {q : LeanCFrontend.Ast.QualType}
    (ha : a.fn.type.ret.ty.nonAtomic = .pointer q) (hd : a.resDest = none) :
    Step L E log (.ret (.ptr (.blk 1 0 .whole)) (.endBlock [1] .stop) a [] mL)
      (some (.retOut (some (.mk 64 (BitVec.ofNat 64 (32 + 0)))) snapL)) (.wait [] (mL.free 1 xLBlk).recordRet) ∧
      (mL.free 1 xLBlk).blocks 1 = some { xLBlk with alive := false, died := some mL.clock } := by
  refine ⟨?_, by simp [Mem.free, Mem.update]⟩
  have hT : ToAbiRet L (L.comps a.unit) (L.enums a.unit) mL a.fn.type.ret.ty.nonAtomic (.ptr (.blk 1 0 .whole)) mL
      (some (.mk 64 (BitVec.ofNat 64 (32 + 0)))) := by
    have h0 : ToAbiRet L (L.comps a.unit) (L.enums a.unit) mL (.pointer q) (.ptr (.blk 1 0 .whole))
        (mL.update 1 { xLBlk with exposed := true }) (some (.mk 64 (BitVec.ofNat 64 (32 + 0)))) :=
      .val (.ptr ⟨xLBlk, rfl, rfl⟩ (.blk (blk := xLBlk) rfl (Nat.zero_le _) (.mk (.known rfl rfl rfl) rfl)))
    rw [ha]; rwa [mL_expose_x] at h0
  have hfree : mL.freeAll (Cont.endBlock [1] .stop).scopes = mL.free 1 xLBlk := rfl
  have hE : (mL.freeAll (Cont.endBlock [1] .stop).scopes).ExposeClosure [.ptr (.blk 1 0 .whole)] (mL.free 1 xLBlk) := by
    rw [hfree]
    exact .done fun b blk _ hb => mL_free_shared hb
  exact .retOut (fun _ _ _ _ _ h => by cases h) hd hT hE (.done mL_freed_resolved) snapOK_mL_freed

/-- **A return into an internal caller is never a return to the
environment**, whatever is below it: a callback's helper returning into
the callback (C17 6.5.2.2p5: the result is the call expression's
value) has no `retOut` step. -/
theorem no_retOut_into_internal (L : Linked) (E : EnvSpec) (log : List Event) {v k a e c k' a' stk m r sn s'} :
    ¬ Step L E log (.ret v k a (.internal e c k' a' :: stk) m) (some (.retOut r sn)) s' := by
  intro h
  cases h with
  | retOut hn | retOutMem hn | retOutMemMissing hn => exact hn _ _ _ _ _ rfl

/-- **The same return, as a callback, keeps its caller's objects**:
read block 0 as an automatic `unsigned char y = 3` of a C caller that
passed `&y` to the foreign `g`, which called `f` back. While `g` is
pending, `y`'s activation is suspended and `y` is alive (C17 6.2.4p6),
so `f`'s return to `g` takes the snapshot after `x` dies and with `y`'s
byte, and the return is recorded in `g`'s history. -/
theorem callback_return_after_free (L : Linked) (E : EnvSpec) (log : List Event) (a : Act)
    (ha : a.fn.type.ret.ty.nonAtomic = .void) (hd : a.resDest = none) (g : String) (args : List AbiVal) (hist : List Event)
    (rt : LeanCFrontend.Ast.QualType) (e : RExpr) (c : ExprCont) (k' : Cont) (a' : Act) (stk : List Frame) :
    Step L E log (.ret .void (.endBlock [1] .stop) a (.pending g args hist rt e c k' a' :: stk) mL)
      (some (.retOut none snapL))
      (.wait (.pending g args (hist ++ [.retOut none (Snapshot.restrict snapL (mL.free 1 xLBlk).sharedMask)]) rt e c k' a' :: stk) (mL.free 1 xLBlk).recordRet) := by
  have hT : ToAbiRet L (L.comps a.unit) (L.enums a.unit) mL a.fn.type.ret.ty.nonAtomic .void mL none := by
    rw [ha]; exact .void
  have hfree : mL.freeAll (Cont.endBlock [1] .stop).scopes = mL.free 1 xLBlk := rfl
  have hE : (mL.freeAll (Cont.endBlock [1] .stop).scopes).ExposeClosure [.void] (mL.free 1 xLBlk) := by
    rw [hfree]
    exact .done fun b blk _ hb => mL_free_shared hb
  exact .retOut (fun _ _ _ _ _ h => by cases h) hd hT hE (.done mL_freed_resolved) snapOK_mL_freed

/-- ... and a snapshot without the caller's `y` is none: it may omit the
dead `x`, not `y`'s byte at 16. -/
theorem not_snapOK_callback_omits_caller :
    ¬ (mL.free 1 xLBlk).SnapOK (snapWith snapL 16 none) := fun h => by
  obtain ⟨v, hv, -⟩ := h 16 0 gBlk 16 ⟨by simp [Mem.free, Mem.update, mL], rfl, rfl, rfl, rfl, Nat.le_refl _,
    by decide⟩
  simp [snapWith] at hv

/-! ## Taking the snapshot reveals nothing -/

theorem toAbi_int_same {T cs es} {m m' : Mem} {t v a} (h : ToAbi T cs es m t v m' a) :
    (∃ z, v = .int z) → m' = m := by
  induction h with
  | int => intro; rfl
  | ptr => rintro ⟨_, h⟩; cases h
  | f32 => intro; rfl
  | f64 => intro; rfl
  | agg => rintro ⟨_, h⟩; cases h
  | enum _ _ _ ih => exact ih

theorem no_expose_mS_aux (z : Int) (b : BlockId) (blk : Block) (hx : (∃ blk, mS.blocks b = some blk ∧ blk.exposed = true) ∨
      (∃ v ∈ [Val.int z], ValReach mS v b) ∨
      ∃ b' blk' i, mS.blocks b' = some blk' ∧ blk'.alive ∧ blk'.shared ∧ i + 8 ≤ blk'.size ∧
        WordReach mS (getBytes blk' i 8) b)
    (hb : mS.blocks b = some blk) (hsh : blk.shared = false) : False := by
      by_cases hb0 : b = 0
      · subst hb0; simp only [mS, ite_true, Option.some.injEq] at hb; subst hb; simp [sBlk] at hsh
      by_cases hb1 : b = 1
      · subst hb1
        rcases hx with ⟨blk', hb', hex⟩ | ⟨v, hv, hr'⟩ | ⟨b', blk', i, hb', -, hsh', hsz, -⟩
        · simp [mS] at hb'; subst hb'; simp [hBlk] at hex
        · simp at hv; subst hv; exact hr'
        · by_cases h0 : b' = 0
          · subst h0; simp only [mS, ite_true, Option.some.injEq] at hb'; subst hb'; simp [sBlk] at hsz
          · by_cases h1 : b' = 1
            · subst h1; simp [mS] at hb'; subst hb'; simp [hBlk] at hsh'
            · simp [mS, h0, h1] at hb'
      · simp [mS, hb0, hb1] at hb

theorem no_expose_mS (z : Int) (b : BlockId) (blk : Block) (hr : Reachable mS [.int z] b)
    (hb : mS.blocks b = some blk) (hsh : blk.shared = false) : False :=
  no_expose_mS_aux z b blk hr.2 hb hsh

/-- `mS` with block 1 placed at `a`. -/
def mSAt (a : Nat) : Mem := mS.update 1 { hBlk with addr := some a }

/-- In `mS`, and in it with block 1 placed, the one shared fragment is
`sBlk`'s, of a pointer to block 1. -/
theorem sharedFrag_mS {m : Mem} (hm : m = mS ∨ ∃ a, m = mSAt a) {p : Ptr} (h : m.SharedFrag p) : p = .blk 1 0 .whole := by
  obtain ⟨x, b, blk, base, i, ⟨hb, -, -, hsh, had, hge, hlt⟩, hc⟩ := h
  have hb' : b = 0 ∧ blk = sBlk := by
    rcases hm with rfl | ⟨a, rfl⟩
    · simp only [mS] at hb
      split at hb
      · cases hb; exact ⟨‹_›, rfl⟩
      · split at hb
        · cases hb; simp [hBlk] at hsh
        · cases hb
    · simp only [mSAt, Mem.update, mS] at hb
      split at hb
      · cases hb; simp [hBlk] at hsh
      · split at hb
        · cases hb; exact ⟨‹_›, rfl⟩
        · cases hb
  obtain ⟨rfl, rfl⟩ := hb'
  simp only [sBlk, Option.some.injEq] at had hlt
  subst had
  have : x - 16 < 4 := by omega
  rcases (show x - 16 = 0 ∨ x - 16 = 1 ∨ x - 16 = 2 ∨ x - 16 = 3 by omega) with e | e | e | e <;>
    rw [e] at hc <;> simp [sBlk] at hc
  exact hc.1.symm

/-- **`mS` is not resolved**: its shared fragment points into block 1,
live and with no address (#1132). -/
theorem mS_not_resolved : ¬ mS.SharedResolved := fun h => by
  have := h (.blk 1 0 .whole) ⟨18, 0, sBlk, 16, 0, sharedAt_mS_mk (by decide) (by decide), rfl⟩ 1 0 .whole hBlk rfl rfl
  simp [hBlk] at this

/-- With block 1 placed, `mS`'s shared fragment is resolved. -/
theorem mSAt_resolved (a : Nat) : (mSAt a).SharedResolved := by
  intro p hp b off _ blk hq hb
  rw [sharedFrag_mS (.inr ⟨a, rfl⟩) hp] at hq
  cases hq
  simp [mSAt, Mem.update] at hb; subst hb; rfl

/-- **Returning an integer from `mS` places block 1 and nothing more**
(#1132): block 1, whose pointer's first fragment is a shared byte of
`sBlk`, is given an address the return's resolution chooses
(`RevealShared.live`), still unexposed and unshared (four bytes are no
whole pointer, so nothing is reachable through them), so that the
snapshot's byte is that address's. -/
theorem int_return_places (L : Linked) (E : EnvSpec) (log : List Event) (a : Act) (z : Int)
    (r : Option AbiVal) (sn : Snapshot) (s' : State)
    (h : Step L E log (.ret (.int z) .stop a [] mS) (some (.retOut r sn)) s') :
    ∃ x, ValidAddr mS 1 hBlk x ∧ s' = .wait [] (mSAt x).recordRet := by
  cases h with
  | retOutMem _ _ hv => cases hv
  | retOut _ _ hr hc hrs _ =>
    have hm₁ : ∀ cs es t m₁ r', ToAbiRet L cs es mS t (.int z) m₁ r' → m₁ = mS := by
      intro cs es t m₁ r' h'
      cases h' with
      | void => rfl
      | val ha => exact toAbi_int_same ha ⟨_, rfl⟩
    rw [hm₁ _ _ _ _ _ hr] at hc
    cases hc with
    | step hs _ =>
      cases hs with
      | mk hreach hb hsh _ => exact (no_expose_mS z _ _ hreach hb hsh).elim
    | done _ =>
      have e : mS.freeAll Cont.stop.scopes = mS := rfl
      rw [e] at hrs
      cases hrs with
      | done hR => exact absurd hR mS_not_resolved
      | step hf hd _ =>
        rw [sharedFrag_mS (.inl rfl) hf] at hd
        cases hd with
        | known hb hal => simp [mS] at hb; subst hb; simp [hBlk] at hal
        | fresh hb hal => simp [mS] at hb; subst hb; simp [hBlk] at hal
        | none hb => simp [mS] at hb
        | other h => exact absurd rfl (h 1 0 .whole)
      | @live _ _ _ _ _ _ _ x hf hq hv hr =>
        rw [sharedFrag_mS (.inl rfl) hf] at hq
        cases hq
        cases hv with
        | known hb _ ha => simp [mS] at hb; subst hb; simp [hBlk] at ha
        | @fresh blk _ hb _ _ hva =>
          simp [mS] at hb; subst hb
          obtain rfl := hr.eq_of_resolved (mSAt_resolved x)
          exact ⟨x, hva, rfl⟩

/-! ## A callback's return during an external call -/

/-- **A callback's return is recorded, with its snapshot, in the history
of the nearest pending frame**, here an external call's, which the
call's contract reads (`hist`), and the snapshot is of the memory the
environment then has; the history holds it restricted to the addresses
then shared (`Mem.sharedMask`), and the return's mask is recorded in the
memory (`Mem.recordRet`) (for an `asm` block's frame, see
`SemTestsAsm.asm_callback_return`). -/
theorem callback_snapshot_in_hist (L : Linked) (E : EnvSpec) (log : List Event) {v k a f args hist rt e c k' a'
    stk m r sn s'}
    (h : Step L E log (.ret v k a (.pending f args hist rt e c k' a' :: stk) m) (some (.retOut r sn)) s') :
    ∃ m' : Mem, s' = .wait (.pending f args (hist ++ [.retOut r (Snapshot.restrict sn m'.sharedMask)]) rt e c k' a' :: stk) m'.recordRet ∧ m'.SnapOK sn := by
  cases h with
  | retOut _ _ _ _ _ hsn | retOutMem _ _ _ _ _ _ _ _ _ _ _ hsn | retOutMemMissing _ _ _ _ hsn => exact ⟨_, rfl, hsn⟩

/-- **A callback's return while a nested external call is pending is
recorded for that call only**: a callback of the outer call `g`, through
an internal call, calls `f`; while `f` is pending, its callback's return
is recorded in `f`'s history and `g`'s is unchanged. So `g`'s history
holds its own responses and the events of its callbacks and the
internal functions they call (`recordEv` walks past internal frames),
but not the events recorded for an external call or `asm` block nested
in them while it is pending: it is not a suffix of the trace. -/
theorem nested_call_own_hist (f g : String) (args args' : List AbiVal) (hf hg : List Event) (rt rt' : LeanCFrontend.Ast.QualType)
    (e e₀ e' : RExpr) (c c₀ c' : ExprCont) (k k₀ k' : Cont) (a a₀ a' : Act) (r : Option AbiVal) (sn : Snapshot) :
    recordEv [.pending f args hf rt e c k a, .internal e₀ c₀ k₀ a₀, .pending g args' hg rt' e' c' k' a']
        (.retOut r sn) =
      [.pending f args (hf ++ [.retOut r sn]) rt e c k a, .internal e₀ c₀ k₀ a₀,
        .pending g args' hg rt' e' c' k' a'] := rfl

/-- **The closed semantics forwards a callback's return**, with its
snapshot, to an external call at the head of the stack (`exit`
included, as during the `atexit` handlers): the event is in the trace,
and in that call's history (`callback_snapshot_in_hist`; for either
kind of frame, `closed_callback_retOut_any`). -/
theorem closed_callback_retOut (L : Linked) (E : EnvSpec) (log : List Event) {v k a f args hist rt e c k' a'
    stk m r sn s'}
    (h : Step L E log (.ret v k a (.pending f args hist rt e c k' a' :: stk) m) (some (.retOut r sn)) s') :
    CStep L E (.run (.ret v k a (.pending f args hist rt e c k' a' :: stk) m) log) (some (.retOut r sn))
      (.run s' (log ++ [.retOut r sn])) := by
  obtain ⟨m', rfl, -⟩ := callback_snapshot_in_hist L E log h
  exact .step h (fun h' => by cases h') (fun _ _ _ _ _ _ h => by cases h)
    (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ h' => by cases h')
    (fun _ _ _ _ h' => by cases h')

/-- **The closed semantics forwards every callback's return**, with its
snapshot, whatever frame it resumes: a pending external call or a
pending `asm` block (the snapshot then goes to the block's history),
since the resumed wait stack is never empty. -/
theorem closed_callback_retOut_any (L : Linked) (E : EnvSpec) (log : List Event) {v k a fr stk m r sn s'}
    (h : Step L E log (.ret v k a (fr :: stk) m) (some (.retOut r sn)) s') :
    CStep L E (.run (.ret v k a (fr :: stk) m) log) (some (.retOut r sn)) (.run s' (log ++ [.retOut r sn])) := by
  cases h with
  | retOut hn hd hT hE hrs hsn =>
    exact .step (.retOut hn hd hT hE hrs hsn) (fun h' => by cases h') (fun _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ h' => by cases fr <;> simp [recordEv] at h')
      (fun _ _ _ _ h' => by cases h')
  | retOutMem hn h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ hrs h₁₀ =>
    exact .step (.retOutMem hn h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ hrs h₁₀) (fun h' => by cases h') (fun _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ h' => by cases fr <;> simp [recordEv] at h')
      (fun _ _ _ _ h' => by cases h')
  | retOutMemMissing hn h₁ h₂ hrs h₃ =>
    exact .step (.retOutMemMissing hn h₁ h₂ hrs h₃) (fun h' => by cases h') (fun _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ h' => by cases fr <;> simp [recordEv] at h')
      (fun _ _ _ _ h' => by cases h')

/-! ## The closed return from `main` -/

/-- **The return from `main` is no return event in the closed
semantics** (it calls `exit`, `CStep.mainRet`), whatever its snapshot. -/
theorem closed_main_no_retOut (L : Linked) (E : EnvSpec) (log : List Event) {v k a m₀ r sn s'} :
    ¬ CStep L E (.run (.ret v k a [] m₀) log) (some (.retOut r sn)) s' := by
  intro h
  cases h with
  | step hs _ _ _ hf =>
    cases hs with
    | retOut | retOutMem | retOutMemMissing => exact hf _ _ _ rfl rfl

/-! ## The projected history (#699)

A contract sees the trace through `Mem.histView`: a past return's
snapshot restricted to the addresses that return shared (its mask in
`Mem.retMasks`, recorded by `Step.retOut`). A snapshot may hold any byte
where no live shared object is (`snapOK_elsewhere_any`); the contract
does not see such a byte. -/

/-- A past return's snapshot: the shared byte at 96 is 0, and 5 at the
private address 32. -/
def snapPriv : Snapshot := fun a => if a = 96 then some 0 else if a = 32 then some 5 else none

/-- A memory whose one recorded return shared only 96. -/
def mMask : Mem := { Mem.empty with retMasks := [fun a => a = 96] }

def logPriv : List Event := [.callIn 64 [] [] 0 0, .retOut none snapPriv]

/-- **Each return's snapshot is restricted to its mask**: the call in is
kept, the return's snapshot keeps 96 and drops 32. -/
theorem histView_restricts :
    mMask.histView logPriv = [.callIn 64 [] [] 0 0, .retOut none (fun a => if a = 96 then some 0 else none)] := by
  simp only [Mem.histView, mMask, logPriv, histViewOf]
  congr 3
  funext a
  by_cases h : a = 96 <;> simp [Snapshot.restrict, snapPriv, h]

/-- A top-level caller that calls in only once a past return showed
`byte` at `a`. -/
def peekE (a : Nat) (byte : BitVec 8) : EnvSpec :=
  { topLevel := fun log _ _ _ => ∃ r s, Event.retOut r s ∈ log ∧ s a = some byte }

/-- **A past private byte is unseen**: the contract that waits for the
5 at 32 refuses the call in, though the trace's snapshot holds it. -/
theorem private_past_byte_unseen (L : Linked) :
    ¬ ContractOK L (peekE 32 5) logPriv mMask [] (.callIn 64 [] [] 0 0) := by
  simp [ContractOK, peekE, histView_restricts]

/-- ... and a shared one is seen: the contract that waits for the 0 at
96 allows it. -/
theorem shared_past_byte_seen (L : Linked) : ContractOK L (peekE 96 0) logPriv mMask [] (.callIn 64 [] [] 0 0) := by
  simp only [ContractOK, peekE, histView_restricts]
  exact ⟨none, fun a => if a = 96 then some 0 else none, by simp, rfl⟩

/-- A return with no recorded mask is seen with no bytes. -/
theorem histView_no_mask : Mem.empty.histView logPriv = [.callIn 64 [] [] 0 0, .retOut none (fun _ => none)] := by
  simp [Mem.histView, Mem.empty, logPriv, histViewOf]

/-- **No startup memory has a mask** (`InitMem.retMasks`). -/
theorem initMem_no_mask (L : Linked) (m : Mem) (h : InitMem L m) : m.retMasks = [] := h.retMasks

/-- ... so `mMask`, which has one, is no startup memory. -/
theorem initMem_not_mMask (L : Linked) : ¬ InitMem L mMask := fun h => by
  have := initMem_no_mask L _ h; simp [mMask] at this

/-- **Each return is seen through its own mask**: two returns, the first
sharing only 96 and the second only 32, each keep their own shared byte
and lose the other. -/
theorem histView_two_masks :
    histViewOf [fun a => a = 96, fun a => a = 32] [.retOut none snapPriv, .retOut none snapPriv] =
      [.retOut none (fun a => if a = 96 then some 0 else none), .retOut none (fun a => if a = 32 then some 5 else none)] := by
  simp only [histViewOf, List.cons.injEq, Event.retOut.injEq, true_and, and_true]
  constructor <;> funext a <;> by_cases h : a = 96 <;> by_cases h' : a = 32 <;> simp_all [Snapshot.restrict, snapPriv]

end VerifiedCC.C.SemTestsSnap
