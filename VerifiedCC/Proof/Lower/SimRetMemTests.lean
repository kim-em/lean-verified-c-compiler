/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SimRetMem
import VerifiedCC.C.SemTestsRetMemRefused

/-!
# Tests: the last window of a return of a result in memory

A synthetic return state built on the fixture `mB` of
`SemTestsRetMemRefused` (the activation `aS` of `SemTestsRetMem`,
returning 24 zero bytes into the environment's object at 4096, with a
shared pointer byte whose block `small` can be placed), at the last
window of the simulation (`RetWin.ret`): C holds the aggregate
`.ret (.agg bs24)` in `mB`, before its store, and `Lc` holds the
object's address `.ret (.ptr (.blk 1 0 .whole))` in `mS`, the memory
after the store; `Lc`'s exposure, at its return, is the identity. The premises are
satisfiable; the transition is checked apart from the re-establishment
of `InvAt` (whole-invariant tests of an admitted unit: Quake Q5 PR 4b).

* `mS_expose`, `mS_expose_at`: the moved exposure there
  (`retMem_expose`): `Lc`'s exposure of the stored bytes at its return
  (`Cfg.RetExpose`) is C's (`ExposeFrags`);
* `lc_retOut`: `Lc` has a return to the environment there, exposing the
  stored bytes (`mS_expose.2 (exposeFrags_bs24 _)`, the identity on
  these fragment-free bytes), converting the address, completing the closure and
  resolving the shared byte.
* `retMem_lastWindow`: every step of `Lc` there is classified by
  `retMemRet_step`: either a silent refusal of the target, with no C
  step (the simulation matches it by `reach_refused`, leaving C where it
  is; on `mB` it does not occur, since the exposure witness
  `mS_expose.2 (exposeFrags_bs24 _)`, `lc_toAbiRet`, `lc_closure` and
  `lc_reveal` give the full success at the memory itself that
  `Lc.Step.retOutRefused` denies), or an undefined step matched by C's
  (`retOutMemShareUB`; nor does it occur, since the exposure witness and
  `lc_toAbiRet` alone give the preparation `Lc.Step.retOutUB` denies),
  or a return to the environment matched by C's `retOutMem` with the
  same event and memories equal up to the external definitions.
* `retMem_lastWindow_retOut`: so `Lc`'s return to the environment and
  C's `retOutMem`, with the same event.

On fixtures of their own (#1607):
* `frag_lastWindow`, `frag_lc_retOut`, `frag_lastWindow_retOut`: with a
  fragment of the live, unexposed `ptee` stored at offset 8 of the
  result object, `Lc` returns to the environment at the last window,
  and every such return leaves `ptee` exposed in `Lc`'s waiting memory
  and in that of the C step it is matched with;
* `lost_lc_refused`, `lost_lc_not_wrong`: with a fragment of the dead
  `lost`, which no address fits, `Lc`'s return fails during its
  preparation, at the moved exposure (`bsL_no_expose`), while at a choice
  of addresses the preparation and the closure hold, so `Lc` refuses
  silently, and no step goes wrong;
* `past_no_prep`, `past_lc_wrong`, `past_lastWindow`: after the store of
  `bsPast`, no choice of addresses gives `Lc`'s preparation, so `Lc`
  goes wrong (`Lc.Step.retOutUB`), and `retMemRet_step` matches that
  step with C's `retOutMemShareUB`.
-/

namespace VerifiedCC.Proof.Lower.SimRetMemTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.C.Mem
open VerifiedCC.C.SemTestsRetMem VerifiedCC.C.SemTestsRetMemRefused

/-- `Lc`'s memory at the last window: `mB` after the store. -/
abbrev mS : C.Mem := mB.update 1 bufStored

/-- The result object's address. -/
abbrev pRes : C.Ptr := .blk 1 0 .whole

/-- `Lc`'s conversion of the result object's address. -/
theorem lc_toAbiRet : Cfg.ToAbiRet mS (some .ptr) (.ptr pRes) (mS.update 1 { bufStored with exposed := true })
    (some (.mk 64 (BitVec.ofNat 64 (4096 + 0)))) := by
  cases toAbi_at (q := aS.fn.type.ret) (stored_blocks1 mB) rfl rfl with
  | ptr h1 h2 => exact .val (.ptr h1 h2)

/-- Every reachable (so alive) block there is already shared: `Lc`'s
closure, rooted at the address, is done. -/
theorem lc_closure : ((mS.update 1 { bufStored with exposed := true }).freeAll Lc.Cont.stop.scopes).ExposeClosure
    [.ptr pRes] (mS.update 1 { bufStored with exposed := true }) :=
  likeR_expose_done (likeR_stored likeR_mB) rfl _

/-- The resolution places `small` at `0x3004`. -/
theorem lc_reveal : (mS.update 1 { bufStored with exposed := true }).RevealShared
    (C.SemTestsRetMemRefused.memD (some bufStored) { smallH with addr := some 0x3004 }) := by
  rw [stored_eq]; exact small_reveal rfl rfl rfl ⟨rfl, bufStored_noFrag⟩

theorem lc_snap : (C.SemTestsRetMemRefused.memD (some bufStored) { smallH with addr := some 0x3004 }).SnapOK snapB := by
  refine snapB_ok (memD_likeR fun _ h => by cases h; exact ⟨rfl, bufStored_noFrag⟩) rfl rfl rfl fun i => ?_
  by_cases hi : i < 24
  · left
    simp only [bufStored, bs24, C.Mem.setBytes, Nat.zero_le, true_and, List.length_replicate, Nat.zero_add, hi,
      ↓reduceIte, Nat.sub_zero, List.getD_eq_getElem?_getD, List.getElem?_replicate, Option.getD_some]
  · right; simp [bufStored, bs24, C.Mem.setBytes, bufBlk, hi]

/-- The moved exposure at the last window (`retMem_expose`): `Lc`'s
exposure of the 24 stored bytes at its return of the address is C's. -/
theorem mS_expose :
    (∀ {M}, Cfg.RetExpose (some 24) mS (.ptr pRes) M → mS.ExposeFrags bs24 (M.withExt mS.extCalls)) ∧
      (∀ {M}, mS.ExposeFrags bs24 M → Cfg.RetExpose (some 24) mS (.ptr pRes) (M.withExt mS.extCalls)) :=
  retMem_expose (store_bs24 (m := mB) rfl) (by decide) (MemEq.refl _)

/-- `mS_expose` at any choice of addresses. -/
theorem mS_expose_at (f : C.BlockId → Option Nat) {M} (h : (mS.withAddrs f).ExposeFrags bs24 M) :
    Cfg.RetExpose (some 24) (mS.withAddrs f) (.ptr pRes) (M.withExt mS.extCalls) :=
  (retMem_expose_at f (store_bs24 (m := mB) rfl) (by decide) (MemEq.refl _)).2 h

/-- **`Lc` returns to the environment at the last window**, for any
activation whose signature returns a pointer and that records the
24-byte result in memory (`Lc.Func.resBytes`) and that has no pending
result object (`Lc.Act.tmps`): its exposure of the stored bytes, which
hold no pointer fragment, changes nothing. -/
theorem lc_retOut {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {a' : Lc.Act}
    (hsig : a'.fn.sig.ret = some .ptr) (htm : a'.tmps = []) (hrb : a'.fn.resBytes = some 24) :
    ∃ r s t', Lc.Step us E log (.ret (.ptr pRes) .stop a' [] mS) (some (.retOut r s)) t' :=
  ⟨_, _, _, .retOut_nil htm (fun _ _ _ _ h => nomatch h)
    ⟨mS, by rw [hrb]; exact mS_expose.2 (exposeFrags_bs24 _), by rw [hsig]; exact lc_toAbiRet⟩
    lc_closure lc_reveal lc_snap⟩

/-- **Every step of `Lc` at the last window of the return is classified**,
from `mB` before the store: either a silent refusal of the target (no C
step is claimed), or an undefined step of `Lc` matched by C's, or a
return to the environment, matched by a C step with the same label. -/
theorem retMem_lastWindow {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {a' : Lc.Act}
    {l : Option C.Event} {t' : Lc.State} (hsig : a'.fn.sig.ret = some .ptr) (htm : a'.tmps = []) (hrb : a'.fn.resBytes = some 24)
    (h : Lc.Step us E log (.ret (.ptr pRes) .stop a' [] mS) l t') :
    (l = none ∧ t' = .refused) ∨ (l = none ∧ t' = .wrong ∧ C.Step LS E log (.ret (.agg bs24) .stop aS [] mB) none .wrong) ∨
      ∃ c', C.Step LS E log (.ret (.agg bs24) .stop aS [] mB) l c' ∧
        ∃ e mC mL', c' = .wait (C.recordEv [] e) mC ∧ t' = .wait (Lc.recordEv [] e) mL' ∧ MemEq mC mL' := by
  rcases retMemRet_step (L := LS) (k := .stop) (stk := []) (stk' := [])
    (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) rfl objSize_t (by decide) objAlign_t padStore_bs24
    (store_bs24 (m := mB) rfl) hsig htm hrb rfl mS_expose.1 (fun f _ h => mS_expose_at f h) h with
    h | h | ⟨_, _, _, _, m₄, _, _, rfl, -, rfl, -, -, -, -, hc⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨_, hc, _, _, _, rfl, rfl, memEq_withExt m₄.recordRet _⟩)

/-- **So `Lc`'s return to the environment and C's `retOutMem`**: `Lc`
returns the address with some event, and C, from the aggregate, returns
with that event too, to a waiting state with the same frames and a
memory equal to `Lc`'s up to the external definitions. -/
theorem retMem_lastWindow_retOut {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {a' : Lc.Act}
    (hsig : a'.fn.sig.ret = some .ptr) (htm : a'.tmps = []) (hrb : a'.fn.resBytes = some 24) :
    ∃ r s t' c', Lc.Step us E log (.ret (.ptr pRes) .stop a' [] mS) (some (.retOut r s)) t' ∧
      C.Step LS E log (.ret (.agg bs24) .stop aS [] mB) (some (.retOut r s)) c' ∧
      ∃ e mC mL', c' = .wait (C.recordEv [] e) mC ∧ t' = .wait (Lc.recordEv [] e) mL' ∧ MemEq mC mL' := by
  obtain ⟨r, s, t', h⟩ := lc_retOut (us := us) (E := E) (log := log) hsig htm hrb
  rcases retMem_lastWindow hsig htm hrb h with ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨c', hc, ht⟩
  · cases ht
  · cases ht
  · exact ⟨r, s, t', c', h, hc, ht⟩

/-! ### A fragment at a nonzero offset of the result object (#1607, item 3)

The same function `s` returns 24 bytes whose byte 8 is fragment 0 of a
pointer to `ptee` (block 4), live, with no address and not exposed. At
the last window, `Lc`'s exposure of the stored bytes (`Cfg.RetExpose`)
exposes `ptee`, and so does C's (`ExposeFrags`) that it matches
(`retMem_expose`): every return to the environment there leaves `ptee`
exposed in both the waiting memory of `Lc` and that of the C step it is
matched with (`retMemRet_step`), and there is such a return. -/

/-- `ptee`: a live 4-byte object of the units, with no address, not
exposed and not shared. -/
def ptee : C.Block :=
  { bufBlk with size := 4, align := 4, addr := none, exposed := false, shared := false, owner := .unit }

/-- The returned bytes: zeros, but for fragment 0 of a pointer to `ptee` at offset 8. -/
def bsO : List C.AByte := List.replicate 8 (.int 0) ++ .frag (.blk 4 0 .whole) 0 :: List.replicate 15 (.int 0)

/-- The memory before the store: the result object (block 1) and `ptee` (block 4). -/
def mO : C.Mem :=
  { C.SemTestsRetMem.mem (fun b => if b = 1 then some bufBlk else if b = 4 then some ptee else none) with next := 5 }

/-- The result object after the store. -/
def bufO : C.Block := C.Mem.setBytes bufBlk 0 bsO

/-- `Lc`'s memory at the last window: `mO` after the store. -/
abbrev mSO : C.Mem := mO.update 1 bufO

theorem padStore_bsO : C.PadStore LS.target (LS.comps aS.unit) (LS.enums aS.unit) aS.fn.type.ret.ty bsO bsO :=
  ⟨C.SemTestsStructAbi.laidOut_flat rfl rfl, rfl, fun i _ _ h1 h2 =>
    .inl ⟨by rw [h1] at h2; exact (Option.some.inj h2).symm, fun hp => absurd hp (t_nopad i)⟩⟩

theorem store_bsO : mO.StoreAgg 24 8 pRes bsO 1 0 mSO :=
  .mk (.blk rfl rfl rfl (by decide) (aligned_buf rfl)) rfl (C.Block.writableBytes_of_constFree rfl rfl 0 24) rfl

/-- Zero bytes before the rest change nothing. -/
theorem exposeFrags_int_pre {m m' : C.Mem} : ∀ (n : Nat) {bs : List C.AByte},
    (m.ExposeFrags (List.replicate n (.int 0) ++ bs) m' ↔ m.ExposeFrags bs m')
  | 0, _ => Iff.rfl
  | n + 1, _ => ⟨fun h => by
      cases h with
      | other _ h => exact (exposeFrags_int_pre n).1 h,
    fun h => .other (fun _ _ h => by cases h) ((exposeFrags_int_pre n).2 h)⟩

/-- Zero bytes alone change nothing. -/
theorem exposeFrags_ints (m : C.Mem) (n : Nat) : m.ExposeFrags (List.replicate n (.int 0)) m := by
  simpa using (exposeFrags_int_pre (m := m) (m' := m) n (bs := [])).2 .nil

/-- **`ptee` is exposed by every exposure of the returned bytes**: the
eight integer bytes change nothing, and the fragment's pointer is to the
live `ptee`, so it converts to an integer (`PtrToInt`), which exposes
it; the rest keeps it exposed. -/
theorem bsO_exposes {M : C.Mem} (h : mSO.ExposeFrags bsO M) : Exp M 4 := by
  rw [bsO, exposeFrags_int_pre] at h
  cases h with
  | fragLive _ hp hr => exact (exp_ptrToInt hp).keep (pk_exposeFrags hr)
  | fragDead hl _ _ => exact absurd (by simp [C.Mem.LivePtr, C.Mem.norm, C.Mem.isAlive, mO, ptee, bufBlk, C.Mem.update, C.SemTestsRetMem.mem]) hl
  | other hne _ => exact absurd rfl (hne _ _)

/-- **Every step of `Lc` at the last window that waits leaves `ptee`
exposed, and so does the C step it is matched with**: `retMemRet_step`
matches it with C's `retOutMem` from the aggregate, and both waiting
memories have the blocks of the C step's chain from its exposure
(`bsO_exposes`). -/
theorem frag_lastWindow {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {a' : Lc.Act}
    {l : Option C.Event} {t' : Lc.State} (hsig : a'.fn.sig.ret = some .ptr) (htm : a'.tmps = []) (hrb : a'.fn.resBytes = some 24)
    (h : Lc.Step us E log (.ret (.ptr pRes) .stop a' [] mSO) l t') :
    ∀ stk mL, t' = .wait stk mL → Exp mL 4 ∧
      ∃ c', C.Step LS E log (.ret (.agg bsO) .stop aS [] mO) l c' ∧ ∃ stk' mC, c' = .wait stk' mC ∧ Exp mC 4 := by
  have hex := retMem_expose store_bsO (by decide) (MemEq.refl _)
  have hexf := fun f {M} (h : (mSO.withAddrs f).ExposeFrags bsO M) =>
    (retMem_expose_at f store_bsO (by decide) (MemEq.refl _)).2 h
  rcases retMemRet_step (L := LS) (k := .stop) (stk := []) (stk' := [])
    (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) rfl objSize_t (by decide) objAlign_t padStore_bsO
    store_bsO hsig htm hrb rfl hex.1 hexf h with
    ⟨-, rfl⟩ | ⟨-, rfl, -⟩ | ⟨_, _, m₁, m₃, m₄, _, mX, rfl, -, rfl, hef, hto, hcl, hrs, hc⟩
  · rintro _ _ ⟨⟩
  · rintro _ _ ⟨⟩
  · rintro _ _ ⟨⟩
    have h₁ : Exp (m₁.withExt mX.extCalls) 4 := by
      cases hto with
      | ptr _ hp => exact (bsO_exposes hef).keep (pk_ptrToInt hp)
    have h₄ : Exp (m₄.withExt mX.extCalls) 4 :=
      ((h₁.keep (pk_freeAll _ _)).keep (pk_exposeClosure hcl)).keep (pk_revealShared hrs)
    exact ⟨h₄, _, hc, _, _, rfl, h₄⟩

/-- `mSO` with `ptee` at 8192 and exposed, by the exposure of the returned bytes. -/
def mSO' : C.Mem :=
  (mSO.update 4 { ptee with addr := some 8192 }).update 4 { ptee with addr := some 8192, exposed := true }

/-- `mSO'` after the conversion of the result object's address (already
at 4096 and exposed) and the sharing of `ptee`. -/
def mSO₃ : C.Mem :=
  (mSO'.update 1 { bufO with exposed := true }).update 4 { ptee with addr := some 8192, exposed := true, shared := true }

theorem mSO_placement : C.Mem.Placement mSO (fun b => if b = 1 then 4096 else 8192) := by
  refine C.Mem.placement_of_bounded ⟨?_, ?_, by simp [mO, C.SemTestsRetMem.mem, C.Mem.update]⟩ ?_
  · intro b blk h
    rcases b with _ | _ | _ | _ | _ | b <;> simp [mO, C.SemTestsRetMem.mem, C.Mem.update] at h <;> subst h <;>
      simp [bufO, ptee, bufBlk, C.Mem.setBytes, C.Block.Fits, C.Mem.addrBound]
  · intro b b' blk blk' hne h h' _ _
    rcases b with _ | _ | _ | _ | _ | b <;> rcases b' with _ | _ | _ | _ | _ | b' <;>
      simp [mO, C.SemTestsRetMem.mem, C.Mem.update] at h h' hne <;> subst h <;> subst h' <;>
      simp [bufO, ptee, bufBlk, C.Mem.setBytes]
  · intro b blk h
    rcases b with _ | _ | _ | _ | _ | b <;> simp [mO, C.SemTestsRetMem.mem, C.Mem.update] at h <;> subst h <;>
      simp [bufO, ptee, bufBlk, C.Mem.setBytes, C.Mem.addrBound]

/-- The exposure of the returned bytes reveals `ptee` at 8192 and exposes it. -/
theorem expose_bsO : mSO.ExposeFrags bsO mSO' := by
  rw [bsO, exposeFrags_int_pre]
  have hb : mSO.blocks 4 = some ptee := rfl
  refine .fragLive (m₁ := mSO') (v := BitVec.ofNat 64 (8192 + 0))
    (by simp [C.Mem.LivePtr, C.Mem.norm, C.Mem.isAlive, mO, C.SemTestsRetMem.mem, C.Mem.update, ptee, bufBlk]) ?_ ?_
  · change mSO.PtrToInt (.blk 4 0 .whole) mSO' _
    refine .blk (blk := ptee) hb (Nat.zero_le _)
      (.mk (m' := mSO.update 4 { ptee with addr := some 8192 }) (blk := { ptee with addr := some 8192 })
        (.fresh (blk := ptee) (a := 8192) hb rfl rfl ?_) (by simp [C.Mem.update]))
    refine ⟨by decide, by decide, by simp [ptee, bufBlk, C.Mem.addrBound], ?_, _, mSO_placement, rfl⟩
    intro b' blk' a' hne h ha _
    rcases b' with _ | _ | _ | _ | _ | b' <;> simp [mO, C.SemTestsRetMem.mem, C.Mem.update] at h hne <;> subst h <;>
      simp [bufO, bufBlk, C.Mem.setBytes] at ha ⊢
    omega
  · exact exposeFrags_ints _ 15

theorem mSO₃_blocks (b : C.BlockId) (blk : C.Block) (h : mSO₃.blocks b = some blk) :
    (b = 1 ∧ blk = { bufO with exposed := true }) ∨ (b = 4 ∧ blk = { ptee with addr := some 8192, exposed := true, shared := true }) := by
  rcases b with _ | _ | _ | _ | _ | b <;> simp [mSO₃, mSO', mO, C.SemTestsRetMem.mem, C.Mem.update] at h
  · exact .inl ⟨rfl, h.symm⟩
  · exact .inr ⟨rfl, h.symm⟩

/-- Each of the stored result object's 24 bytes is 0 or the fragment;
past them (index 24 on, outside the object), `.undef`. -/
theorem bufO_contents (j : Nat) :
    bufO.contents j = .int 0 ∨ bufO.contents j = .frag (.blk 4 0 .whole) 0 ∨ bufO.contents j = .undef := by
  simp only [bufO, C.Mem.setBytes]
  split
  · rw [List.getD_eq_getElem?_getD]
    cases hx : bsO[j - 0]? with
    | none => exact .inr (.inr rfl)
    | some x =>
      have hm := List.mem_of_getElem? hx
      simp only [bsO, List.mem_append, List.mem_cons, List.mem_replicate] at hm
      rcases hm with ⟨-, rfl⟩ | rfl | ⟨-, rfl⟩
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inl rfl
  · exact .inr (.inr rfl)

/-- **`Lc` returns to the environment at the last window**, exposing
`ptee` (`expose_bsO`), converting the address, sharing `ptee`, with the
shared bytes resolved and every integer byte there 0 (`ptee`'s address
8192 has low byte 0). -/
theorem frag_lc_retOut {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {a' : Lc.Act}
    (hsig : a'.fn.sig.ret = some .ptr) (htm : a'.tmps = []) (hrb : a'.fn.resBytes = some 24) :
    ∃ r s stk m, Lc.Step us E log (.ret (.ptr pRes) .stop a' [] mSO) (some (.retOut r s)) (.wait stk m) := by
  have hex := (retMem_expose store_bsO (by decide) (MemEq.refl _)).2 expose_bsO
  have hb1 : mSO'.blocks 1 = some bufO := rfl
  refine ⟨_, fun _ => some 0, _, _, .retOut_nil (m₃ := mSO₃) htm (fun _ _ _ _ h => nomatch h)
    ⟨_, by rw [hrb]; exact hex, by
      rw [hsig]; exact .val (.ptr ⟨_, hb1, rfl⟩ (.blk hb1 (by decide) (.mk (.known hb1 rfl rfl) hb1)))⟩
    (.step (.mk (b := 4) (blk := { ptee with addr := some 8192, exposed := true })
      ⟨⟨_, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩⟩ rfl rfl (.mk (.known rfl rfl rfl) rfl))
      (.done fun b blk _ hb => ?_)) (.done ?_) ?_⟩
  · rcases mSO₃_blocks b blk hb with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  · rintro p ⟨a, b, blk, base, i, ⟨hb, -⟩, hc⟩ b' off sb blk' hn hb'
    rcases mSO₃_blocks b blk hb with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rcases bufO_contents (a - base) with h | h | h <;> rw [h] at hc <;> cases hc
      cases hn
      rcases mSO₃_blocks _ _ hb' with ⟨h, -⟩ | ⟨-, rfl⟩
      · cases h
      · rfl
    · simp [ptee, bufBlk] at hc
  · intro a b blk base hs
    refine ⟨0, rfl, fun w hw => ?_⟩
    obtain ⟨hb, -⟩ := hs
    rcases mSO₃_blocks b blk hb with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rcases bufO_contents (a - base) with h | h | h
      · simp only [h, C.Mem.intByte, Option.some.injEq] at hw; exact hw
      · simp [h, C.Mem.intByte, C.Mem.fragAddr, C.Mem.norm, mSO₃, C.Mem.update] at hw
        rw [← hw]; decide
      · simp [h, C.Mem.intByte] at hw
    · simp [ptee, bufBlk, C.Mem.intByte] at hw

/-- **So there is a return to the environment at the last window, and
it leaves `ptee` exposed in `Lc`'s waiting memory and in that of the C
step it is matched with.** -/
theorem frag_lastWindow_retOut {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {a' : Lc.Act}
    (hsig : a'.fn.sig.ret = some .ptr) (htm : a'.tmps = []) (hrb : a'.fn.resBytes = some 24) :
    ∃ r s stk mL, Lc.Step us E log (.ret (.ptr pRes) .stop a' [] mSO) (some (.retOut r s)) (.wait stk mL) ∧ Exp mL 4 ∧
      ∃ c', C.Step LS E log (.ret (.agg bsO) .stop aS [] mO) (some (.retOut r s)) c' ∧
        ∃ stk' mC, c' = .wait stk' mC ∧ Exp mC 4 := by
  obtain ⟨r, s, stk, mL, h⟩ := frag_lc_retOut (us := us) (E := E) (log := log) hsig htm hrb
  exact ⟨r, s, stk, mL, h, frag_lastWindow hsig htm hrb h stk mL rfl⟩

/-! ### A refusal at the moved exposure (#1607, item 4)

The returned bytes' first byte is fragment 0 of a pointer to `lost`
(block 3), dead, with no address, and as large as the address space,
so that no address can be revealed for it at the memory itself
(`Mem.DeadAddr`). At a choice of addresses that gives it one
(`Mem.withAddrs`), `Lc`'s exposure at its return (`Cfg.RetExpose`)
accepts the address recorded there (`RevealDead.known`, which changes
nothing), and the conversion and the closure that
`Lc.Step.retOutRefused` asks for then hold. At the memory itself the
return fails during its preparation, at that exposure
(`bsL_no_expose`). So `Lc` refuses, silently, and it is not undefined
(`Lc.Step.retOutUB` asks that no choice give the preparation). -/

/-- `lost`: dead, with no address, as large as the address space. -/
def lost : C.Block := { ptee with size := C.Mem.addrBound, alive := false, died := some 1 }

/-- The returned bytes: fragment 0 of a pointer to `lost`, then zeros. -/
def bsL : List C.AByte := .frag (.blk 3 0 .whole) 0 :: List.replicate 23 (.int 0)

/-- The memory before the store: the result object (block 1) and `lost` (block 3). -/
def mL₀ : C.Mem :=
  { C.SemTestsRetMem.mem (fun b => if b = 1 then some bufBlk else if b = 3 then some lost else none) with next := 4 }

/-- The result object after the store. -/
def bufL : C.Block := C.Mem.setBytes bufBlk 0 bsL

/-- `Lc`'s memory at the last window. -/
abbrev mSL : C.Mem := mL₀.update 1 bufL

theorem store_bsL : mL₀.StoreAgg 24 8 pRes bsL 1 0 mSL :=
  .mk (.blk rfl rfl rfl (by decide) (aligned_buf rfl)) rfl (C.Block.writableBytes_of_constFree rfl rfl 0 24) rfl

/-- The choice of addresses giving `lost` the address 8. -/
def fL : C.BlockId → Option Nat := fun b => if b = 3 then some 8 else none

/-- At `fL`, the exposure of the returned bytes reveals nothing new:
`lost` has its address there. -/
theorem expose_bsL_at : (mSL.withAddrs fL).ExposeFrags bsL (mSL.withAddrs fL) :=
  .fragDead (fun ⟨_, h, ha⟩ => by simp [C.Mem.withAddrs, mL₀, C.SemTestsRetMem.mem, C.Mem.update, lost] at h; simp [← h] at ha)
    (.known (blk := { lost with addr := some 8 }) (by simp [C.Mem.withAddrs, mL₀, C.SemTestsRetMem.mem, C.Mem.update, fL, lost, ptee, bufBlk])
      rfl rfl) (exposeFrags_ints _ 23)

/-- At the memory itself, no exposure of the returned bytes exists:
`lost` is dead, and no address can be revealed for it. -/
theorem bsL_no_expose (M : C.Mem) : ¬ mSL.ExposeFrags bsL M := by
  have hb : mSL.blocks 3 = some lost := rfl
  intro h
  cases h with
  | fragLive hl _ _ =>
    simp [C.Mem.LivePtr, C.Mem.norm, C.Mem.isAlive, mL₀, C.SemTestsRetMem.mem, C.Mem.update, lost] at hl
  | fragDead _ hd _ =>
    change mSL.RevealDead (.blk 3 0 .whole) _ at hd
    cases hd with
    | known hb' _ ha => rw [hb] at hb'; cases hb'; simp [lost, ptee, bufBlk] at ha
    | fresh hb' _ _ hv =>
      rw [hb] at hb'; cases hb'
      obtain ⟨-, hpos, hle, -⟩ := hv
      simp only [lost] at hle; omega
    | none hb' => rw [hb] at hb'; cases hb'
    | other hne => exact absurd rfl (hne _ _ _)
  | other hne _ => exact absurd rfl (hne _ _)

/-- At `fL`, the preparation of `Lc`'s return holds: the exposure
(`expose_bsL_at`), then the conversion of the result object's address,
at 4096. -/
theorem lost_prep_at {a' : Lc.Act} (hsig : a'.fn.sig.ret = some .ptr) (hrb : a'.fn.resBytes = some 24) :
    Cfg.RetPrep a'.fn.resBytes a'.fn.sig.ret (mSL.withAddrs fL) (.ptr pRes)
      (((mSL.withAddrs fL).withExt (mSL.withAddrs fL).extCalls).update 1 { bufL with exposed := true })
      (some (.mk 64 (BitVec.ofNat 64 (4096 + 0)))) := by
  have hex := (retMem_expose_at fL store_bsL (by decide) (MemEq.refl _)).2 expose_bsL_at
  have hb1 : ((mSL.withAddrs fL).withExt (mSL.withAddrs fL).extCalls).blocks 1 = some bufL := by
    simp [C.Mem.withAddrs, bufL, bufBlk, C.Mem.setBytes, fL]
  exact ⟨_, by rw [hrb]; exact hex, by
    rw [hsig]; exact .val (.ptr ⟨_, hb1, rfl⟩ (.blk hb1 (by decide) (.mk (.known hb1 rfl rfl) hb1)))⟩

/-- **`Lc` refuses at the last window** (`Lc.Step.retOutRefused`): at
`fL` the exposure and the conversion of the address hold, and the
closure is done (`lost` is dead, so not reachable); at the memory itself
the exposure has no witness (`bsL_no_expose`). -/
theorem lost_lc_refused {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {a' : Lc.Act}
    (hsig : a'.fn.sig.ret = some .ptr) (htm : a'.tmps = []) (hrb : a'.fn.resBytes = some 24) :
    Lc.Step us E log (.ret (.ptr pRes) .stop a' [] mSL) none .refused := by
  refine .retOutRefused_nil (f := fL) htm (fun _ _ _ _ h => nomatch h) (lost_prep_at hsig hrb)
    (.done fun b blk hr hb => ?_) ?_
  · obtain ⟨⟨blk', hb', ha⟩, -⟩ := hr
    rw [hb] at hb'; cases hb'
    change (C.Mem.update _ 1 _).blocks b = some blk at hb
    by_cases h1 : b = 1
    · subst h1; simp [C.Mem.update] at hb; subst hb; rfl
    · by_cases h3 : b = 3
      · subst h3
        simp [C.Mem.withAddrs, C.Mem.update, mL₀, C.SemTestsRetMem.mem, fL] at hb
        subst hb; simp [lost] at ha
      · simp [C.Mem.withAddrs, C.Mem.update, mL₀, C.SemTestsRetMem.mem, fL, h1, h3] at hb
  · rintro ⟨_, _, _, _, ⟨M, he, -⟩, -⟩
    rw [hrb] at he
    exact bsL_no_expose _ ((retMem_expose store_bsL (by decide) (MemEq.refl _)).1 he)

/-- **And `Lc` is not undefined there**: no step goes wrong, since the
preparation holds at `fL` (`Lc.Step.retOutUB` asks that it hold at no
choice). -/
theorem lost_lc_not_wrong {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {a' : Lc.Act}
    {l : Option C.Event} (hsig : a'.fn.sig.ret = some .ptr) (hrb : a'.fn.resBytes = some 24) :
    ¬ Lc.Step us E log (.ret (.ptr pRes) .stop a' [] mSL) l .wrong := by
  intro h
  cases h with
  | retOutUB _ hno => exact hno ⟨fL, _, _, lost_prep_at hsig hrb⟩

/-! ### The undefined branch at the last window (#1607, item 5)

`Lc` after the store of `SemTestsRetMemRefused.bsPast` (whose first
byte is fragment 0 of a pointer 5 bytes into the live 1-byte `saved`,
past its end) into the result object of `mB`. No choice of addresses
gives the preparation of the return (`Cfg.RetPrep`): its exposure
would be C's (`retMem_expose_at`), which has none (`bsPast_no_expose`).
So `Lc` goes wrong (`Lc.Step.retOutUB`), and the simulation matches
that step with C's `retOutMemShareUB` from the aggregate
(`retMemRet_step`). -/

/-- `Lc`'s memory at the last window: `mB` after the store of `bsPast`. -/
abbrev mSP : C.Mem := mB.update 1 (C.Mem.setBytes bufBlk 0 bsPast)

/-- **No choice of addresses gives the preparation of `Lc`'s return.** -/
theorem past_no_prep {a' : Lc.Act} (hrb : a'.fn.resBytes = some 24) (f : C.BlockId → Option Nat) :
    ¬ ∃ m₁ r, Cfg.RetPrep a'.fn.resBytes a'.fn.sig.ret (mSP.withAddrs f) (.ptr pRes) m₁ r := by
  rintro ⟨_, _, M, he, -⟩
  rw [hrb] at he
  exact bsPast_no_expose (by simp [C.Mem.update, mB, memD]) f _
    ((retMem_expose_at f (store_bsPast (m := mB) rfl) (by decide) (MemEq.refl _)).1 he)

/-- **`Lc` goes wrong at the last window** (`Lc.Step.retOutUB`). -/
theorem past_lc_wrong {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {a' : Lc.Act}
    (hrb : a'.fn.resBytes = some 24) :
    Lc.Step us E log (.ret (.ptr pRes) .stop a' [] mSP) none .wrong :=
  .retOutUB (fun _ _ _ _ h => nomatch h) fun ⟨f, h⟩ => past_no_prep hrb f h

/-- **And the simulation matches that step with C's**: `retMemRet_step`
classifies it as undefined, with the C step from the aggregate going
wrong too (`C.Step.retOutMemShareUB`). -/
theorem past_lastWindow {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {a' : Lc.Act}
    (hsig : a'.fn.sig.ret = some .ptr) (htm : a'.tmps = []) (hrb : a'.fn.resBytes = some 24) :
    C.Step LS E log (.ret (.agg bsPast) .stop aS [] mB) none .wrong := by
  rcases retMemRet_step (L := LS) (k := .stop) (stk := []) (stk' := [])
    (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) rfl objSize_t (by decide) objAlign_t padStore_bsPast
    (store_bsPast (m := mB) rfl) hsig htm hrb rfl
    (retMem_expose (store_bsPast (m := mB) rfl) (by decide) (MemEq.refl _)).1
    (fun f _ h => (retMem_expose_at f (store_bsPast (m := mB) rfl) (by decide) (MemEq.refl _)).2 h)
    (past_lc_wrong (us := us) (E := E) (log := log) hrb) with
    ⟨-, h⟩ | ⟨-, -, hc⟩ | ⟨_, _, _, _, _, _, _, h, -⟩
  · cases h
  · exact hc
  · cases h

end VerifiedCC.Proof.Lower.SimRetMemTests
