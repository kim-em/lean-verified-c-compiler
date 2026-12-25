/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc.SemTests
import VerifiedCC.Proof.Lower.RetMemFacts

/-!
# Tests: only the return to the environment exposes a result in memory

A synthetic return-state fixture: one function, `fnR`, marked as
returning its result in memory (`Func.resBytes = some 1`, the address
returned as a pointer; its body and the size are not a lowering's),
returns the address of its result object, block 0 of `memP`
(below), whose first byte is a fragment of a pointer to
`tgt` (block 1), live, with no address and not exposed (Quake Q5 PR C2,
#1544's F1; the C side is `C.SemTestsInternalMem.ret_mem_no_expose`).

* `memF_no_expose`: `Mem.ExposeFrags` has no witness over a fragment of
  a dead block no address can be revealed for (block 1 of `memF`, as
  large as the address space): the exposure does not skip it.
* `ext_exposes`: returned to the environment, the exposure phase of the
  preparation (`Cfg.RetExpose`, as `C.Step.retOutMem`'s
  `Mem.ExposeFrags`) has a witness that exposes `tgt`.
* `ext_prep_exposes`: every preparation of that return (`Cfg.RetPrep`,
  the premise of `Lc.Step.retOut` and `Lc.Step.retOutRefused`) leaves
  `tgt` exposed.
* `void_prep`: a return of the same function with no value (`.void`,
  falling through the closing `}`) prepares with the memory unchanged,
  `tgt` unexposed (`Cfg.RetExpose.missing`, as
  `C.Step.retOutMemMissing`), and the missing INTEGER bits.
* `int_no_expose`: returned into a caller of the units, the same
  function's return (`Lc.Step.retInternal`, as `C.Step.retInternalMem`)
  resumes the caller with the memory as it was, `tgt` still with no
  address and not exposed, and it is the only step there.
* `ext_step`, `ext_step_exposes` (#1607): the return to the environment
  as an `Lc.Step.retOut` (exposing `tgt`, converting the address,
  sharing both blocks; the shared bytes are already resolved, which the
  resolution phase checks, and the snapshot is taken), and
  every step from that state that waits leaves `tgt` exposed, since the
  cleanup, the closure and the resolution keep exposed blocks exposed
  (`pk_exposeClosure`, `pk_revealShared`); `cfg_ext_step`,
  `cfg_ext_step_exposes`: the same in Cfg, for `Cfg.Func.resBytes = some 1`.
* Which failure the return takes (#1607), in Lc and Cfg: with a
  fragment of a dead block too large to place (`memF`), it refuses
  (`gone_lc_refused`, `gone_cfg_refused`): the preparation and the
  closure hold at the choice `fG`, and at `memF` itself the preparation
  already fails (`gone_no_prep`); it does not go wrong (`gone_lc_not_wrong`,
  `gone_cfg_not_wrong`); with a fragment 5 bytes into a live 1-byte
  object (`memB`), no choice gives it (`past_no_prep`), so it goes wrong
  (`past_lc_wrong`, `past_cfg_wrong`) and does not refuse
  (`past_lc_not_refused`, `past_cfg_not_refused`).
-/

namespace VerifiedCC.IR.Lc.SemTestsRetExpose

open VerifiedCC.IR VerifiedCC.C VerifiedCC.IR.Lc VerifiedCC.IR.Lc.SemTests
open VerifiedCC.Proof.Lower


/-! ### The fixture

`arrP`'s first byte is fragment 0 of a pointer to the live, unexposed
`tgt`, which has no address yet but can be placed. Its exposure
(`expose_tgt`) reveals an address for `tgt` (here 8192) and sets its
`exposed` flag; no byte changes. -/

/-- `tgt`: a live 4-byte object, with no address, not exposed. -/
def tgt : Block := { arr with size := 4, align := 4 }

/-- `arr` with its first byte fragment 0 of a pointer to `tgt`. -/
def arrP : Block := { arr with contents := fun j => if j = 0 then .frag (.blk 1 0 .whole) 0 else .undef }

/-- `arrP` at block 0 and `tgt` at block 1. -/
def memP : Mem := { memArr with blocks := fun b => if b = 0 then some arrP else if b = 1 then some tgt else none, next := 2 }

/-- `memP` after the exposure: `tgt` at 8192, exposed. -/
def memP' : Mem :=
  (memP.update 1 { tgt with addr := some 8192 }).update 1 { tgt with addr := some 8192, exposed := true }

/-- The placement `arrP` at 4096 and `tgt` at 8192 counts. -/
theorem memP_placement : Mem.Placement memP (fun b => if b = 0 then 4096 else 8192) := by
  refine Mem.placement_of_bounded ⟨?_, ?_, by simp [memP, memArr]⟩ ?_
  · intro b blk h
    rcases b with _ | _ | b <;> simp [memP] at h <;> subst h <;>
      simp [arrP, tgt, arr, Block.Fits, Mem.addrBound]
  · intro b b' blk blk' hne h h' _ _
    rcases b with _ | _ | b <;> rcases b' with _ | _ | b' <;> simp [memP] at h h' hne <;> subst h <;> subst h' <;>
      simp [arrP, tgt, arr]
  · intro b blk h
    rcases b with _ | _ | b <;> simp [memP] at h <;> subst h <;> simp [arrP, tgt, arr, Mem.addrBound]

theorem expose_tgt : Mem.ExposeFrags memP (Mem.getBytes arrP 0 1) memP' := by
  change Mem.ExposeFrags memP [.frag (.blk 1 0 .whole) 0] memP'
  refine .fragLive (m₁ := memP') (v := BitVec.ofNat 64 (8192 + 0)) (by simp [Mem.LivePtr, Mem.norm, Mem.isAlive, memP, tgt, arr]) ?_ .nil
  change memP.PtrToInt (.blk 1 0 .whole) memP' _
  have hb : memP.blocks 1 = some tgt := rfl
  refine .blk (blk := tgt) hb (Nat.zero_le _)
    (.mk (m' := memP.update 1 { tgt with addr := some 8192 }) (blk := { tgt with addr := some 8192 })
      (.fresh (blk := tgt) (a := 8192) hb rfl rfl ?_) (by simp [Mem.update]))
  refine ⟨by decide, by decide, by simp [tgt, arr, Mem.addrBound], ?_, _, memP_placement, rfl⟩
  intro b' blk' a' hne h ha
  rcases b' with _ | _ | b' <;> simp [memP] at h hne <;> subst h <;> simp [arrP, arr] at ha

/-- `gone`: block 1, dead, with no address, and as large as the address
space, so that no address can be revealed for it (`Mem.DeadAddr` asks
`0 < a` and `a + size ≤ Mem.addrBound`). -/
def gone : Block := { arr with size := Mem.addrBound, alive := false, died := some 1 }

/-- `arr` with its first byte fragment 0 of a pointer to `gone`. -/
def arrF : Block := { arr with contents := fun j => if j = 0 then .frag (.blk 1 0 .whole) 0 else .undef }

/-- `arrF` at block 0 and `gone` at block 1. -/
def memF : Mem := { memArr with blocks := fun b => if b = 0 then some arrF else if b = 1 then some gone else none, next := 2 }

/-- `Mem.ExposeFrags` does not skip a fragment of a dead block it cannot
reveal: the fragment in `arrF`'s first byte points to `gone`, and no
address can be revealed for it, so the exposure has no witness. -/
theorem memF_no_expose : ¬ ∃ m', Mem.ExposeFrags memF (Mem.getBytes arrF 0 1) m' := by
  rintro ⟨m', h⟩
  change Mem.ExposeFrags memF [.frag (.blk 1 0 .whole) 0] m' at h
  cases h with
  | fragLive hl _ _ => simp [Mem.LivePtr, Mem.norm, Mem.isAlive, memF, gone, arr] at hl
  | fragDead _ hd _ =>
    change Mem.RevealDead memF (.blk 1 0 .whole) _ at hd
    cases hd with
    | known hb _ ha => simp only [memF, Nat.one_ne_zero, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [gone, arr] at ha
    | fresh hb _ _ hv =>
      simp only [memF, Nat.one_ne_zero, ↓reduceIte, Option.some.injEq] at hb; subst hb
      obtain ⟨-, hpos, hle, -⟩ := hv
      simp only [gone] at hle; omega
    | none hb => simp [memF] at hb
    | other hne => exact absurd rfl (hne _ _ _)
  | other hne _ => exact absurd rfl (hne _ _)

/-- A function returning a 1-byte result in memory: its result is the
result object's address. -/
def fnR : Func := { fnInt with sig := { params := [], ret := some .ptr }, resBytes := some 1 }

/-- An activation of `fnR`. -/
def aR : Act := Act.start 0 fnR []

/-- The result object's address: block 0 of `memP`. -/
abbrev p0 : Ptr := .blk 0 0 .whole

/-- Before the return, `tgt` has no address and is not exposed. -/
theorem tgt_before : (memP.blocks 1).map (fun blk => (blk.exposed, blk.addr)) = some (false, none) := rfl

/-- **The return to the environment exposes `tgt`**: `fnR`'s
preparation of its return exposes the fragment in its result object
(`Cfg.RetExpose.expose`, `expose_tgt`), which gives `tgt` an address
and exposes it. -/
theorem ext_exposes : Cfg.RetExpose aR.fn.resBytes memP (.ptr p0) memP' ∧
    (memP'.blocks 1).map (·.exposed) = some true :=
  ⟨.expose (pp := p0) (b := 0) (off := 0) (blk := arrP) rfl rfl rfl rfl (by decide) expose_tgt, rfl⟩

/-- **Every preparation of the return to the environment leaves `tgt`
exposed**: its exposure is of the result object's one byte, the
fragment of the pointer to the live `tgt`, which exposes `tgt`
(`Mem.ExposeFrags.fragLive`, `exp_ptrToInt`), and the conversion of the
address keeps it so (`pk_ptrToInt`). -/
theorem ext_prep_exposes {m₁ : Mem} {r : Option AbiVal}
    (h : Cfg.RetPrep aR.fn.resBytes aR.fn.sig.ret memP (.ptr p0) m₁ r) : Exp m₁ 1 := by
  obtain ⟨M, he, ht⟩ := h
  obtain ⟨_, -, -, hpi⟩ := toAbiRet_ptr ht
  refine Exp.keep ?_ (pk_ptrToInt hpi)
  cases he with
  | expose hn hb _ _ _ hef =>
    cases hn
    cases hb
    change Mem.ExposeFrags memP [.frag (.blk 1 0 .whole) 0] M at hef
    cases hef with
    | fragLive _ hpi' hrest =>
      cases hrest
      exact exp_ptrToInt hpi'
    | fragDead hl _ _ => exact absurd (by simp [Mem.LivePtr, Mem.norm, Mem.isAlive, memP, tgt, arr]) hl
    | other hne _ => exact absurd rfl (hne _ _)

/-- **The return into a caller of the units exposes nothing**: from the
same function, with the same result object, the caller resumes with
the address and the memory as it was (`Lc.Step.retInternal`; `.stop`
has no scope to free), `tgt` still with no address and not exposed;
every step there is this one. -/
theorem int_no_expose {E : EnvSpec} {log : List Event} {dst : Option ATemp} {k' : Cont} {a' : Act}
    {stk : List Frame} :
    Step [] E log (.ret (.ptr p0) .stop aR (.internal dst k' a' :: stk) memP) none
        (.stmt .skip k' (a'.setDst dst (.ptr p0)) stk memP) ∧
      (∀ {l : Option Event} {s : State}, Step [] E log (.ret (.ptr p0) .stop aR (.internal dst k' a' :: stk) memP) l s →
        l = none ∧ s = .stmt .skip k' (a'.setDst dst (.ptr p0)) stk memP) ∧
      (memP.blocks 1).map (fun blk => (blk.exposed, blk.addr)) = some (false, none) := by
  refine ⟨.retInternal (by simp [Val.Indet]), fun h => ?_, rfl⟩
  cases h with
  | retInternal => exact ⟨rfl, rfl⟩
  | retIndetUB hv => simp [Val.Indet] at hv
  | retOut hne | retOutRefused hne | retOutUB hne => exact absurd rfl (hne _ _ _ _)

/-- **A return with no value exposes nothing**: the same function's
return of `.void` prepares with any INTEGER bits (`ToAbiRet.missing`)
and the memory as it is, and every preparation of it leaves the memory
as it is, so `tgt` stays with no address and not exposed. -/
theorem void_prep (w : BitVec 64) :
    Cfg.RetPrep aR.fn.resBytes aR.fn.sig.ret memP .void memP (some (.mk 64 w)) ∧
      ∀ {m₁ : Mem} {r : Option AbiVal}, Cfg.RetPrep aR.fn.resBytes aR.fn.sig.ret memP .void m₁ r → m₁ = memP := by
  refine ⟨Cfg.retPrep_void.2 (.missing (t := .ptr) rfl), fun h => ?_⟩
  rw [Cfg.retPrep_void] at h
  cases h with
  | val h => cases h
  | missing _ => rfl

/-! ### A return to the environment, as a step (#1607, item 1) -/

/-- Recording the return (`Mem.recordRet`) keeps every block as it is. -/
theorem pk_recordRet (m : Mem) : PickKeep m m.recordRet := ⟨rfl, rfl, fun _ blk h => ⟨blk, h, id⟩⟩

/-- Every step from `fnR`'s return of its result object's address to the
environment that waits leaves `tgt` exposed: its preparation exposes
`tgt` (`ext_prep_exposes`), and the cleanup, the sharing closure and the
resolution of the shared bytes keep it exposed (`pk_freeAll`,
`pk_exposeClosure`, `pk_revealShared`); the refusal and undefined
constructors do not end in a waiting state, and none returns into a
caller of the units. -/
theorem ext_step_exposes {E : EnvSpec} {log : List Event} {l : Option Event} {s : State}
    (h : Step [] E log (.ret (.ptr p0) .stop aR [] memP) l s) : ∀ stk m, s = .wait stk m → Exp m 1 := by
  cases h with
  | retOut _ hp hcl hrs _ =>
    rintro _ _ ⟨⟩
    exact (((ext_prep_exposes hp).keep (pk_freeAll _ _)).keep (pk_exposeClosure hcl)).keep
      ((pk_revealShared hrs).trans (pk_recordRet _))
  | _ => rintro _ _ ⟨⟩

/-- `memP'` with `arrP` given 4096 and exposed, by the conversion of its address. -/
def memQ : Mem :=
  (memP'.update 0 { arrP with addr := some 4096 }).update 0 { arrP with addr := some 4096, exposed := true }

theorem memP'_placement : Mem.Placement memP' (fun b => if b = 0 then 4096 else 8192) := by
  refine Mem.placement_of_bounded ⟨?_, ?_, by simp [memP', memP, memArr, Mem.update]⟩ ?_
  · intro b blk h
    rcases b with _ | _ | b <;> simp [memP', memP, Mem.update] at h <;> subst h <;>
      simp [arrP, tgt, arr, Block.Fits, Mem.addrBound]
  · intro b b' blk blk' hne h h' _ _
    rcases b with _ | _ | b <;> rcases b' with _ | _ | b' <;> simp [memP', memP, Mem.update] at h h' hne <;> subst h <;> subst h' <;>
      simp [arrP, tgt, arr]
  · intro b blk h
    rcases b with _ | _ | b <;> simp [memP', memP, Mem.update] at h <;> subst h <;> simp [arrP, tgt, arr, Mem.addrBound]

/-- The conversion of the returned address reveals `arrP` at 4096 and exposes it. -/
theorem toAbi_p0 : Cfg.ToAbiRet memP' (some .ptr) (.ptr p0) memQ (some (.mk 64 4096)) := by
  have hb : memP'.blocks 0 = some arrP := rfl
  refine .val (.ptr ⟨_, hb, rfl⟩ (.blk hb (by decide) (.mk (.fresh hb rfl rfl ?_) rfl)))
  refine ⟨by decide, by decide, by simp [arrP, arr, Mem.addrBound], ?_, _, memP'_placement, rfl⟩
  intro b' blk' a' hne h ha
  rcases b' with _ | _ | b' <;> simp [memP', memP, Mem.update] at h hne <;> subst h <;> simp [tgt, arr, arrP] at ha ⊢
  omega

/-- `arrP` and `tgt` with their addresses, exposed and shared. -/
def blk0 : Block := { arrP with addr := some 4096, exposed := true, shared := true }
def blk1 : Block := { tgt with addr := some 8192, exposed := true, shared := true }

/-- `memQ` after the sharing closure of the returned address: both blocks shared. -/
def memS : Mem := (memQ.update 0 blk0).update 1 blk1

theorem memS_blocks (b : BlockId) (blk : Block) (h : memS.blocks b = some blk) : (b = 0 ∧ blk = blk0) ∨ (b = 1 ∧ blk = blk1) := by
  rcases b with _ | _ | b <;> simp [memS, memQ, memP', memP, Mem.update] at h
  · exact .inl ⟨rfl, h.symm⟩
  · exact .inr ⟨rfl, h.symm⟩

/-- The sharing closure of the returned address shares `arrP` (the
root) and `tgt` (exposed). -/
theorem memQ_close : Mem.ExposeClosure [.ptr p0] memQ memS := by
  refine .step (.mk (b := 0) (blk := { arrP with addr := some 4096, exposed := true })
    ⟨⟨_, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩⟩ rfl rfl (.mk (.known rfl rfl rfl) rfl)) ?_
  refine .step (.mk (b := 1) (blk := { tgt with addr := some 8192, exposed := true })
    ⟨⟨_, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩⟩ rfl rfl (.mk (.known rfl rfl rfl) rfl)) ?_
  refine .done fun b blk _ hb => ?_
  rcases memS_blocks b blk hb with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl

/-- The one shared fragment, `arrP`'s first byte, points to `tgt`,
which has an address. -/
theorem memS_resolved : memS.SharedResolved := by
  rintro p ⟨a, b, blk, base, i, ⟨hb, -, -, -, -, -, -⟩, hc⟩ b' off sb blk' hn hb'
  rcases memS_blocks b blk hb with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · simp only [blk0, arrP] at hc
    split at hc
    · cases hc; cases hn; rcases memS_blocks _ _ hb' with ⟨h, -⟩ | ⟨-, rfl⟩
      · cases h
      · rfl
    · cases hc
  · simp [blk1, tgt, arr] at hc

/-- Every shared byte's integer value, where it has one, is 0: `arrP`'s
first byte is the low byte of `tgt`'s address 8192. -/
theorem memS_snap : memS.SnapOK fun _ => some 0 := by
  intro a b blk base hs
  refine ⟨0, rfl, fun w hw => ?_⟩
  obtain ⟨hb, -⟩ := hs
  rcases memS_blocks b blk hb with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · simp only [blk0, arrP] at hw
    split at hw
    · simp [Mem.intByte, Mem.fragAddr, Mem.norm, memS, Mem.update, blk1] at hw
      rw [← hw]; decide
    · simp [Mem.intByte] at hw
  · simp [blk1, tgt, arr, Mem.intByte] at hw

/-- **A return to the environment from `fnR`, as a step**: it prepares
the return (`ext_exposes`, `toAbi_p0`), shares `arrP` and `tgt`
(`memQ_close`), and waits, with `tgt` exposed, as every such step leaves
it (`ext_step_exposes`). -/
theorem ext_step {E : EnvSpec} {log : List Event} :
    ∃ s, Step [] E log (.ret (.ptr p0) .stop aR [] memP) (some (.retOut (some (.mk 64 4096)) fun _ => some 0)) s ∧
      ∃ stk m, s = .wait stk m ∧ Exp m 1 := by
  have hs := Step.retOut (us := []) (E := E) (log := log) (k := .stop) (a := aR) (stk := [])
    (fun _ _ _ _ h => by cases h) ⟨memP', ext_exposes.1, toAbi_p0⟩ memQ_close (.done memS_resolved) memS_snap
  exact ⟨_, hs, _, _, rfl, ext_step_exposes hs _ _ rfl⟩

/-! ### The same return in Cfg (#1607, item 2)

`Cfg.Step.retOut` for a function whose result is returned in memory
(`Cfg.Func.resBytes = some 1`), returning the same result object of the
same memory: the preparation exposes `tgt`, and every step that waits
leaves it exposed. -/

/-- `Cfg.SemTests.ptrFn` returning a 1-byte result in memory. -/
def cfgR : Cfg.Func := { Cfg.SemTests.ptrFn with resBytes := some 1 }

/-- An activation of `cfgR` with the result object's address in `xp`. -/
def aC : Cfg.Act := Cfg.SemTests.act cfgR (Cfg.Temps.init.set ⟨_, Cfg.SemTests.xp⟩ (.ptr p0))

/-- **Every step of `cfgR`'s return to the environment that waits leaves
`tgt` exposed**, as in Lc (`ext_step_exposes`). -/
theorem cfg_ext_step_exposes {E : EnvSpec} {log : List Event} {l : Option Event} {s : Cfg.State}
    (h : Cfg.Step Cfg.SemTests.R [] E log (.run [] (.ret (some ⟨_, .temp Cfg.SemTests.xp⟩) []) aC [] memP) l s) :
    ∀ stk m, s = .wait stk m → Exp m 1 := by
  cases h with
  | retOut _ hv hp hcl hrs _ =>
    rintro _ _ ⟨⟩
    cases hv
    exact (((ext_prep_exposes hp).keep (pk_freeAll _ _)).keep (pk_exposeClosure hcl)).keep
      ((pk_revealShared hrs).trans (pk_recordRet _))
  | _ => rintro _ _ ⟨⟩

/-- **`cfgR`'s return to the environment, as a step**, waits with `tgt`
exposed. -/
theorem cfg_ext_step {E : EnvSpec} {log : List Event} :
    ∃ s, Cfg.Step Cfg.SemTests.R [] E log (.run [] (.ret (some ⟨_, .temp Cfg.SemTests.xp⟩) []) aC [] memP)
        (some (.retOut (some (.mk 64 4096)) fun _ => some 0)) s ∧
      ∃ stk m, s = .wait stk m ∧ Exp m 1 := by
  have hs := Cfg.Step.retOut (R := Cfg.SemTests.R) (gs := []) (E := E) (log := log) (r := some ⟨_, .temp Cfg.SemTests.xp⟩) (first := []) (a := aC) (stk := [])
    (fun _ _ _ _ _ h => by cases h) rfl ⟨memP', ext_exposes.1, toAbi_p0⟩ memQ_close (.done memS_resolved) memS_snap
  exact ⟨_, hs, _, _, rfl, cfg_ext_step_exposes hs _ _ rfl⟩

/-! ### Which failure a return to the environment takes (#1607, item 6)

`fnR` (`cfgR` in Cfg) returning its result object, block 0, to the
environment, in two memories:
* `memF`: the result object's byte is a fragment of `gone`, dead and too
  large to be given an address. At the memory itself the exposure has
  no witness (`memF_no_expose`); at the choice `fG`, which gives `gone`
  the address 8 and the result object 4096, the preparation and the
  closure hold. So the return refuses (`retOutRefused`), and is not
  undefined.
* `memB`: the result object's byte is a fragment of a pointer 5 bytes
  into `one`, a live 1-byte object. Its conversion's offset check fails
  whatever addresses are chosen, so no preparation exists at any choice:
  the return is undefined (`retOutUB`), and does not refuse. -/

/-- The choice giving the result object 4096 and `gone` 8. -/
def fG : BlockId → Option Nat := fun b => if b = 0 then some 4096 else some 8

/-- `memF` at `fG`. -/
abbrev memFG : Mem := memF.withAddrs fG

/-- `memFG` after the conversion of the result object's address. -/
def memFG₁ : Mem := memFG.update 0 { arrF with addr := some 4096, exposed := true }

/-- `memFG₁` after the sharing closure: the result object shared. -/
def memFG₃ : Mem := memFG₁.update 0 { arrF with addr := some 4096, exposed := true, shared := true }

/-- At `fG`, the preparation of the return holds. -/
theorem gone_prep_at : Cfg.RetPrep aR.fn.resBytes aR.fn.sig.ret memFG (.ptr p0) memFG₁ (some (.mk 64 (BitVec.ofNat 64 (4096 + 0)))) := by
  have hb0 : memFG.blocks 0 = some { arrF with addr := some 4096 } := by simp [memF, C.Mem.withAddrs, fG, arrF, arr]
  have hb1 : memFG.blocks 1 = some { gone with addr := some 8 } := by simp [memF, C.Mem.withAddrs, fG, gone, arr]
  refine ⟨memFG, .expose (pp := p0) (b := 0) (off := 0) rfl hb0 rfl rfl (by decide) ?_, ?_⟩
  · change Mem.ExposeFrags memFG [.frag (.blk 1 0 .whole) 0] memFG
    exact .fragDead (fun ⟨_, h, ha⟩ => by rw [hb1] at h; cases h; simp [gone] at ha) (.known hb1 rfl rfl) .nil
  · exact .val (.ptr ⟨_, hb0, rfl⟩ (.blk hb0 (by decide) (.mk (blk := { arrF with addr := some 4096 }) (.known hb0 rfl rfl) hb0)))

theorem memFG₃_alive (b : BlockId) (blk : Block) (h : memFG₃.blocks b = some blk) (ha : blk.alive = true) :
    b = 0 ∧ blk = { arrF with addr := some 4096, exposed := true, shared := true } := by
  rcases b with _ | _ | b <;> simp [memFG₃, memFG₁, memF, C.Mem.withAddrs, C.Mem.update, fG] at h
  · exact ⟨rfl, h.symm⟩
  · subst h; simp [gone] at ha

/-- At `fG`, the closure shares the result object; `gone` is dead, so not reachable. -/
theorem gone_close_at : Mem.ExposeClosure [.ptr p0] memFG₁ memFG₃ := by
  refine .step (.mk (b := 0) (blk := { arrF with addr := some 4096, exposed := true })
    ⟨⟨_, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩⟩ rfl rfl (.mk (.known rfl rfl rfl) rfl)) (.done fun b blk hr hb => ?_)
  obtain ⟨⟨blk', hb', ha⟩, -⟩ := hr
  rw [hb] at hb'; cases hb'
  obtain ⟨-, rfl⟩ := memFG₃_alive b blk hb ha
  rfl

/-- At `memF` itself, the preparation has no witness. -/
theorem gone_no_prep {m₁ : Mem} {r : Option AbiVal} :
    ¬ Cfg.RetPrep aR.fn.resBytes aR.fn.sig.ret memF (.ptr p0) m₁ r := by
  rintro ⟨M, he, -⟩
  cases he with
  | expose hn hb _ _ _ hef =>
    cases hn; cases hb
    exact memF_no_expose ⟨_, hef⟩

/-- **Lc refuses the return from `memF`** (`Lc.Step.retOutRefused`) ... -/
theorem gone_lc_refused {E : EnvSpec} {log : List Event} :
    Step [] E log (.ret (.ptr p0) .stop aR [] memF) none .refused :=
  .retOutRefused (f := fG) (fun _ _ _ _ h => by cases h) gone_prep_at gone_close_at
    fun ⟨_, _, _, _, hp, _⟩ => gone_no_prep hp

/-- ... **and does not go wrong**: the preparation holds at `fG`. -/
theorem gone_lc_not_wrong {E : EnvSpec} {log : List Event} {l : Option Event} :
    ¬ Step [] E log (.ret (.ptr p0) .stop aR [] memF) l .wrong := by
  intro h
  cases h with
  | retOutUB _ hno => exact hno ⟨fG, _, _, gone_prep_at⟩

/-- **Cfg refuses the same return** (`Cfg.Step.retOutRefused`) ... -/
theorem gone_cfg_refused {E : EnvSpec} {log : List Event} :
    Cfg.Step Cfg.SemTests.R [] E log (.run [] (.ret (some ⟨_, .temp Cfg.SemTests.xp⟩) []) aC [] memF) none .refused :=
  .retOutRefused (f := fG) (v := .ptr p0) (fun _ _ _ _ _ h => by cases h) rfl gone_prep_at gone_close_at
    fun ⟨_, _, _, _, hp, _⟩ => gone_no_prep hp

/-- ... **and does not go wrong**. -/
theorem gone_cfg_not_wrong {E : EnvSpec} {log : List Event} {l : Option Event} :
    ¬ Cfg.Step Cfg.SemTests.R [] E log (.run [] (.ret (some ⟨_, .temp Cfg.SemTests.xp⟩) []) aC [] memF) l .wrong := by
  intro h
  cases h with
  | retOutUB _ hv hno => cases hv; exact hno ⟨fG, _, _, gone_prep_at⟩
  | retUB hv => cases hv

/-- `one`: a live 1-byte object, block 1. -/
def one : Block := { arr with size := 1, align := 1 }

/-- `arr` with its first byte fragment 0 of a pointer 5 bytes into `one`. -/
def arrB : Block := { arr with contents := fun j => if j = 0 then .frag (.blk 1 5 .whole) 0 else .undef }

/-- `arrB` at block 0 and `one` at block 1. -/
def memB : Mem := { memArr with blocks := fun b => if b = 0 then some arrB else if b = 1 then some one else none, next := 2 }

/-- **No choice of addresses gives the preparation from `memB`**: the
fragment's pointer is to the live `one`, so it must convert
(`PtrToInt`), whose offset check fails; recording addresses changes no
size or liveness. -/
theorem past_no_prep (f : BlockId → Option Nat) {m₁ : Mem} {r : Option AbiVal} :
    ¬ Cfg.RetPrep aR.fn.resBytes aR.fn.sig.ret (memB.withAddrs f) (.ptr p0) m₁ r := by
  have hb1 : (memB.withAddrs f).blocks 1 = some { one with addr := one.addr <|> f 1 } := by
    simp [memB, C.Mem.withAddrs]
  rintro ⟨M, he, -⟩
  cases he with
  | expose hn hb _ _ _ hef =>
    cases hn
    simp only [memB, C.Mem.withAddrs, ↓reduceIte, Option.map_some, Option.some.injEq] at hb
    subst hb
    change Mem.ExposeFrags (memB.withAddrs f) [.frag (.blk 1 5 .whole) 0] M at hef
    cases hef with
    | fragLive _ hp _ =>
      change (memB.withAddrs f).PtrToInt (.blk 1 5 .whole) _ _ at hp
      cases hp with
      | blk hb hoff _ => rw [hb1] at hb; cases hb; simp [one, arr] at hoff
    | fragDead hnl _ _ => exact hnl (show (memB.withAddrs f).isAlive 1 by simp [Mem.isAlive, hb1, one, arr])
    | other hne _ => exact absurd rfl (hne _ _)

/-- **Lc goes wrong on the return from `memB`** (`Lc.Step.retOutUB`) ... -/
theorem past_lc_wrong {E : EnvSpec} {log : List Event} :
    Step [] E log (.ret (.ptr p0) .stop aR [] memB) none .wrong :=
  .retOutUB (fun _ _ _ _ h => by cases h) fun ⟨f, _, _, hp⟩ => past_no_prep f hp

/-- ... **and does not refuse**: a refusal needs the preparation at some choice. -/
theorem past_lc_not_refused {E : EnvSpec} {log : List Event} {l : Option Event} :
    ¬ Step [] E log (.ret (.ptr p0) .stop aR [] memB) l .refused := by
  intro h
  cases h with
  | retOutRefused _ hp _ _ => exact past_no_prep _ hp

/-- **Cfg goes wrong on the same return** (`Cfg.Step.retOutUB`) ... -/
theorem past_cfg_wrong {E : EnvSpec} {log : List Event} :
    Cfg.Step Cfg.SemTests.R [] E log (.run [] (.ret (some ⟨_, .temp Cfg.SemTests.xp⟩) []) aC [] memB) none .wrong :=
  .retOutUB (v := .ptr p0) (fun _ _ _ _ _ h => by cases h) rfl fun ⟨f, _, _, hp⟩ => past_no_prep f hp

/-- ... **and does not refuse**. -/
theorem past_cfg_not_refused {E : EnvSpec} {log : List Event} {l : Option Event} :
    ¬ Cfg.Step Cfg.SemTests.R [] E log (.run [] (.ret (some ⟨_, .temp Cfg.SemTests.xp⟩) []) aC [] memB) l .refused := by
  intro h
  cases h with
  | retOutRefused _ hv hp _ _ => cases hv; exact past_no_prep _ hp

end VerifiedCC.IR.Lc.SemTestsRetExpose
