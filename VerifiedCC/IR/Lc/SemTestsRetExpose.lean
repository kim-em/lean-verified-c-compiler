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

end VerifiedCC.IR.Lc.SemTestsRetExpose
