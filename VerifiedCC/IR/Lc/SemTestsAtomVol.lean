/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc.SemTests

/-!
# An atomic access to a volatile `int` makes its event (A5-1c-ii)

docs/design/ATOMICS.md, A5-1c-ii: an `aload`, `astore` or `armw` whose
access hits a volatile bit (`¬ NoVolHit`) is judged by
`AtomVolInstrStep` (`Lc.Step.atomVol`, `Cfg.Step.atomVol`), not by
`InstrStep`; when its access, reveal and values succeed it makes the
event of its access, and such a state is not undefined (`instrUB` and
`opUB` ask that neither rule steps). On the `volatile int[4]` of
`SemTests` (`memVD`, `memVDs`), four-byte accesses of `a[1]`:

* `lc_aload_vol`: an atomic load reads 7, its event a volatile read of
  7's bits at `0x1004`;
* `lc_astore_vol`: an atomic store of 7 writes it and places the array,
  its event a volatile write of 7's bits;
* `lc_armw_vol`: an atomic add of 1 reads 7 and writes 8 (`memR`), its
  one event a `volRMW` of 7's bits and 8's;
* `lc_aload_vol_step`, `lc_astore_vol_step`, `lc_armw_vol_step`,
  `cfg_aload_vol_step`: each steps with its event;
* `lc_aload_vol_not_wrong`, `cfg_aload_vol_not_wrong`: the load has no
  silent step to `.wrong`, though it has no ordinary step
  (`lc_aload_vol_no_instrStep`): without `instrUB`'s and `opUB`'s premise
  that it has no `AtomVolInstrStep`, each would go wrong; likewise the
  store and the read-modify-write (`lc_astore_vol_not_wrong`,
  `lc_armw_vol_not_wrong`, `cfg_astore_vol_not_wrong`,
  `cfg_armw_vol_not_wrong`);
* `lc_aload_plain_no_atomVol`, `lc_astore_plain_no_atomVol`: on the
  ordinary `int[4]` (`memArr`) the atomic load and store hit no volatile
  bit and have no `AtomVolInstrStep`.
-/

namespace VerifiedCC.IR.Lc.SemTestsAtomVol

open VerifiedCC.IR VerifiedCC.C VerifiedCC.IR.Lc VerifiedCC.IR.Lc.SemTests
open LeanCFrontend

/-- `t2 := atomic_load(t1)`, `t1 = &a[1]`. -/
def alI : Instr := .aload (t := .cint) ⟨2⟩ (.temp (t := .ptr) ⟨1⟩) 4 .seqCst .plain
/-- `atomic_store(t1, 7)`. -/
def asI : Instr := .astore (.temp (t := .ptr) ⟨1⟩) (ci 7) 4 .seqCst
/-- `t2 := atomic_fetch_add(t1, 1)`. -/
def armI : Instr := .armw .add (t := .cint) ⟨2⟩ (.temp (t := .ptr) ⟨1⟩) (ci 1) 4 .seqCst .plain

theorem memVDs_aligned : Mem.Aligned memVDs (.blk 0 4 .whole) 4 := by
  intro pl ⟨hc, _⟩
  have := (hc.1 0 _ memVDs_block).1
  simp only [Mem.setBytes, varr7, varr, arr] at this
  simp only [Ptr.loc, Mem.locOf]
  omega

/-- `a[1]` of the placed array is volatile. -/
theorem memVDs_hit : ¬ NoVolHit memVDs 0 4 4 := fun h =>
  h _ memVDs_block (C.Block.volBits_of_volAtB 4 0 (by decide) (by decide) (C.VolFacts.getLsbD_255 (by decide))
    (by decide +kernel))

/-- ... and so is the unplaced array's. -/
theorem memVD_hit : ¬ NoVolHit memVD 0 4 4 := fun h =>
  h varr (by simp [memVD, C.SemTests.mem1]) (C.Block.volBits_of_volAtB 4 0 (by decide) (by decide)
    (C.VolFacts.getLsbD_255 (by decide)) (by decide +kernel))

theorem memVDs_load :
    LoadAt .plain memVDs (Cfg.chunkOf .cint) 4 (.blk 0 4 .whole) 0 4 memVDs (.int 7) :=
  Mem.Load.mk (.blk memVDs_block rfl rfl (by decide) memVDs_aligned) memVDs_block (.int (ints := [7, 0, 0, 0])
    (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h)
      (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h) .nil)))) rfl)

/-- **An atomic load of a volatile `int`** reads 7, its event a volatile
read of 7's bits at `0x1004`. -/
theorem lc_aload_vol :
    AtomVolInstrStep ctxArr ρ₁ alI memVDs (.vol false (0x1000 + 4) (.mk 32 (BitVec.ofInt 32 7)))
      (ρ₁.set ⟨.cint, ⟨2⟩⟩ (.int 7)) memVDs :=
  .load (q := .blk 0 4 .whole) (b := 0) (off := 4) (by decide) memVDs_load memVDs_hit
    (Mem.Reveal.known memVDs_block rfl rfl) .int

/-- **An atomic store to a volatile `int`** writes 7 and places the
array, its event a volatile write of 7's bits at `0x1004`. -/
theorem lc_astore_vol :
    AtomVolInstrStep ctxArr ρ₁ asI memVD (.vol true (0x1000 + 4) (.mk 32 (BitVec.ofInt 32 7))) ρ₁ memVDs := by
  refine .store (q := .blk 0 4 .whole) (v := .int 7) (b := 0) (off := 4) (by decide) (by decide)
    (.mk (blk := varr) (.blk (blk := varr) (by simp [memVD, C.SemTests.mem1]) rfl rfl (by decide) (memVD_aligned 4 (by decide)))
      (by simp [memVD, C.SemTests.mem1]) (by writable_bytes) rfl) memVD_hit
    (Mem.Reveal.fresh (m := memVD') (b := 0) (blk := varr7) (a := 0x1000) (by simp [memVD', Mem.update, varr7]) rfl rfl
      ⟨by decide, by decide, by decide, fun b' blk' a' hne hb' _ _ => (by
        have h0 : memVD'.blocks b' = none := by simp [memVD', Mem.update, memVD, C.SemTests.mem1, hne]
        rw [h0] at hb'; cases hb'),
        _, (memVD'_eq ▸ C.SemTests.placement_one varr7 0x1000 (by decide) (by decide) (by decide)
          (by simp [varr7, Mem.setBytes, varr, arr]) : Mem.Placement memVD' _), rfl⟩)
    .int

/-- After the read-modify-write: `a[1]` holds 8. -/
def memR : Mem := memVDs.update 0 (Mem.setBytes { varr7 with addr := some 0x1000 } 4 ((bytesOfInt 4 8).map .int))

/-- **An atomic read-modify-write of a volatile `int`** is one event, a
`volRMW` of the old value's bits (7) and the new's (8), and writes 8
(`memR`). -/
theorem lc_armw_vol :
    AtomVolInstrStep ctxArr ρ₁ armI memVDs
      (.volRMW (0x1000 + 4) (.mk 32 (BitVec.ofInt 32 7)) (.mk 32 (BitVec.ofInt 32 8)))
      (ρ₁.set ⟨.cint, ⟨2⟩⟩ (.int 7)) memR := by
  have hb : memR.blocks 0
      = some (Mem.setBytes { varr7 with addr := some 0x1000 } 4 ((bytesOfInt 4 8).map .int)) := by
    simp [memR, Mem.update]
  exact .rmw (q := .blk 0 4 .whole) (b := 0) (off := 4) (y := .int 1) (z := .int 8) (by decide) (by decide)
    memVDs_load rfl
    (.mk (blk := { varr7 with addr := some 0x1000 }) (.blk memVDs_block rfl rfl (by decide) memVDs_aligned)
      memVDs_block (by writable_bytes) rfl)
    memVDs_hit (Mem.Reveal.known hb rfl rfl) .int .int

/-- The atomic load has no ordinary step: its access hits a volatile
bit (`NoVolHit`). -/
theorem lc_aload_vol_no_instrStep : ¬ ∃ ρ' m', InstrStep ctxArr ρ₁ alI memVDs ρ' m' := by
  rintro ⟨_, _, h⟩
  cases h with
  | aload hp hL hv =>
    simp only [Expr.eval, ρ₁, Cfg.Temps.set] at hp
    cases hp
    cases hL with
    | mk hr hb _ =>
      have : memVDs.norm (.blk 0 4 .whole) = .blk 0 4 .whole := rfl
      rw [this] at hr
      cases hr with
      | blk hb' =>
        rw [memVDs_block] at hb'; cases hb'
        exact memVDs_hit hv

variable {a : Act} {k : Cont} {stk : List Frame} {E : EnvSpec} {log : List Event}

/-- At `Lc`, the atomic load steps with its event. -/
theorem lc_aload_vol_step (hc : a.ctx [] = ctxArr) (ht : a.temps = ρ₁) :
    Lc.Step [] E log (.stmt (.instr alI) k a stk memVDs) (some (.vol false (0x1000 + 4) (.mk 32 (BitVec.ofInt 32 7))))
      (.stmt .skip k { a with temps := ρ₁.set ⟨.cint, ⟨2⟩⟩ (.int 7) }
        (recordEv stk (.vol false (0x1000 + 4) (.mk 32 (BitVec.ofInt 32 7)))) memVDs) :=
  .atomVol (by rw [hc, ht]; exact lc_aload_vol)

/-- **It is not undefined**: no silent step goes wrong. It has no
ordinary step (`lc_aload_vol_no_instrStep`), so without `instrUB`'s
premise that it has no `AtomVolInstrStep` it would go wrong. -/
theorem lc_aload_vol_not_wrong (hc : a.ctx [] = ctxArr) (ht : a.temps = ρ₁) :
    ¬ Lc.Step [] E log (.stmt (.instr alI) k a stk memVDs) none .wrong := by
  intro h
  cases h with
  | instrUB _ _ _ hna _ => rw [hc, ht] at hna; exact hna ⟨_, _, _, lc_aload_vol⟩
  | vaArgPlacedUB hva => cases hva
  | volUB hv => cases hv
  | call hcs => cases hcs
  | callUB hcl _ => cases hcl

/-- The store and the read-modify-write step with their events too ... -/
theorem lc_astore_vol_step (hc : a.ctx [] = ctxArr) (ht : a.temps = ρ₁) :
    Lc.Step [] E log (.stmt (.instr asI) k a stk memVD) (some (.vol true (0x1000 + 4) (.mk 32 (BitVec.ofInt 32 7))))
      (.stmt .skip k { a with temps := ρ₁ } (recordEv stk (.vol true (0x1000 + 4) (.mk 32 (BitVec.ofInt 32 7)))) memVDs) :=
  .atomVol (by rw [hc, ht]; exact lc_astore_vol)

theorem lc_armw_vol_step (hc : a.ctx [] = ctxArr) (ht : a.temps = ρ₁) :
    Lc.Step [] E log (.stmt (.instr armI) k a stk memVDs)
      (some (.volRMW (0x1000 + 4) (.mk 32 (BitVec.ofInt 32 7)) (.mk 32 (BitVec.ofInt 32 8))))
      (.stmt .skip k { a with temps := ρ₁.set ⟨.cint, ⟨2⟩⟩ (.int 7) }
        (recordEv stk (.volRMW (0x1000 + 4) (.mk 32 (BitVec.ofInt 32 7)) (.mk 32 (BitVec.ofInt 32 8)))) memR) :=
  .atomVol (by rw [hc, ht]; exact lc_armw_vol)

/-- ... and neither goes wrong silently. -/
theorem lc_astore_vol_not_wrong (hc : a.ctx [] = ctxArr) (ht : a.temps = ρ₁) :
    ¬ Lc.Step [] E log (.stmt (.instr asI) k a stk memVD) none .wrong := by
  intro h
  cases h with
  | instrUB _ _ _ hna _ => rw [hc, ht] at hna; exact hna ⟨_, _, _, lc_astore_vol⟩
  | vaArgPlacedUB hva => cases hva
  | volUB hv => cases hv
  | call hcs => cases hcs
  | callUB hcl _ => cases hcl

theorem lc_armw_vol_not_wrong (hc : a.ctx [] = ctxArr) (ht : a.temps = ρ₁) :
    ¬ Lc.Step [] E log (.stmt (.instr armI) k a stk memVDs) none .wrong := by
  intro h
  cases h with
  | instrUB _ _ _ hna _ => rw [hc, ht] at hna; exact hna ⟨_, _, _, lc_armw_vol⟩
  | vaArgPlacedUB hva => cases hva
  | volUB hv => cases hv
  | call hcs => cases hcs
  | callUB hcl _ => cases hcl

/-- The Cfg state of the atomic load, in an activation of `ctxArr`'s
slots holding `ρ₁`. -/
def actA : Cfg.Act := Cfg.SemTests.act Cfg.SemTests.twoWay ρ₁ ctxArr.slot

theorem actA_ctx : actA.ctx [] = ctxArr := rfl

variable {stkC : List Cfg.Frame}

/-- At `Cfg`'s shared rules, the atomic load steps with its event. -/
theorem cfg_aload_vol_step :
    Cfg.Step instrSem [] E log (.run [.op alI] (.ret none) actA stkC memVDs)
      (some (.vol false (0x1000 + 4) (.mk 32 (BitVec.ofInt 32 7))))
      (.run [] (.ret none) { actA with temps := ρ₁.set ⟨.cint, ⟨2⟩⟩ (.int 7) }
        (Cfg.recordEv stkC (.vol false (0x1000 + 4) (.mk 32 (BitVec.ofInt 32 7)))) memVDs) :=
  .atomVol rfl lc_aload_vol.atomVolEv lc_aload_vol

/-- **Nor at `Cfg`**: no silent step goes wrong, though there is no
ordinary step; without `opUB`'s premise it would. -/
theorem cfg_aload_vol_not_wrong :
    ¬ Cfg.Step instrSem [] E log (.run [.op alI] (.ret none) actA stkC memVDs) none .wrong := by
  intro h
  cases h with
  | opUB _ _ _ hna _ => exact hna ⟨_, _, _, lc_aload_vol.atomVolEv, lc_aload_vol⟩
  | vaArgPlacedUB hva => cases hva
  | volUB hv => cases hv

/-- Nor do the store and the read-modify-write at `Cfg`. -/
theorem cfg_astore_vol_not_wrong :
    ¬ Cfg.Step instrSem [] E log (.run [.op asI] (.ret none) actA stkC memVD) none .wrong := by
  intro h
  cases h with
  | opUB _ _ _ hna _ => exact hna ⟨_, _, _, lc_astore_vol.atomVolEv, lc_astore_vol⟩
  | vaArgPlacedUB hva => cases hva
  | volUB hv => cases hv

theorem cfg_armw_vol_not_wrong :
    ¬ Cfg.Step instrSem [] E log (.run [.op armI] (.ret none) actA stkC memVDs) none .wrong := by
  intro h
  cases h with
  | opUB _ _ _ hna _ => exact hna ⟨_, _, _, lc_armw_vol.atomVolEv, lc_armw_vol⟩
  | vaArgPlacedUB hva => cases hva
  | volUB hv => cases hv

/-- **A non-hit control**: on the ordinary `int[4]` (`memArr`) the
atomic load hits no volatile bit, and has no `AtomVolInstrStep`. -/
theorem lc_aload_plain_no_atomVol : ¬ ∃ ev ρ' m', AtomVolInstrStep ctxArr ρ₁ alI memArr ev ρ' m' := by
  rintro ⟨_, _, _, h⟩
  cases h with
  | load _ _ hv =>
    exact hv (NoVolHit.of_none fun blk hb j k => by
      simp only [memArr] at hb
      split at hb
      · cases hb; exact declTy_noVol rfl j k
      · cases hb)

/-- ... and the atomic store to it has none either. -/
theorem lc_astore_plain_no_atomVol : ¬ ∃ ev ρ' m', AtomVolInstrStep ctxArr ρ₁ asI memArr ev ρ' m' := by
  rintro ⟨_, _, _, h⟩
  cases h with
  | store _ _ _ hv =>
    exact hv (NoVolHit.of_none fun blk hb j k => by
      simp only [memArr] at hb
      split at hb
      · cases hb; exact declTy_noVol rfl j k
      · cases hb)

end VerifiedCC.IR.Lc.SemTestsAtomVol
