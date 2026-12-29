/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SimStmtInit

/-!
# Step lemmas: entering a block

The lowered `scope` allocates its slots as C's block allocates its
objects (`allocSlots_allocLocals`, `allocLocals_allocSlots`), from
memories equal but for `extCalls` (`AllocLocals.ext`): the results match,
the body's statements then the end of the block; or both are undefined
(`block_run`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

variable {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {fl : Bool}
variable {bf : Bool}

/-- C's allocation of a block's objects, with other external
definitions. -/
theorem _root_.VerifiedCC.C.AllocLocals.ext {L : C.Linked} {a a' : C.Act} {m m₁ : C.Mem} {xs bs}
    (h : C.AllocLocals L a m xs a' m₁ bs) (d : String → Option (Nat × List C.ExtCall)) :
    C.AllocLocals L a (m.withExt d) xs a' (m₁.withExt d) bs := by
  induction h with
  | nil => exact .nil
  | cons hlv hsz hpl _ ih => exact .cons hlv hsz hpl ih

/-- **Entering a block.** -/
theorem block_run {am : Bool} {vo : Bool} {EM : EMatch} (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) {log i S K a' stk' m' xs body k a stk m l t' P X n₀ ss sts n₁ L B}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E) (hV : X.vars = funcVars a.body)
    (hxs : xs.toList.map X.E.slotOf = ss.map some) (hb : LowSLAt fl X body.toList n₀ sts n₁) (hk : LowKAt fl X k L B)
    (hc : cfg S K = (.scope ss (seqList sts) :: L, B)) (hm : MemEq m m')
    (hstk : StkRAt EM ps us fl stk stk') (hd : DstChain a'.fn.sig.ret stk') (hn : ¬ Stutter S K)
    (hinv : InvAt ⟨fl, vo, false, am, false⟩ ps (.stmt (.block xs body) k a stk m) bf) (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl EM ps us E i (.stmt (.block xs body) k a stk m, log) l t' := by
  obtain ⟨rfl, hK⟩ := head_of_cfg hn hc
  obtain ⟨-, -, P₀, B₀, -, hg, -⟩ := hinv.sinv
  have hcs : (srcL ps).comps a.unit = P.composites := CStep.comps_of_unit hA.prog
  have hes : (srcL ps).enums a.unit = P.enums := CStep.enums_of_unit hA.prog
  have hlv : ∀ x ∈ xs.toList, ∃ lv, a.localVar x = some lv := fun x hx => by
    obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.1 (hg.block.2.1 x hx)
    obtain ⟨lv, hlv, -⟩ := Progress.varTy_localVar hty
    exact ⟨lv, hlv⟩
  have hok : SlotsOK (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) X.E.slotOf a'.fn.slots a := by
    rw [hS.units.target, hX, hcs, hes]; exact hA.ok
  have hr : SlotR X.E.slotOf a'.slots a.locals := by rw [hX]; exact hA.slots
  have hk' : LowKAt fl X k (kflat K).1 (kflat K).2 := by rw [hK]; exact hk
  cases h with
  | @scope _ _ _ _ _ _ σ' m₁ bs ha =>
    obtain ⟨a₁, hal, hr', hfn, hbd, hu⟩ := allocSlots_allocLocals (L := srcL ps) hA.declTy hok hr hxs hlv ha
    have hal' := hal.ext m.extCalls
    rw [← hm.eq_withExt] at hal'
    have hA₁ : ActRAt fl ps us P a₁ { a' with slots := σ' } := hA.alloc (by rw [← hX]; exact hr') hfn hbd hu (allocLocals_va hal) (C.allocLocals_resDest hal)
    exact reach_step (.block hal') (.stmt (i := meas (seqList sts) (.scope bs K)) hA₁ (by rw [hbd]; exact hX) (by rw [hbd]; exact hV)
      (.run (LowSAt.null (n := 0)) (.seq hb (.endBlock hk')) (by simp [cfg, flatS, flatS_seqList, kflat])
        (memEq_withExt _ _)) (Nat.le_refl _) hstk hd)
  | scopeUB _ hno =>
    refine reach_wrong (.blockUB (localVar_sized hok hxs hlv) ?_)
    rintro ⟨a₁, m₁, bs, hal⟩
    have hal' := hal.ext m'.extCalls
    rw [hm] at hal'
    obtain ⟨σ', h'⟩ := allocLocals_allocSlots (σ := a'.slots) hal' hA.declTy hok hxs
    exact hno ⟨σ', _, bs, h'⟩

end VerifiedCC.Proof.Lower
