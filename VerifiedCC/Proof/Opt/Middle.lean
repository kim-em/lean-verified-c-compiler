/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.Pass
import VerifiedCC.Proof.Opt.SlotsSsa
import VerifiedCC.Proof.Opt.SlotsLinearise
import VerifiedCC.Proof.Lower.LinChecks
import VerifiedCC.Compile.Pipeline
import VerifiedCC.Proof.Prune.Basic
import VerifiedCC.Proof.Ssa.Form

/-!
# The passes' input: `Pre` of the middle end's output

docs/design/OPT.md, section 2.1. The schedule (`Opt.run_refines`) takes
`Opt.Pre` of each unit it runs on, `middle lc` for a lowered unit `lc`
(`Compile.middleAt`). `pre_middle` proves it from the checks after
lowering (`Lc.Ok`) and positive slot sizes, which `Main/Compose.lean`
reads from the check after the passes (`progExtra`, through the
headers the passes keep):

* `Cfg.Ok`: `Linearise.ok`, kept by the prune (`Prune.prune_ok`) and
  SSA construction (`Ssa.ssa_ok`);
* the blocks' parameters without duplicates: none in the linearised
  code (`Linearise.noParams`), and SSA construction's are distinct
  (`Ssa.rwBlock_params_nodup`);
* calls agreeing with their signatures and returned values of the
  result type (`ProgCommon.calls`, `.rets`): `Lc.Ok`'s (`Stmt.check`),
  carried through linearisation (`Linearise.every_blocks`), the prune
  (`progBody_prune`) and SSA construction (`ssa_progBody`);
* the slot discipline: `linearise_slotDisc`, kept by the prune
  (`slotDisc_prune`) and SSA construction (`ssa_slotDisc`).

The prune keeps the headers and a subset of the blocks, so it keeps
each of these.

The schedule also takes SSA of the non-floating temporaries
(`Cfg.SsaInt`) of each unit (`ssaInt_middle`): SSA construction's
(`Ssa.construct_ssaInt`), from `Cfg.Ok` and the blocks' distinct
parameters of the pruned linearised unit.
-/

namespace VerifiedCC.Compile.Linearise

open VerifiedCC.IR

/-- The blocks of a linearised `Lc.Ok` unit have distinct parameters
(SSA construction's premise): they have none (`Linearise.every_blocks`
gives the empty list, from which this follows). -/
theorem noParams {q : Lc.Unit} (hok : Lc.Ok q) :
    ∀ f ∈ (linearise q).funcs, ∀ lb ∈ f.blocks, lb.2.params.Nodup := by
  intro f hf lb hlb
  simp only [linearise, List.mem_map] at hf
  obtain ⟨fn, hfn, rfl⟩ := hf
  have hck : fn.check = true := by
    simp only [Lc.Ok, Lc.Unit.check, Bool.and_eq_true, List.all_eq_true] at hok; exact hok.2 fn hfn
  have h2 : fn.body.check fn.sig.ret 0 = true := by
    simp only [Lc.Func.check, Bool.and_eq_true] at hck; exact hck.1.1.1.1.1.2
  rw [(every_blocks (PR := fun v => ∀ e, v = some e → some e.1 = fn.sig.ret)
    (fun _ h => nomatch h) (Lc.Stmt.Every.of_check_dyn _ h2) lb hlb).1]
  exact List.nodup_nil

end VerifiedCC.Compile.Linearise

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile VerifiedCC.Compile.Opt

/-- `callTypedB` is `Bridge.CallTyped`. -/
theorem callTyped_of {i : Cfg.Inst} (h : callTypedB i = true) : Bridge.CallTyped i := by
  cases i with
  | op i =>
    cases i with
    | call dst f sig args =>
      simp only [callTypedB, Instr.sigOk, Bool.and_eq_true, beq_iff_eq] at h
      refine ⟨h.1, fun x hx => ?_⟩
      subst hx
      have h2 := h.2; simp at h2; exact h2.symm
    | _ => trivial
  | _ => trivial

/-- `retTypedB` is `Bridge.RetTyped`. -/
theorem retTyped_of {fn : Cfg.Func} {t : Cfg.Term} (h : retTypedB fn t = true) : Bridge.RetTyped fn t := by
  cases t with
  | ret v _ =>
    cases v with
    | some e => simpa [retTypedB, Bridge.RetTyped] using h
    | none => trivial
  | _ => trivial

/-- `progExtra`'s blocks' half: every call agrees with its signature, and
every returned value is of the result type. -/
def progBody (g : Cfg.Unit) : Bool :=
  g.funcs.all fun fn => fn.blocks.all fun lb => lb.2.body.all callTypedB && retTypedB fn lb.2.term

theorem progBody_linearise {q : Lc.Unit} (hok : Lc.Ok q) :
    progBody (linearise q) = true := by
  simp only [progBody, List.all_eq_true, Bool.and_eq_true]
  intro f hf lb hlb
  simp only [linearise, List.mem_map] at hf
  obtain ⟨fn, hfn, rfl⟩ := hf
  have hck : fn.check = true := by
    simp only [Lc.Ok, Lc.Unit.check, Bool.and_eq_true, List.all_eq_true] at hok; exact hok.2 fn hfn
  have h2 : fn.body.check fn.sig.ret 0 = true := by
    simp only [Lc.Func.check, Bool.and_eq_true] at hck; exact hck.1.1.1.1.1.2
  have hb := Linearise.every_blocks (PR := fun v => ∀ e, v = some e → some e.1 = fn.sig.ret)
    (fun _ h => nomatch h) (Lc.Stmt.Every.of_check_dyn _ h2) lb hlb
  refine ⟨fun i hi => ?_, ?_⟩
  · have := hb.2.1 i hi
    cases i with
    | op i => exact this
    | _ => rfl
  · have := hb.2.2
    revert this
    cases lb.2.term with
    | ret v _ =>
      cases v with
      | some e => intro h; simp only [retTypedB, lineariseFunc]; exact decide_eq_true (h.1 e rfl)
      | none => intro _; rfl
    | _ => intro _; rfl

/-- **SSA construction keeps `progBody`** (as `Ssa.ssa_progExtra`). -/
theorem ssa_progBody {g : Cfg.Unit} (h : progBody g = true) : progBody (ssa g) = true := by
  simp only [progBody, List.all_eq_true, Bool.and_eq_true] at h ⊢
  intro fn hfn
  simp only [ssa, List.mem_map] at hfn
  obtain ⟨f, hf, rfl⟩ := hfn
  have hb := h f hf
  cases hk : Ssa.ok f with
  | false => rw [Proof.Ssa.func_not_ok hk]; exact hb
  | true =>
    have key : ∀ lb ∈ (Ssa.pre f).blocks, (∀ i ∈ lb.2.body, callTypedB i = true) ∧ retTypedB f lb.2.term = true :=
      Proof.Ssa.pre_blocks_cases hb (fun _ => ⟨by simp [Ssa.entryBlock], rfl⟩)
    intro lb hlb
    obtain ⟨b, hb', e⟩ := Proof.Ssa.mem_func_blocks hk hlb
    rw [e]
    refine ⟨?_, ?_⟩
    · intro i hi
      obtain ⟨i, hi', σ, n, rfl⟩ := Proof.Ssa.mem_rwBody hi
      rw [Proof.Ssa.callTypedB_rwInst]; exact (key _ hb').1 i hi'
    · simp only [Ssa.rwBlock]
      rw [Proof.Ssa.retTypedB_rwTerm]; exact (key _ hb').2

/-- The blocks of SSA construction's output have distinct parameters, if
its input's have. -/
theorem ssa_nodup {g : Cfg.Unit} (h : ∀ f ∈ g.funcs, ∀ lb ∈ f.blocks, lb.2.params.Nodup) :
    ∀ f ∈ (ssa g).funcs, ∀ lb ∈ f.blocks, lb.2.params.Nodup := by
  intro fn hfn lb hlb
  simp only [ssa, List.mem_map] at hfn
  obtain ⟨f, hf, rfl⟩ := hfn
  cases hk : Ssa.ok f with
  | false => rw [Proof.Ssa.func_not_ok hk] at hlb; exact h f hf lb hlb
  | true =>
    obtain ⟨b, hb, e⟩ := Proof.Ssa.mem_func_blocks hk hlb
    rw [e]
    exact Proof.Ssa.rwBlock_params_nodup hk hb

/-- The prune keeps `progBody`: it keeps the signatures and a subset of
the blocks. -/
theorem progBody_prune {g : Cfg.Unit} (h : progBody g = true) : progBody (prune g) = true := by
  simp only [progBody, List.all_eq_true, Bool.and_eq_true, Proof.Prune.prune_funcs, List.mem_map] at h ⊢
  rintro _ ⟨f, hf, rfl⟩ ⟨l, b⟩ hb
  have := h f hf (l, b) (Proof.Prune.mem_pruneFunc_blocks hb)
  refine ⟨this.1, ?_⟩
  have e : retTypedB (pruneFunc f) b.term = retTypedB f b.term := by
    unfold retTypedB; split <;> simp
  exact e ▸ this.2

theorem noParams_prune {g : Cfg.Unit} (h : ∀ f ∈ g.funcs, ∀ lb ∈ f.blocks, lb.2.params.Nodup) :
    ∀ f ∈ (prune g).funcs, ∀ lb ∈ f.blocks, lb.2.params.Nodup := by
  intro f hf lb hlb
  rw [Proof.Prune.prune_funcs] at hf
  obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf
  exact h f₀ hf₀ lb (Proof.Prune.mem_pruneFunc_blocks (l := lb.1) (b := lb.2) hlb)

theorem slotDisc_prune {g : Cfg.Unit} (h : SlotDisc g) : SlotDisc (prune g) := by
  intro f hf
  rw [Proof.Prune.prune_funcs] at hf
  obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf
  exact Proof.Prune.funcDisc_pruneFunc (h f₀ hf₀)

/-- **`Pre` of the middle end's output** for an `Lc.Ok` unit whose slots
have positive sizes. -/
theorem pre_middle {lc : Lc.Unit} (hok : Lc.Ok lc) (hpos : ∀ fn ∈ (middle lc).funcs, ∀ d ∈ fn.slots, 0 < d.size) :
    Pre (middle lc) := by
  have hok' := Proof.Prune.prune_ok (Linearise.ok hok)
  have hb := ssa_progBody (progBody_prune (progBody_linearise hok))
  simp only [progBody, List.all_eq_true, Bool.and_eq_true] at hb
  refine ⟨Proof.Ssa.ssa_ok hok', ssa_nodup (noParams_prune (Linearise.noParams hok)), ⟨hpos, ?_, ?_⟩,
    ssa_slotDisc hok' (slotDisc_prune (linearise_slotDisc hok))⟩
  · intro fn hfn l blk hl i hi
    exact callTyped_of ((hb fn hfn (l, blk) hl).1 i hi)
  · intro fn hfn l blk hl
    exact retTyped_of (hb fn hfn (l, blk) hl).2

/-- **SSA of the non-floating temporaries of the middle end's output**
for an `Lc.Ok` unit. -/
theorem ssaInt_middle {lc : Lc.Unit} (hok : Lc.Ok lc) : Cfg.SsaInt (middle lc) :=
  Proof.Ssa.construct_ssaInt (Proof.Prune.prune_ok (Linearise.ok hok)) (noParams_prune (Linearise.noParams hok))

end VerifiedCC.Proof.Opt
