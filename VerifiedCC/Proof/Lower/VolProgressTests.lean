/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SInvAtTests
import VerifiedCC.IR.Lc.LowerTestsVolatile

/-!
# Progress at a volatile load, at `vol := true`

The load progress part of the cstep test (docs/design/VOLATILE.md,
c-2a-iii-2b). The state evaluates the volatile read `v` of
`C.SemTestsVolatile.vload`, discarded, in the activation `dblAct` of
`double f(void) { return 1.0; }` (`dblUnit`), over the memory where `v`
holds 7 (`mem 8 seven vI2`):

- the state has the progress invariant at the floats flag and at
  `vol := true` (`SInvAt ⟨true, true, false, false, false⟩`) and the jump facts (`JInv`), both
  proved: the read is a volatile scalar load (`VolOK`) whose operand is
  a designator (`VolKids`);
- so progress (`SInvAt.progress`) holds of it: it is not stuck;
- every step from it is the volatile read of 7 (`vState_step_read`):
  the event of address 20 and the 32-bit value 7, to the state `vNext`
  holding the value 7; no silent step, and none to undefined behaviour.
  So the step progress gives is that `Step.vol` (`vState_progress_read`);
- the execution of the read keeps both invariants at `vol := true`
  (`SInvAt.star`, `SJInvAt.star`), so `vNext` has them (`vNext_inv`);
- and the invariant holds at `vol := false` too, where `GR` admits the
  read as well (`GR`'s volatile cases do not depend on the flag).

Owner: the volatile lane (c-2a-iii-2b).
-/

namespace VerifiedCC.Proof.Lower.VolProgressTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend VerifiedCC.Proof.Lower VerifiedCC.Proof.Lower.TInvTests
open VerifiedCC.C.SemTestsVolatile VerifiedCC.IR.Lc.LowerTests VerifiedCC.IR.Lc.LowerTestsVolatile.E2E VerifiedCC.Proof.Lower.SInvAtTests

/-- The linked unit `dblUnit`. -/
abbrev LD : C.Linked := srcL [dblUnit]

/-- The state: the volatile read `v`, discarded, at the bottom of `f`'s
body, with `v` holding 7. -/
def vState : C.State := .expr vload .discard (.endBlock [] .stop) dblAct [] (mem 8 seven vI2)

/-- The read is a volatile scalar load (`VolOK`). -/
theorem vload_volOK : Progress.VolOK LD.target (LD.enums dblAct.unit) (.conv .lvalue (lv vintTy) false false []) C.SemTestsVolatile.intTy :=
  ⟨rfl, ⟨_, rfl, rfl⟩, rfl, id⟩

/-- It has the runtime expression facts (`GR`, through `NodeOK`'s
volatile disjunct). -/
theorem vload_gr : Progress.GR LD dblAct vload :=
  .op (.inr (.inr (.inr (.inr (.inl vload_volOK))))) (fun e h => by simp [Progress.seqRest] at h)
    (fun k hk => by simp only [List.mem_singleton] at hk; subst hk; exact .loc)
    (fun _ _ h => by cases h) (fun _ => .loc)

/-- `f`'s activation has its facts in the memory. -/
theorem act_ok : Progress.ActOK LD dblAct (mem 8 seven vI2) where
  sizes v hv := by simp [dblAct, jumpBody] at hv
  bound _ _ h := by cases h
  defn := ⟨dblFn.symbol, by simp [C.Linked.funDefIn, dblUnit, dblFn, dblAct]⟩
  inj _ _ _ h := by cases h
  resDest := rfl
  outDest := rfl
  vaLive b hb := by simp [Progress.vaBlocks, dblAct] at hb
  vaLocal _ _ h := by cases h

/-- **The state has the progress invariant at `vol := true`** (and at
the floats flag), proved. -/
theorem vState_sInv {vo : Bool} : Progress.SInvAt ⟨true, vo, false, false, false⟩ LD vState :=
  ⟨⟨minv7, ⟨List.nodup_nil, fun _ h => by simp [Progress.stkScopes, C.Cont.scopes] at h⟩, fun _ h => by cases h⟩,
    act_ok, dblUnit, [], rfl, .inl vload_gr, rfl, nofun, .inl rfl, .inl trivial,
    ⟨[], [], rfl, (fun _ h => by cases h), Or.inl ⟨rfl, rfl, rfl, fun _ h => by cases h⟩⟩⟩

/-- And the jump facts. -/
theorem vState_jInv : Progress.JInv vState :=
  ⟨trivial, trivial, fun _ h => by cases h⟩

/-- **Progress at the volatile load, at `vol := true`**: with the
invariant proved, `SInvAt.progress` applies, and the state is not final,
undefined, a bad environment or a trap, so it steps. -/
theorem vState_steps (E : C.EnvSpec) (log : List C.Event) : ∃ l s', C.Step LD E log vState l s' := by
  rcases Progress.SInvAt.progress (E := E) (log := log) dblUnit_unitsAt (vState_sInv (vo := true)) vState_jInv trivial (by simp) with
    h | h | h | h | h
  · cases h
  · cases h
  · cases h
  · cases h
  · rcases h with h | h
    · cases h
    · exact h

/-- `v` holding 7 reads 7, with the event of address 20, in this
activation (`VolStep` asks only the target). -/
theorem vState_volStep :
    C.VolStep LD dblAct vload (mem 8 seven vI2) (.vol false 20 (.mk 32 7))
      (.val (.int 7) [⟨false, 0, 4, 4, false, false, false, .plain⟩]) (mem 8 seven vI2) :=
  .load (c := .int 4 true) (al := 4) (b := 0) (off := 4) (base := 16) rfl rfl
    (.ofLoad (.mk (resolve4 (Nat.le_refl _)) rfl decode7) (by simp)) (by simp [C.WriteClash]) (reveal16 (off := 4))
    (.int rfl)

/-- **Every volatile step of the read is that one**: the event of address
20 and the 32-bit value 7, the value 7 read with its touch, and the
memory unchanged. -/
theorem vState_volStep_det {ev : C.Event} {r' : C.RExpr} {m' : C.Mem}
    (h : C.VolStep LD dblAct vload (mem 8 seven vI2) ev r' m') :
    ev = .vol false 20 (.mk 32 7) ∧ r' = .val (.int 7) [⟨false, 0, 4, 4, false, false, false, .plain⟩] ∧
      m' = mem 8 seven vI2 := by
  cases h with
  | load _ hacc hlv _ hr hvv =>
    cases hacc
    have key : ∀ {b off m₁ v}, (mem 8 seven vI2).LoadV (.int 4 true) 4 (.blk 0 4 .whole) b off m₁ v →
        b = 0 ∧ off = 4 ∧ m₁ = mem 8 seven vI2 ∧ v = .int 7 := fun hlv => by
      cases hlv with
      | wide _ hl₁ _ hp _ =>
        cases hl₁ with
        | mk hr _ _ =>
          cases hr
          cases hp with
          | mk hb _ _ hex =>
            obtain ⟨i, -, hu⟩ := hex
            simp only [mem, ↓reduceIte, Option.some.injEq] at hb
            subst hb
            simp only [blk, seven] at hu; split at hu <;> cases hu
      | other _ hl =>
        cases hl with
        | mk hres hb hd =>
          cases hres
          simp only [mem, ↓reduceIte, Option.some.injEq] at hb
          subst hb
          have hd' : C.Mem.Decode ((mem 8 seven vI2).commit (.blk 0 4 .whole) true) (.int 4 true)
              (([7, 0, 0, 0] : List (BitVec 8)).map .int) _ _ := hd
          cases hd' with
          | int he hi =>
            simp [C.Mem.intBytes, C.Mem.intByte] at hi; subst hi
            exact ⟨rfl, rfl, VerifiedCC.IR.Lc.LowerTestsVolatile.E2E.exposeInts_det _ he, rfl⟩
          | indet _ _ _ hi => simp [C.Mem.intBytes, C.Mem.intByte] at hi
    obtain ⟨rfl, rfl, rfl, rfl⟩ := key hlv
    obtain ⟨rfl, rfl⟩ := VerifiedCC.IR.Lc.LowerTestsVolatile.E2E.base_of_reveal rfl rfl hr
    have hav := C.SemTestsVolatile.volAbi_int hvv
    cases hvv
    exact ⟨by rw [hav]; rfl, rfl, rfl⟩

/-- The state after the read: the value 7, with the read's touch. -/
def vNext : C.State :=
  .expr (.val (.int 7) [⟨false, 0, 4, 4, false, false, false, .plain⟩]) .discard (.endBlock [] .stop) dblAct []
    (mem 8 seven vI2)

/-- **Its step is `Step.vol`**: the read of 7, with its event. -/
theorem vState_step_vol (E : C.EnvSpec) (log : List C.Event) :
    C.Step LD E log vState (some (.vol false 20 (.mk 32 7))) vNext :=
  .vol (noConflict_le1 _ (by decide)) .here vState_volStep


/-! ### Every step of the state is the volatile read

So the step progress gives is `Step.vol`: no silent step (`Red`, or one
to undefined behaviour) applies. -/

/-- The redexes of `vload`: itself, or its operand. -/
theorem plug_vload {r r' e' : C.RExpr} (h : C.Plug vload r r' e') : r = vload ∨ r = .loc (.blk 0 4 .whole) [] := by
  generalize hv : vload = e at h
  cases h with
  | here => subst hv; exact .inl rfl
  | @kid _ _ _ i _ _ _ _ hk hp =>
    simp only [vload, C.RExpr.op.injEq] at hv; obtain ⟨-, -, rfl⟩ := hv
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk; cases hp; exact .inr rfl
    · simp at hk
  | seqd => cases hv
  | pend => cases hv

/-- Plugging at `vload` itself replaces the whole expression. -/
theorem plug_vload_self {r' e' : C.RExpr} (h : C.Plug vload vload r' e') : e' = r' := by
  generalize hv : vload = e at h
  generalize hr : vload = r at h
  cases h with
  | here => rfl
  | @kid _ _ _ i _ _ _ _ hk hp =>
    simp only [vload, C.RExpr.op.injEq] at hv; obtain ⟨-, -, rfl⟩ := hv
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
      generalize hl : C.RExpr.loc (.blk 0 4 .whole) [] = k at hp
      cases hp <;> cases hl
    · simp at hk
  | seqd => cases hv
  | pend => cases hv

theorem plugRet_vload {r r' e' : C.RExpr} (h : C.PlugRet vload r r' e') : r = vload ∨ r = .loc (.blk 0 4 .whole) [] := by
  generalize hv : vload = e at h
  cases h with
  | here => subst hv; exact .inl rfl
  | @kid _ _ _ i _ _ _ _ hk hp =>
    simp only [vload, C.RExpr.op.injEq] at hv; obtain ⟨-, -, rfl⟩ := hv
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk; cases hp; exact .inr rfl
    · simp at hk
  | seqd => cases hv
  | pend => cases hv

theorem plug2_vload {r a ea b eb : C.RExpr} (h : C.Plug2 vload r a ea b eb) : r = vload ∨ r = .loc (.blk 0 4 .whole) [] := by
  generalize hv : vload = e at h
  cases h with
  | here => subst hv; exact .inl rfl
  | @kid _ _ _ i _ _ _ _ _ _ hk hp =>
    simp only [vload, C.RExpr.op.injEq] at hv; obtain ⟨-, -, rfl⟩ := hv
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk; cases hp; exact .inr rfl
    · simp at hk
  | seqd => cases hv
  | pend => cases hv

/-- Revealing more addresses leaves the memory as it is: its one block
is revealed and alive. -/
theorem revealMore7 {m₁ : C.Mem} (h : (mem 8 seven vI2).RevealMore m₁) : m₁ = mem 8 seven vI2 := by
  generalize hm : mem 8 seven vI2 = m at h
  induction h with
  | refl => rfl
  | @step _ _ _ b _ hr _ ih =>
    subst hm
    cases hr with
    | known => exact ih rfl
    | fresh hb _ ha =>
      by_cases h0 : b = 0
      · subst h0; simp [mem, blk] at hb; subst hb; cases ha
      · simp [mem, h0] at hb
  | dead hr _ ih =>
    subst hm
    cases hr with
    | @known b _ _ _ _ hb hal =>
      by_cases h0 : b = 0
      · subst h0; simp [mem, blk] at hb; subst hb; cases hal
      · simp [mem, h0] at hb
    | @fresh b _ _ _ _ hb hal =>
      by_cases h0 : b = 0
      · subst h0; simp [mem, blk] at hb; subst hb; cases hal
      · simp [mem, h0] at hb
    | none => exact ih rfl
    | other => exact ih rfl

/-- **Every step from the state is the volatile read of 7**: the event
of address 20 and the 32-bit value 7, to `vNext`. No silent step
applies, to a value or to undefined behaviour. -/
theorem vState_step_read (E : C.EnvSpec) (log : List C.Event) {l : Option C.Event} {s' : C.State}
    (h : C.Step LD E log vState l s') : l = some (.vol false 20 (.mk 32 7)) ∧ s' = vNext := by
  generalize hs : vState = s at h
  cases h
  all_goals try (simp only [vState, vload, C.State.expr.injEq, reduceCtorEq, false_and, and_false] at hs; done)
  all_goals (simp only [vState, C.State.expr.injEq] at hs; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hs)
  case alloca => rcases plugRet_vload ‹C.PlugRet vload _ _ _› with h | h <;> simp [vload] at h
  case allocaUB => rcases plug_vload ‹C.Plug vload _ _ _› with h | h <;> simp [vload] at h
  case atomic => rcases plugRet_vload ‹C.PlugRet vload _ _ _› with rfl | rfl <;> cases ‹C.AtomicStep _ _ _ _ _ _›
  case atomicUB =>
    rcases plug_vload ‹C.Plug vload _ _ _› with rfl | rfl <;> simp [C.AtomicRedex, vload, C.AtomicNodeIn] at *
  case atomicUBSome => rcases plug_vload ‹C.Plug vload _ _ _› with rfl | rfl <;> cases ‹C.AtomicUBSome _ _ _›
  case atomicVol => rcases plugRet_vload ‹C.PlugRet vload _ _ _› with rfl | rfl <;> cases ‹C.AtomicVolStep _ _ _ _ _ _ _›
  case atomicVolUB | atomicHitUB =>
    rcases plug_vload ‹C.Plug vload _ _ _› with rfl | rfl <;> simp [C.AtomicVolRedex, C.AtomicRedex, C.AtomicNodeIn, vload] at *
  case call =>
    rename_i hc
    cases hc <;> (rcases plug_vload ‹C.Plug vload _ _ _› with h | h <;> simp [vload] at h)
  case callPreUB => rcases plug_vload ‹C.Plug vload _ _ _› with h | h <;> simp [vload] at h
  case callPreCompUB => rcases plug_vload ‹C.Plug vload _ _ _› with h | h <;> simp [vload] at h
  case callUB => rcases plug_vload ‹C.Plug vload _ _ _› with h | h <;> simp [vload] at h
  case exprAggUB =>
    rcases plug_vload ‹C.Plug vload _ _ _› with h | h <;> simp only [vload, C.RExpr.op.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [C.AggNodeIn, lv, vintTy, Ast.Expr.ty, QualType.quals, QualType.ty] at *
  case exprConflictUB => exact absurd ‹C.ExprConflict vload› (noConflict_le1 _ (by decide))
  case exprStep =>
    have hp := ‹C.PlugRed vload _ _ _›
    unfold C.PlugRed at hp
    split at hp
    · rcases plugRet_vload hp with rfl | rfl <;> simp [vload, C.RExpr.isBuiltin] at *
    · rcases plug_vload hp with rfl | rfl
      · refine (VerifiedCC.C.noStep_of_imm (by simp [C.RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
          ‹C.Red _ vload _ _ _›).elim
        cases h with
        | defer => exact hnp _ _ rfl
        | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
        | load hv => revert hv; decide
        | loadNullptr hv => revert hv; decide
        | loadAgg hv => revert hv; decide
      · cases ‹C.Red _ (.loc _ _) _ _ _›
  case exprUB =>
    rcases plug_vload ‹C.Plug vload _ _ _› with rfl | rfl <;> simp [C.RedInSlice, C.NodeInSlice, vload, vintTy, lv, Ast.Expr.ty, QualType.quals] at *
  case exprUBSome =>
    exfalso
    rcases plug_vload ‹C.Plug vload _ _ _› with rfl | rfl
    · cases ‹C.RedUB _ vload _› with
      | placed _ hr _ => obtain ⟨-, hv, -⟩ := hr; revert hv; decide
      | picked _ _ _ hr _ => obtain ⟨-, hv, -⟩ := hr; revert hv; decide
      | bitField _ hb _ => cases hb
      | volBitField ha => cases ha
      | volCplxLoad _ hc => exact hc.elim
      | volVa ha => cases ha
      | volAgg ha _ _ hc => cases ha <;> cases hc
      | nullptrAccess hn => obtain ⟨hv, -⟩ := hn; revert hv; decide
      | volObj ha hv _ =>
        simp only [C.accessed, vload, lv, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨-, rfl, -⟩ := ha
        revert hv; decide
    · have hu := ‹C.RedUB _ (.loc (.blk 0 4 .whole) []) _›
      generalize hl : C.RExpr.loc (.blk 0 4 .whole) [] = r at hu
      cases hu <;> first
        | (cases hl; done)
        | (subst hl; exact absurd ‹C.RedInSlice _ _ (.loc _ _)› (by simp [C.RedInSlice]))
        | (subst hl; exact absurd ‹C.RedReadsPick _ _ _ (.loc _ _) _ _ _› (by rintro ⟨_, _, _, _, h, -⟩; simp [C.readTarget] at h))
        | (subst hl; exact absurd ‹C.NullptrRedex (.loc _ _)› (by simp [C.NullptrRedex]))
        | (subst hl; exact absurd ‹C.BFRedex _ _ (.loc _ _)› (fun h => by cases h))
        | (subst hl; exact absurd ‹C.accessed (.loc _ _) = some _› (by simp [C.accessed]))
  case stmtExprS => rcases plug_vload ‹C.Plug vload _ _ _› with h | h <;> simp [vload] at h
  case stmtExprUB => rcases plug_vload ‹C.Plug vload _ _ _› with h | h <;> simp [vload] at h
  case trap => rcases plug_vload ‹C.Plug vload _ _ _› with h | h <;> simp [vload] at h
  case vol =>
    have hp := ‹C.Plug vload _ _ _›
    rcases plug_vload hp with rfl | rfl
    · obtain ⟨rfl, rfl, rfl⟩ := vState_volStep_det ‹C.VolStep _ _ _ _ _ _ _›
      rw [plug_vload_self hp]; exact ⟨rfl, rfl⟩
    · cases ‹C.VolStep _ _ _ _ _ _ _›
  case volRMW => rcases plug2_vload ‹C.Plug2 vload _ _ _ _ _› with rfl | rfl <;> cases ‹C.VolRMW _ _ _ _ _ _ _ _›
  case volRMWReadConflictUB => rcases plug2_vload ‹C.Plug2 vload _ _ _ _ _› with rfl | rfl <;> cases ‹C.VolRMW _ _ _ _ _ _ _ _›
  case volRMWUB => rcases plug_vload ‹C.Plug vload _ _ _› with rfl | rfl <;> simp [C.VolRMWRedex, vload] at *
  case volUB =>
    rcases plug_vload ‹C.Plug vload _ _ _› with rfl | rfl
    · have hno := ‹¬∃ ev r'' m', C.VolStep LD dblAct vload _ ev r'' m'›
      cases ‹C.RevealPick _ _ vload _ _› with
      | reveal hm => rw [revealMore7 hm] at hno; exact absurd ⟨_, _, _, vState_volStep⟩ hno
      | pick hm hrp hpk =>
        rw [revealMore7 hm] at hrp hpk
        obtain ⟨t, p, c, al, h₁, -, -, -, hres⟩ := hrp
        simp only [C.readTarget, vload, Option.some.injEq, Prod.mk.injEq] at h₁
        obtain ⟨rfl, rfl⟩ := h₁
        cases hres
        cases hpk with
        | mk hb _ _ hu =>
          simp only [mem, ↓reduceIte, Option.some.injEq] at hb; subst hb
          obtain ⟨i, -, hi⟩ := hu
          simp only [blk, seven] at hi; split at hi <;> cases hi
    · exact absurd ‹C.VolRedex _ _ (.loc _ _)› (by simp [C.VolRedex])

/-- **So the step progress gives is the volatile read**: the state
steps (`SInvAt.progress`), and every step from it, the one progress
gives among them, is the read of 7 at address 20 (`Step.vol`) to
`vNext`, not a silent step or one to undefined behaviour (`Step.volUB`,
`Step.exprUB`). -/
theorem vState_progress_read (E : C.EnvSpec) (log : List C.Event) :
    ∃ l s', C.Step LD E log vState l s' ∧ l = some (.vol false 20 (.mk 32 7)) ∧ s' = vNext := by
  obtain ⟨l, s', h⟩ := vState_steps E log
  exact ⟨l, s', h, vState_step_read E log h⟩

/-- No silent redex rule steps it (`Red` asks a non-volatile lvalue for
a load): its step is the volatile one. -/
example (r' : C.RExpr) (m' : C.Mem) : ¬ C.Red ⟨LD, dblAct⟩ vload (mem 8 seven vI2) r' m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [C.RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load hv => revert hv; decide
  | loadNullptr hv => revert hv; decide
  | loadAgg hv => revert hv; decide

/-- The invariant at `vol := false` too: `GR`'s volatile cases do not
depend on the flag. -/
example : Progress.SInvAt ⟨true, false, false, false, false⟩ LD vState := vState_sInv

/-- **Preservation over the read, at `vol := true`**: the execution of
the read keeps both invariants (`SInvAt.star`, `SJInvAt.star`, generic in
`vol` since c-2a-iii-2b-1), so the state it reaches has them. -/
theorem vNext_inv (E : C.EnvSpec) (log : List C.Event) :
    Progress.SInvAt ⟨true, true, false, false, false⟩ LD vNext ∧ Progress.JInv vNext := by
  obtain ⟨l, s', h, rfl, rfl⟩ := vState_progress_read E log
  have hst : VerifiedCC.Sem.Star (C.openLTS LD E) (vState, log) ((some (.vol false 20 (.mk 32 7))).toList ++ [])
      (vNext, log ++ (some (.vol false 20 (.mk 32 7))).toList) :=
    .step (s' := (vNext, log ++ (some (.vol false 20 (.mk 32 7))).toList)) ⟨h, rfl⟩ (.refl _)
  exact ⟨Progress.SInvAt.star (vo := true) dblUnit_unitsAt hst vState_sInv,
    (Progress.SJInvAt.star (vo := true) dblUnit_unitsAt hst ⟨vState_sInv, vState_jInv⟩).2⟩

end VerifiedCC.Proof.Lower.VolProgressTests
