/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.VolProgressTests
import VerifiedCC.Proof.Lower.TInvStep
import VerifiedCC.Proof.Lower.ExprStepOf

/-!
# The typing invariant over a volatile load, at `vol := true`

The load simulation part of the cstep test (docs/design/VOLATILE.md,
c-2a-iii-2c). The state evaluates the lvalue conversion of the global
`v` (a volatile read) in `volatile int v; int f(void) { v; }` (`pUnit`),
with a synthetic designator, already evaluated to the `volatile int` object of `C.SemTestsVolatile`, revealed
at 16, discarded, over the
memory where the object holds 7 (`mem 8 seven vI2`):

- the unit is typed at `vol := true` and not at `vol := false`
  (`pUnit_checkAt`): the global `v` is a volatile lvalue;
- the state has the progress invariant at `vol := true` (`pState_sInv`)
  and the typing invariant there (`pState_tInv`), both proved;
- its step is the volatile read of 7 (`Step.vol`, `pState_step_vol`),
  with the event of address 20 and the 32-bit value 7;
- the typing invariant holds after it (`pNext_tInv`), by
  `TInvAt.cstep` with the progress invariant `hsi` the proved one, not
  assumed;
- and a concrete check of the C helper `exprCode_volStep` uses
  (`rstar_vol`), applied to that already built `VolStep`
  (`pState_rstar_vol`): C makes the step with that event, or goes wrong
  silently (`SilentBad`), the helper's two outcomes. It does not apply
  `exprCode_volStep`: the linked fixture that does is assigned to #1387,
  which does not have it yet.

The pipeline refuses the unit until c-2c sets `vol := true` in
`Typed.check` and admits volatile globals; the flip's test of the whole
simulation reuses this source unit and test pattern, not these exact
states: here the read is at offset 4 of a synthetic eight-byte block 0,
which no invariant here relates to the linked object of `v`, and the
memory has no block for `f`. The lowering's invariant (`InvAt`, its
globals' facts, `InvAt.globalTys`) needs a block for each linked symbol
at its startup type, so that test builds properly linked states.

Owner: the volatile lane (c-2a-iii-2c).
-/

namespace VerifiedCC.Proof.Lower.VolCStepTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend VerifiedCC.Proof.Lower VerifiedCC.Proof.Lower.TInvTests
open VerifiedCC.C.SemTestsVolatile VerifiedCC.IR.Lc.LowerTests VerifiedCC.IR.Lc.LowerTestsVolatile.E2E
open VerifiedCC.Proof.Lower.SInvAtTests VerifiedCC.Proof.Lower.VolProgressTests

/-- `volatile int v;`, a tentative definition. -/
def vG : GlobalVar where
  name := "v"
  symbol := "v"
  type := vintTy
  linkage := Linkage.external
  status := DefStatus.tentative
  threadLocal := false
  align := 4
  loc := pos0

/-- The volatile lvalue `v` (`C.SemTestsVolatile.lv`). -/
abbrev vDeref : Ast.Expr := lv vintTy

/-- `v`, read: the lvalue conversion of the volatile lvalue `v`. -/
def readVP : Ast.Expr := .mk (.conv .lvalue vDeref false false []) C.SemTestsVolatile.intTy .rvalue pos0

def pBody : FunctionBody := jumpBody (.block #[] #[.expr readVP])

/-- `int f(void) { v; }`. -/
def pFn : FunctionDecl := { constFn with body := some pBody }

/-- `volatile int v; int f(void) { v; }`. -/
def pUnit : Ast.Program := { (default : Ast.Program) with globals := #[vG], functions := #[pFn] }

/-- **The unit is typed at `vol := true`**, and not at `vol := false`:
the global `v` is a volatile lvalue. -/
theorem pUnit_checkAt : (Typed.checkAt true pUnit false true, Typed.checkAt true pUnit) = (true, false) := by
  decide +kernel

theorem pUnit_typed : ∀ P ∈ [pUnit], Typed.checkAt true P false true = true := fun P hP => by
  simp at hP; subst hP; exact (Prod.mk.inj pUnit_checkAt).1

abbrev LP : C.Linked := srcL [pUnit]

/-- An activation of `f`. -/
def pAct : C.Act := { unit := 0, fn := pFn, body := pBody, locals := fun _ => none, va := none }

/-- The read, its designator evaluated to the object. -/
def pLoad : C.RExpr := .op (.conv .lvalue (vDeref) false false []) C.SemTestsVolatile.intTy [.loc (.blk 0 4 .whole) []]

/-- The state: the read, discarded, at the bottom of `f`'s body, with
the object holding 7. -/
def pState : C.State := .expr pLoad .discard (.endBlock [] .stop) pAct [] (mem 8 seven vI2)

/-- The read is a volatile scalar load (`VolOK`). -/
theorem pLoad_volOK : Progress.VolOK LP.target (.conv .lvalue (vDeref) false false []) C.SemTestsVolatile.intTy :=
  ⟨rfl, ⟨_, rfl, rfl⟩, rfl, id⟩

theorem pLoad_gr : Progress.GR LP pAct pLoad :=
  .op (.inr (.inr (.inr (.inr pLoad_volOK)))) (fun e h => by simp [Progress.seqRest] at h)
    (fun k hk => by simp only [List.mem_singleton] at hk; subst hk; exact .loc)
    (fun _ _ h => by cases h) (fun _ => .loc)

theorem pAct_ok : Progress.ActOK LP pAct (mem 8 seven vI2) where
  sizes v hv := by simp [pAct, pBody, jumpBody] at hv
  bound _ _ h := by cases h
  defn := ⟨pFn.symbol, by simp [C.Linked.funDefIn, pUnit, pFn, pAct]⟩
  inj _ _ _ h := by cases h
  resDest := rfl
  vaLive b hb := by simp [Progress.vaBlocks, pAct] at hb
  vaLocal _ _ h := by cases h

/-- **The progress invariant at `vol := true`**, proved. -/
theorem pState_sInv {vo : Bool} : Progress.SInvAt true vo LP pState :=
  ⟨⟨minv7, ⟨List.nodup_nil, fun _ h => by simp [Progress.stkScopes, C.Cont.scopes] at h⟩, fun _ h => by cases h⟩,
    pAct_ok, pUnit, [], rfl, .inl pLoad_gr, rfl, .inl rfl, trivial,
    ⟨[], [], rfl, (fun _ h => by cases h), Or.inl ⟨rfl, rfl, rfl, fun _ h => by cases h⟩⟩⟩

/-- **The typing invariant at `vol := true`**: the read is typed there
(`TRAt`), its operand evaluated. -/
theorem pState_tInv : TInvAt [pUnit] true true pState :=
  ⟨.inl ⟨pUnit, rfl, .op ⟨.rvalue, pos0, .inl (by decide +kernel)⟩
      (fun k hk => by simp only [List.mem_singleton] at hk; subst hk; exact .loc),
    trivial, trivial⟩, fun _ h => nomatch h⟩

/-- Its volatile step: the read of 7, with the event of address 20. -/
theorem pLoad_volStep :
    C.VolStep LP pLoad (mem 8 seven vI2) (.vol false 20 (.mk 32 7))
      (.val (.int 7) [⟨false, 0, 4, 4, false, false, false, .plain⟩]) (mem 8 seven vI2) := by
  unfold pLoad
  exact C.VolStep.load (L := LP) (e := vDeref) (fp := []) (m := mem 8 seven vI2) (c := .int 4 true) (al := 4) (b := 0) (off := 4) (base := 16) rfl rfl
    (.ofLoad (.mk (resolve4 (Nat.le_refl _)) rfl decode7) (by simp)) (by simp [C.WriteClash]) (reveal16 (off := 4))
    (.int rfl)

/-- The state after the read: the value 7, with the read's touch. -/
def pNext : C.State :=
  .expr (.val (.int 7) [⟨false, 0, 4, 4, false, false, false, .plain⟩]) .discard (.endBlock [] .stop) pAct []
    (mem 8 seven vI2)

/-- **Its step is `Step.vol`**: the read of 7, with its event. -/
theorem pState_step_vol (E : C.EnvSpec) (log : List C.Event) :
    C.Step LP E log pState (some (.vol false 20 (.mk 32 7))) pNext :=
  .vol (noConflict_le1 _ (by decide)) .here pLoad_volStep

theorem pUnit_noSret : ∀ P ∈ [pUnit], C.NoSret P := fun P hP d hd b hb => by
  simp only [List.mem_singleton] at hP; subst hP
  have hd' : d = pFn := by simpa [pUnit] using hd
  subst hd'
  decide +kernel

/-- **The typing invariant over the read, at `vol := true`**
(`TInvAt.cstep`), from the progress invariant proved of the state. -/
theorem pNext_tInv (E : C.EnvSpec) (log : List C.Event) : TInvAt [pUnit] true true pNext :=
  TInvAt.cstep pUnit_typed pUnit_noSret (pState_step_vol E log) pState_sInv pState_tInv

/-- **A concrete check of the C helper** `exprCode_volStep` uses at a
read's `vload` (`rstar_vol`), at the state: C makes
the read, with its event, to `pNext`, or silently goes wrong on
conflicting accesses. -/
theorem pState_rstar_vol (E : C.EnvSpec) (log : List C.Event) :
    VerifiedCC.Sem.Plus (C.openLTS LP E) (pState, log) [.vol false 20 (.mk 32 7)]
        (pNext, log ++ [.vol false 20 (.mk 32 7)]) ∨
      VerifiedCC.Sem.SilentBad (C.openLTS LP E) (pState, log) :=
  rstar_vol (E := E) (c := .discard) (k := .endBlock [] .stop) (stk := []) (log := log) CStep.IsCtx.id
    (x := pLoad) .refl pLoad_volStep

end VerifiedCC.Proof.Lower.VolCStepTests
