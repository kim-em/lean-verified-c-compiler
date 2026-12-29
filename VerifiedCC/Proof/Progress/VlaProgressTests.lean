/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Main

/-!
# Progress at a VLA bound store, at `va := true`

The progress part of VLA PR 2b-p-1 (docs/design/VLA.md, section 10), on
`int f(void) { size_t b; b = 3 (as a declarator's bound); return 0; }`
(`vbUnit`, written as the frontend's tree: the hidden bound object `b` of
type `unsigned long` at its access alignment 8, and its `vlaBound`):

- the unit has the progress invariant's facts of the units at
  `va := true` (`UnitsAt ⟨false, false, true, false, false⟩`): it is typed at `vla`,
  and has no VLA storage statement (`Stmt.hasVlaStore`);
- the state storing the bound's value 3 into `b`'s block (`vbState`) has
  the progress invariant (`SInvAt`), the jump facts (`JInv`) and the
  locals' shape (`StateShape`), all proved;
- so progress (`SInvAt.progress`) holds of it: it steps
  (`vbState_steps`), and the store succeeds (`vbState_stores`, through
  `vlaBound_init`: the step is `Step.vlaBoundV`, not undefined, and the
  bound object then holds 3);
- the statement before it, `vlaBound "b" 3` (`vbStmt`), has the
  invariants too, progress applies (`vbStmt_steps`), and its step is
  `Step.vlaBoundS` into that value context (`vbStmt_enters`).

Preservation at `va := true` (2b-p-2b): every step from `vbStmt` and
from `vbState` keeps `SInvAt` (`SInvAt.step`, its `vlaBoundS` and
`vlaBoundV` cases; `vbStmt_pres`, `vbState_pres`, `vbStore_sInv`), so
every state reachable from `vbStmt` is final, undefined, a bad
environment, a fault or a trap, or steps (`vbStmt_reach`, through
`SJRSInvAt.star`), and `C.progress_vla` applies to the unit
(`lv_progress`). A body with a variable length array object and its
`vlaAlloc` (as the frontend emits a VLA declaration; here a constructor
fixture) is excluded by the `vlaAlloc` alone (`vaBody_excluded`); a local
of the table alone, with no `vlaAlloc`, is what `bodyVaOk`'s locals
conjunct refuses (`tableOnly_refused`), and the guard refuses a
`vlaAlloc` with no such local (`allocOnly_refused`).

The guard `Stmt.hasVlaStore` refuses each form excluded at `va`, also
nested in a statement expression, a compound literal's initialiser and
a call's argument (`guard_*`); `GoodSAt` and `GoodStepAt` consult it
(`goodS_refuses`, `goodStep_refuses`). It admits the nodes whose
operands are `vmKids` (`sizeof` of a variable length array type and the
pointer arithmetic through a pointer to one; 2b-p-3), the pointer
arithmetic only with an element size that is `C.exprEarlyOk true`
(`guard_vm_stride`; A5-3's merge): a synthetic unit
returning a `vlaSizeof` node of `int [b]` with a constant size is one of
`UnitsAt` (`vsUnit_unitsAt`), and
`C.progress_vla` applies to it (`vs_progress`).

Owner: the VLA lane (2b-p-1, 2b-p-3).
-/

namespace VerifiedCC.Proof.Progress.VlaProgressTests


open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Frontend VerifiedCC.Proof.CStep VerifiedCC.Sem

private def pos : SrcPos := { file := "t.c", line := 1, col := 1 }
private def intQ : QualType := .mk (.int .int) {} none
private def ulQ : QualType := .mk (.int .ulong) {} none
private def i0 : Ast.Expr := .mk (.intConst 0) intQ .rvalue pos
private def ul3 : Ast.Expr := .mk (.intConst 3) ulQ .rvalue pos

/-- The hidden bound object, of `size_t` at its access alignment. -/
def bVar : LocalVar := { name := "b", source := "b", type := ulQ, align := 8, loc := pos }

def vbBody : FunctionBody :=
  { params := #[], locals := #[bVar], body := .block #["b"] #[.vlaBound "b" ul3, .ret (some i0)] }

def vbFn : FunctionDecl :=
  { name := "f", symbol := "f", type := .mk intQ [] false true, linkage := .external,
    definition := .external, isInline := false, noreturn := false, body := some vbBody, align := none,
    loc := pos }

def vbUnit : Program :=
  { target := "x86_64-linux", composites := #[], enums := #[], globals := #[], functions := #[vbFn],
    strings := #[] }

def LV : Linked := { target := Target.x86_64_linux, units := [vbUnit], profile := fun _ => .base }

/-- The unit is typed at `vla := true`, with no VLA storage statement and
no variable length array object (`Progress.bodyVaOk`). -/
theorem vbUnit_typed : ∀ P ∈ LV.units, ((!true || P.functions.toList.all fun d => d.body.all fun b =>
    Progress.bodyVaOk P b) && Typed.checkAt false P true false) = true := by
  intro P hP
  simp only [LV, List.mem_singleton] at hP; subst hP
  decide +kernel

theorem vbUnit_unitsAt : Progress.UnitsAt ⟨false, false, true, false, false⟩ LV where
  target := rfl
  typed := vbUnit_typed
  scope := by
    intro P hP
    simp only [LV, List.mem_singleton] at hP; subst hP
    show Progress.Scoped.check vbUnit = true
    decide +kernel
  incoming := by
    intro P hP d hd b hb p hp
    simp only [LV, List.mem_singleton] at hP; subst hP
    have hd' : d = vbFn := by simpa [vbUnit] using hd
    subst hd'
    simp only [vbFn, Option.some.injEq] at hb; subst hb
    simp [vbBody] at hp
  memRes := fun P hP d hd b hb hr => by
    simp only [LV, List.mem_singleton] at hP; subst hP
    have hd' : d = vbFn := by simpa [vbUnit] using hd
    subst hd'
    simp [vbFn, retInMem, intQ, FunType.ret, QualType.ty] at hr
  incomingTy := by
    intro P hP d hd b hb p hp
    simp only [LV, List.mem_singleton] at hP; subst hP
    have hd' : d = vbFn := by simpa [vbUnit] using hd
    subst hd'
    simp only [vbFn, Option.some.injEq] at hb; subst hb
    simp [vbBody] at hp

/-- `b`'s block: 8 bytes at alignment 8, live, placed at 16. -/
def bBlk : Block :=
  { size := 8, align := 8, contents := fun _ => .undef, alive := true, addr := some 16, exposed := false,
    born := 0, died := none, shared := false, kind := .object true, owner := .unit, ty := .untyped }

def vbMem : Mem :=
  { blocks := fun b => if b = 0 then some bBlk else none, next := 1, clock := 1, retMasks := [],
    handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

theorem vbMem_consistent : vbMem.Consistent (fun _ => 16) := by
  refine ⟨fun b blk' hb => ?_, fun b b' _ _ hne hb hb' _ _ => ?_, fun c hc => by simp [vbMem] at hc⟩
  · by_cases h : b = 0
    · subst h; simp only [vbMem, ↓reduceIte, Option.some.injEq] at hb; subst hb
      simp [bBlk, Mem.addrBound, Block.Fits]
    · simp [vbMem, h] at hb
  · by_cases h : b = 0
    · subst h
      by_cases h' : b' = 0
      · exact absurd h'.symm hne
      · simp [vbMem, h'] at hb'
    · simp [vbMem, h] at hb

theorem vbMem_minv : MInv vbMem where
  bounded b hb := by
    have : b ≠ 0 := by rintro rfl; simp [vbMem] at hb
    simp [vbMem, this]
  died b blk' hb _ := by
    by_cases h : b = 0
    · subst h; simp only [vbMem, ↓reduceIte, Option.some.injEq] at hb; subst hb; rfl
    · simp [vbMem, h] at hb
  consistent := ⟨_, vbMem_consistent⟩

/-- `f`'s activation, with `b` bound to block 0. -/
def vbAct : Act :=
  { unit := 0, fn := vbFn, body := vbBody, locals := fun x => if x = "b" then some 0 else none, va := none }

/-- The continuation after the bound's store: the `return`, then the
end of `f`'s block and of its body. -/
def vbK : Cont := .seq [.ret (some i0)] (.endBlock [0] (.endBlock [] .stop))

/-- The state: the bound's value 3 being stored into `b`'s block. -/
def vbState : State := .expr (.val (.int 3) []) (.vlaBound 0 ulQ) vbK vbAct [] vbMem

theorem vbAct_ok : Progress.ActOK LV vbAct vbMem where
  sizes v hv := by
    simp [vbAct, vbBody] at hv; subst hv; rfl
  bound x b h := by
    simp only [vbAct] at h
    split at h
    · subst_vars; cases h
      exact ⟨bVar, bBlk, by simp [Act.localVar, vbAct, vbBody, bVar], rfl, rfl⟩
    · cases h
  defn := ⟨"f", by simp [Linked.funDefIn, LV, vbUnit, vbFn, vbAct]⟩
  inj x y b hx hy := by
    simp only [vbAct] at hx hy
    split at hx <;> split at hy <;> simp_all
  resDest := by simp [vbAct, vbFn, LV, retInMem, intQ, FunType.ret, QualType.ty]
  outDest := rfl
  vaLive b hb := by simp [Progress.vaBlocks, vbAct] at hb
  vaLocal _ _ _ hb := by simp [Progress.vaBlocks, vbAct] at hb

theorem vbState_sInv : Progress.SInvAt ⟨false, false, true, false, false⟩ LV vbState := by
  refine ⟨⟨vbMem_minv, ⟨by simp [vbK, Cont.scopes, Progress.stkScopes], fun b hb => ?_⟩, fun _ h => by cases h⟩,
    vbAct_ok, vbUnit, ["b"], rfl, .inl .val, rfl, fun _ h => h, .inr trivial, .inl ?_, ?_⟩
  · simp [vbK, Cont.scopes, Progress.stkScopes] at hb; subst hb
    exact ⟨bBlk, rfl, rfl, rfl⟩
  · refine ⟨rfl, ⟨_, rfl⟩, "b", bVar, by simp, rfl, by simp [Act.localVar, vbAct, vbBody, bVar], rfl, ?_⟩
    decide
  · refine ⟨?_, ["b"], [], rfl, ?_, .inr ?_⟩
    rotate_right
    · exact ⟨[], [], rfl, fun x hx => absurd hx List.not_mem_nil,
        Or.inl ⟨rfl, rfl, rfl, fun b hb => absurd hb List.not_mem_nil⟩⟩
    · intro s hs
      simp only [List.mem_singleton] at hs; subst hs
      unfold Progress.GoodSAt; decide +kernel
    · intro x hx; simp at hx; subst hx; exact ⟨0, by simp, rfl⟩

theorem vbState_jInv : Progress.JInv vbState :=
  ⟨trivial, ⟨by intro s hs; simp at hs; subst hs; decide, trivial⟩, fun _ h => by cases h⟩

theorem vbState_shape : StateShape vbState := by
  refine ⟨fun x b hx => ?_, fun _ h => by cases h⟩
  simp only [vbAct] at hx
  split at hx
  · subst_vars; cases hx
    exact ⟨by decide, bBlk, rfl, rfl, bVar, by simp [Act.decls, vbAct, vbBody], rfl, fun _ => rfl⟩
  · cases hx

/-- **Progress at the bound store, at `va := true`**: with the invariants
proved, `SInvAt.progress` applies, and the state is not final, undefined,
a bad environment, a fault or a trap, so it steps. -/
theorem vbState_steps (E : EnvSpec) (log : List Event) : ∃ l s', Step LV E log vbState l s' := by
  rcases Progress.SInvAt.progress (E := E) (log := log) vbUnit_unitsAt vbState_sInv vbState_jInv trivial
    (fun _ => vbState_shape) with h | h | h | h | h
  · cases h
  · cases h
  · cases h
  · cases h
  · rcases h with h | h
    · cases h
    · exact h

/-- The bound object's initialisation relation (`Mem.Initialise`) holds
for any integer (`vlaBound_init`, from `vbState`'s invariants, which do
not depend on the value); `Step.vlaBoundV` also needs the bound to be
positive and representable. -/
theorem vb_init (v : Int) : ∃ m', vbMem.Initialise (.int 8 false) 8 (.blk 0 0 .whole) (.int v) 0 0 m' := by
  obtain ⟨hm, hact, P, B, hP, -, -, -, -, hc, hk⟩ := vbState_sInv
  cases hP
  have hxB : "b" ∈ B := by
    rcases hc with ⟨-, -, x, lv, hx, hxb, -⟩ | hr
    · simp only [vbAct] at hxb
      split at hxb
      · subst_vars; exact hx
      · cases hxb
    · cases hr.1
  exact vlaBound_init (fl := false) (vo := false) vbUnit_unitsAt (P := vbUnit) (B := B)
    (x := "b") (lv := bVar) (kb := .ulong) (al := 8) hm hact vbState_shape.1 rfl hk hxB rfl
    (by simp [Act.localVar, vbAct, vbBody, bVar]) rfl rfl rfl v

/-- The store succeeds: `Step.vlaBoundV`, to the `.null` statement before
the `return` (in `vbK`), and the bound object then holds 3. -/
theorem vbState_stores (E : EnvSpec) (log : List Event) :
    ∃ m', Step LV E log vbState none (.stmt .null vbK vbAct [] m') ∧ boundVal m' 0 = some 3 := by
  obtain ⟨m', hst⟩ := vb_init (convInt LV.target .ulong 3)
  refine ⟨m', .vlaBoundV (by decide) rfl (by decide) rfl hst, ?_⟩
  cases hst with
  | mk _ hb he =>
    simp only [vbMem, ↓reduceIte, Option.some.injEq] at hb; subst hb
    rw [show Mem.encode _ (.int (convInt LV.target .ulong 3)) = some ((bytesOfInt 8 3).map .int) from rfl] at he
    cases he
    rfl

private theorem val_noConflict (n : Int) : ¬ ExprConflict (RExpr.val (Val.int n) []) := by
  rintro ⟨_, _, _, _, _, hp, _⟩; cases hp

/-- The store of the bound's value `n` (`vbState` is `n = 3`). -/
def vbStateN (n : Int) : State := .expr (.val (.int n) []) (.vlaBound 0 ulQ) vbK vbAct [] vbMem

/-- And a positive, representable bound is not undefined: no step of
its store is to `.wrong` (`Step.vlaBoundUB` applies to a value that is
not an integer, or an integer that is not positive or out of range). -/
theorem vbN_not_wrong (n : Int) (h0 : 0 < n) (hr : InRange LV.target .ulong n) (E : EnvSpec) (log : List Event) (l) :
    ¬ Step LV E log (vbStateN n) l .wrong := by
  intro h
  cases h
  case vlaBoundUB hn hty =>
    cases hty; rcases hn n rfl with hn | hn
    · omega
    · exact hn hr
  case exprUB hp hs _ => cases hp; exact hs
  case exprUBSome hp hu =>
    cases hp; cases hu <;> first | (simp only [RedInSlice] at *; done) | (rename_i h; cases h; done) | (rename_i h _; cases h; done) | (rename_i h _ _; cases h; done) | (rename_i h _ _ _; cases h; done) | (rename_i h _ _ _ _; cases h; done) | (rename_i _ h; cases h; done) | (rename_i _ h _; cases h; done) | (rename_i _ h _ _; cases h; done) | (rename_i _ h _ _ _; cases h; done) | (rename_i _ h _ _ _ _; cases h; done) | (rename_i _ _ h; cases h; done) | (rename_i _ _ h _; cases h; done) | (rename_i _ _ h _ _; cases h; done) | (rename_i _ _ h _ _ _; cases h; done) | (rename_i _ _ _ h; cases h; done) | (rename_i _ _ _ h _; cases h; done) | (rename_i _ _ _ h _ _; cases h; done) | (rename_i _ _ _ _ h; cases h; done) | (rename_i _ _ _ _ h _; cases h; done)
  all_goals (try (have hp := ‹Plug (RExpr.val (Val.int n) []) _ _ _›; cases hp))
  all_goals (try (have hp := ‹PlugRet (RExpr.val (Val.int n) []) _ _ _›; cases hp))
  all_goals (first
    | exact val_noConflict n ‹_›
    | (rename_i h; cases h; done)
    | (rename_i h _; cases h; done)
    | (rename_i h _ _; cases h; done)
    | (rename_i h _ _ _; cases h; done)
    | (rename_i h _ _ _ _; cases h; done)
    | (rename_i h _ _ _ _ _; cases h; done)
    | (rename_i h _ _ _ _ _ _; cases h; done))

theorem vbState_not_wrong (E : EnvSpec) (log : List Event) (l) : ¬ Step LV E log vbState l .wrong :=
  vbN_not_wrong 3 (by decide) (by decide) E log l

/-- The least bound C17 6.7.6.2p5 permits, 1, is stored, and is not
undefined. -/
theorem vbOne_stores (E : EnvSpec) (log : List Event) :
    (∃ m', Step LV E log (vbStateN 1) none (.stmt .null vbK vbAct [] m') ∧ boundVal m' 0 = some 1) ∧
      ∀ l, ¬ Step LV E log (vbStateN 1) l .wrong := by
  refine ⟨?_, vbN_not_wrong 1 (by decide) (by decide) E log⟩
  obtain ⟨m', hst⟩ := vb_init (convInt LV.target .ulong 1)
  refine ⟨m', .vlaBoundV (by decide) rfl (by decide) rfl hst, ?_⟩
  cases hst with
  | mk _ hb he =>
    simp only [vbMem, ↓reduceIte, Option.some.injEq] at hb; subst hb
    rw [show Mem.encode _ (.int (convInt LV.target .ulong 1)) = some ((bytesOfInt 8 1).map .int) from rfl] at he
    cases he
    rfl

/-- The largest size `size_t` holds, `SIZE_MAX`, is stored too, and is
not undefined (the inclusive upper bound; `2 ^ 64` is undefined,
`vla_bound_too_large_ub`). -/
theorem vbMax_stores (E : EnvSpec) (log : List Event) :
    (∃ m', Step LV E log (vbStateN (2 ^ 64 - 1)) none
      (.stmt .null vbK vbAct [] m') ∧ boundVal m' 0 = some (2 ^ 64 - 1)) ∧
      ∀ l, ¬ Step LV E log (vbStateN (2 ^ 64 - 1)) l .wrong := by
  refine ⟨?_, vbN_not_wrong _ (by decide) (by decide) E log⟩
  obtain ⟨m', hst⟩ := vb_init (convInt LV.target .ulong (2 ^ 64 - 1))
  refine ⟨m', .vlaBoundV (by decide) rfl (by decide) rfl hst, ?_⟩
  cases hst with
  | mk _ hb he =>
    simp only [vbMem, ↓reduceIte, Option.some.injEq] at hb; subst hb
    rw [show Mem.encode _ (.int (convInt LV.target .ulong (2 ^ 64 - 1))) =
      some ((bytesOfInt 8 (2 ^ 64 - 1)).map .int) from rfl] at he
    cases he
    rfl

/-! ### Progress at the bound statement itself

Before the store: the statement `vlaBound "b" 3` (`vbStmt`) has the
invariants too, so progress applies, and its step is `Step.vlaBoundS`,
into the bound's value context `vlaBound 0 ulQ` of `vbState`. -/

def vbStmt : State := .stmt (.vlaBound "b" ul3) vbK vbAct [] vbMem

theorem vbStmt_sInv : Progress.SInvAt ⟨false, false, true, false, false⟩ LV vbStmt := by
  refine ⟨⟨vbMem_minv, ⟨by simp [vbK, Cont.scopes, Progress.stkScopes], fun b hb => ?_⟩, fun _ h => by cases h⟩,
    vbAct_ok, vbUnit, ["b"], rfl, ?_, .inl ?_⟩
  · simp [vbK, Cont.scopes, Progress.stkScopes] at hb; subst hb
    exact ⟨bBlk, rfl, rfl, rfl⟩
  · unfold Progress.GoodSAt; decide +kernel
  · refine ⟨?_, ["b"], [], rfl, ?_, .inr ?_⟩
    rotate_right
    · exact ⟨[], [], rfl, fun x hx => absurd hx List.not_mem_nil,
        Or.inl ⟨rfl, rfl, rfl, fun b hb => absurd hb List.not_mem_nil⟩⟩
    · intro s hs
      simp only [List.mem_singleton] at hs; subst hs
      unfold Progress.GoodSAt; decide +kernel
    · intro x hx; simp at hx; subst hx; exact ⟨0, by simp, rfl⟩

theorem vbStmt_jInv : Progress.JInv vbStmt :=
  ⟨by decide, ⟨by intro s hs; simp at hs; subst hs; decide, trivial⟩, fun _ h => by cases h⟩

theorem vbStmt_steps (E : EnvSpec) (log : List Event) : ∃ l s', Step LV E log vbStmt l s' := by
  rcases Progress.SInvAt.progress (E := E) (log := log) vbUnit_unitsAt vbStmt_sInv vbStmt_jInv trivial
    (fun _ => vbState_shape) with h | h | h | h | h
  · cases h
  · cases h
  · cases h
  · cases h
  · rcases h with h | h
    · cases h
    · exact h

/-- The step enters the bound's value context, `vbState`'s, at the
source expression. -/
theorem vbStmt_enters (E : EnvSpec) (log : List Event) :
    Step LV E log vbStmt none (.expr (.src ul3) (.vlaBound 0 ulQ) vbK vbAct [] vbMem) :=
  .vlaBoundS (lv := bVar) (by simp [vbAct]) (by simp [Act.localVar, vbAct, vbBody, bVar])

/-- The bound's expression `3` evaluates (`Red.intConst`), from the
statement's step to the store's state `vbState`: the three steps chain. -/
theorem vbStmt_evaluates (E : EnvSpec) (log : List Event) :
    Step LV E log (.expr (.src ul3) (.vlaBound 0 ulQ) vbK vbAct [] vbMem) none vbState :=
  .exprStep (by rintro ⟨_, _, _, _, _, hp, _⟩; cases hp) (by simp only [PlugRed, RExpr.isBuiltin]; exact .here) .intConst

theorem vbStmt_chain (E : EnvSpec) (log : List Event) :
    ∃ m', Step LV E log vbStmt none (.expr (.src ul3) (.vlaBound 0 ulQ) vbK vbAct [] vbMem) ∧
      Step LV E log (.expr (.src ul3) (.vlaBound 0 ulQ) vbK vbAct [] vbMem) none vbState ∧
      Step LV E log vbState none (.stmt .null vbK vbAct [] m') ∧ boundVal m' 0 = some 3 :=
  let ⟨m', h, hv⟩ := vbState_stores E log
  ⟨m', vbStmt_enters E log, vbStmt_evaluates E log, h, hv⟩

/-! ### Preservation at `va := true` -/

/-- Every step of the bound statement (`Step.vlaBoundS`) keeps the
invariant (`SInvAt.step`: the bound's value context `GoodCAt .vlaBound`,
from `Typed.boundObjOk`). -/
theorem vbStmt_pres (E : EnvSpec) (log : List Event) {l : Option Event} {s' : State}
    (h : Step LV E log vbStmt l s') : Progress.SInvAt ⟨false, false, true, false, false⟩ LV s' :=
  Progress.SInvAt.step vbUnit_unitsAt h vbStmt_sInv (fun _ => ⟨rfl, rfl⟩)

/-- Every step of the bound's store keeps it (the store changes the
contents of `b`'s block only, `initialise_pres`). -/
theorem vbState_pres (E : EnvSpec) (log : List Event) {l : Option Event} {s' : State}
    (h : Step LV E log vbState l s') : Progress.SInvAt ⟨false, false, true, false, false⟩ LV s' :=
  Progress.SInvAt.step vbUnit_unitsAt h vbState_sInv (fun _ => ⟨rfl, rfl⟩)

/-- The state after the store, the `.null` before the `return`, has the
invariant. -/
theorem vbStore_sInv (E : EnvSpec) (log : List Event) :
    ∃ m', Step LV E log vbState none (.stmt .null vbK vbAct [] m') ∧
      Progress.SInvAt ⟨false, false, true, false, false⟩ LV (.stmt .null vbK vbAct [] m') ∧ boundVal m' 0 = some 3 :=
  let ⟨m', h, hv⟩ := vbState_stores E log
  ⟨m', h, vbState_pres E log h, hv⟩

/-- **No state reachable from the bound statement is stuck**: the
invariants hold of every one (`SJRSInvAt.star`), so `SInvAt.progress`
applies. -/
theorem vbStmt_reach (E : EnvSpec) {s : State × List Event} {tr : List Event}
    (h : Star (openLTS LV E) (vbStmt, []) tr s) :
    (openLTS LV E).final s ∨ (openLTS LV E).ub s ∨ (openLTS LV E).envBad s ∨
      (openLTS LV E).trap s ∨ (openLTS LV E).fault s ∨ ∃ l s', Step LV E s.2 s.1 l s' := by
  have hi := Progress.SJRSInvAt.star vbUnit_unitsAt h ⟨vbStmt_sInv, vbStmt_jInv, trivial, vbState_shape⟩
  exact hi.1.progress vbUnit_unitsAt hi.2.1 hi.2.2.1 (fun _ => hi.2.2.2)

/-- The corollary applies to the unit. -/
theorem lv_progress (E : EnvSpec) {m₀ : Mem} (h₀ : Progress.InitMemUpTo LV m₀) (tr : List Event) :
    ¬ Behaves (openLTS LV E) (.wait [] m₀, []) (.stuck tr) :=
  C.progress_vla E LV vbUnit_unitsAt h₀ tr

/-! ### A variable length array object is excluded by its allocation

`bodyVaOk` asks that no local be a variable length array object. A
constructor fixture in the shape of a frontend VLA declaration
(`int a[b];`: the local `a` and its `vlaAlloc`; here with the literal `3`
as its byte count and no cleanup, unlike the frontend's canonical size
and `vlaFree`) is excluded by its `vlaAlloc` (`Stmt.hasVlaStore`) already;
each conjunct also refuses alone. -/

/-- `a`, of type `int [b]`: a variable length array object. -/
def aVar : LocalVar :=
  { name := "a", source := "a", type := .mk (.array intQ (.variable "b")) {} none, align := 16, loc := pos }

theorem aVar_vlaObject : (Slice.QualType.vlaObject? #[] aVar.type).isSome = true := by decide

def vaBody : FunctionBody :=
  { params := #[], locals := #[bVar, aVar],
    body := .block #["b"] #[.vlaBound "b" ul3, .vlaAlloc "a" ul3 16, .ret (some i0)] }

/-- The body holds its `vlaAlloc`, so `bodyVaOk` is `false` by its first
conjunct alone, at any program. -/
theorem vaBody_excluded (P : Program) :
    Progress.Stmt.hasVlaStore vaBody.body = true ∧ Progress.bodyVaOk P vaBody = false := by
  have h : Progress.Stmt.hasVlaStore vaBody.body = true := by decide
  exact ⟨h, by simp [Progress.bodyVaOk, h]⟩

/-- The locals conjunct alone: `a` in the table, the body `vbBody`'s
statement (no `vlaAlloc`), which the guard passes. -/
def tableOnly : FunctionBody := { vbBody with locals := #[bVar, aVar] }

theorem tableOnly_refused :
    Progress.Stmt.hasVlaStore tableOnly.body = false ∧ Progress.bodyVaOk vbUnit tableOnly = false := by
  decide

/-- The guard alone: a `vlaAlloc` with no variable length array local. -/
def allocOnly : FunctionBody :=
  { vbBody with body := .block #["b"] #[.vlaBound "b" ul3, .vlaAlloc "b" ul3 16, .ret (some i0)] }

theorem allocOnly_refused :
    (allocOnly.locals.toList.all fun v => (Slice.QualType.vlaObject? vbUnit.enums v.type).isNone) = true ∧
      Progress.bodyVaOk vbUnit allocOnly = false := by
  decide

/-- `vbBody` itself passes both. -/
theorem vbBody_ok : Progress.bodyVaOk vbUnit vbBody = true := by decide

/-! ### The guard refuses the forms excluded at `va` -/

private def x1 : Ast.Expr := .mk (.var (.local "x")) ulQ .lvalue pos
private def eOf (n : ExprNode) : Ast.Expr := .mk n intQ .rvalue pos

theorem guard_vlaAlloc : Progress.Stmt.hasVlaStore (.vlaAlloc "x" ul3 16) = true := rfl
theorem guard_vlaFree : Progress.Stmt.hasVlaStore (.vlaFree #["x"]) = true := rfl
theorem guard_vlaExit : Progress.Stmt.hasVlaStore (.vlaExit #["x"] .break) = true := rfl
theorem guard_vlaBoundExpr : Progress.Stmt.hasVlaStore (.ret (some (eOf (.vlaBoundExpr "b" ul3 i0)))) = true := rfl
theorem guard_vlaBoundExpr_init :
    Progress.Stmt.hasVlaStore (.init "y" #[.store #[] (eOf (.vlaBoundExpr "b" ul3 i0))]) = true := rfl
/-- `__builtin_alloca` in each of its forms: plain, `_with_align` and
`_with_align_and_max`. -/
theorem guard_alloca (al mx) :
    Progress.Stmt.hasVlaStore (.expr (eOf (.builtin (.alloca al mx) #[ul3] "__builtin_alloca" false))) = true := rfl
private def vlaSz : Ast.Expr := .mk (.vlaSizeof (.mk (.array intQ (.variable "b")) {} none) ul3) ulQ .rvalue pos
private def pv : Ast.Expr := .mk (.var (.local "p")) ulQ .rvalue pos
private def pl : Ast.Expr := .mk (.var (.local "p")) ulQ .lvalue pos
/-- A synthetic constructor fixture in the shape of `typedef int Row[n];
return sizeof(Row);`: a declarator's bound, then a `vlaSizeof` node of
`int [b]` whose size operand is the constant `3`, not the frontend's
canonical size reading the saved bound.
The guard admits it, and the nodes of pointer arithmetic through a
pointer to a variable length array (2b-p-3). -/
theorem guard_vlaSizeof :
    Progress.Stmt.hasVlaStore (.block #["b"] #[.vlaBound "b" ul3, .ret (some vlaSz)]) = false := rfl
theorem guard_vlaSizeof_bound : Progress.Stmt.hasVlaStore (.vlaBound "c" vlaSz) = false := rfl
theorem guard_vmPtrAdd : Progress.Stmt.hasVlaStore (.init "q" #[.store #[] (eOf (.vmPtrAdd pv i0 ul3 false))]) = false := rfl
theorem guard_vmPtrDiff : Progress.Stmt.hasVlaStore (.ret (some (eOf (.vmPtrDiff pv pv ul3)))) = false := rfl
theorem guard_vmPtrCompoundAssign (sub) :
    Progress.Stmt.hasVlaStore (.expr (eOf (.vmPtrCompoundAssign pl i0 ul3 sub))) = false := by cases sub <;> rfl
theorem guard_vmPtrIncDec (pre inc) :
    Progress.Stmt.hasVlaStore (.expr (eOf (.vmPtrIncDec pre inc pl ul3))) = false := by cases pre <;> cases inc <;> rfl
/-- An excluded form below an admitted node is still refused, in each
operand position, the stride included. -/
private def bx : Ast.Expr := eOf (.vlaBoundExpr "b" ul3 i0)
private def gx (n : ExprNode) : Bool := Progress.Stmt.hasVlaStore (.expr (eOf n))
theorem guard_vm_nested :
    gx (.vlaSizeof intQ bx) ∧
      gx (.vmPtrAdd bx i0 ul3 false) ∧ gx (.vmPtrAdd pv bx ul3 false) ∧ gx (.vmPtrAdd pv i0 bx false) ∧
      gx (.vmPtrDiff bx pv ul3) ∧ gx (.vmPtrDiff pv bx ul3) ∧ gx (.vmPtrDiff pv pv bx) ∧
      gx (.vmPtrCompoundAssign bx i0 ul3 false) ∧ gx (.vmPtrCompoundAssign pl bx ul3 false) ∧
      gx (.vmPtrCompoundAssign pl i0 bx false) ∧
      gx (.vmPtrIncDec false true bx ul3) ∧ gx (.vmPtrIncDec false true pl bx) := by
  decide
/-- A pointer operation whose element size is not `C.exprEarlyOk true`
(here an atomic load) is refused, for each of the four (`VmSzOK`, A5-3:
no atomic operation may step while a compound assignment's read is
held); the same atomic load in an operand that is not the stride, or as
a `vlaSizeof`'s size, is admitted, and so is a stride that is a call
with clean operands (`exprEarlyOk true` admits calls). -/
private def ax : Ast.Expr := eOf (.atomicLoad pl .seqCst false)
theorem guard_vm_stride :
    gx (.vmPtrAdd pv i0 ax false) ∧ gx (.vmPtrDiff pv pv ax) ∧ gx (.vmPtrCompoundAssign pl i0 ax false) ∧
      gx (.vmPtrIncDec false true pl ax) ∧
      gx (.vmPtrAdd pv ax ul3 false) = false ∧ gx (.vmPtrIncDec false true ax ul3) = false ∧
      gx (.vlaSizeof intQ ax) = false ∧ gx (.vmPtrAdd pv i0 (eOf (.call x1 #[i0] vbFn.type false)) false) = false := by
  decide
theorem guard_stmtExpr :
    Progress.Stmt.hasVlaStore (.expr (eOf (.stmtExpr #[] #[.vlaFree #["x"]] none))) = true := rfl
theorem guard_compoundLit :
    Progress.Stmt.hasVlaStore (.expr (eOf (.compoundLit "c" #[.store #[] (eOf (.stmtExpr #[] #[.vlaAlloc "x" ul3 16] none))]))) = true := rfl
theorem guard_callArg :
    Progress.Stmt.hasVlaStore (.expr (eOf (.call x1 #[i0, eOf (.stmtExpr #[] #[.vlaExit #["x"] .break] none)] vbFn.type false))) = true := rfl
/-- The same wrappers with a clean child are admitted: the guard looks
into the statement list, the initialiser and the argument list. -/
theorem guard_stmtExpr_clean : Progress.Stmt.hasVlaStore (.expr (eOf (.stmtExpr #[] #[.null] none))) = false := rfl
theorem guard_compoundLit_clean :
    Progress.Stmt.hasVlaStore (.expr (eOf (.compoundLit "c" #[.store #[] (eOf (.stmtExpr #[] #[.null] none))]))) = false := rfl
theorem guard_callArg_clean :
    Progress.Stmt.hasVlaStore (.expr (eOf (.call x1 #[i0, eOf (.stmtExpr #[] #[.null] none)] vbFn.type false))) = false := rfl
/-- The statement form of a bound is in scope. -/
theorem guard_vlaBound : Progress.Stmt.hasVlaStore (.vlaBound "b" ul3) = false := rfl

/-! ### The invariants consult the guard

Each refuses an excluded form whatever its typing: a statement
(`GoodSAt`) and an initialisation step (`GoodStepAt`). -/

theorem goodS_refuses (P a B) : ¬ Progress.GoodSAt ⟨false, false, true, false, false⟩ P a B (.ret (some (eOf (.vlaBoundExpr "b" ul3 i0)))) :=
  fun h => by
    have := Progress.vlaFree_store h.1 rfl
    rw [guard_vlaBoundExpr] at this; cases this

theorem goodStep_refuses (P a B ty) :
    ¬ Progress.GoodStepAt ⟨false, false, true, false, false⟩ P a B ty (.store #[] (eOf (.vlaBoundExpr "b" ul3 i0))) :=
  fun h => by
    have := Progress.vlaFree_store h.1 rfl
    cases this

/-! ### A unit with `vlaSizeof` at `va` (2b-p-3) -/

/-- A synthetic tree: a bound object `b`, its statement setter
(`vlaBound "b" 3`), then `return` of a bare `vlaSizeof` node (with a
constant size operand), in the shape of a saved typedef's `sizeof`. -/
def vsBody : FunctionBody :=
  { params := #[], locals := #[bVar], body := .block #["b"] #[.vlaBound "b" ul3, .ret (some vlaSz)] }

def vsFn : FunctionDecl := { vbFn with type := .mk ulQ [] false true, body := some vsBody }

def vsUnit : Program := { vbUnit with functions := #[vsFn] }

/-- `Typed` accepts it at `vla := true`. -/
theorem vsUnit_typed : Typed.checkAt false vsUnit true false = true := by decide +kernel

/-- The unit is one of `UnitsAt` at `va := true` (2b-p-3: the guard
admits `vlaSizeof`). -/
theorem vsUnit_unitsAt : Progress.UnitsAt ⟨false, false, true, false, false⟩ { LV with units := [vsUnit] } where
  target := rfl
  typed := by
    intro P hP
    simp only [List.mem_singleton] at hP; subst hP
    decide +kernel
  scope := by
    intro P hP
    simp only [List.mem_singleton] at hP; subst hP
    show Progress.Scoped.check vsUnit = true
    decide +kernel
  incoming := by
    intro P hP d hd b hb p hp
    simp only [List.mem_singleton] at hP; subst hP
    have hd' : d = vsFn := by simpa [vsUnit] using hd
    subst hd'
    simp only [vsFn, Option.some.injEq] at hb; subst hb
    simp [vsBody] at hp
  memRes := fun P hP d hd b hb hr => by
    simp only [List.mem_singleton] at hP; subst hP
    have hd' : d = vsFn := by simpa [vsUnit] using hd
    subst hd'
    simp [vsFn, retInMem, ulQ, FunType.ret, QualType.ty] at hr
  incomingTy := by
    intro P hP d hd b hb p hp
    simp only [List.mem_singleton] at hP; subst hP
    have hd' : d = vsFn := by simpa [vsUnit] using hd
    subst hd'
    simp only [vsFn, Option.some.injEq] at hb; subst hb
    simp [vsBody] at hp

/-- The corollary applies to it. -/
theorem vs_progress (E : EnvSpec) {m₀ : Mem} (h₀ : Progress.InitMemUpTo { LV with units := [vsUnit] } m₀)
    (tr : List Event) : ¬ Behaves (openLTS { LV with units := [vsUnit] } E) (.wait [] m₀, []) (.stuck tr) :=
  C.progress_vla E _ vsUnit_unitsAt h₀ tr

end VerifiedCC.Proof.Progress.VlaProgressTests
