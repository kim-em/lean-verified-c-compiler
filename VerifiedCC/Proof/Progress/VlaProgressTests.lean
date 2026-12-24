/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Step

/-!
# Progress at a VLA bound store, at `va := true`

The progress part of VLA PR 2b-p-1 (docs/design/VLA.md, section 10), on
`int f(void) { size_t b; b = 3 (as a declarator's bound); return 0; }`
(`vbUnit`, written as the frontend's tree: the hidden bound object `b` of
type `unsigned long` at its access alignment 8, and its `vlaBound`):

- the unit has the progress invariant's facts of the units at
  `va := true` (`UnitsAt ⟨false, false, true⟩`): it is typed at `vla`,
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

The guard `Stmt.hasVlaStore` refuses each form left to VLA PR 3, also
nested in a statement expression, a compound literal's initialiser and
a call's argument (`guard_*`).

Owner: the VLA lane (2b-p-1).
-/

namespace VerifiedCC.Proof.Progress.VlaProgressTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Frontend VerifiedCC.Proof.CStep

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

/-- The unit is typed at `vla := true`, with no VLA storage statement. -/
theorem vbUnit_typed : ∀ P ∈ LV.units, ((!true || P.functions.toList.all fun d => d.body.all fun b =>
    !Progress.Stmt.hasVlaStore b.body) && Typed.checkAt false P true false) = true := by
  intro P hP
  simp only [LV, List.mem_singleton] at hP; subst hP
  decide +kernel

theorem vbUnit_unitsAt : Progress.UnitsAt ⟨false, false, true⟩ LV where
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

theorem vbState_sInv : Progress.SInvAt ⟨false, false, true⟩ LV vbState := by
  refine ⟨⟨vbMem_minv, ⟨by simp [vbK, Cont.scopes, Progress.stkScopes], fun b hb => ?_⟩, fun _ h => by cases h⟩,
    vbAct_ok, vbUnit, ["b"], rfl, .inl .val, rfl, .inr trivial, .inl ?_, ?_⟩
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
a bad environment or a trap, so it steps. -/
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

/-- The store succeeds: `Step.vlaBoundV`, to the `return`, not undefined
behaviour (`vlaBound_init`). -/
theorem vbState_stores (E : EnvSpec) (log : List Event) :
    ∃ m', Step LV E log vbState none (.stmt .null vbK vbAct [] m') ∧ boundVal m' 0 = some 3 := by
  obtain ⟨hm, hact, P, B, hP, -, -, -, hc, hk⟩ := vbState_sInv
  cases hP
  have hxB : "b" ∈ B := by
    rcases hc with ⟨-, -, x, lv, hx, hxb, -⟩ | hr
    · simp only [vbAct] at hxb
      split at hxb
      · subst_vars; exact hx
      · cases hxb
    · cases hr.1
  obtain ⟨m', hst⟩ := vlaBound_init (fl := false) (vo := false) vbUnit_unitsAt (P := vbUnit) (B := B)
    (x := "b") (lv := bVar) (kb := .ulong) (al := 8) hm hact vbState_shape.1 rfl hk hxB rfl
    (by simp [Act.localVar, vbAct, vbBody, bVar]) rfl rfl rfl (convInt LV.target .ulong 3)
  refine ⟨m', .vlaBoundV (by decide) rfl (by decide) rfl hst, ?_⟩
  cases hst with
  | mk _ hb he =>
    simp only [vbMem, ↓reduceIte, Option.some.injEq] at hb; subst hb
    rw [show Mem.encode _ (.int (convInt LV.target .ulong 3)) = some ((bytesOfInt 8 3).map .int) from rfl] at he
    cases he
    rfl

/-! ### Progress at the bound statement itself

Before the store: the statement `vlaBound "b" 3` (`vbStmt`) has the
invariants too, so progress applies, and its step is `Step.vlaBoundS`,
into the bound's value context `vlaBound 0 ulQ` of `vbState`. -/

def vbStmt : State := .stmt (.vlaBound "b" ul3) vbK vbAct [] vbMem

theorem vbStmt_sInv : Progress.SInvAt ⟨false, false, true⟩ LV vbStmt := by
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

/-! ### The guard refuses the forms left to VLA PR 3 -/

private def x1 : Ast.Expr := .mk (.var (.local "x")) ulQ .lvalue pos
private def eOf (n : ExprNode) : Ast.Expr := .mk n intQ .rvalue pos

theorem guard_vlaAlloc : Progress.Stmt.hasVlaStore (.vlaAlloc "x" ul3 16) = true := rfl
theorem guard_vlaFree : Progress.Stmt.hasVlaStore (.vlaFree #["x"]) = true := rfl
theorem guard_vlaExit : Progress.Stmt.hasVlaStore (.vlaExit #["x"] .break) = true := rfl
theorem guard_vlaBoundExpr : Progress.Stmt.hasVlaStore (.ret (some (eOf (.vlaBoundExpr "b" ul3 i0)))) = true := rfl
theorem guard_vlaBoundExpr_init :
    Progress.Stmt.hasVlaStore (.init "y" #[.store #[] (eOf (.vlaBoundExpr "b" ul3 i0))]) = true := rfl
theorem guard_alloca : Progress.Stmt.hasVlaStore (.expr (eOf (.builtin (.alloca none none) #[ul3] "__builtin_alloca" false))) = true := rfl
theorem guard_stmtExpr :
    Progress.Stmt.hasVlaStore (.expr (eOf (.stmtExpr #[] #[.vlaFree #["x"]] none))) = true := rfl
theorem guard_compoundLit :
    Progress.Stmt.hasVlaStore (.expr (eOf (.compoundLit "c" #[.store #[] (eOf (.stmtExpr #[] #[.vlaAlloc "x" ul3 16] none))]))) = true := rfl
theorem guard_callArg :
    Progress.Stmt.hasVlaStore (.expr (eOf (.call x1 #[i0, eOf (.stmtExpr #[] #[.vlaExit #["x"] .break] none)] vbFn.type false))) = true := rfl
/-- The statement form of a bound is in scope. -/
theorem guard_vlaBound : Progress.Stmt.hasVlaStore (.vlaBound "b" ul3) = false := rfl

end VerifiedCC.Proof.Progress.VlaProgressTests
