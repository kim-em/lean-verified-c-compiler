/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Expr
import VerifiedCC.Proof.CStep.RetMem
import VerifiedCC.Proof.StmtExprView

/-!
# Activations returning their result in memory (Quake Q5 C1b-ii-b)

The facts of the progress invariant about the activations of a
function whose result is returned in memory (`C.retInMem`, psABI §3.2.3):
only a call in enters one (`ActOK.resDest`), since an internal call's
type returns no structure or union (`NodeOK`'s call) and is compatible
with the definition's (`compat_ret_notComp`); a return with a value of
the shape the invariant records (`RetMemOK`) stores it when the result
object is valid (`Step.retOutMem`), with fallbacks otherwise; falling
off the end stores nothing (`Step.retOutMemMissing`).

Owner: lane A.
-/

namespace VerifiedCC.Proof.Progress

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Frontend VerifiedCC.Proof.CStep

variable {L : Linked} {a : Act}

/-- A function type compatible with one returning no structure or union
returns none. -/
theorem compat_ret_notComp {u₁ u₂ : Nat} {f g : FunType} (h : L.CompatTy u₁ u₂ (.function f) (.function g))
    (hg : ∀ c, g.ret.ty ≠ .composite c) : ∀ c, f.ret.ty ≠ .composite c := by
  intro c hc
  obtain ⟨R, -, -, hR⟩ := h
  obtain ⟨⟨t, q, w⟩, ps, v, p⟩ := f
  obtain ⟨⟨t', q', w'⟩, ps', v', p'⟩ := g
  simp only [QualType.ty] at hc hg
  subst hc
  simp only [tyCompatIn, funCompatIn, qtCompatIn, Bool.and_eq_true] at hR
  cases t' <;> first | exact absurd rfl (hg _) | simp_all [tyCompatIn]

/-- The type of a call the invariant's expression facts cover returns no
structure or union (`NodeOK`'s call). -/
theorem call_retNotComp {e e' r' : RExpr} {fn : Ast.Expr} {args : Array Ast.Expr} {fty : FunType} {gen : Bool}
    {ty : QualType} {kids : List RExpr} (hp : Plug e (.op (.call fn args fty gen) ty kids) r' e') (he : GR L a e) :
    ∀ c, fty.ret.ty ≠ .composite c := by
  have hg := (plug_GR hp he).1
  cases hg with
  | op hn _ _ _ _ =>
    rcases hn with hn | ⟨f, args', fty', gen', heq, -, -, -, hr, -⟩ | ⟨nm, fe, heq⟩ | hn | hn
    · simp [NodeInSlice] at hn
    · cases heq; exact hr
    · cases heq
    · simp [AggOK] at hn
    · simp [VolOK] at hn

/-- The definition an internal call enters does not return its result in
memory (`CallStep.internal`'s compatibility, `call_retNotComp`); that it
returns no structure or union at all is `compat_ret_notComp`. -/
theorem internal_retNotComp {e e' r' : RExpr} {fn : Ast.Expr} {args : Array Ast.Expr} {fty : FunType} {gen : Bool}
    {ty : QualType} {kids : List RExpr} {u : Nat} {d : FunctionDecl}
    (hp : Plug e (.op (.call fn args fty gen) ty kids) r' e') (he : GR L a e)
    (hc : L.CompatTy u a.unit (.function d.type) (.function fty)) :
    retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty = false :=
  retInMem_of_notComp (compat_ret_notComp hc (call_retNotComp hp he))

/-- `UnitsAt.memRes` holds of units none of whose definitions returns its
result in memory (`C.NoSret`). -/
theorem memRes_of_noSret {P : Program} (h : C.NoSret P) : MemResOK Target.x86_64_linux P := by
  intro d hd b hb hr
  rw [h d hd b hb] at hr
  cases hr


/-! ### The return of `x` -/

/-- Every list of bytes has a padding store (`PadStore`) at a laid out
type: its padding bytes that hold no integer take the value 0. -/
theorem padStore_exists {T : Target} {cs : Array Composite} {es : Array EnumInfo} {t : CType} (hl : LaidOut T cs es t) (bs : List AByte) :
    ∃ bs', PadStore T cs es t bs bs' := by
  classical
  refine ⟨bs.mapIdx fun i b => if PadAt T cs es t i → ∃ v, b = .int v then b else .int 0, hl, by simp, ?_⟩
  intro i b b' hb hb'
  rw [List.getElem?_mapIdx, hb] at hb'
  simp only [Option.map_some, Option.some.injEq] at hb'
  subst hb'
  split
  · exact .inl ⟨rfl, by assumption⟩
  · rename_i hn
    exact .inr ⟨(Classical.not_imp.1 hn).1, _, rfl⟩

theorem getElem?_single_some {α : Type} {x y : α} {i : Nat} : [x][i]? = some y ↔ i = 0 ∧ x = y := by
  cases i <;> simp [eq_comm]

/-- The runtime expressions `RetMemE` takes: a source operand, a value or
a designator, under lvalue conversions with non-volatile operand types.
-/
inductive RMOk : RExpr → Prop
  | src {X} : RMOk (.src X)
  | val {v fp} : RMOk (.val v fp)
  | loc {p fp} : RMOk (.loc p fp)
  | conv {X cf fe rp ty x} : X.ty.quals.volatile = false → RMOk x → RMOk (.op (.conv .lvalue X cf fe rp) ty [x])

theorem RetMemE.ok {e : RExpr} (h : RetMemE L a e) : RMOk e := by
  cases h with
  | src => exact .src
  | var _ hv => exact .conv hv .src
  | loc _ hv => exact .conv hv .loc
  | val => exact .val

theorem RMOk.single {x : RExpr} {i : Nat} {k : RExpr} (h : [x][i]? = some k) (hx : RMOk x) : RMOk k := by
  rw [getElem?_single_some] at h
  obtain ⟨-, rfl⟩ := h
  exact hx

theorem RMOk.plug {e r r' e' : RExpr} (h : Plug e r r' e') (he : RMOk e) : RMOk r := by
  induction h with
  | here => exact he
  | kid hk _ ih => cases he with | conv _ hx => exact ih (RMOk.single hk hx)
  | seqd _ ih => cases he
  | pend _ ih => cases he

theorem RMOk.plugRet {e r r' e' : RExpr} (h : PlugRet e r r' e') (he : RMOk e) : RMOk r :=
  let ⟨_, hp, _⟩ := h.plug; he.plug hp

theorem RMOk.not_builtin {r : RExpr} (h : RMOk r) : r.isBuiltin = false := by
  cases h <;> rfl

theorem RMOk.plugRed {e r r' e' : RExpr} (h : PlugRed e r r' e') (he : RMOk e) : Plug e r r' e' := by
  unfold PlugRed at h
  split at h
  · rename_i hb
    obtain ⟨_, hp, -⟩ := h.plug
    rw [(he.plug hp).not_builtin] at hb; cases hb
  · exact h

/-- A structure's bytes read are as many as its size. -/
theorem loadAgg_length {m m' : Mem} {n al : Nat} {p : Ptr} {b : BlockId} {off : Nat} {bs : List AByte}
    (h : m.LoadAgg n al p b off m' bs) : bs.length = n := by
  cases h; simp [Mem.getBytes]

theorem accessOf_composite {T : Target} {es : Array EnumInfo} {q : QualType} {k : Nat} (h : q.ty = .composite k) : accessOf T es q = none := by
  simp [accessOf, chunkOf, h]

/-- Each successful reduction (`Red`) of a form of `RetMemE` is to the
next form. A full step can also go to undefined behaviour: `retMem_step`.
-/
theorem retMemE_red {e r r' e' : RExpr} {m m' : Mem} (hr : RetMemE L a e)
    (hc : ∃ c, a.fn.type.ret.ty = .composite c) (hp : Plug e r r' e') (hred : Red ⟨L, a⟩ r m r' m') :
    RetMemE L a e' := by
  cases hr with
  | src h₁ h₂ =>
    obtain ⟨rfl, rfl⟩ := plug_src_inv hp
    cases hred with
    | unfold hk => simp only [kidsOf, Option.some.injEq] at hk; subst hk; exact .var h₁ h₂
    | _ => simp_all [vmKids]
  | var h₁ h₂ =>
    rcases plug_op1_inv hp with ⟨rfl, rfl⟩ | ⟨x', hp₁, rfl⟩
    · cases hred <;> simp_all [getElem?_single_some]
    · obtain ⟨rfl, rfl⟩ := plug_src_inv hp₁
      cases hred with
      | localVar => exact .loc h₁ h₂
      | _ => simp_all [kidsOf, vmKids]
  | loc h₁ h₂ =>
    rcases plug_op1_inv hp with ⟨rfl, rfl⟩ | ⟨x', hp₁, rfl⟩
    · obtain ⟨cc, hcc⟩ := hc
      cases hred with
      | loadAgg _ _ _ hn _ hl =>
        rw [h₁] at hn
        exact .val hn (loadAgg_length hl)
      | load _ hac =>
        rw [accessOf_composite (h₁.trans hcc)] at hac; cases hac
      | loadNullptr _ hnp => rw [h₁, hcc] at hnp; cases hnp
      | _ => simp_all [getElem?_single_some, storeLhs]
    · cases hp₁; cases hred
  | val =>
    obtain ⟨rfl, rfl⟩ := plug_val_inv hp
    cases hred

/-- Every step of a full expression of `RetMemE` with the return's
context: to undefined behaviour, an expression step (`Step.exprStep`),
or, from the value, the return (`Step.retV`). -/
theorem retMem_step {E : EnvSpec} {log : List Event} {e : RExpr} {k : Cont} {stk : List Frame} {m : Mem}
    {l : Option Event} {s' : State} (hr : RetMemE L a e) (h : Step L E log (.expr e .ret k a stk m) l s') :
    s' = .wrong ∨ (∃ r r' e' m', PlugRed e r r' e' ∧ Red ⟨L, a⟩ r m r' m' ∧ s' = .expr e' .ret k a stk m') ∨
      ∃ v fp, e = .val v fp ∧ s' = .ret v k a stk m := by
  have hok := hr.ok
  cases h
  all_goals first
    | exact .inl rfl
    | (exfalso; cases hr; done)
    | (exfalso; obtain ⟨⟩ := hok.plug (by assumption); done)
    | (exfalso; obtain ⟨⟩ := hok.plugRet (by assumption); done)
    | skip
  case exprStep => exact .inr (.inl ⟨_, _, _, _, by assumption, by assumption, rfl⟩)
  case retV => exact .inr (.inr ⟨_, _, rfl, rfl⟩)
  case call =>
    exfalso
    rename_i hc
    cases hc <;> (obtain ⟨⟩ := hok.plug (by assumption))
  case vol =>
    exfalso
    rename_i hvs
    have := hok.plug (by assumption)
    cases hvs <;> cases this <;> simp_all
  case atomic =>
    exfalso
    have := hok.plugRet (by assumption)
    cases (by assumption : AtomicStep _ _ _ _ _ _) <;> cases this
  case atomicVol =>
    exfalso
    have := hok.plugRet (by assumption)
    cases (by assumption : AtomicVolStep _ _ _ _ _ _ _) <;> cases this
  case volRMW | volRMWReadConflictUB =>
    exfalso
    have := hok.plug (Plug2.plug (by assumption))
    cases (by assumption : VolRMW _ _ _ _ _ _ _ _) <;> cases this
  case volRMWUB =>
    exfalso
    have := hok.plug (by assumption)
    cases this <;> simp_all [VolRMWRedex]
  case stmtExprS =>
    exfalso
    rename_i _ hp _ _
    cases hr with
    | src => obtain ⟨h₁, -⟩ := plug_src_inv hp; simp at h₁
    | var =>
      rcases plug_op1_inv hp with ⟨h₁, -⟩ | ⟨x', hp₁, -⟩
      · cases h₁
      · obtain ⟨h₁, -⟩ := plug_src_inv hp₁; simp at h₁
    | loc =>
      rcases plug_op1_inv hp with ⟨h₁, -⟩ | ⟨x', hp₁, -⟩
      · cases h₁
      · cases hp₁
    | val => obtain ⟨h₁, -⟩ := plug_val_inv hp; cases h₁

end VerifiedCC.Proof.Progress
