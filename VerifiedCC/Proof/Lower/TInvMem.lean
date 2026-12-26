/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.TInv

/-!
# The stages of a call returned in memory along C's redex steps

`MemRAt` (`TInv.lean`): the full expression of a call whose result is
returned in memory at statement position (`Typed.memStmt`, Quake Q5 PR
C2-low-1b). A redex of it is in one of its typed parts (`TRAt`) or is
one of its stages (`memR_plug`, `memR_plugRet`), and C's redex steps
keep it (`memR_red`, `memR_plugRed`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend VerifiedCC.Proof.CStep

variable {Y : Typed.Ctx} {fl vo am : Bool}

theorem forall_mem_set {P : C.RExpr → Prop} {kids : List C.RExpr} {i : Nat} {k : C.RExpr} (h : ∀ x ∈ kids, P x)
    (hk : P k) : ∀ x ∈ kids.set i k, P x := fun x hx => by
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact h x hx
  · exact hk

/-- The callee of a call `Typed.memCallOk` admits is typed (`SrcTAt`). -/
theorem memCallOk_fn {fn : Ast.Expr} {args fty ty} (h : Typed.memCallOk Y fn args fty ty fl vo am false = true) :
    SrcTAt Y ⟨fl, vo, false, am, true⟩ fn := by
  simp only [Typed.memCallOk, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.1.1.1.1.1.1.1.1.1.1.1 with h | h
  · exact .inr (.inr (.inl h))
  · exact .inl h.1

/-- So are its arguments (`Typed.argList`). -/
theorem memCallOk_args {fn : Ast.Expr} {args fty ty} (h : Typed.memCallOk Y fn args fty ty fl vo am false = true) :
    ∀ e ∈ args.toList, SrcTAt Y ⟨fl, vo, false, am, true⟩ e := by
  simp only [Typed.memCallOk, Bool.and_eq_true] at h
  exact argList_kids h.1.2

/-- The assignment `Typed.memStmt` admits: to a typed designator, not
volatile, of a structure type, of a call `Typed.memCallOk` admits. -/
theorem memStmt_assign {l r : Ast.Expr} {ty c loc} (h : Typed.memStmt Y (.mk (.assign l r) ty c loc) fl vo am false = true) :
    Typed.lvalue Y l fl false vo am = true ∧ l.ty.quals.volatile = false ∧
      (∃ k, l.ty.ty = .composite k ∧ Slice.copyOk Y.P.composites Y.P.enums k = true) ∧
      ∃ fn args fty gen rty rc rl, r = .mk (.call fn args fty gen) rty rc rl ∧
        Typed.memCallOk Y fn args fty rty fl vo am false = true := by
  unfold Typed.memStmt at h
  split at h
  · cases ‹Ast.Expr.mk _ _ _ _ = _›
  · next fn args fty gen rty rc rl ty' c' l' heq =>
    cases heq
    split at h
    · next k hk =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.2, ⟨k, hk, h.2⟩, fn, args, fty, gen, rty, rc, rl, rfl, h.1.1.1.2⟩
    · cases h
  · cases h

/-- The full expression `Typed.memStmt` admits starts a stage of `MemRAt`. -/
theorem memR_of_memStmt {e : Ast.Expr} (h : Typed.memStmt Y e fl vo am false = true) : MemRAt Y fl vo am (.src e) := by
  obtain ⟨n, ty, c, l⟩ := e
  cases n with
  | call fn args fty gen => exact .callSrc h
  | assign => exact .assignSrc h
  | _ => simp [Typed.memStmt] at h

/-- A position of a `MemRAt` expression is in one of its typed parts
(`TRAt`), or is one of its stages. -/
theorem memR_plug {e r r' e' : C.RExpr} (h : C.Plug e r r' e') (he : MemRAt Y fl vo am e) :
    (TRAt Y ⟨fl, vo, false, am, true⟩ r ∧ (TRAt Y ⟨fl, vo, false, am, true⟩ r' → NotSrc r' → MemRAt Y fl vo am e')) ∨
      (MemRAt Y fl vo am r ∧ (MemRAt Y fl vo am r' → MemRAt Y fl vo am e')) := by
  induction h with
  | here => exact .inr ⟨he, id⟩
  | @kid n ty kids i k r r' k' hk hp ih =>
    cases he with
    | callOp hok hkids =>
      obtain ⟨h₁, h₂⟩ := plug_TR hp (hkids _ (List.mem_of_getElem? hk))
      exact .inl ⟨h₁, fun ht hn => .callOp hok (forall_mem_set hkids (h₂ ht hn))⟩
    | assignOp hv hc hl hr hkl hkc =>
      rcases i with _ | _ | i
      · cases hk
        obtain ⟨h₁, h₂⟩ := plug_TR hp hkl
        exact .inl ⟨h₁, fun ht hn => .assignOp hv hc hl hr (h₂ ht hn) hkc⟩
      · cases hk
        rcases ih hkc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact .inl ⟨h₁, fun ht hn => .assignOp hv hc hl hr hkl (h₂ ht hn)⟩
        · exact .inr ⟨h₁, fun hm => .assignOp hv hc hl hr hkl (h₂ hm)⟩
      · simp at hk
    | tr ht hn =>
      obtain ⟨h₁, h₂⟩ := plug_TR (.kid hk hp) ht
      exact .inl ⟨h₁, fun ht' hn' => .tr (h₂ ht' hn') (plug_notSrc (.kid hk hp) hn')⟩
  | seqd hp _ =>
    cases he with
    | tr ht hn =>
      obtain ⟨h₁, h₂⟩ := plug_TR (.seqd hp) ht
      exact .inl ⟨h₁, fun ht' hn' => .tr (h₂ ht' hn') (plug_notSrc (.seqd hp) hn')⟩
  | pend hp ih =>
    cases he with
    | pend hm =>
      rcases ih hm with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact .inl ⟨h₁, fun ht hn => .pend (h₂ ht hn)⟩
      · exact .inr ⟨h₁, fun hm => .pend (h₂ hm)⟩
    | tr ht hn =>
      obtain ⟨h₁, h₂⟩ := plug_TR (.pend hp) ht
      exact .inl ⟨h₁, fun ht' hn' => .tr (h₂ ht' hn') (plug_notSrc (.pend hp) hn')⟩

/-- `memR_plug`, for the position a call returns into (`PlugRet`). -/
theorem memR_plugRet {e r r' e' : C.RExpr} (h : C.PlugRet e r r' e') (he : MemRAt Y fl vo am e) :
    (TRAt Y ⟨fl, vo, false, am, true⟩ r ∧ (TRAt Y ⟨fl, vo, false, am, true⟩ r' → NotSrc r' → MemRAt Y fl vo am e')) ∨
      (MemRAt Y fl vo am r ∧ (MemRAt Y fl vo am r' → MemRAt Y fl vo am e')) := by
  induction h with
  | here => exact .inr ⟨he, id⟩
  | @kid n ty kids i k r r' k' hk hp ih =>
    cases he with
    | callOp hok hkids =>
      obtain ⟨h₁, h₂⟩ := plugRet_TR hp (hkids _ (List.mem_of_getElem? hk))
      exact .inl ⟨h₁, fun ht hn => .callOp hok (forall_mem_set hkids (h₂ ht hn))⟩
    | assignOp hv hc hl hr hkl hkc =>
      rcases i with _ | _ | i
      · cases hk
        obtain ⟨h₁, h₂⟩ := plugRet_TR hp hkl
        exact .inl ⟨h₁, fun ht hn => .assignOp hv hc hl hr (h₂ ht hn) hkc⟩
      · cases hk
        rcases ih hkc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact .inl ⟨h₁, fun ht hn => .assignOp hv hc hl hr hkl (h₂ ht hn)⟩
        · exact .inr ⟨h₁, fun hm => .assignOp hv hc hl hr hkl (h₂ hm)⟩
      · simp at hk
    | tr ht hn =>
      obtain ⟨h₁, h₂⟩ := plugRet_TR (.kid hk hp) ht
      exact .inl ⟨h₁, fun ht' hn' => .tr (h₂ ht' hn') (plugRet_notSrc (.kid hk hp) hn')⟩
  | seqd hp _ =>
    cases he with
    | tr ht hn =>
      obtain ⟨h₁, h₂⟩ := plugRet_TR (.seqd hp) ht
      exact .inl ⟨h₁, fun ht' hn' => .tr (h₂ ht' hn') (plugRet_notSrc (.seqd hp) hn')⟩
  | pend hp ih =>
    cases he with
    | pend hm =>
      rcases ih hm with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact .inl ⟨h₁, fun ht hn => .pend (h₂ ht hn)⟩
      · exact .inr ⟨h₁, fun hm => .pend (h₂ hm)⟩
    | tr ht hn =>
      obtain ⟨h₁, h₂⟩ := plugRet_TR (.pend hp) ht
      exact .inl ⟨h₁, fun ht' hn' => .tr (h₂ ht' hn') (plugRet_notSrc (.pend hp) hn')⟩

/-- A typed replacement that is no source expression (a value, a
location, or the hole `.hole` a suspended call leaves) fills a position
of a `MemRAt` expression. -/
theorem memR_plug_done {e r r' e' : C.RExpr} (h : C.Plug e r r' e') (he : MemRAt Y fl vo am e)
    (hr : TRAt Y ⟨fl, vo, false, am, true⟩ r') (hn : NotSrc r') : MemRAt Y fl vo am e' := by
  rcases memR_plug h he with ⟨-, h₂⟩ | ⟨-, h₂⟩
  · exact h₂ hr hn
  · exact h₂ (.tr hr hn)

theorem memR_plugRet_done {e r r' e' : C.RExpr} (h : C.PlugRet e r r' e') (he : MemRAt Y fl vo am e)
    (hr : TRAt Y ⟨fl, vo, false, am, true⟩ r') (hn : NotSrc r') : MemRAt Y fl vo am e' := by
  rcases memR_plugRet h he with ⟨-, h₂⟩ | ⟨-, h₂⟩
  · exact h₂ hr hn
  · exact h₂ (.tr hr hn)

/-- **A redex step keeps `MemRAt`**: a stage's operands start typed
(`memCallOk_fn`, `memCallOk_args`, `memStmt_assign`), a pending store
is lifted past a stage or made, and every other step is of a typed part
(`red_TR`) or leaves a value. -/
theorem memR_red {X : C.Ctx} {r r' : C.RExpr} {m m' : C.Mem} (h : C.Red X r m r' m') (hr : MemRAt Y fl vo am r) :
    MemRAt Y fl vo am r' := by
  have hv : ∀ {v fp}, MemRAt Y fl vo am (.val v fp) := .tr .val fun _ h => nomatch h
  cases hr with
  | tr ht hn => exact .tr (red_TR h ht) (red_ne_src h ht)
  | callSrc hok =>
    cases h with
    | unfold hk =>
      simp only [C.kidsOf, Option.some.injEq] at hk
      subst hk
      refine .callOp hok fun x hx => ?_
      simp only [List.map_cons, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨e, he, rfl⟩
      · exact .src (memCallOk_fn hok)
      · exact .src (memCallOk_args hok e he)
    | vmUnfold hk => simp [C.vmKids] at hk
  | assignSrc hms =>
    obtain ⟨hl, hvol, hc, fn, args, fty, gen, rty, rc, rl, rfl, hok⟩ := memStmt_assign hms
    cases h with
    | unfold hk =>
      simp only [C.kidsOf, Option.some.injEq] at hk
      subst hk
      exact .assignOp hvol hc (.inr (.inl hl)) ⟨_, _, _, _, _, _, _, rfl⟩ (.src (.inr (.inl hl))) (.callSrc hok)
    | vmUnfold hk => simp [C.vmKids] at hk
  | assignOp hvol hc hl hr hkl hkc =>
    cases h with
    | @pendLift _ _ _ i _ _ _ _ hi =>
      rcases i with _ | _ | i
      · cases hi
        cases hkl with
        | pend _ hk => exact .pend (.assignOp hvol hc hl hr hk hkc)
      · cases hi
        cases hkc with
        | pend hm => exact .pend (.assignOp hvol hc hl hr hkl hm)
        | tr ht _ => cases ht with | pend hn hk => exact .pend (.assignOp hvol hc hl hr hkl (.tr hk hn))
      · simp at hi
    | _ =>
      first
        | exact hv
        | exact .pend hv
        | (simp only [C.compoundLhs, C.vmStride, reduceCtorEq] at *; done)
  | callOp hok hkids =>
    cases h
    all_goals first
      | exact hv
      | (simp only [C.compoundLhs, C.vmStride, C.storeLhs, C.liftThrough, reduceCtorEq, Bool.false_eq_true] at *; done)
  | pend hm =>
    cases h with
    | pendFire => exact hm

/-- **C's redex steps keep `MemRAt`**: of a typed part (`red_TR`), or of
a stage (`memR_red`). -/
theorem memR_plugRed {X : C.Ctx} {e r r' e' : C.RExpr} {m m' : C.Mem} (hp : C.PlugRed e r r' e')
    (hr : C.Red X r m r' m') (he : MemRAt Y fl vo am e) : MemRAt Y fl vo am e' := by
  unfold C.PlugRed at hp
  split at hp
  · rcases memR_plugRet hp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact h₂ (red_TR hr h₁) (red_ne_src hr h₁)
    · exact h₂ (memR_red hr h₁)
  · rcases memR_plug hp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact h₂ (red_TR hr h₁) (red_ne_src hr h₁)
    · exact h₂ (memR_red hr h₁)

/-- No `MemRAt` expression is one of a statement expression at statement
position before its statements (`Progress.SEPre`). -/
theorem memR_not_sePre {E : Ast.Expr} {body : Array Stmt} {e : C.RExpr} (hp : Progress.SEPre E e)
    (hv : Stmt.voidStmtExpr? (.expr E) = some body) (h : MemRAt Y fl vo am e) : False := by
  cases h with
  | tr ht _ => exact not_TR_sePre hp hv ht
  | callSrc | assignSrc =>
    cases hp
    rcases view_shape hv with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, h⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ <;> cases h
  | callOp | assignOp | pend => cases hp

/-- A continuation keeps its typing with the temporary of a call returned
in memory in its base (`Cont.addBase`, `CallStep.internalMem`). -/
theorem typedK_addBase {ret : QualType} {mem : Bool} {b : C.BlockId} (k : C.Cont) :
    TypedKAt Y ret ⟨fl, vo, false, am, mem⟩ k → TypedKAt Y ret ⟨fl, vo, false, am, mem⟩ (k.addBase b) := by
  induction k with
  | stop => exact id
  | seq _ _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | endBlock _ k ih =>
    cases k with
    | stop => exact id
    | _ => exact ih
  | loopWhile _ _ _ ih => exact fun h => ⟨h.1, h.2.1, h.2.2.1, ih h.2.2.2⟩
  | loopDo _ _ _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | loopFor _ _ _ _ _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | endSwitch _ ih => exact ih
  | initRest _ _ _ _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | stmtExpr _ _ _ _ _ _ ih => exact fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ih h.2.2.2.2⟩
  | initSlots _ _ _ _ ih => exact fun h => ⟨h.1, ih h.2⟩

/-- And without the temporaries at their end (`Cont.dropBase`, `Step.tmpsEnd`). -/
theorem typedK_dropBase {ret : QualType} {mem : Bool} {bs : List C.BlockId} (k : C.Cont) :
    TypedKAt Y ret ⟨fl, vo, false, am, mem⟩ k → TypedKAt Y ret ⟨fl, vo, false, am, mem⟩ (k.dropBase bs) := by
  induction k with
  | stop => exact id
  | seq _ _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | endBlock _ k ih =>
    cases k with
    | stop => exact id
    | _ => exact ih
  | loopWhile _ _ _ ih => exact fun h => ⟨h.1, h.2.1, h.2.2.1, ih h.2.2.2⟩
  | loopDo _ _ _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | loopFor _ _ _ _ _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | endSwitch _ ih => exact ih
  | initRest _ _ _ _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | stmtExpr _ _ _ _ _ _ ih => exact fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ih h.2.2.2.2⟩
  | initSlots _ _ _ _ ih => exact fun h => ⟨h.1, ih h.2⟩

/-- The use of a `MemETAt` expression's value, with a temporary more
(`ExprCont.addTmp`). -/
theorem memC_addTmp {c : C.ExprCont} {b : C.BlockId} (h : c = .discard ∨ ∃ bs, c = .tmps bs .discard) :
    c.addTmp b = .discard ∨ ∃ bs, c.addTmp b = .tmps bs .discard := by
  rcases h with rfl | ⟨bs, rfl⟩
  · exact .inr ⟨[b], rfl⟩
  · exact .inr ⟨bs ++ [b], rfl⟩

/-- A call `Typed.memCallOk` admits is of a structure or union result
(`C.retInMem`). -/
theorem memCallOk_comp {fn : Ast.Expr} {args fty ty} (h : Typed.memCallOk Y fn args fty ty fl vo am false = true) :
    ∃ k, fty.ret.ty = .composite k := by
  cases hk : fty.ret.ty with
  | composite c => exact ⟨c, rfl⟩
  | _ => simp [Typed.memCallOk, C.retInMem, hk] at h

/-- A function type of a structure or union result has no lowered
signature (`sigOf?`): the lowering's call instructions are of scalar
results. -/
theorem sigOf?_comp {es : Array EnumInfo} {T : Target} {f : FunType} {fl' : Bool} {k : Nat}
    (h : f.ret.ty = .composite k) : sigOf? es T f fl' = none := by
  cases fl' <;> simp [sigOf?, sigStyOf?, styOf?, h]

theorem callType_ret (fty : FunType) (args : Array Ast.Expr) : (Slice.callType fty args).ret = fty.ret := by
  unfold Slice.callType; split <;> rfl

/-- **The expression match relates no stage of a memory statement**
(`MRAt`, the match of ordinary lowered code): a `MemRAt` expression it
relates is of `TRAt`. The lowering has no expression for a call
(`LowRAt`), a matched call has a lowered signature (`sigOf?`, none for a
call returned in memory), and an assignment of a structure is matched
only from the lvalue conversion of its source. -/
theorem MRAt.memR_tr {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {fl' : Bool} {e : C.RExpr} {n code r n'}
    (hm : MRAt X G ρ m fl' e n code r n') (h : MemRAt Y fl vo am e) : TRAt Y ⟨fl, vo, false, am, true⟩ e := by
  cases h with
  | tr ht _ => exact ht
  | callSrc hok =>
    obtain ⟨k, hk⟩ := memCallOk_comp hok
    cases hm with
    | src hl =>
      cases hl with
      | memcpyLen h => simp [Slice.memcpyLen?] at h
      | callVoid _ _ hsig => rw [sigOf?_comp (by rw [callType_ret]; exact hk)] at hsig; cases hsig
      | callVal _ _ hsig => rw [sigOf?_comp (by rw [callType_ret]; exact hk)] at hsig; cases hsig
  | callOp hok =>
    obtain ⟨k, hk⟩ := memCallOk_comp hok
    cases hm with
    | callVoid _ _ _ hsig => rw [sigOf?_comp (by rw [callType_ret]; exact hk)] at hsig; cases hsig
    | callVal _ _ _ hsig => rw [sigOf?_comp (by rw [callType_ret]; exact hk)] at hsig; cases hsig
  | assignSrc hms =>
    obtain ⟨-, -, ⟨k, hk, -⟩, fn, args, fty, gen, rty, rc, rl, rfl, -⟩ := memStmt_assign hms
    cases hm with
    | src hl =>
      cases hl with
      | assign _ hst => rw [hk] at hst; cases fl' <;> simp [styOf?] at hst
      | vassign _ hst => rw [hk] at hst; cases fl' <;> simp [styOf?] at hst
      | assignAgg hrv => cases hrv
      | memcpyLen h => simp [Slice.memcpyLen?] at h
      | bfassign _ hb _ =>
        simp only [Ast.Expr.ty] at hk
        cases fl' <;> simp [bfAcc, styOf?, hk] at hb
  | assignOp _ hc _ hr =>
    obtain ⟨k, hk, -⟩ := hc
    obtain ⟨fn, args, fty, gen, rty, rc, rl, rfl⟩ := hr
    cases hm with
    | assign _ hst => rw [hk] at hst; cases fl' <;> simp [styOf?] at hst
    | vassign _ hst => rw [hk] at hst; cases fl' <;> simp [styOf?] at hst
    | bfassign _ hb _ _ =>
      simp only [Ast.Expr.ty] at hk
      cases fl' <;> simp [bfAcc, styOf?, hk] at hb
  | pend => cases hm

end VerifiedCC.Proof.Lower
