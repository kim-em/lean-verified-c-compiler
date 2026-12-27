/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.StmtExpr
import VerifiedCC.Proof.Progress.Goto
import VerifiedCC.Proof.CStep.RetMem
import VerifiedCC.Proof.CStep.VaEntry
import VerifiedCC.Proof.Progress.MemRes
import VerifiedCC.Proof.Progress.VolEntry
import VerifiedCC.Proof.Progress.Temps
import VerifiedCC.C.InheritVol

/-!
# Every step keeps the progress invariant

`SInvAt.step`: for units of the first slice (`UnitsAt ⟨fl, vo, va, am, mem⟩`, at either
flag of the floats slice and of atomic operations), with `vo = false` and
`am = false` when `va` (`hvv : va = true → vo = false ∧ am = false`: at
`vla := true` a body is typed at `vol := false` and `atom := false`,
`UnitsAt.vlaVo`), every step of `C.Step` from a state
satisfying `SInvAt ⟨fl, vo, va, am, mem⟩` leads to one that does, and so every state
reachable from a startup memory does (`SInvAt.star`, `sInv_init`).

Owner: lane A.
-/

namespace VerifiedCC.Proof.Progress

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Frontend VerifiedCC.Proof.CStep VerifiedCC.Sem

variable {L : Linked} {E : EnvSpec} {fl : Bool} {vo : Bool} {va : Bool} {am : Bool}
variable {mem : Bool} {bf : Bool}

theorem goodS_null {P : Program} {a : Act} {B : List String} : GoodSAt ⟨fl, vo, va, am, mem⟩ P a B .null bf :=
  ⟨by simp [Typed.stmt, Stmt.hasVlaStore], by simp [scS], by simp [Typed.blockVars], by simp [Typed.blockVars], by simp [stmtRefs], by simp [Typed.gotoNames]⟩

/-- A statement other than the end `.null` of a `.stop` continuation runs
in a `GoodK` one. -/
theorem goodK_of {vo : Bool} {P : Program} {a : Act} {B : List String} {s : Stmt} {k : Cont}
    (h : GoodKAt ⟨fl, vo, va, am, mem⟩ P a B k bf ∨ (k = .stop ∧ s = .null)) (hn : ¬ (k = .stop ∧ s = .null)) : GoodKAt ⟨fl, vo, va, am, mem⟩ P a B k bf :=
  h.resolve_right hn

macro "nostop" : tactic => `(tactic| (rintro ⟨h1, h2⟩; first | (cases h1; done) | (cases h2; done)))

/-- The statement expressions of a good continuation are at statement
position, with no label (`seStmtListOk`), so a `goto` finds no label
inside one (`Cont.seekIn`). -/
theorem goodK_seekIn {vo : Bool} {P : Program} {a : Act} {l : String} :
    ∀ {B : List String} {k : Cont}, GoodKAt ⟨fl, vo, va, am, mem⟩ P a B k bf → k.seekIn l = none
  | _, .stop, _ => rfl
  | _, .seq _ k, h => by simp only [Cont.seekIn]; exact goodK_seekIn (k := k) h.2
  | _, .loopWhile _ _ k, h => by simp only [Cont.seekIn]; exact goodK_seekIn (k := k) h.2
  | _, .loopDo _ _ k, h => by simp only [Cont.seekIn]; exact goodK_seekIn (k := k) h.2
  | _, .loopFor _ _ _ _ k, h => by simp only [Cont.seekIn]; exact goodK_seekIn (k := k) h.2
  | _, .initRest _ _ _ k, h | _, .initSlots _ _ _ k, h => by simp only [Cont.seekIn]; exact goodK_seekIn (k := k) h.2.2
  | _, .endSwitch k, h => by simp only [Cont.seekIn]; exact goodK_seekIn (k := k) h
  | _, .endBlock _ k, h => by
    simp only [Cont.seekIn]
    obtain ⟨xs, B', -, -, h | h⟩ := h
    · rw [h.1]; rfl
    · exact goodK_seekIn (k := k) h
  | _, .stmtExpr _ _ body _ _ k, h => by
    simp only [Cont.seekIn, seStmtListOk_seek h.2.2.2.2.1]
    exact goodK_seekIn (k := k) h.2.2.2.2.2

/-- A new full expression: `Typed`-typed, scoped, using the unit's
globals. -/
theorem src_ok (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) {P : Program} {a : Act} {B : List String} {k : Cont}
    (hP : L.units[a.unit]? = some P) (hk : GoodKAt ⟨fl, vo, va, am, mem⟩ P a B k bf) {e : Ast.Expr}
    (h : Typed.expr (ctxOf P a) e fl va vo am bf = true ∧ scE P.enums B e = true ∧ ∀ s ∈ exprRefs e, s ∈ usedSyms P)
    (hgd : va = true → Expr.hasVlaStore e = false) :
    GRAt L a bf (.src e) ∧ (RExpr.src e).holes = 0 ∧ (bf = true → ¬ IsBfD (.src e)) ∧ NotLv (.src e) :=
  have hg := ge_exprAt (sctx hU hP hk) fl va vo am e h.1 hgd h.2.1 h.2.2
  ⟨.src hg.1, rfl, fun _ => hg.2, notLv_of_exprAt h.1 hgd⟩

/-- At `va`, a good statement holds no form excluded at `va`
(`GoodSAt`'s guard, `Stmt.hasVlaStore`). -/
theorem GoodSAt.vguard {P : Program} {a : Act} {B : List String} {s : Stmt} (h : GoodSAt ⟨fl, vo, va, am, mem⟩ P a B s bf) :
    va = true → Stmt.hasVlaStore s = false :=
  vlaFree_store h.1

/-- The guard of a full expression of a good statement (`GoodSAt.vguard`),
read off `Stmt.hasVlaStore`. -/
macro "vguard" h:term : term => `(fun hv => by
  have hx := GoodSAt.vguard $h hv
  simp only [Stmt.hasVlaStore, Expr.optVlaStore, Bool.or_eq_false_iff] at hx
  first | exact hx | exact hx.1 | exact hx.2 | exact hx.1.1 | exact hx.1.2)

theorem funDefIn_unit {u : Nat} {sym : String} {x : FunctionDecl × FunctionBody} (h : L.funDefIn u sym = some x) :
    ∃ P, L.units[u]? = some P := by
  unfold Linked.funDefIn at h
  split at h
  · exact ⟨_, by assumption⟩
  · cases h

/-- The parameters of a function `Typed.func` accepts, at either flag,
have slice types at the flag `vo` (`sliceAt? vo`) or, at `true`,
floating types of the slice. -/
theorem sigTyOk_sliceAt {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : Typed.sigTyOk es q vo = true) :
    (Slice.QualType.sliceAt? es vo q).isSome = true := by
  cases vo <;> simpa only [Typed.sigTyOk] using h

theorem func_paramTy {T : Target} {p : Program} {d : FunctionDecl} {b : FunctionBody}
    (h : Typed.func T p d b fl false vo am bf mem = true) :
    ∀ q ∈ b.params.toList, (Slice.QualType.sliceAt? p.enums vo q.var.type).isSome = true ∨
      (Slice.QualType.flt? q.var.type).isSome = true := by
  cases fl
  · simp only [Typed.func, Bool.and_eq_true, List.all_eq_true] at h
    exact fun q hq => .inl (sigTyOk_sliceAt (h.1.1.1.1.1.1.1.2 q hq))
  · simp only [Typed.func, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
    exact fun q hq => (h.1.1.1.1.1.1.1.1.2 q hq).imp_left sigTyOk_sliceAt

/-- A definition `Typed.func` accepts has as many parameters as the type
it is entered at. -/
theorem typed_params_length {fl vo : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody}
    (ht : Typed.func Target.x86_64_linux P d body fl false vo am bf mem = true) :
    body.params.toList.length = (Frontend.Slice.defType d body).params.length := by
  cases fl with
  | false =>
    simp only [Typed.func, Bool.and_eq_true, beq_iff_eq] at ht
    simpa using congrArg List.length ht.1.1.1.1.1.1.2
  | true =>
    simp only [Typed.func, Bool.and_eq_true, beq_iff_eq] at ht
    simpa using congrArg List.length ht.1.1.1.1.1.1.1.2


/-- The named-parameter type (`Slice.namedType`) of the type a
definition `Typed.func` accepts is entered at (`Slice.defType`: its own
type, or, without a prototype, its result and declared parameter types)
passes `funTypeOk` at the same flag, if its result is not returned in
memory or it is variadic (`hns`; otherwise `Typed.func` may admit it by
`defRetMemOk`). -/
theorem func_funType {T : Target} {p : Program} {d : FunctionDecl} {b : FunctionBody}
    (h : Typed.func T p d b fl false vo am bf mem = true)
    (hns : C.retInMem T p.composites p.enums d.type.ret.ty = false ∨ d.type.variadic = true) :
    Typed.funTypeOk p.enums (Slice.namedType (Slice.defType d b)) fl vo = true := by
  rcases hns with hns | hns <;> cases fl <;>
    simp only [Typed.func, Typed.defRetMemOk, hns, Bool.false_and, Bool.not_true, Bool.and_false, Bool.or_false,
      Bool.and_eq_true] at h <;>
    exact h.1.1.1.1.1.2.1

/-- `func_funType`'s conclusion (`funTypeOk`) for a definition of the
units, from its linked premise (`L.funDefIn`). -/
theorem def_funType (hU : UnitsAt ⟨fl, vo, false, am, mem⟩ L bf) {u : Nat} {sym : String} {d : FunctionDecl} {body : FunctionBody}
    (hdef : L.funDefIn u sym = some (d, body))
    (hns : retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty = false ∨ d.type.variadic = true) :
    Typed.funTypeOk (L.enums u) (Slice.namedType (Slice.defType d body)) fl vo = true := by
  obtain ⟨P, hP⟩ := funDefIn_unit hdef
  have hPm : P ∈ L.units := List.mem_of_getElem? hP
  obtain ⟨hd, hbd⟩ := funDefIn_mem hP hdef
  rw [hU.target, comps_of_unit hP, enums_of_unit hP] at hns
  rw [enums_of_unit hP]
  exact func_funType (defFacts (hU.typed P hPm) (hU.scope P hPm) hd hbd).func hns

theorem param_notComp {es : Array EnumInfo} {q : QualType}
    (h : (Slice.QualType.sliceAt? es vo q).isSome = true ∨ (Slice.QualType.flt? q).isSome = true) :
    ∀ c, q.ty ≠ .composite c := by
  rcases h with h | h
  · exact sliceAt_notComp h
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h; rw [(flt?_inv hk).1]; intro c hc; cases hc

/-- The same for a slice type at the flag or a floating type. -/
theorem sliceAtFlt_notComp {es : Array EnumInfo} {vo : Bool} {q : QualType}
    (h : ((match vo with | false => Slice.QualType.slice? es q | true => Slice.QualType.sliceV? es q)).isSome = true ∨
      (Slice.QualType.flt? q).isSome = true) :
    ∀ c, q.ty ≠ .composite c := by
  rcases h with h | h
  · exact sliceAt_notComp h
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h; rw [(flt?_inv hk).1]; intro c hc; cases hc

/-- **A stored subobject is not complex**, at either flag `vo`: the
store of an initialisation (`Typed.initStep`'s `.store`,
VerifiedCCSpec/Frontend/Typed.lean:773) asks a slice type at the flag
(`Slice.CType.sliceV?`, VerifiedCCSpec/Frontend/Slice.lean:573, has no
complex type, nor has `slice?`) or a floating one (`flt?`), so a
volatile complex object is refused there. This gives `GoodCAt`'s `.init`
arm at `vol := true` for an admitted program. -/
theorem sliceAtFlt_notCplx {es : Array EnumInfo} {vo : Bool} {T : Target} {q : QualType}
    (h : ((match vo with | false => Slice.QualType.slice? es q | true => Slice.QualType.sliceV? es q)).isSome = true ∨
      (Slice.QualType.flt? q).isSome = true) :
    ¬ IsCplx T q.ty := by
  obtain ⟨t, qs, w⟩ := q
  intro hc
  cases t <;> simp only [IsCplx, QualType.ty] at hc
  rcases h with h | h
  · cases vo <;> simp [Slice.QualType.slice?, Slice.QualType.sliceV?, Slice.CType.slice?, Slice.CType.sliceV?] at h
  · simp [Slice.QualType.flt?] at h

theorem param_notAtomicCplx {es : Array EnumInfo} {q : QualType}
    (h : (Slice.QualType.sliceAt? es vo q).isSome = true ∨ (Slice.QualType.flt? q).isSome = true) :
    ∀ fk sz al, q.ty ≠ .atomic (.complex fk) sz al := by
  rcases h with h | h
  · exact sliceAt_notAtomicCplx h
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h; rw [(flt?_inv hk).1]; intro fk sz al hc; cases hc

/-- A parameter of enumerated type of a definition `Typed.func` accepts
has a chunk (its compatible integer type's, `Slice.enumSliceKind?`;
docs/design/ENUMS.md E3-ii). -/
theorem param_enumChunk {es : Array EnumInfo} {q : QualType}
    (h : (Slice.QualType.sliceAt? es vo q).isSome = true ∨ (Slice.QualType.flt? q).isSome = true) :
    ∀ e, q.ty.nonAtomic = .enum e → chunkOf Target.x86_64_linux es q.ty ≠ none := by
  intro e he hc
  rcases h with h | h
  · have ha := sliceAt_access h
    simp [accessOf, hc] at ha
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h; rw [(flt?_inv hk).1] at he; cases he

/-- The function type of a definition `Typed.func` accepts at
`vla := true` passes `funTypeOkV`. -/
theorem func_funTypeV {T : Target} {p : Program} {d : FunctionDecl} {b : FunctionBody}
    (h : Typed.func T p d b fl true vo am bf mem = true) :
    Typed.funTypeOkV p.enums (Slice.namedType (Slice.defType d b)) fl = true := by
  cases fl <;>
  · simp only [Typed.func, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.2.1

/-- The result facts of a definition of the units that does not return
its result in memory, or is variadic: no type `noAbiTy` excludes from the
ABI boundary, and no structure or union. At `vla := false` from
`funTypeOk` (`def_funType`), at `true` from `funTypeOkV`
(`func_funTypeV`). -/
theorem def_retFacts (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) {u : Nat} {sym : String} {d : FunctionDecl} {body : FunctionBody}
    (hdef : L.funDefIn u sym = some (d, body))
    (hns : retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty = false ∨ d.type.variadic = true) :
    noAbiTy L.target d.type.ret.ty = false ∧ ∀ c, d.type.ret.ty ≠ .composite c := by
  have h : noAbiTy Target.x86_64_linux (Slice.namedType (Slice.defType d body)).ret.ty = false ∧
      ∀ c, (Slice.namedType (Slice.defType d body)).ret.ty ≠ .composite c := by
    cases va with
    | false => exact funType_noAbiAt (def_funType hU hdef hns)
    | true =>
      obtain ⟨P, hP⟩ := funDefIn_unit hdef
      obtain ⟨hd, hbd⟩ := funDefIn_mem hP hdef
      exact funTypeV_noAbi (func_funTypeV (checkAt_func (hU.checkAt (List.mem_of_getElem? hP)) hd hbd))
  rw [hU.target]
  rwa [Frontend.Slice.namedType_ret, Frontend.Slice.defType_ret] at h

/-- A definition of the units that does not return its result in memory,
or is variadic, has a result type `noAbiTy` does not exclude from the ABI
boundary, at either flag: at `true` a floating one has an ABI format. -/
theorem def_retNoAbi (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) {u : Nat} {sym : String} {d : FunctionDecl} {body : FunctionBody}
    (hdef : L.funDefIn u sym = some (d, body))
    (hns : retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty = false ∨ d.type.variadic = true) :
    noAbiTy L.target d.type.ret.ty = false :=
  (def_retFacts hU hdef hns).1

theorem def_retNotComp (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) {u : Nat} {sym : String} {d : FunctionDecl} {body : FunctionBody}
    (hdef : L.funDefIn u sym = some (d, body))
    (hns : retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty = false ∨ d.type.variadic = true) :
    ∀ c, d.type.ret.ty ≠ .composite c :=
  (def_retFacts hU hdef hns).2

/-! ### The definitions at `vla := true`

`Typed.func` at `vla := true` checks the parameters' variably modified
views (`Slice.QualType.vmSlice?`) and the function type by
`Typed.funTypeOkV`. -/

/-- A variably modified view is of an integer type of the slice, an
enumerated type, or a pointer. -/
theorem vmSlice_tyCases {es : Array EnumInfo} {q : QualType} (h : (Slice.QualType.vmSlice? es q).isSome = true) :
    (∃ k, Slice.intKindOk k = true ∧ q.ty = .int k) ∨ (∃ e, q.ty = .enum e) ∨ ∃ q', q.ty = .pointer q' := by
  obtain ⟨t, qs, w⟩ := q
  simp only [Slice.QualType.vmSlice?] at h
  split at h
  · cases t <;> simp_all [Slice.CType.vmSlice?, QualType.ty]
  · cases h

/-- The parameters of a definition `Typed.func` accepts at `vla := true`
have a variably modified view, or, at `true`, a floating type (a named
enumerated parameter of a variadic definition too, since
docs/design/ENUMS.md E5). -/
theorem func_paramTyV {T : Target} {p : Program} {d : FunctionDecl} {b : FunctionBody}
    (h : Typed.func T p d b fl true vo am bf mem = true) :
    ∀ q ∈ b.params.toList, (Slice.QualType.vmSlice? p.enums q.var.type).isSome = true ∨
        fl = true ∧ (Slice.QualType.flt? q.var.type).isSome = true := by
  intro q hq
  cases fl <;>
  · simp only [Typed.func, Bool.and_eq_true, List.all_eq_true] at h
    have := h.1.1.1.1.1.1.1.1.2 q hq
    simp only [Bool.and_eq_true, Bool.or_eq_true] at this
    simpa using this

/-- An enumerated type's view is its slice type. -/
theorem vmSlice_enum_slice {es : Array EnumInfo} {q : QualType} {e : EnumId} (ht : q.ty = .enum e) :
    Slice.QualType.vmSlice? es q = Slice.QualType.slice? es q := by
  obtain ⟨t, qs, w⟩ := q
  simp only [QualType.ty] at ht; subst ht
  simp [Slice.QualType.vmSlice?, Slice.QualType.slice?, Slice.CType.vmSlice?, Slice.CType.slice?]

/-- A function type of `funTypeOkV` returns a slice type, a floating
type or `void`, as one of `funTypeOk` (`funType_ret`). -/
theorem funTypeV_ret {es : Array EnumInfo} {f : FunType} {fl : Bool} (hf : Typed.funTypeOkV es f fl = true) :
    (Slice.QualType.sliceAt? es false f.ret).isSome = true ∨ (Slice.QualType.flt? f.ret).isSome = true ∨
      Slice.isVoidTy f.ret = true := by
  simp only [Typed.funTypeOkV, Bool.and_eq_true, Bool.or_eq_true] at hf
  rcases hf.2 with (h | ⟨-, h⟩) | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- A result of a slice type, a floating type or `void` is no structure
or union, nor an atomic one (`funType_retNotCompNA`'s argument). -/
theorem ret_notCompNA_of {es : Array EnumInfo} {vo' : Bool} {q : QualType}
    (h : (Slice.QualType.sliceAt? es vo' q).isSome = true ∨ (Slice.QualType.flt? q).isSome = true ∨
      Slice.isVoidTy q = true) :
    ∀ c, q.ty.nonAtomic ≠ .composite c := by
  intro c hc
  rcases h with h | h | h
  · exact sliceAt_notCompNA h c hc
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
    rw [(flt?_inv hk).1] at hc; cases hc
  · obtain ⟨t, _, _⟩ := q
    cases t <;> simp_all [Slice.isVoidTy, QualType.ty, CType.nonAtomic]

/-- A type of a variably modified view, or a floating one, is no
structure or union, atomic complex type, nor enumerated (if it holds no
enumerated type). -/
theorem paramV_facts {es : Array EnumInfo} {q : QualType}
    (h : (Slice.QualType.vmSlice? es q).isSome = true ∨ fl = true ∧ (Slice.QualType.flt? q).isSome = true) :
    (∀ c, q.ty ≠ .composite c) ∧ (∀ fk sz al, q.ty ≠ .atomic (.complex fk) sz al) ∧
      (Slice.CType.enumHeld q.ty = false → ∀ e, q.ty.nonAtomic ≠ .enum e) := by
  rcases h with h | ⟨-, h⟩
  · rcases vmSlice_tyCases h with ⟨k, -, ht⟩ | ⟨e, ht⟩ | ⟨q', ht⟩ <;> rw [ht] <;>
      refine ⟨fun _ hc => (nomatch hc), fun _ _ _ hc => (nomatch hc), fun he _ hc => ?_⟩
    · cases hc
    · simp [Slice.CType.enumHeld] at he
    · cases hc
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
    rw [(flt?_inv hk).1]
    exact ⟨fun _ hc => (nomatch hc), fun _ _ _ hc => (nomatch hc), fun _ _ hc => (nomatch hc)⟩

/-- No function of the units has a parameter of structure or union type. -/
theorem units_paramsNotComp (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) : ParamsNotComp L := by
  intro u sym d body hdef q hq
  obtain ⟨P, hP⟩ := funDefIn_unit hdef
  have hPm : P ∈ L.units := List.mem_of_getElem? hP
  obtain ⟨hd, hbd⟩ := funDefIn_mem hP hdef
  cases va
  · exact param_notComp (func_paramTy (defFacts (hU.typed P hPm) (hU.scope P hPm) hd hbd).func q hq)
  · exact (paramV_facts (func_paramTyV (checkAt_func (hU.checkAt hPm) hd hbd) q hq)).1

/-- Nor one of atomic complex type. -/
theorem units_paramsNotAtomicCplx (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) : ParamsNotAtomicCplx L := by
  intro u sym d body hdef q hq
  obtain ⟨P, hP⟩ := funDefIn_unit hdef
  have hPm : P ∈ L.units := List.mem_of_getElem? hP
  obtain ⟨hd, hbd⟩ := funDefIn_mem hP hdef
  cases va
  · exact param_notAtomicCplx (func_paramTy (defFacts (hU.typed P hPm) (hU.scope P hPm) hd hbd).func q hq)
  · exact (paramV_facts (func_paramTyV (checkAt_func (hU.checkAt hPm) hd hbd) q hq)).2.1

/-- Nor one of enumerated type that no rule binds (`C.EnumParams`). -/
theorem units_paramsNotEnum (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) : ParamsNotEnum L := by
  intro u sym d body hdef q hq
  obtain ⟨P, hP⟩ := funDefIn_unit hdef
  have hPm : P ∈ L.units := List.mem_of_getElem? hP
  obtain ⟨hd, hbd⟩ := funDefIn_mem hP hdef
  cases va
  rotate_left
  · have h := func_paramTyV (checkAt_func (hU.checkAt hPm) hd hbd) q hq
    rw [hU.target, enums_of_unit hP]
    intro e he
    rcases h with h | ⟨-, h⟩
    · rcases vmSlice_tyCases h with ⟨k, -, ht⟩ | ⟨e', ht⟩ | ⟨q', ht⟩
      · rw [ht] at he; cases he
      · refine param_enumChunk (vo := false) (.inl ?_) e he
        show (Slice.QualType.slice? _ _).isSome = true
        rw [← vmSlice_enum_slice ht]; exact h
      · rw [ht] at he; cases he
    · exact param_enumChunk (vo := false) (.inr h) e he
  have hf := (defFacts (hU.typed P hPm) (hU.scope P hPm) hd hbd).func
  rw [hU.target, enums_of_unit hP]
  exact param_enumChunk (func_paramTy hf q hq)

/-- The result of an activation with no result object is not returned
in memory (`ActOK.resDest`). -/
theorem ActOK.notMem {a : Act} {m : Mem} (h : ActOK L a m) (hn : a.resDest = none) :
    retInMem L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = false := by
  have := h.resDest; rw [hn] at this; exact this.symm

/-- The activation of a state with no result object runs a function of
the units, which returns no value of a type without an ABI value
(`noAbiTy`). -/
theorem act_retNoAbi (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) {a : Act} {m : Mem} (h : ActOK L a m) (hn : a.resDest = none) :
    noAbiTy L.target a.fn.type.ret.ty = false :=
  have ⟨_, hdef⟩ := h.defn
  def_retNoAbi hU hdef (.inl (h.notMem hn))

/-- The result of a definition of the units that does not return its
result in memory, or is variadic, is no structure or union, nor an
atomic one (`VaCallOut`'s first clause). -/
theorem def_retNotCompNA (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) {u : Nat} {sym : String} {d : FunctionDecl} {body : FunctionBody}
    (hdef : L.funDefIn u sym = some (d, body))
    (hns : retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty = false ∨ d.type.variadic = true) :
    ∀ c, d.type.ret.ty.nonAtomic ≠ .composite c := by
  cases va with
  | false =>
    have h := funType_retNotCompNA (def_funType hU hdef hns)
    rwa [Frontend.Slice.namedType_ret, Frontend.Slice.defType_ret] at h
  | true =>
    obtain ⟨P, hP⟩ := funDefIn_unit hdef
    obtain ⟨hd, hbd⟩ := funDefIn_mem hP hdef
    have hf := func_funTypeV (checkAt_func (hU.checkAt (List.mem_of_getElem? hP)) hd hbd)
    have h := ret_notCompNA_of (funTypeV_ret hf)
    rwa [Frontend.Slice.namedType_ret, Frontend.Slice.defType_ret] at h

/-- The received type of a parameter of a definition of the units is of
the slice, or floating at `true`: it has a `va_list` class, an enumerated
one at its compatible integer type (`vaTy`). -/
theorem param_incoming (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) {u : Nat} {sym : String} {d : FunctionDecl} {body : FunctionBody}
    (hdef : L.funDefIn u sym = some (d, body)) :
    ∀ p ∈ body.params.toList, (vaClass Target.x86_64_linux (vaTy (L.enums u) p.incoming.ty.nonAtomic)).isSome = true := by
  obtain ⟨P, hP⟩ := funDefIn_unit hdef
  have hPm : P ∈ L.units := List.mem_of_getElem? hP
  obtain ⟨hd, hbd⟩ := funDefIn_mem hP hdef
  rw [enums_of_unit hP]
  intro p hp
  obtain ⟨-, hfl⟩ := hU.incoming P hPm d hd body hbd p hp
  have he := hU.incomingTy P hPm d hd body hbd p hp
  -- An enumerated parameter of the slice is classed as its slice kind.
  have henum : ∀ e k, p.var.type.ty = .enum e → Frontend.Slice.enumSliceKind? P.enums e = some k →
      Frontend.Slice.intKindOk k = true →
      (vaClass Target.x86_64_linux (vaTy P.enums p.incoming.ty.nonAtomic)).isSome = true := by
    intro e k ht hk hok
    have hi : p.incoming.ty = .enum e := by
      rw [ht] at he; revert he; cases p.incoming.ty <;> simp [CType.erase]
    have hek := Frontend.Slice.enumSliceKind?_enumKind hk
    rw [hi]; simp only [CType.nonAtomic, vaTy, hek]
    cases k <;> simp [Frontend.Slice.intKindOk] at hok <;> rfl
  cases va with
  | true =>
    -- At `vla := true`: a variably modified view (an integer type of the
    -- slice, an enumerated one, or a pointer) or a floating type.
    have h := func_paramTyV (checkAt_func (hU.checkAt hPm) hd hbd) p hp
    rcases h with h | ⟨rfl, h⟩
    · rcases vmSlice_tyCases h with ⟨k, hk, ht⟩ | ⟨e', ht⟩ | ⟨q', ht⟩
      · have hi : p.incoming.ty = .int k := by
          rw [ht] at he; revert he; cases p.incoming.ty <;> simp [CType.erase]
        rw [hi]; cases k <;> simp [Slice.intKindOk] at hk <;> rfl
      · rw [vmSlice_enum_slice ht] at h
        rcases sliceAt_tyCases (vo := false) h with ⟨k, hk, ht' | ⟨e'', ht', hes⟩⟩ | ⟨q', ht'⟩
        · rw [ht] at ht'; cases ht'
        · rw [ht] at ht'; cases ht'; exact henum _ _ ht hes hk
        · rw [ht] at ht'; cases ht'
      · have hi : ∃ q'', p.incoming.ty = .pointer q'' := by
          rw [ht] at he; revert he; cases p.incoming.ty <;> simp [CType.erase]
        obtain ⟨q'', hi⟩ := hi
        rw [hi]; obtain ⟨t', qs', w'⟩ := q''; cases t' <;> rfl
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 ((hfl rfl) ▸ h)
      obtain ⟨ht, hk', -⟩ := flt?_inv hk
      rw [ht]; rcases hk' with rfl | rfl <;> rfl
  | false =>
  have hf := (defFacts (hU.typed P hPm) (hU.scope P hPm) hd hbd).func
  rcases func_paramTy hf p hp with h | h
  · -- An integer type of the slice, an enumerated one or a pointer: the
    -- received type is the same one up to typedef names and qualifiers
    -- (`CType.erase`).
    rcases sliceAt_tyCases h with ⟨k, hk, ht | ⟨e', ht, hes⟩⟩ | ⟨q', ht⟩
    · have hi : p.incoming.ty = .int k := by
        rw [ht] at he; revert he; cases p.incoming.ty <;> simp [CType.erase]
      rw [hi]; cases k <;> simp [Slice.intKindOk] at hk <;> rfl
    · exact henum _ _ ht hes hk
    · have hi : ∃ q'', p.incoming.ty = .pointer q'' := by
        rw [ht] at he; revert he; cases p.incoming.ty <;> simp [CType.erase]
      obtain ⟨q'', hi⟩ := hi
      rw [hi]; obtain ⟨t', qs', w'⟩ := q''; cases t' <;> rfl
  · cases fl with
    | false =>
      -- Not floating: at `false` the parameters have slice types.
      simp only [Typed.func, Bool.and_eq_true, List.all_eq_true] at hf
      have h' : (Slice.QualType.sliceAt? P.enums vo p.var.type).isSome = true := sigTyOk_sliceAt (hf.1.1.1.1.1.1.1.2 p hp)
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
      have := sliceAt_notFlt h'
      rw [(flt?_inv hk).1] at this; simp [isFltTy] at this
    | true =>
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 ((hfl rfl) ▸ h)
      obtain ⟨ht, hk', -⟩ := flt?_inv hk
      rw [ht]; rcases hk' with rfl | rfl <;> rfl

/-- So its named parameters have a `va_list` layout (`vaFixed`). -/
theorem def_vaFixed (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) {u : Nat} {sym : String} {d : FunctionDecl} {body : FunctionBody}
    (hdef : L.funDefIn u sym = some (d, body)) (_hv : d.type.variadic = true) :
    (vaFixed L.target 0 vaGpEnd 0 (body.params.toList.map (vaTy (L.enums u) ·.incoming.ty.nonAtomic))).isSome = true := by
  rw [hU.target]
  have h := param_incoming hU hdef
  have key : ∀ (ts : List CType), (∀ t ∈ ts, (vaClass Target.x86_64_linux t).isSome = true) →
      ∀ gp fp o, (vaFixed Target.x86_64_linux gp fp o ts).isSome = true := by
    intro ts
    induction ts with
    | nil => intro _ _ _ _; rfl
    | cons t ts ih =>
      intro ht gp fp o
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (ht t (List.mem_cons_self ..))
      simp only [vaFixed, hk]
      exact ih (fun q hq => ht q (List.mem_cons_of_mem _ hq)) _ _ _
  exact key _ (fun t ht => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
    exact h p hp) _ _ _

/-- A variadic definition of the units has a prototype listing its
parameters (`Typed.func_variadicProto`, `typed_params_length`). -/
theorem def_vaShape (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) {u : Nat} {sym : String} {d : FunctionDecl} {body : FunctionBody}
    (hdef : L.funDefIn u sym = some (d, body)) (hv : d.type.variadic = true) :
    d.type.prototyped = true ∧ body.params.size = d.type.params.length := by
  obtain ⟨P, hP⟩ := funDefIn_unit hdef
  have hPm : P ∈ L.units := List.mem_of_getElem? hP
  obtain ⟨hd, hbd⟩ := funDefIn_mem hP hdef
  cases va
  · have hf := (defFacts (hU.typed P hPm) (hU.scope P hPm) hd hbd).func
    have hp := Typed.func_variadicProto hf hv
    refine ⟨hp, ?_⟩
    have := typed_params_length hf
    rw [Frontend.Slice.defType_of_prototyped hp, Array.length_toList] at this
    exact this
  · -- At `vla := true`, from `Typed.func`'s arm at the flag.
    have hf := checkAt_func (hU.checkAt hPm) hd hbd
    have hp : d.type.prototyped = true := by
      cases hp : d.type.prototyped
      · cases fl <;> simp [Typed.func, hv, hp] at hf
      · rfl
    refine ⟨hp, ?_⟩
    simp only [Typed.func, Bool.and_eq_true, beq_iff_eq] at hf
    have := congrArg List.length hf.1.1.1.1.1.1.1.2
    simp only [List.length_map, Frontend.Slice.defType_of_prototyped hp, Array.length_toList] at this
    exact this

/-- Nor a structure or union. -/
theorem act_retNotComp (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) {a : Act} {m : Mem} (h : ActOK L a m) (hn : a.resDest = none) :
    ∀ c, a.fn.type.ret.ty ≠ .composite c :=
  have ⟨_, hdef⟩ := h.defn
  def_retNotComp hU hdef (.inl (h.notMem hn))

/-- **The result facts of an activation with a result object**: those
of its definition (`MemResOK`, from `UnitsAt.memRes`), at the
activation's unit. -/
theorem act_memFacts (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) {a : Act} {m : Mem} (h : ActOK L a m) (hs : a.resDest.isSome) :
    LaidOut L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty ∧ (objSize L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty).isSome ∧
      (objAlign L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty).isSome ∧
      (∀ q : QualType, q.ty = a.fn.type.ret.ty → q.quals.volatile = false → ¬ VolIn (L.comps a.unit) q) ∧
      Slice.copyTyOk (L.comps a.unit) (L.enums a.unit) ((L.comps a.unit).size + 1) a.fn.type.ret.ty = true := by
  obtain ⟨_, hdef⟩ := h.defn
  obtain ⟨P, hP⟩ := funDefIn_unit hdef
  obtain ⟨hd, hbd⟩ := funDefIn_mem hP hdef
  have hr := h.resDest
  rw [hs, comps_of_unit hP, enums_of_unit hP] at hr
  rw [comps_of_unit hP, enums_of_unit hP]
  exact hU.memRes P (List.mem_of_getElem? hP) _ hd _ hbd hr.symm

/-- The result type of an activation with a result object is laid out,
with a size and an alignment, and no non-volatile view of it has a
volatile member (`act_memFacts`). -/
theorem act_memRes (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) {a : Act} {m : Mem} (h : ActOK L a m) (hs : a.resDest.isSome) :
    LaidOut L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty ∧ (objSize L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty).isSome ∧
      (objAlign L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty).isSome ∧
      ∀ q : QualType, q.ty = a.fn.type.ret.ty → q.quals.volatile = false → ¬ VolIn (L.comps a.unit) q :=
  have h := act_memFacts hU h hs
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- The `.ret` clause of `SInvAt` for a return with value `v`, given
that `v` is `.void` or has as many bytes as the result type's size when
there is a result object. Whether that object is still valid is checked
at the outgoing step when there are bytes to store (`Step.retOutMem`,
`Step.retOutMemGone`); falling off the end skips it
(`Step.retOutMemMissing`). -/
theorem act_retClause (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) {a : Act} {m : Mem} (h : ActOK L a m) {v : Val}
    (hv : ∀ n, objSize L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = some n →
      v = .void ∨ ∃ bs, v = .agg bs ∧ bs.length = n) :
    (noAbiTy L.target a.fn.type.ret.ty = false ∧ (∀ c, a.fn.type.ret.ty ≠ .composite c) ∧ a.resDest = none) ∨
      (a.resDest.isSome ∧ RetMemOK L a v) := by
  cases hd : a.resDest with
  | none => exact .inl ⟨act_retNoAbi hU h hd, act_retNotComp hU h hd, rfl⟩
  | some p =>
    have hs : a.resDest.isSome := by rw [hd]; rfl
    obtain ⟨hl, hn, hal, -⟩ := act_memRes hU h hs
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hn
    obtain ⟨al, hal⟩ := Option.isSome_iff_exists.1 hal
    exact .inr ⟨rfl, by rw [← h.resDest, hd]; rfl, hl, n, al, hn, hal, hv n hn⟩

/-- A type of the slice's element (`QualType.elem?`: an integer type, a
pointer, a floating type, a structure or union as an array's element, or
an array of fixed length of them) holds no run-time length (`Ty.hasVla`),
unlike a result of `QualType.vmElem?` or `QualType.vlaArr?`. -/
theorem elem_noVla (es : Array EnumInfo) (q : QualType) :
    ∀ ty, Slice.QualType.elem? es q = some ty → ty.hasVla = false := by
  apply Slice.QualType.elem?.induct es (fun t => ∀ ty, Slice.CType.slice? es t = some ty → ty.hasVla = false)
    (fun q => ∀ ty, Slice.QualType.elem? es q = some ty → ty.hasVla = false) (fun _ => True)
    (fun q => ∀ ty, Slice.QualType.slice? es q = some ty → ty.hasVla = false)
  all_goals
    intros
    try trivial
  all_goals
    simp_all [Slice.CType.slice?, Slice.QualType.elem?, Slice.QualType.slice?, Option.map_eq_some_iff]
  all_goals (try subst_vars)
  all_goals (try (obtain ⟨_, _, rfl⟩ := ‹∃ _, _ ∧ _›))
  all_goals simp_all [Slice.Ty.hasVla]

/-- A type other than an array is no variable length array object
(`QualType.vlaObject?`: off the arrays, `vlaArr?` is `elem?`, which
holds no run-time length, `elem_noVla`). -/
theorem vlaObject_notArr {es : Array EnumInfo} {q : QualType} (h : ∀ e l, q.ty ≠ .array e l) :
    (Slice.QualType.vlaObject? es q).isNone = true := by
  obtain ⟨t, qs, w⟩ := q
  have he : Slice.QualType.vlaArr? es ⟨t, qs, w⟩ = Slice.QualType.elem? es ⟨t, qs, w⟩ := by
    cases t <;> first | (exact absurd rfl (h _ _)) | rfl
  unfold Slice.QualType.vlaObject?
  rw [he]
  cases hq : Slice.QualType.elem? es ⟨t, qs, w⟩ with
  | none => rfl
  | some ty => simp [Option.filter, elem_noVla es _ ty hq]

/-- **The entry facts of a definition** of the units, at either flag
`va`: the names of its parameters and locals are distinct, each has a
size, and the names of its parameters and its blocks' objects are
distinct. At `vla := true` a parameter has a variably modified view or a
floating type (`func_paramTyV`), so it is no array and no variable length
array object (`vlaObject_notArr`), nor is a local (`UnitsAt.noVlaObj`):
`Typed.func` gives each a size. -/
theorem def_entryFacts (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) {P : Program} (hPm : P ∈ L.units) {d : FunctionDecl}
    {body : FunctionBody} (hd : d ∈ P.functions.toList) (hbd : d.body = some body) :
    let vars := body.params.toList.map (·.var) ++ body.locals.toList
    (vars.map (·.name)).Nodup ∧ (∀ v ∈ vars, (C.objSize Target.x86_64_linux P.composites P.enums v.type.ty).isSome) ∧
      (pnames body ++ Typed.blockVars body.body).Nodup := by
  cases va with
  | false =>
    obtain ⟨h1, h2, h3, -⟩ := func_facts (defFacts (hU.typed P hPm) (hU.scope P hPm) hd hbd).func
    exact ⟨h1, h2, h3⟩
  | true =>
    have hf := checkAt_func (hU.checkAt hPm) hd hbd
    obtain ⟨h1, h3, -⟩ := func_factsV hf
    refine ⟨h1, fun v hv => ?_, h3⟩
    have hvo : (Slice.QualType.vlaObject? P.enums v.type).isNone = true := by
      rcases List.mem_append.1 hv with hv | hv
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hv
        apply vlaObject_notArr
        rcases func_paramTyV hf q hq with h | ⟨-, h⟩
        · rcases vmSlice_tyCases h with ⟨k, -, ht⟩ | ⟨e', ht⟩ | ⟨q', ht⟩ <;> rw [ht] <;> intro _ _ hc <;> cases hc
        · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
          rw [(flt?_inv hk).1]; intro _ _ hc; cases hc
      · exact hU.noVlaObj hPm rfl hd hbd v hv
    have hvo' : (Slice.QualType.vlaObject? P.enums v.type).isSome = false := by
      revert hvo; cases Slice.QualType.vlaObject? P.enums v.type <;> simp
    have h := (show Typed.func Target.x86_64_linux P d body fl true vo am bf mem = true from hf)
    cases fl <;>
    · simp only [Typed.func, Bool.and_eq_true, List.all_eq_true] at h
      have h' := (h.1.1.1.1.1.1.1.1.1.2 v hv).2
      rw [hvo'] at h'
      revert h'
      cases C.objSize Target.x86_64_linux P.composites P.enums v.type.ty <;> simp

/-- **Entering a function** of the units, by a call or a callback, at its
entry statement (`entryS`: `C.volEntry` for a function with a volatile
parameter, else its body). -/
theorem enter_fun (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) (hvv : va = true → vo = false ∧ am = false) {u : Nat} {sym : String} {d : FunctionDecl} {body : FunctionBody}
    (hdef : L.funDefIn u sym = some (d, body)) {m m' : Mem} {stk : List Frame} (hm : MemOKAt ⟨fl, vo, va, am, mem⟩ L m [] stk bf)
    {vs : List Val} {a' : Act} {bs : List BlockId}
    (hb : BindParams L (Act.start u d body) m body.params.toList vs a' m' bs)
    (hrm : retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty = false) :
    SInvAt ⟨fl, vo, va, am, mem⟩ L (.stmt (entryS body) (.endBlock bs .stop) a' stk m') bf := by
  obtain ⟨P, hP⟩ := funDefIn_unit hdef
  have hPm : P ∈ L.units := List.mem_of_getElem? hP
  obtain ⟨hd, hbd⟩ := funDefIn_mem hP hdef
  obtain ⟨hnames, hsizes, hnd⟩ := def_entryFacts hU hPm hd hbd
  have hlv : ∀ p ∈ body.params.toList, (Act.start u d body).localVar p.var.name = some p.var := fun p hp =>
    find_name hnames (List.mem_append_left _ (List.mem_map_of_mem hp))
  have af := bindParams_facts hb hm.1 hlv
  have hm' := hm.enter af.minv af.keep af.nodup af.fresh af.live
  have hbody : a'.body = body := af.body
  have hfn : a'.fn = d := af.fn
  have hunit : a'.unit = u := af.unit
  have hP' : L.units[a'.unit]? = some P := by rw [hunit]; exact hP
  have hact : ActOK L a' m' := ⟨by rw [hbody, hU.target, hunit, comps_of_unit hP, enums_of_unit hP]; exact hsizes,
    af.boundOK (fun _ _ h => by cases h), ⟨sym, by rw [hunit, hfn, hbody]; exact hdef⟩,
    af.inj (fun _ _ _ h => by cases h) (fun _ _ h => by cases h), by rw [af.resDest, hunit, hfn, hrm]; rfl, af.outDest,
    fun b hb => by simp [vaBlocks, af.va, Act.start] at hb, fun _ b _ hb => by simp [vaBlocks, af.va, Act.start] at hb⟩
  refine ⟨hm', hact, P, pnames body, hP', ?_, .inl ?_⟩
  · have := entry_good hU hvv hact hP'
    rw [hbody] at this; exact this
  · exact ⟨pnames body, [], (List.append_nil _).symm, af.bound, .inl ⟨rfl, by rw [hbody]; rfl, rfl,
    fun b hb => .inl (af.onto (List.nodup_append.1 hnd).1 b hb)⟩⟩

/-- **Entering a function whose result is returned in memory**, by a call
in (`Step.callIn` with `InArgs.mem`) or an internal call
(`CallStep.internalMem`, `CallStep.internalMemVol`): as `enter_fun`, at
the activation whose result destination is the result object
(`Act.startIn`). -/
theorem enter_funMem (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) (hvv : va = true → vo = false ∧ am = false) {u : Nat} {sym : String} {d : FunctionDecl} {body : FunctionBody}
    (hdef : L.funDefIn u sym = some (d, body)) {m m' : Mem} {stk : List Frame} (hm : MemOKAt ⟨fl, vo, va, am, mem⟩ L m [] stk bf)
    {p : Ptr} {vs : List Val} {a' : Act} {bs : List BlockId}
    (hb : BindParams L (Act.startIn u d body (some p)) m body.params.toList vs a' m' bs)
    (hrm : retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty = true) :
    SInvAt ⟨fl, vo, va, am, mem⟩ L (.stmt (entryS body) (.endBlock bs .stop) a' stk m') bf := by
  obtain ⟨P, hP⟩ := funDefIn_unit hdef
  have hPm : P ∈ L.units := List.mem_of_getElem? hP
  obtain ⟨hd, hbd⟩ := funDefIn_mem hP hdef
  obtain ⟨hnames, hsizes, hnd⟩ := def_entryFacts hU hPm hd hbd
  have hlv : ∀ q ∈ body.params.toList, (Act.startIn u d body (some p)).localVar q.var.name = some q.var := fun q hq =>
    find_name hnames (List.mem_append_left _ (List.mem_map_of_mem hq))
  have af := bindParams_facts hb hm.1 hlv
  have hm' := hm.enter af.minv af.keep af.nodup af.fresh af.live
  have hbody : a'.body = body := af.body
  have hfn : a'.fn = d := af.fn
  have hunit : a'.unit = u := af.unit
  have hP' : L.units[a'.unit]? = some P := by rw [hunit]; exact hP
  have hact : ActOK L a' m' := ⟨by rw [hbody, hU.target, hunit, comps_of_unit hP, enums_of_unit hP]; exact hsizes,
    af.boundOK (fun _ _ h => by cases h), ⟨sym, by rw [hunit, hfn, hbody]; exact hdef⟩,
    af.inj (fun _ _ _ h => by cases h) (fun _ _ h => by cases h), by rw [af.resDest, hunit, hfn, hrm]; rfl, af.outDest,
    fun b hb => by simp [vaBlocks, af.va, Act.startIn, Act.start] at hb,
    fun _ b _ hb => by simp [vaBlocks, af.va, Act.startIn, Act.start] at hb⟩
  refine ⟨hm', hact, P, pnames body, hP', ?_, .inl ?_⟩
  · have := entry_good hU hvv hact hP'
    rw [hbody] at this; exact this
  · exact ⟨pnames body, [], (List.append_nil _).symm, af.bound, .inl ⟨rfl, by rw [hbody]; rfl, rfl,
    fun b hb => .inl (af.onto (List.nodup_append.1 hnd).1 b hb)⟩⟩

/-- **Entering a variadic function** (`CallStep.internalVa`): as
`enter_fun`, with the register save area and the overflow area after the
parameters' blocks, in the function's own scope. -/
theorem enter_funVa (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) (hvv : va = true → vo = false ∧ am = false) {u : Nat} {sym : String} {d : FunctionDecl} {body : FunctionBody}
    (hdef : L.funDefIn u sym = some (d, body)) {m m' : Mem} {stk : List Frame} (hm : MemOKAt ⟨fl, vo, va, am, mem⟩ L m [] stk bf)
    {vs : List Val} {a' : Act} {bs : List BlockId}
    (hb : BindParams L (Act.start u d body) m body.params.toList vs a' m' bs) (hv : d.type.variadic = true)
    {osz : Nat} {lay : List VaSlot} {gp fo o : Nat}
    (hc : ∃ pl, Mem.Consistent ((m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc osz 16
      .untyped (.object true) .unit false).1 pl) :
    SInvAt ⟨fl, vo, va, am, mem⟩ L (.stmt (entryS body) (.endBlock (bs ++ [m'.next, m'.next + 1]) .stop)
      { a' with va := some ⟨m'.next, m'.next + 1, gp, fo, o⟩ } stk (CStep.vaEntryMem m' osz lay)) bf := by
  obtain ⟨hm', hact, P, B, hP, hg, hk⟩ := enter_fun hU hvv hdef hm hb (retInMem_of_notComp (def_retNotComp hU hdef (.inr hv)))
  obtain ⟨hw', ⟨hnd, hal⟩, hfr⟩ := hm'
  simp only [Cont.scopes, List.append_nil] at hnd hal
  obtain ⟨hw'', hk''⟩ := CStep.vaEntry_pres (lay := lay) hw' hc hw'
  have hR := CStep.vaEntry_reg (lay := lay) hw' hc
  have hO := CStep.vaEntry_ovf (lay := lay) hw' hc
  have hlt : ∀ b ∈ bs ++ stkScopes stk, b < m'.next := fun b hb => by
    obtain ⟨blk, h1, -⟩ := hal b hb; exact hw'.lt_next h1
  have hva : vaBlocks a' = [] := by
    have := (bindParams_facts hb hm.1 (fun p hp => by
      obtain ⟨P', hP'⟩ := funDefIn_unit hdef
      obtain ⟨hd, hbd⟩ := funDefIn_mem hP' hdef
      obtain ⟨hnames, -, -⟩ := def_entryFacts hU (List.mem_of_getElem? hP') hd hbd
      exact find_name hnames (List.mem_append_left _ (List.mem_map_of_mem hp)))).va
    simp [vaBlocks, this, Act.start]
  refine ⟨⟨hw'', ⟨?_, fun b hb => ?_⟩, fun f hf => (hfr f hf).sk (Keep.sizeKeep hk'')⟩, ?_, P, B, hP,
    hg.congr rfl rfl, ?_⟩
  · simp only [Cont.scopes, List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
    have hperm : (bs ++ m'.next :: (m'.next + 1) :: stkScopes stk).Perm (m'.next :: (m'.next + 1) :: (bs ++ stkScopes stk)) :=
      List.perm_middle.trans (List.Perm.cons _ List.perm_middle)
    refine hperm.nodup_iff.2 (List.nodup_cons.2 ⟨fun h => ?_, List.nodup_cons.2 ⟨fun h => ?_, hnd⟩⟩)
    · rcases List.mem_cons.1 h with h | h
      · exact Nat.succ_ne_self _ h.symm
      · exact Nat.lt_irrefl _ (hlt _ h)
    · exact Nat.lt_irrefl _ (Nat.lt_trans (Nat.lt_succ_self _) (hlt _ h))
  · simp only [Cont.scopes, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with (hb | rfl | rfl) | hb
    · exact keep_alive_unit hk'' (hal b (List.mem_append_left _ hb))
    · exact hR
    · exact hO
    · exact keep_alive_unit hk'' (hal b (List.mem_append_right _ hb))
  · have ha := hact.sk (Keep.sizeKeep hk'')
    refine ⟨ha.sizes, ha.bound, ha.defn, ha.inj, ha.resDest, ha.outDest, fun b hb => ?_, fun x b hx hb => ?_⟩
    · simp only [vaBlocks, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · obtain ⟨blk, h, -⟩ := hR; exact ⟨blk, h⟩
      · obtain ⟨blk, h, -⟩ := hO; exact ⟨blk, h⟩
    · have := hact.lt_next hw' x b hx
      simp only [vaBlocks, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact Nat.lt_irrefl _ this
      · exact Nat.lt_irrefl _ (Nat.lt_trans (Nat.lt_succ_self _) this)
  · rcases hk with ⟨xs, B', hB, hxs, (⟨-, hxs', hB', hon⟩ | hk')⟩ | ⟨h, -⟩
    · refine .inl ⟨xs, B', hB, fun x hx => ?_, .inl ⟨rfl, hxs', hB', fun b hb => ?_⟩⟩
      · obtain ⟨b, hb, he⟩ := hxs x hx; exact ⟨b, List.mem_append_left _ hb, he⟩
      · rcases List.mem_append.1 hb with hb | hb
        · rcases hon b hb with h | h
          · exact .inl h
          · rw [hva] at h; cases h
        · exact .inr (by simpa [vaBlocks] using hb)
    · exact hk'.elim
    · cases h

theorem hasVolatile_of_volatile {t : QualType} (h : t.quals.volatile = true) : hasVolatile t = true := by
  obtain ⟨t, q, w⟩ := t
  simp only [QualType.quals] at h
  cases t <;> simp [hasVolatile, h]

/-- The volatile facts of a good zero step: its subobject has no
volatile part of its own, and no enclosing object is volatile. -/
theorem GoodStepAt.zeroFacts {P : Program} {a : Act} {B : List String} {ty sty : QualType} {path : Array SubobjectStep}
    {off : Nat} (h : GoodStepAt ⟨fl, vo, va, am, mem⟩ P a B ty (.zero path) bf)
    (hs : subobject Target.x86_64_linux P.composites P.enums ty path.toList = some (off, sty)) :
    hasVolatile sty = false ∧ volAbove P.composites ty path.toList = false := by
  obtain ⟨h₁, -, -⟩ := h
  replace h₁ := vlaFree_typed h₁
  simp only [Typed.initStep] at h₁
  have hT : (ctxOf P a).T = Target.x86_64_linux := rfl
  rw [hT, show (ctxOf P a).P.composites = P.composites from rfl, show (ctxOf P a).P.enums = P.enums from rfl, hs] at h₁
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h₁; exact ⟨h₁.1.2, h₁.2⟩

theorem GoodStepAt.zero {P : Program} {a : Act} {B : List String} {ty sty : QualType} {path : Array SubobjectStep}
    {off : Nat} (h : GoodStepAt ⟨fl, vo, va, am, mem⟩ P a B ty (.zero path) bf)
    (hs : subobject Target.x86_64_linux P.composites P.enums ty path.toList = some (off, sty)) :
    hasVolatile sty = false :=
  (h.zeroFacts hs).1

/-- A good store is at its subobject's declared type (`Typed.initStep`'s
`!inheritsVol`), so `Step.initStore`'s inherited type is that type. -/
theorem GoodStepAt.inheritVol {P : Program} {a : Act} {B : List String} {ty sty : QualType} {path : Array SubobjectStep}
    {e : Ast.Expr} {off : Nat} (h : GoodStepAt ⟨fl, vo, va, am, mem⟩ P a B ty (.store path e) bf)
    (hs : subobject Target.x86_64_linux P.composites P.enums ty path.toList = some (off, sty)) :
    inheritVol P.composites ty path.toList sty = sty := by
  obtain ⟨h₁, -, -⟩ := h
  replace h₁ := vlaFree_typed h₁
  have hT : (ctxOf P a).T = Target.x86_64_linux := rfl
  have hP : (ctxOf P a).P = P := rfl
  refine inheritVol_of ?_
  cases va <;> cases fl <;> simp only [Typed.initStep] at h₁ <;> rw [hT, hP, hs] at h₁ <;>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h₁ <;> exact h₁.2

/-- The non-atomic view of an initialised subobject (`Typed.atomView`)
has its qualifiers. -/
theorem atomView_quals (c : Bool) (q : QualType) : (Typed.atomView c q).quals = q.quals := by
  cases c <;> rfl

/-- A complex subobject's non-atomic view is complex (an `_Atomic` type
is not). -/
theorem atomView_cplx {T : Target} (c : Bool) {q : QualType} (h : IsCplx T q.ty) : IsCplx T (Typed.atomView c q).ty := by
  obtain ⟨t, qs, w⟩ := q
  cases c
  · exact h
  · cases t <;> first | exact h | exact h.elim

/-- An `_Atomic` type of a size its base's (`atomicScalarOk`) whose
base has a slice type at the flag `vo`, or a floating one, has its
base's chunk (`chunkOf`), so an access. -/
theorem atomic_access {b : CType} {qs : Quals} {w : Option String} {sz al : Nat} {es : Array EnumInfo} {vo : Bool}
    (hok : atomicScalarOk Target.x86_64_linux b sz = true)
    (hb : (Slice.QualType.sliceAt? es vo (.mk b qs w)).isSome = true ∨ (Slice.QualType.flt? (.mk b qs w)).isSome = true) :
    (accessOf Target.x86_64_linux es (.mk (.atomic b sz al) qs w)).isSome = true := by
  rcases hb with hb | hb
  · rcases sliceAt_tyCases hb with ⟨k, hk, ht | ⟨e, ht, -⟩⟩ | ⟨q', ht⟩ <;>
      simp only [QualType.ty] at ht <;> subst ht
    · unfold accessOf
      cases k <;> simp [Slice.intKindOk] at hk <;> simp [QualType.ty, chunkOf, alignOf, scalarAlign, hok]
    · simp [atomicScalarOk] at hok
    · obtain ⟨t', _, _⟩ := q'
      simp only [atomicScalarOk, beq_iff_eq] at hok
      unfold accessOf
      cases t' <;> simp [QualType.ty, chunkOf, alignOf, scalarAlign, hok, atomicScalarOk]
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hb
    obtain ⟨ht, hk', -⟩ := flt?_inv hk
    simp only [QualType.ty] at ht; subst ht
    unfold accessOf
    simp only [atomicScalarOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hok.1
    rcases hk' with rfl | rfl <;>
      simp [QualType.ty, chunkOf, alignOf, scalarAlign, atomicScalarOk, hf, hok.2]

/-- **The access of an initialised subobject**: a subobject whose
non-atomic view (`Typed.atomView`) has a slice type at the flag `vo`, or
a floating one, and which has a size (`Typed.fits`), has an access. An
`_Atomic` one has its base's chunk (`atomic_access`): its size
(`scalarSize`) asks `atomicScalarOk`, which no `_Atomic` enumerated type
and no size other than its base's has. -/
theorem atomView_access {es : Array EnumInfo} {cs : Array Composite} {vo c : Bool} {q : QualType}
    (hs : (Slice.QualType.sliceAt? es vo (Typed.atomView c q)).isSome = true ∨
      (Slice.QualType.flt? (Typed.atomView c q)).isSome = true)
    (hn : (objSize Target.x86_64_linux cs es q.ty).isSome = true) :
    (accessOf Target.x86_64_linux es q).isSome = true := by
  have hv : ∀ q' : QualType, ((Slice.QualType.sliceAt? es vo q').isSome = true ∨ (Slice.QualType.flt? q').isSome = true) →
      (accessOf Target.x86_64_linux es q').isSome = true := by
    intro q' h
    rcases h with h | h
    · exact sliceAt_access h
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
      exact flt_access hk
  cases c
  · exact hv q hs
  · obtain ⟨t, qs, w⟩ := q
    cases t with
    | atomic b sz al =>
      simp only [QualType.ty, objSize, scalarSize] at hn
      split at hn
      · exact atomic_access ‹_› hs
      · cases hn
    | _ => exact hv _ hs

theorem GoodStepAt.store {P : Program} {a : Act} {B : List String} {ty sty : QualType} {path : Array SubobjectStep}
    {e : Ast.Expr} {off : Nat} (h : GoodStepAt ⟨fl, vo, va, am, mem⟩ P a B ty (.store path e) bf)
    (hs : subobject Target.x86_64_linux P.composites P.enums ty path.toList = some (off, sty)) :
    ((va = false ∧ ((Slice.QualType.sliceAt? P.enums vo (Typed.atomView (am && !Typed.atomVolInit (ctxOf P a) ty path sty) sty)).isSome = true ∨
        (Slice.QualType.flt? (Typed.atomView (am && !Typed.atomVolInit (ctxOf P a) ty path sty) sty)).isSome = true) ∨
      va = true ∧ ((Slice.QualType.vmSlice? P.enums sty).isSome = true ∨ (Slice.QualType.flt? sty).isSome = true)) ∧
      (objSize Target.x86_64_linux P.composites P.enums sty.ty).isSome = true) ∧
      (Typed.expr (ctxOf P a) e fl va vo am bf = true ∧ scE P.enums B e = true ∧ ∀ s ∈ exprRefs e, s ∈ usedSyms P) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  replace h₁ := vlaFree_typed h₁
  have hT : (ctxOf P a).T = Target.x86_64_linux := rfl
  have hP : (ctxOf P a).P = P := rfl
  have h₂' : scE P.enums B e = true := by simpa [scStep] using h₂
  have h₃' : ∀ s ∈ exprRefs e, s ∈ usedSyms P := by simpa [stepRefs] using h₃
  have hfz : Typed.fits (ctxOf P a) ty off sty = true → (objSize Target.x86_64_linux P.composites P.enums sty.ty).isSome = true := by
    intro h; unfold Typed.fits at h; split at h
    · rename_i n _ hn _; exact Option.isSome_iff_exists.2 ⟨n, hn⟩
    · cases h
  cases va <;> cases fl
  · simp only [Typed.initStep] at h₁
    rw [hT, hP, hs] at h₁
    simp only [Bool.and_eq_true] at h₁
    exact ⟨⟨.inl ⟨rfl, .inl h₁.1.1.1.1⟩, hfz h₁.1.2⟩, h₁.1.1.1.2, h₂', h₃'⟩
  · simp only [Typed.initStep] at h₁
    rw [hT, hP, hs] at h₁
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h₁
    exact ⟨⟨.inl ⟨rfl, h₁.1.1.1.1⟩, hfz h₁.1.2⟩, h₁.1.1.1.2, h₂', h₃'⟩
  · simp only [Typed.initStep] at h₁
    rw [hT, hP, hs] at h₁
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.false_and, Bool.or_false] at h₁
    exact ⟨⟨.inr ⟨rfl, .inl h₁.1.1.1.1⟩, hfz h₁.1.2⟩, h₁.1.1.1.2, h₂', h₃'⟩
  · simp only [Typed.initStep] at h₁
    rw [hT, hP, hs] at h₁
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.true_and] at h₁
    exact ⟨⟨.inr ⟨rfl, h₁.1.1.1.1⟩, hfz h₁.1.2⟩, h₁.1.1.1.2, h₂', h₃'⟩

/-- At `va`, the value of a good store holds no form excluded at `va`
(`GoodStepAt`'s guard, `InitStep.hasVlaStore`). -/
theorem GoodStepAt.vguard {P : Program} {a : Act} {B : List String} {ty : QualType} {path : Array SubobjectStep}
    {e : Ast.Expr} (h : GoodStepAt ⟨fl, vo, va, am, mem⟩ P a B ty (.store path e) bf) : va = true → Expr.hasVlaStore e = false :=
  vlaFree_store h.1

/-- A path ending in a bit-field (`bfSubobject`) names no subobject. -/
theorem bfSubobject_subobject {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} :
    ∀ {ty : QualType} {path : List SubobjectStep} {x}, bfSubobject T cs es ty path = some x → subobject T cs es ty path = none := by
  intro ty path
  induction path generalizing ty with
  | nil => intro x h; cases ty with | mk t q w => cases t <;> simp [bfSubobject] at h
  | cons s rest ih =>
    intro x h
    rcases ty with ⟨t, q, w⟩
    cases t <;> cases s <;> try simp [bfSubobject] at h
    case array.element e len i =>
      cases len <;> simp [bfSubobject] at h
      obtain ⟨hi, h⟩ := h
      simp only [subobject, hi, ite_true]
      split at h
      · rename_i heq; simp [ih heq]
      · simp at h
    case composite.member c c' i =>
      cases rest with
      | nil =>
        simp only [bfSubobject] at h
        simp only [subobject]
        split at h <;> simp_all
        split at h <;> simp_all
      | cons s' rest' =>
        simp only [bfSubobject] at h
        simp only [subobject]
        split at h <;> simp_all
        split at h <;> simp_all
        obtain ⟨-, a, b, hb, -⟩ := h
        simp [ih _ _ hb]

/-- A good store with a store rule (`InitStoreOK`), whose value may be
evaluated out of list order (`Step.initEarly`): in the slice it is no
bit-field store, and its value is a good expression. -/
theorem GoodStepAt.storeOK (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) {P : Program} {a : Act} {B : List String} {ty : QualType}
    {path : Array SubobjectStep} {e : Ast.Expr} (hP : L.units[a.unit]? = some P)
    (h : GoodStepAt ⟨fl, vo, va, am, mem⟩ P a B ty (.store path e) bf) (hok : InitStoreOK L.target (L.comps a.unit) (L.enums a.unit) ty path) :
    Typed.expr (ctxOf P a) e fl va vo am bf = true ∧ scE P.enums B e = true ∧ ∀ s ∈ exprRefs e, s ∈ usedSyms P := by
  rw [hU.target, comps_of_unit hP, enums_of_unit hP] at hok
  rcases hok with ⟨off, sty, hsub⟩ | ⟨off, bf, hbf⟩
  · exact (h.store hsub).2
  · exfalso
    have h₁ := vlaFree_typed h.1
    have hT : (ctxOf P a).T = Target.x86_64_linux := rfl
    have hPc : (ctxOf P a).P = P := rfl
    cases va <;> cases fl <;> simp only [Typed.initStep] at h₁ <;> rw [hT, hPc, bfSubobject_subobject hbf] at h₁ <;> cases h₁

/-- The subobject of a good store of an automatic object `x` in scope
has an access and, at `vol := false`, is not volatile (at `true`, not
complex if volatile): the context `.init` of its value is good. -/
theorem GoodStepAt.initCtx (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) {P : Program} {a : Act} {B : List String} {ty sty : QualType}
    {path : Array SubobjectStep} {e : Ast.Expr} {b : BlockId} {off : Nat} (hP : L.units[a.unit]? = some P)
    (h : GoodStepAt ⟨fl, vo, va, am, mem⟩ P a B ty (.store path e) bf)
    (hsub : subobject L.target (L.comps a.unit) (L.enums a.unit) ty path.toList = some (off, sty))
    (hx : ∃ x lv, x ∈ B ∧ a.locals x = some b ∧ a.localVar x = some lv ∧ lv.type = ty) :
    GoodCAt ⟨fl, vo, va, am, mem⟩ L P a B (.init b off sty) bf := by
  rw [comps_of_unit hP, enums_of_unit hP] at hsub
  obtain ⟨x, lv, hxB, hxb, hlv, rfl⟩ := hx
  refine ⟨?_, ?_, x, lv, path.toList, hxB, hxb, hlv, hsub⟩
  · rw [hU.target] at hsub; rw [hU.target, enums_of_unit hP]
    obtain ⟨⟨hsl, hsz⟩, -⟩ := h.store hsub
    rcases hsl with ⟨-, hsl⟩ | ⟨-, hsl | hsl⟩
    · -- An `_Atomic` subobject has its base's access (`atomView_access`).
      exact atomView_access hsl hsz
    · exact (vm_access hsl).2
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hsl
      exact flt_access hk
  · rw [hU.target] at hsub
    rcases (h.store hsub).1.1 with ⟨-, hsl⟩ | ⟨-, hsl⟩
    · -- The non-atomic view has the subobject's qualifiers
      -- (`atomView_quals`), and is complex if the subobject is
      -- (`atomView_cplx`).
      cases vo with
      | false =>
        rcases hsl with hsl | hsl
        · have := (scalar_access hsl).1; rwa [atomView_quals] at this
        · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hsl
          have := (flt?_inv hk).2.2; rwa [atomView_quals] at this
      | true => exact fun _ hc => sliceAtFlt_notCplx (vo := true) hsl (atomView_cplx _ hc)
    · -- At `va`, a variably modified view or a floating type: not volatile.
      have hnv : sty.quals.volatile = false := by
        rcases hsl with hsl | hsl
        · exact (vm_access hsl).1
        · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hsl
          exact (flt?_inv hk).2.2
      cases vo with
      | false => exact hnv
      | true => intro hv; rw [hnv] at hv; cases hv

/-- `SInvAt` with the full expression of an expression state good
(`GR`) and its context good (`GoodCAt`): a state other than one of a
statement expression at statement position before its statements
(`SEAt`, `SInvAt.step`) or of the return of a result in memory
(`RetMemAt`), which can be `GR` without `GoodCAt`. -/
def SInvGR (fl : Bool) (vo : Bool) (va : Bool) (am : Bool) (mem : Bool) (L : Linked) (bf : Bool) : State → Prop
  | .expr e c k a stk m => MemOKAt ⟨fl, vo, va, am, mem⟩ L m k.scopes stk bf ∧ ActOK L a m ∧
      ∃ P B, L.units[a.unit]? = some P ∧ GRAt L a bf e ∧ e.holes = 0 ∧ (bf = true → ¬ IsBfD e) ∧ (c.base = .discard ∨ NotLv e) ∧
        GoodCAt ⟨fl, vo, va, am, mem⟩ L P a B c bf ∧ GoodKTAt ⟨fl, vo, va, am, mem⟩ P a B c k bf
  | s => SInvAt ⟨fl, vo, va, am, mem⟩ L s bf

/-- Preservation from a state of `SInvGR`. -/
theorem SInvGR.step (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) (hvv : va = true → vo = false ∧ am = false) {log : List Event} {s s' : State} {l : Option Event} (h : Step L E log s l s') (hs : SInvGR fl vo va am mem L bf s) :
    SInvAt ⟨fl, vo, va, am, mem⟩ L s' bf := by
  cases h with
  -- Statements.
  | nullSeq =>
    obtain ⟨hm, hact, P, B, hP, -, hk⟩ := hs
    replace hk := goodK_of hk (by nostop)
    exact ⟨hm, hact, P, B, hP, hk.1 _ (List.mem_cons_self ..), .inl ⟨fun s hs => hk.1 s (List.mem_cons_of_mem _ hs), hk.2⟩⟩
  | nullSeqEnd =>
    obtain ⟨hm, hact, P, B, hP, -, hk⟩ := hs
    replace hk := goodK_of hk (by nostop)
    exact ⟨hm, hact, P, B, hP, goodS_null, .inl hk.2⟩
  | nullEnd =>
    obtain ⟨hm, hact, P, B, hP, -, hk⟩ := hs
    obtain ⟨xs, B', rfl, -, hk⟩ := goodK_of hk (by nostop)
    obtain ⟨hm', hsk⟩ := MemOKAt.freeAll hm
    exact ⟨hm', hact.sk hsk, P, B', hP, goodS_null, hk.symm.imp_right fun h => ⟨h.1, rfl⟩⟩
  | nullWhile =>
    obtain ⟨hm, hact, P, B, hP, -, hk⟩ := hs
    replace hk := goodK_of hk (by nostop)
    exact ⟨hm, hact, P, B, hP, hk.1, .inl hk.2⟩
  | nullDo =>
    obtain ⟨hm, hact, P, B, hP, -, hk⟩ := hs
    obtain ⟨hg, hk⟩ := goodK_of hk (by nostop)
    obtain ⟨h₁, h₂, hnb, h₃⟩ := src_ok hU hP hk hg.doWhile.1 (vguard hg)
    exact ⟨hm, hact, P, B, hP, .inl h₁, h₂, hnb, .inr h₃, .inl hg, hk⟩
  | nullForStep =>
    obtain ⟨hm, hact, P, B, hP, -, hk⟩ := hs
    obtain ⟨hg, hk⟩ := goodK_of hk (by nostop)
    obtain ⟨h₁, h₂, hnb, h₃⟩ := src_ok hU hP hk (hg.for.2.1 _ rfl) (vguard hg)
    exact ⟨hm, hact, P, B, hP, .inl h₁, h₂, hnb, .inr h₃, .inl hg, hk⟩
  | nullFor =>
    obtain ⟨hm, hact, P, B, hP, -, hk⟩ := hs
    obtain ⟨hg, hk⟩ := goodK_of hk (by nostop)
    exact ⟨hm, hact, P, B, hP, hg, .inl hk⟩
  | nullStop => exact ⟨hs.1, act_retClause hU hs.2.1 fun _ _ => .inl rfl⟩
  | @exprS e k a stk m =>
    obtain ⟨hm, hact, P, B, hP, hg, hk⟩ := hs
    replace hk := goodK_of hk (by nostop)
    cases hv : Stmt.voidStmtExpr? (.expr e) with
    | none =>
      cases hx : Typed.expr (ctxOf P a) e fl va vo am bf
      · -- A call returned in memory at statement position (`Typed.memStmt`).
        obtain ⟨-, hms, h₂, h₃⟩ := hg.exprMem hv hx
        obtain ⟨hge, -⟩ := ge_memStmt (sctx hU hP hk) hms h₂ h₃
        exact ⟨hm, hact, P, B, hP, .inl (.src hge.1), rfl, fun _ => hge.2, .inl rfl, .inl trivial, hk⟩
      · obtain ⟨h₁, h₂, hnb, -⟩ := src_ok hU hP hk ⟨hx, (hg.exprMem' hv).1, (hg.exprMem' hv).2⟩ (vguard hg)
        exact ⟨hm, hact, P, B, hP, .inl h₁, h₂, hnb, .inl rfl, .inl trivial, hk⟩
    | some body =>
      exact ⟨hm, hact, P, B, hP, .inr ⟨rfl, e, body, .src, hv, hg⟩, rfl, fun _ => SEAt.nob ⟨rfl, e, body, .src, hv, hg⟩,
        .inl rfl, .inl trivial, hk⟩
  | @block xs body k a stk m a' m' bs hal =>
    obtain ⟨hm, hact, P, B, hP, hg, hk⟩ := hs
    replace hk := goodK_of hk (by nostop)
    obtain ⟨hfresh, -, hbody⟩ := hg.block
    have af := allocLocals_facts hal hm.1
    have hm' := hm.enter af.minv af.keep af.nodup af.fresh af.live
    refine ⟨hm', ⟨by rw [af.body, af.unit]; exact hact.sizes, af.boundOK (hact.bound),
      by rw [af.unit, af.fn, af.body]; exact hact.defn, af.inj hact.inj (hact.lt_next hm.1),
      (by rw [af.resDest, af.unit, af.fn]; exact hact.resDest), af.outDest.trans hact.outDest, (hact.va_af hm.1 af).1, (hact.va_af hm.1 af).2⟩, P, xs.toList ++ B,
      by rw [af.unit]; exact hP, goodS_null, .inl ⟨fun s hs => (hbody s hs).congr af.body af.fn, xs.toList, B, rfl,
      af.bound, .inr (hk.congr af.body af.fn af.va (fun x hx => af.other x fun h => hfresh x h hx))⟩⟩
  | blockUB => trivial
  -- The VLA statements: none without the flag `va` (`Typed.stmt`); at
  -- `va` the storage statements are excluded (`Stmt.hasVlaStore`).
  | vlaAllocS | vlaFreeS | vlaExitS =>
    obtain ⟨-, -, P, B, -, hg, -⟩ := hs
    cases va
    · simp [GoodSAt, Typed.stmt] at hg
    · exact absurd (hg.vguard rfl) (by simp [Stmt.hasVlaStore])
  -- At `va`, the `vmDecl` and `vmStatic` markers have no effect: a
  -- bound's evaluation and an initialiser are statements of their own
  -- (`vlaBound`, `init`).
  | vmDeclS | vmStaticS =>
    obtain ⟨hm, hact, P, B, hP, hg, hk⟩ := hs
    cases va
    · simp [GoodSAt, Typed.stmt] at hg
    · replace hk := goodK_of hk (by nostop)
      exact ⟨hm, hact, P, B, hP, goodS_null, .inl hk⟩
  -- At `va`, a declarator's bound: its expression is evaluated for the
  -- bound object, a local in scope of `size_t`'s layout
  -- (`Typed.boundObjOk`), the context `GoodCAt .vlaBound` asks.
  | @vlaBoundS bnd e k a stk m b lv hb hlv =>
    obtain ⟨hm, hact, P, B, hP, hg, hk⟩ := hs
    cases va
    · simp [GoodSAt, Typed.stmt] at hg
    · replace hk := goodK_of hk (by nostop)
      have ht := vlaFree_typed hg.1
      simp only [Typed.stmt, Bool.and_eq_true] at ht
      obtain ⟨⟨hfind, hte⟩, -⟩ := ht
      obtain ⟨ty, hty, hok⟩ := (Option.any_eq_true _ _).1 hfind
      have hlv' : a.localVar bnd = some ty := by unfold Act.localVar; exact hty
      rw [hlv] at hlv'; cases hlv'
      have hsc := hg.2.1
      simp only [scS, Bool.and_eq_true, decide_eq_true_eq] at hsc
      have hrf : ∀ s ∈ exprRefs e, s ∈ usedSyms P := by simpa [stmtRefs] using hg.2.2.2.2.1
      obtain ⟨h₁, h₂, hnb, h₃⟩ := src_ok hU hP hk ⟨hte, hsc.2, hrf⟩ (vguard hg)
      simp only [Typed.boundObjOk, Typed.qIsSizeT, Bool.and_eq_true] at hok
      obtain ⟨⟨hint, -⟩, hal⟩ := hok
      have hkb : ∃ kb, lv.type.ty = .int kb := by
        split at hint
        · exact ⟨_, by assumption⟩
        · cases hint
      refine ⟨hm, hact, P, B, hP, .inl h₁, h₂, hnb, .inr h₃, .inl ⟨rfl, hkb, bnd, lv, hsc.1, hb, hlv, rfl, ?_⟩, hk⟩
      rw [hU.target, enums_of_unit hP]; exact hal
  -- The bound's store changes the contents of its object only
  -- (`initialise_pres`).
  | vlaBoundV _ _ _ _ hi =>
    obtain ⟨hm, hact, P, B, hP, -, -, -, -, -, hk⟩ := hs
    obtain ⟨hm', hkp⟩ := hm.pres (initialise_pres hi)
    exact ⟨hm', hact.sk (Keep.sizeKeep hkp), P, B, hP, goodS_null, .inl hk⟩
  | vlaAllocV =>
    obtain ⟨-, -, P, B, -, -, -, -, -, hc, -⟩ := hs
    exact hc.elim
  | vlaBoundUB | vlaAllocUB | allocaUB => trivial
  | alloca _ hb _ hp =>
    obtain ⟨-, -, -, -, -, he, -⟩ := hs
    exact (not_GR_alloca hb (plugRet_GR hp he).1).elim
  | @initS x steps k a stk m b lv hb hlv _ =>
    obtain ⟨hm, hact, P, B, hP, hg, hk⟩ := hs
    replace hk := goodK_of hk (by nostop)
    obtain ⟨hx, ty, hty, hsteps⟩ := hg.init
    obtain ⟨lv', hlv', hty'⟩ := varTy_localVar hty
    rw [hlv] at hlv'; cases hlv'
    exact ⟨hm, hact, P, B, hP, goodS_null, .inl ⟨fun st hst => hty' ▸ hsteps st hst, ⟨x, lv, hx, hb, hlv, rfl⟩, hk⟩⟩
  | @initAgg x steps k a stk m b lv n blk hb hlv _ _ _ hblk _ _ =>
    obtain ⟨hm, hact, P, B, hP, hg, hk⟩ := hs
    replace hk := goodK_of hk (by nostop)
    obtain ⟨hx, ty, hty, hsteps⟩ := hg.init
    obtain ⟨lv', hlv', hty'⟩ := varTy_localVar hty
    rw [hlv] at hlv'; cases hlv'
    obtain ⟨hm', hkp⟩ := hm.pres (pres_update (blk' := Mem.setBytes blk 0 (List.replicate n (.int 0))) hblk
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl)
    exact ⟨hm', hact.sk (Keep.sizeKeep hkp), P, B, hP, goodS_null, .inl ⟨fun st hst => hty' ▸ hsteps st hst,
      ⟨x, lv, hx, hb, hlv, rfl⟩, hk⟩⟩
  | initNil =>
    obtain ⟨hm, hact, P, B, hP, -, hk⟩ := hs
    replace hk := goodK_of hk (by nostop)
    exact ⟨hm, hact, P, B, hP, goodS_null, .inl hk.2.2⟩
  | @initStore b ty path e rest k a stk m off sty hsub =>
    obtain ⟨hm, hact, P, B, hP, -, hk⟩ := hs
    obtain ⟨hsteps, hb, hk⟩ := goodK_of hk (by nostop)
    have hst := hsteps _ (List.mem_cons_self ..)
    rw [hU.target, comps_of_unit hP, enums_of_unit hP] at hsub
    rw [comps_of_unit hP, hst.inheritVol hsub]
    have hc := hst.initCtx hU hP (by rw [hU.target, comps_of_unit hP, enums_of_unit hP]; exact hsub) hb
    obtain ⟨-, he⟩ := hst.store hsub
    obtain ⟨h₁, h₂, hnb, h₃⟩ := src_ok hU hP hk he hst.vguard
    exact ⟨hm, hact, P, B, hP, .inl h₁, h₂, hnb, .inr h₃, .inl hc, fun st h => hsteps st (List.mem_cons_of_mem _ h), hb, hk⟩
  | @initZero b ty path rest k a stk m off sty n blk hsub _ _ hn hblk hal hoff =>
    obtain ⟨hm, hact, P, B, hP, -, hk⟩ := hs
    obtain ⟨hsteps, hb, hk⟩ := goodK_of hk (by nostop)
    obtain ⟨hm', hkp⟩ := hm.pres (pres_update (blk' := Mem.setBytes blk off (List.replicate n (.int 0))) hblk
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl)
    exact ⟨hm', hact.sk (Keep.sizeKeep hkp), P, B, hP, goodS_null,
      .inl ⟨fun st h => hsteps st (List.mem_cons_of_mem _ h), hb, hk⟩⟩
  | initZeroVol hsub hv =>
    obtain ⟨_, _, P, B, hP, _, hk⟩ := hs
    obtain ⟨hsteps, _, _⟩ := goodK_of hk (by nostop)
    rw [hU.target, comps_of_unit hP, enums_of_unit hP] at hsub
    obtain ⟨h1, h2⟩ := (hsteps _ (List.mem_cons_self ..)).zeroFacts hsub
    rw [comps_of_unit hP] at hv
    rcases hv with hv | hv
    · rw [hasVolatile_of_volatile hv] at h1; cases h1
    · rw [hv] at h2; cases h2
  | initZeroSplit hsub _ hv =>
    obtain ⟨_, _, P, B, hP, _, hk⟩ := hs
    obtain ⟨hsteps, _, _⟩ := goodK_of hk (by nostop)
    rw [hU.target, comps_of_unit hP, enums_of_unit hP] at hsub
    obtain ⟨h1, h2⟩ := (hsteps _ (List.mem_cons_self ..)).zeroFacts hsub
    rw [comps_of_unit hP] at hv
    rcases hv with hv | hv
    · rw [hv] at h1; cases h1
    · rw [hv] at h2; cases h2
  | @initString b ty path units count rest k a stk m off sty q n ek blk _ _ _ _ _ _ _ hblk =>
    obtain ⟨hm, hact, P, B, hP, -, hk⟩ := hs
    obtain ⟨hsteps, hb, hk⟩ := goodK_of hk (by nostop)
    obtain ⟨hm', hkp⟩ := hm.pres (pres_update
      (blk' := Mem.setBytes blk off (strInitBytes (unitSize L.target ek) units count n)) hblk
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl)
    exact ⟨hm', hact.sk (Keep.sizeKeep hkp), P, B, hP, goodS_null,
      .inl ⟨fun st h => hsteps st (List.mem_cons_of_mem _ h), hb, hk⟩⟩
  | @initStoreBF _ _ _ _ _ _ a _ _ _ _ hbf =>
    obtain ⟨_, _, P, B, hP, _, hk⟩ := hs
    obtain ⟨hsteps, _, _⟩ := goodK_of hk (by nostop)
    rw [hU.target, comps_of_unit hP, enums_of_unit hP] at hbf
    have h₁ := vlaFree_typed (hsteps _ (List.mem_cons_self ..)).1
    have hT : (ctxOf P a).T = Target.x86_64_linux := rfl
    have hPc : (ctxOf P a).P = P := rfl
    cases va <;> cases fl <;> simp only [Typed.initStep] at h₁ <;> rw [hT, hPc, bfSubobject_subobject hbf] at h₁ <;> cases h₁
  | @initZeroBF _ _ _ _ _ a _ _ _ _ _ hbf _ _ =>
    obtain ⟨_, _, P, B, hP, _, hk⟩ := hs
    obtain ⟨hsteps, _, _⟩ := goodK_of hk (by nostop)
    rw [hU.target, comps_of_unit hP, enums_of_unit hP] at hbf
    have h₁ := vlaFree_typed (hsteps _ (List.mem_cons_self ..)).1
    have hT : (ctxOf P a).T = Target.x86_64_linux := rfl
    have hPc : (ctxOf P a).P = P := rfl
    simp only [Typed.initStep] at h₁
    rw [hT, hPc, bfSubobject_subobject hbf] at h₁
    cases h₁
  -- The order of an initialiser list's values (issue #688).
  | @initEarly b ty s₀ s₁ rest pre path e post k a stk m heq hok _ =>
    obtain ⟨hm, hact, P, B, hP, -, hk⟩ := hs
    obtain ⟨hsteps, hb, hk⟩ := goodK_of hk (by nostop)
    have hrest : ∀ st ∈ pre ++ .store path e :: post, GoodStepAt ⟨fl, vo, va, am, mem⟩ P a B ty st bf := fun st h =>
      hsteps st (heq ▸ h)
    have hst := hrest _ (List.mem_append_right _ (List.mem_cons_self ..))
    obtain ⟨h₁, h₂, hnb, h₃⟩ := src_ok hU hP hk (hst.storeOK hU hP hok) hst.vguard
    refine ⟨hm, hact, P, B, hP, .inl h₁, h₂, hnb, .inr h₃, .inl ⟨fun sl hsl => ?_, hst, hb⟩, hk⟩
    rcases List.mem_append.1 hsl with hsl | hsl
    · obtain ⟨st, hst', rfl⟩ := List.mem_map.1 hsl
      exact hrest st (List.mem_append_left _ hst')
    · obtain ⟨st, hst', rfl⟩ := List.mem_map.1 hsl
      exact hrest st (List.mem_append_right _ (List.mem_cons_of_mem _ hst'))
  | @initSlotsEarly b ty sl₀ sl₁ rest pre path e post k a stk m heq hok _ =>
    obtain ⟨hm, hact, P, B, hP, -, hk⟩ := hs
    obtain ⟨hsl, hb, hk⟩ := goodK_of hk (by nostop)
    have hrest : ∀ sl ∈ pre ++ .step (.store path e) :: post, GoodSlotAt ⟨fl, vo, va, am, mem⟩ P a B ty sl bf := fun sl h =>
      hsl sl (heq ▸ h)
    have hst : GoodStepAt ⟨fl, vo, va, am, mem⟩ P a B ty (.store path e) bf := hrest _ (List.mem_append_right _ (List.mem_cons_self ..))
    obtain ⟨h₁, h₂, hnb, h₃⟩ := src_ok hU hP hk (hst.storeOK hU hP hok) hst.vguard
    refine ⟨hm, hact, P, B, hP, .inl h₁, h₂, hnb, .inr h₃, .inl ⟨fun sl h => ?_, hst, hb⟩, hk⟩
    rcases List.mem_append.1 h with h | h
    · exact hrest sl (List.mem_append_left _ h)
    · exact hrest sl (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  | initHoldV =>
    obtain ⟨hm, hact, P, B, hP, -, -, -, -, ⟨hsl, hst, hb⟩, hk⟩ := hs
    refine ⟨hm, hact, P, B, hP, goodS_null, .inl ⟨fun sl h => ?_, hb, hk⟩⟩
    rcases List.mem_append.1 h with h | h
    · exact hsl sl (List.mem_append_left _ h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact hst
      · exact hsl sl (List.mem_append_right _ h)
  | initSlotsStep =>
    obtain ⟨hm, hact, P, B, hP, -, hk⟩ := hs
    obtain ⟨hsl, hb, hk⟩ := goodK_of hk (by nostop)
    refine ⟨hm, hact, P, B, hP, goodS_null, .inl ⟨fun st h => ?_, hb, fun sl h => hsl sl (List.mem_cons_of_mem _ h), hb, hk⟩⟩
    rw [List.mem_singleton] at h
    subst h
    exact hsl _ (List.mem_cons_self ..)
  | @initSlotsHeld b ty path e v fp rest k a stk m off sty hsub =>
    obtain ⟨hm, hact, P, B, hP, -, hk⟩ := hs
    obtain ⟨hsl, hb, hk⟩ := goodK_of hk (by nostop)
    have hst : GoodStepAt ⟨fl, vo, va, am, mem⟩ P a B ty (.store path e) bf := hsl _ (List.mem_cons_self ..)
    rw [comps_of_unit hP, hst.inheritVol (by rw [← hU.target, ← comps_of_unit hP, ← enums_of_unit hP]; exact hsub)]
    exact ⟨hm, hact, P, B, hP, .inl .val, rfl, fun _ h => h, .inr trivial, .inl (hst.initCtx hU hP hsub hb),
      fun sl h => hsl sl (List.mem_cons_of_mem _ h), hb, hk⟩
  | @initSlotsHeldBF b ty path e v fp rest k a stk m off bfl hbf =>
    obtain ⟨_, _, P, B, hP, _, hk⟩ := hs
    obtain ⟨hsl, _, _⟩ := goodK_of hk (by nostop)
    rw [hU.target, comps_of_unit hP, enums_of_unit hP] at hbf
    have h₁ := vlaFree_typed (show GoodStepAt ⟨fl, vo, va, am, mem⟩ P a B ty (.store path e) bf from hsl _ (List.mem_cons_self ..)).1
    have hT : (ctxOf P a).T = Target.x86_64_linux := rfl
    have hPc : (ctxOf P a).P = P := rfl
    cases va <;> cases fl <;> simp only [Typed.initStep] at h₁ <;> rw [hT, hPc, bfSubobject_subobject hbf] at h₁ <;> cases h₁
  | @initSlotsSplit b ty path rest k a stk m off sty q n hsub _ hv =>
    obtain ⟨_, _, P, B, hP, _, hk⟩ := hs
    obtain ⟨hsl, _, _⟩ := goodK_of hk (by nostop)
    rw [hU.target, comps_of_unit hP, enums_of_unit hP] at hsub
    obtain ⟨h1, h2⟩ := (show GoodStepAt ⟨fl, vo, va, am, mem⟩ P a B ty (.zero path) bf from hsl _ (List.mem_cons_self ..)).zeroFacts hsub
    rw [comps_of_unit hP] at hv
    rcases hv with hv | hv
    · rw [hv] at h1; cases h1
    · rw [hv] at h2; cases h2
  | initSlotsNil =>
    obtain ⟨hm, hact, P, B, hP, -, hk⟩ := hs
    replace hk := goodK_of hk (by nostop)
    exact ⟨hm, hact, P, B, hP, goodS_null, .inl hk.2.2⟩
  | iteS =>
    obtain ⟨hm, hact, P, B, hP, hg, hk⟩ := hs
    replace hk := goodK_of hk (by nostop)
    obtain ⟨hc, ht, he⟩ := hg.ite
    obtain ⟨h₁, h₂, hnb, h₃⟩ := src_ok hU hP hk hc (vguard hg)
    exact ⟨hm, hact, P, B, hP, .inl h₁, h₂, hnb, .inr h₃, .inl ⟨ht, he⟩, hk⟩
  | whileS =>
    obtain ⟨hm, hact, P, B, hP, hg, hk⟩ := hs
    replace hk := goodK_of hk (by nostop)
    obtain ⟨h₁, h₂, hnb, h₃⟩ := src_ok hU hP hk hg.while.1 (vguard hg)
    exact ⟨hm, hact, P, B, hP, .inl h₁, h₂, hnb, .inr h₃, .inl hg, hk⟩
  | doS =>
    obtain ⟨hm, hact, P, B, hP, hg, hk⟩ := hs
    replace hk := goodK_of hk (by nostop)
    exact ⟨hm, hact, P, B, hP, hg.doWhile.2, .inl ⟨hg, hk⟩⟩
  | forS =>
    obtain ⟨hm, hact, P, B, hP, hg, hk⟩ := hs
    replace hk := goodK_of hk (by nostop)
    obtain ⟨h₁, h₂, hnb, h₃⟩ := src_ok hU hP hk (hg.for.1 _ rfl) (vguard hg)
    exact ⟨hm, hact, P, B, hP, .inl h₁, h₂, hnb, .inr h₃, .inl hg, hk⟩
  | forNone =>
    obtain ⟨hm, hact, P, B, hP, hg, hk⟩ := hs
    replace hk := goodK_of hk (by nostop)
    exact ⟨hm, hact, P, B, hP, hg.for.2.2, .inl ⟨hg, hk⟩⟩
  | breakS hb =>
    obtain ⟨hm, hact, P, B, hP, -, hk⟩ := hs
    replace hk := goodK_of hk (by nostop)
    obtain ⟨B', hk', hsc⟩ := hk.breakOut hb
    rw [hsc] at hm
    obtain ⟨hm', hsk⟩ := MemOKAt.freeAll hm
    exact ⟨hm', hact.sk hsk, P, B', hP, goodS_null, .inl hk'⟩
  | continueS hb =>
    obtain ⟨hm, hact, P, B, hP, -, hk⟩ := hs
    replace hk := goodK_of hk (by nostop)
    obtain ⟨B', hk', hsc⟩ := hk.continueAt hb
    rw [hsc] at hm
    obtain ⟨hm', hsk⟩ := MemOKAt.freeAll hm
    exact ⟨hm', hact.sk hsk, P, B', hP, goodS_null, .inl hk'⟩
  | switchS =>
    obtain ⟨hm, hact, P, B, hP, hg, hk⟩ := hs
    replace hk := goodK_of hk (by nostop)
    obtain ⟨h₁, h₂, hnb, h₃⟩ := src_ok hU hP hk hg.switch.1 (vguard hg)
    exact ⟨hm, hact, P, B, hP, .inl h₁, h₂, hnb, .inr h₃, .inl hg.switch.2, hk⟩
  | caseS =>
    obtain ⟨hm, hact, P, B, hP, hg, hk⟩ := hs
    replace hk := goodK_of hk (by nostop)
    exact ⟨hm, hact, P, B, hP, hg.label (l := "") (.inl rfl), .inl hk⟩
  | defaultS =>
    obtain ⟨hm, hact, P, B, hP, hg, hk⟩ := hs
    replace hk := goodK_of hk (by nostop)
    exact ⟨hm, hact, P, B, hP, hg.label (lo := 0) (hi := 0) (l := "") (.inr (.inl rfl)), .inl hk⟩
  | labelS =>
    obtain ⟨hm, hact, P, B, hP, hg, hk⟩ := hs
    replace hk := goodK_of hk (by nostop)
    exact ⟨hm, hact, P, B, hP, hg.label (lo := 0) (hi := 0) (.inr (.inr rfl)), .inl hk⟩
  | gotoLeave hseek hkp _ =>
    obtain ⟨hm, hact, P, B, hP, hg, hk⟩ := hs
    replace hk := goodK_of hk (by nostop)
    obtain ⟨B₁, hk₁, -, hnd, hsub⟩ := goto_kept hU hvv hm hact hP hk hseek hkp
    obtain ⟨hm', hsk⟩ := hm.freeSub hnd hsub
    exact ⟨hm', hact.sk hsk, P, B₁, hP, hg.goto_any, .inl hk₁⟩
  | gotoS hseek hkp hall hen =>
    obtain ⟨hm, hact, P, B, hP, hg, hk⟩ := hs
    replace hk := goodK_of hk (by nostop)
    obtain ⟨B₁, hk₁, hp₁, hnd, hsub⟩ := goto_kept hU hvv hm hact hP hk hseek hkp
    have hm₁ := hm.perm ((List.perm_ext_iff_of_nodup (List.nodup_append.1 hm.2.1.1).1 hnd).2
      fun b => ⟨hall b, hsub b⟩)
    obtain ⟨hm', hact', hu, -, -, B', ht, hk'⟩ := enter_good hen hp₁ hk₁ hm₁ hact
    exact ⟨hm', hact', P, B', by rw [hu]; exact hP, ht, .inl hk'⟩
  | gotoUB => trivial
  | gotoInLeave hf _ _ | gotoInS hf _ _ _ =>
    obtain ⟨-, -, P, B, -, -, hk⟩ := hs
    replace hk := goodK_of hk (by nostop)
    rw [goodK_seekIn hk] at hf; cases hf
  | gotoInUB => trivial
  | stmtExprS _ hp _ =>
    obtain ⟨-, -, -, -, -, he, -⟩ := hs
    cases (plug_GR hp he).1 with
    | src he => cases he with
      | node hk => simp [kidsOf] at hk
      | vm hk => simp [vmKids] at hk
  | stmtExprUB => trivial
  | stmtExprEnd =>
    obtain ⟨-, -, P, B, -, -, hk⟩ := hs
    rcases hk with hk | ⟨h, -⟩
    · cases hk.2.1
    · cases h
  | stmtExprVoid hp =>
    obtain ⟨hm, hact, P, B, hP, -, hk⟩ := hs
    obtain ⟨rfl, -, rfl, hse, -, hk⟩ := goodK_of hk (by nostop)
    have hh : _ = _ := hp.holes
    rw [hse.holes] at hh
    exact ⟨by simpa [Cont.scopes, Mem.freeAll] using hm, hact, P, B, hP, .inl (hse.fill hp).1,
      by simp [RExpr.holes] at hh; omega, fun _ => hse.fill_nob hp, .inl rfl, .inl trivial, hk⟩
  | stmtExprVal | stmtExprLoc =>
    obtain ⟨_, _, P, B, _, _, _, -, _, hc, _⟩ := hs
    exact hc.elim
  | nullSwitch =>
    obtain ⟨hm, hact, P, B, hP, -, hk⟩ := hs
    replace hk := goodK_of hk (by nostop)
    exact ⟨hm, hact, P, B, hP, goodS_null, .inl hk⟩
  | switchV hsel hent =>
    obtain ⟨hm, hact, P, B, hP, -, -, -, -, hc, hk⟩ := hs
    obtain ⟨hm', hact', hu, -, -, B', ht, hk'⟩ :=
      enter_good hent (selectCase_good hc hsel) (k := .endSwitch _) hk hm hact
    exact ⟨hm', hact', P, B', by rw [hu]; exact hP, ht, .inl hk'⟩
  | switchSkip =>
    obtain ⟨hm, hact, P, B, hP, -, -, -, -, -, hk⟩ := hs
    exact ⟨hm, hact, P, B, hP, goodS_null, .inl hk⟩
  | switchEnterUB | switchUB => trivial
  | retNone => exact ⟨hs.1, act_retClause hU hs.2.1 fun _ _ => .inl rfl⟩
  | @retSome e k a stk m =>
    obtain ⟨hm, hact, P, B, hP, hg, hk⟩ := hs
    replace hk := goodK_of hk (by nostop)
    cases hn : a.resDest with
    | none =>
      obtain ⟨h₁, h₂, hnb, h₃⟩ := src_ok hU hP hk (hg.ret (act_retNotComp hU hact hn)) (vguard hg)
      exact ⟨hm, hact, P, B, hP, .inl h₁, h₂, hnb, .inr h₃, .inl hn, hk⟩
    | some p =>
      -- `return x;` of a result returned in memory (`Typed.retMem`).
      have hsm : a.resDest.isSome := by rw [hn]; rfl
      obtain ⟨cc, hcc⟩ := comp_of_retInMem (show retInMem L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = true by
        rw [← hact.resDest]; exact hsm)
      obtain ⟨-, hsz, -, hnv⟩ := act_memRes hU hact hsm
      obtain ⟨x, xt, xc, xl, cf, fe, rp, t, tc, tl, rfl, hxt, hxv, hx⟩ := hg.retMem hcc
      obtain ⟨b, -, hb⟩ := hk.bound x hx
      refine ⟨hm, hact, P, B, hP, .inl (.src (GEN.node' rfl (.inr (.inr (.inr (.inl ?_)))) ?_ (by simp [seqRest])
        (fun hv => ?_)).1), rfl, (fun _ h => by simp [IsBfD] at h), .inr (by simp [NotLv]), .inr ⟨rfl, hsm, .src hxt hxv⟩, hk⟩
      · exact ⟨hxv, hnv xt hxt hxv, ⟨cc, hxt.trans hcc⟩, show (objSize _ _ _ xt.ty).isSome = true by rw [hxt]; exact hsz⟩
      · intro e he
        simp only [List.mem_singleton] at he; subst he
        exact GEN.localVar (by rw [hb]; rfl)
      · simp only [VolOK, Expr.ty, hxv] at hv; cases hv.1
  -- Expressions.
  | exprStep _ hp hred =>
    obtain ⟨hm, hact, P, B, hP, he, hh, hnb, hl, hc, hk⟩ := hs
    obtain ⟨hm', hkp⟩ := hm.pres (red_pres hred)
    obtain ⟨hr, hr'⟩ := plugRed_GR hp he
    have h₁ := hp.holes; have h₃ := hp.holes_zero hh; have h₂ := red_holes hred h₃
    refine ⟨hm', hact.sk (Keep.sizeKeep hkp), P, B, hP, .inl (hr' (red_GR hred hr) (red_isLv hred) (red_notLv hred) (red_done hred)
      (.inr (red_earlyOk hred hr)) (fun _ => red_isBfD hred)), by omega,
      fun hbt h => hnb hbt (plugRed_isBfD hp (red_isBfD hred) h), ?_, .inl hc, hk⟩
    rcases hl with hl | hl
    · exact .inl hl
    · exact .inr (plugRed_notLv hp hl (red_notLv hred))
  | @vol _ _ _ _ _ _ _ _ _ _ ev _ hp hv =>
    -- A volatile load or assignment (`VolOK`): its value, the memory
    -- kept (`volStep_pres`), the event recorded in the frames.
    obtain ⟨hm, hact, P, B, hP, he, hh, hnb, hl, hc, hk⟩ := hs
    obtain ⟨hm', hkp⟩ := (hm.recordEv ev).pres (volStep_pres hv)
    obtain ⟨-, hr'⟩ := plug_GR hp he
    have hnl := volStep_not_isLv hv
    obtain ⟨v, fp, rfl⟩ := volStep_val hv
    have h₁ := hp.holes
    refine ⟨hm', hact.sk (Keep.sizeKeep hkp), P, B, hP, .inl (hr' .val (fun h => (hnl h).elim) (fun _ => trivial)
      (by cases hv <;> rfl) (.inr fun _ => rfl)), by simp [RExpr.holes] at h₁; omega,
      fun hbt h => hnb hbt (plug_isBfD hp (fun h => by simp [IsBfD] at h) h), ?_, .inl hc, hk⟩
    rcases hl with hl | hl
    · exact .inl hl
    · exact .inr (plug_notLv hp hl fun _ => trivial)
  | volUB => trivial
  | @volRMW _ _ _ _ _ _ _ _ _ _ evs _ _ hp hv =>
    -- A volatile read-modify-write: its value, the memory kept
    -- (`volRMW_pres`), its events recorded in the frames.
    obtain ⟨hm, hact, P, B, hP, he, hh, hnb, hl, hc, hk⟩ := hs
    obtain ⟨hm', hkp⟩ := (hm.recordEvs evs).pres (volRMW_pres hv)
    have hp₁ := hp.plug
    obtain ⟨-, hr'⟩ := plug_GR hp₁ he
    have hnl := volRMW_not_isLv hv
    obtain ⟨v, fp, rfl⟩ := volRMW_val hv
    have h₁ := hp₁.holes
    refine ⟨hm', hact.sk (Keep.sizeKeep hkp), P, B, hP, .inl (hr' .val (fun h => (hnl h).elim) (fun _ => trivial)
      (by cases hv <;> rfl) (.inr fun _ => rfl)), by simp [RExpr.holes] at h₁; omega,
      fun hbt h => hnb hbt (plug_isBfD hp₁ (fun h => by simp [IsBfD] at h) h), ?_, .inl hc, hk⟩
    rcases hl with hl | hl
    · exact .inl hl
    · exact .inr (plug_notLv hp₁ hl fun _ => trivial)
  | volRMWUB | volRMWReadConflictUB | asmVolRMWConflictUB | asmVolRMWConflictTmpsUB => trivial
  | atomic _ hp _ ha hro =>
    -- An atomic operation (`AtomOK`): its value, the memory kept
    -- (`atomicStep_pres`); it is sequenced as a call (`PlugRet`).
    obtain ⟨hm, hact, P, B, hP, he, hh, hnb, hl, hc, hk⟩ := hs
    obtain ⟨hr, hr'⟩ := plugRet_GR hp he
    obtain ⟨hm', hkp⟩ := hm.pres (atomicStep_pres ha hr)
    have hnl := atomicStep_not_isLv ha
    have hd := atomicStep_done ha
    obtain ⟨v, fp, rfl⟩ := atomicStep_val ha
    have h₁ := hp.holes
    refine ⟨hm', hact.sk (Keep.sizeKeep hkp), P, B, hP, .inl (hr' .val (fun h => (hnl h).elim) (fun _ => trivial) hd
      (.inl hro)), by simp [RExpr.holes] at h₁; omega,
      fun hbt h => hnb hbt (plugRet_isBfD hp (fun h => by simp [IsBfD] at h) h), ?_, .inl hc, hk⟩
    rcases hl with hl | hl
    · exact .inl hl
    · exact .inr (plugRet_notLv hp hl fun _ => trivial)
  | @atomicVol _ _ _ _ _ _ _ _ _ _ ev _ hp hv hro =>
    -- The same for a volatile one, with its event recorded.
    obtain ⟨hm, hact, P, B, hP, he, hh, hnb, hl, hc, hk⟩ := hs
    obtain ⟨hr, hr'⟩ := plugRet_GR hp he
    obtain ⟨hm', hkp⟩ := (hm.recordEv ev).pres (atomicVolStep_pres hv hr)
    have hnl := atomicVolStep_not_isLv hv
    have hd := atomicVolStep_done hv
    obtain ⟨v, fp, rfl⟩ := atomicVolStep_val hv
    have h₁ := hp.holes
    refine ⟨hm', hact.sk (Keep.sizeKeep hkp), P, B, hP, .inl (hr' .val (fun h => (hnl h).elim) (fun _ => trivial) hd
      (.inl hro)), by simp [RExpr.holes] at h₁; omega,
      fun hbt h => hnb hbt (plugRet_isBfD hp (fun h => by simp [IsBfD] at h) h), ?_, .inl hc, hk⟩
    rcases hl with hl | hl
    · exact .inl hl
    · exact .inr (plugRet_notLv hp hl fun _ => trivial)
  | atomicUB | atomicVolUB | atomicHitUB | atomicUBSome => trivial
  | exprUB => trivial
  | exprUBSome => trivial
  | exprConflictUB => trivial
  | callUB => trivial
  | callPreUB | callPreCompUB => trivial

  | call _ hc hro =>
    obtain ⟨hm, hact, P, B, hP, he, hh, hnb, hl, hgc, hk⟩ := hs
    cases hc with
    | internalVol hp _ _ _ _ _ _ hdef _ hcmp _ _ hv hrf hbind =>
      -- A function with volatile parameters is entered at `volEntry`
      -- (`entryS`), as `internal`.
      have hsusp := suspend hp hP hact he hh hnb hl hgc hk nofun rfl hro
      have hm₁ : MemOKAt ⟨fl, vo, va, am, mem⟩ L _ [] (.internal _ _ _ _ :: _) bf :=
        ⟨hm.1, by simpa [stkScopes_cons, Frame.scopes] using hm.2.1,
          fun f hf => by
            rcases List.mem_cons.1 hf with rfl | hf
            · exact hsusp
            · exact hm.2.2 f hf⟩
      have := enter_fun hU hvv hdef hm₁ hbind hrf
      rwa [entryS_of_vol hv] at this
    -- A call returned in memory: the result object is a fresh temporary
    -- of the full expression, in the caller's scopes (`MemOKAt.allocTmp`).
    | internalMem hp _ _ _ _ _ _ hdef _ _ _ _ hnv hrm _ _ halloc hcons hbind =>
      obtain ⟨hm₀, hkp, hbt⟩ := hm.allocTmp halloc hcons
      obtain ⟨hsusp, hsc⟩ := ((suspend hp hP hact he hh hnb hl hgc hk nofun rfl hro).sk (Keep.sizeKeep hkp)).addTmp hbt
      have := enter_funMem hU hvv hdef (hm₀.pushTmp hsusp hsc) hbind hrm
      rwa [entryS_of_noVol hnv] at this
    | internalMemVol hp _ _ _ _ _ _ hdef _ _ _ _ hv hrm _ _ halloc hcons hbind =>
      obtain ⟨hm₀, hkp, hbt⟩ := hm.allocTmp halloc hcons
      obtain ⟨hsusp, hsc⟩ := ((suspend hp hP hact he hh hnb hl hgc hk nofun rfl hro).sk (Keep.sizeKeep hkp)).addTmp hbt
      have := enter_funMem hU hvv hdef (hm₀.pushTmp hsusp hsc) hbind hrm
      rwa [entryS_of_vol hv] at this
    | internalVa hp _ _ _ _ _ _ hdef hvar _ _ _ _ hbind _ _ hc _ =>
      -- The entry is `entryS`'s, whether or not a parameter is volatile.
      have hsusp := suspend hp hP hact he hh hnb hl hgc hk nofun rfl hro
      have hm₁ : MemOKAt ⟨fl, vo, va, am, mem⟩ L _ [] (.internal _ _ _ _ :: _) bf :=
        ⟨hm.1, by simpa [stkScopes_cons, Frame.scopes] using hm.2.1,
          fun f hf => by
            rcases List.mem_cons.1 hf with rfl | hf
            · exact hsusp
            · exact hm.2.2 f hf⟩
      exact enter_funVa hU hvv hdef hm₁ hbind hvar hc
    | internal hp _ _ _ _ _ _ hdef _ hcmp _ _ hnv hrf hbind =>
      have hsusp := suspend hp hP hact he hh hnb hl hgc hk nofun rfl hro
      have hm₁ : MemOKAt ⟨fl, vo, va, am, mem⟩ L _ [] (.internal _ _ _ _ :: _) bf :=
        ⟨hm.1, by simpa [stkScopes_cons, Frame.scopes] using hm.2.1,
          fun f hf => by
            rcases List.mem_cons.1 hf with rfl | hf
            · exact hsusp
            · exact hm.2.2 f hf⟩
      have := enter_fun hU hvv hdef hm₁ hbind hrf
      rwa [entryS_of_noVol hnv] at this
    | placeRefused => trivial
    | placeMemRefused => trivial
    | externalMem hp _ _ _ _ _ _ _ _ _ _ hto _ hcl hrs hrm hsz hal halloc hrev hblkT =>
      -- The result temporary, placed and shared, is the pending call's
      -- `outDest` (`PendOutAt`), a temporary of the full expression.
      obtain ⟨hmA, hkA⟩ := hm.pres (((toAbiList_pres hto).trans (exposeClosure_pres hcl)).trans (revealShared_pres hrs))
      obtain ⟨hmB, hkB, hbt⟩ := hmA.allocTmp halloc (consistent_of_reveal_new hrev (alloc_addr_none halloc))
      obtain ⟨hmC, hkC⟩ := hmB.pres ((((reveal_pres hrev).trans (pres_share hblkT)).trans
        (recordExt_pres _ _ _ _)).trans (pushView_pres _))
      obtain ⟨hsusp, hsc⟩ :=
        ((((suspend hp hP hact he hh hnb hl hgc hk nofun rfl hro).sk (Keep.sizeKeep hkA)).sk (Keep.sizeKeep hkB)).sk (Keep.sizeKeep hkC)).addTmp hbt
      exact hmC.pushPendTmp hsusp hsc hact.outDest hrm (by rw [hsz]; rfl) (by rw [hal]; rfl)
    | external hp _ _ _ _ _ _ _ _ _ _ hto _ hcl hrs hrf =>
      have hsusp := suspend hp hP hact he hh hnb hl hgc hk nofun rfl hro
      obtain ⟨hm', hkp⟩ := hm.pres (((((toAbiList_pres hto).trans (exposeClosure_pres hcl)).trans
        (revealShared_pres hrs)).trans (recordExt_pres _ _ _ _)).trans (pushView_pres _))
      exact ⟨hm'.1, by simpa [stkScopes_cons, Frame.scopes] using hm'.2.1,
        fun f hf => by
          rcases List.mem_cons.1 hf with rfl | hf
          · exact ⟨by rw [Act.outDest_none_eq hact.outDest]; exact hsusp.sk (Keep.sizeKeep hkp), .inl ⟨hact.outDest, hrf⟩⟩
          · exact hm'.2.2 f hf⟩
  -- Full expressions.
  | @tmpsEnd r bs c k a stk m hd =>
    obtain ⟨hm, hact, P, B, hP, he, hh, hnb, hl, ⟨hc, hnt⟩, hk⟩ := hs
    obtain ⟨k₀, hk₀, rfl, hsc, hdrop⟩ := GoodKTAt.scopes hk
    simp only [ExprCont.tmpsOf] at hsc hdrop ⊢ hm
    rw [hsc] at hm
    obtain ⟨hm', hsk⟩ := MemOKAt.freeTail hm
    rw [hdrop]
    exact ⟨hm', hact.sk hsk, P, B, hP, .inl he, hh, hnb, hl, .inl hc, (goodKT_of_not hnt).2 hk₀⟩
  | discardV =>
    obtain ⟨hm, hact, P, B, hP, -, -, -, -, -, hk⟩ := hs
    exact ⟨hm, hact, P, B, hP, goodS_null, .inl hk⟩
  | discardL =>
    obtain ⟨hm, hact, P, B, hP, -, -, -, -, -, hk⟩ := hs
    exact ⟨hm, hact, P, B, hP, goodS_null, .inl hk⟩
  | iteV =>
    obtain ⟨hm, hact, P, B, hP, -, -, -, -, ⟨ht, he⟩, hk⟩ := hs
    rename_i b _
    exact ⟨hm, hact, P, B, hP, by cases b <;> assumption, .inl hk⟩
  | whileV =>
    obtain ⟨hm, hact, P, B, hP, -, -, -, -, hw, hk⟩ := hs
    split
    · exact ⟨hm, hact, P, B, hP, hw.while.2, .inl ⟨hw, hk⟩⟩
    · exact ⟨hm, hact, P, B, hP, goodS_null, .inl hk⟩
  | doV =>
    obtain ⟨hm, hact, P, B, hP, -, -, -, -, hw, hk⟩ := hs
    split
    · exact ⟨hm, hact, P, B, hP, hw, .inl hk⟩
    · exact ⟨hm, hact, P, B, hP, goodS_null, .inl hk⟩
  | forV =>
    obtain ⟨hm, hact, P, B, hP, -, -, -, -, hw, hk⟩ := hs
    split
    · exact ⟨hm, hact, P, B, hP, hw.for.2.2, .inl ⟨hw, hk⟩⟩
    · exact ⟨hm, hact, P, B, hP, goodS_null, .inl hk⟩
  | forStepV =>
    obtain ⟨hm, hact, P, B, hP, -, -, -, -, hw, hk⟩ := hs
    exact ⟨hm, hact, P, B, hP, hw, .inl hk⟩
  | condUB => trivial
  | retV =>
    obtain ⟨hm, hact, _, _, _, _, _, -, _, hc, _⟩ := hs
    exact ⟨hm, .inl ⟨act_retNoAbi hU hact hc, act_retNotComp hU hact hc, hc⟩⟩
  | retMissingUB => trivial
  | initV _ _ hst =>
    obtain ⟨hm, hact, P, B, hP, -, -, -, -, -, hk⟩ := hs
    obtain ⟨hm', hkp⟩ := hm.pres (initialise_pres hst)
    exact ⟨hm', hact.sk (Keep.sizeKeep hkp), P, B, hP, goodS_null, .inl hk⟩
  | initVol _ _ hst hr ha =>
    -- A volatile object's initialisation: the memory kept through the
    -- store, the reveal and the event's value (as `VolStep.store`'s),
    -- the event recorded in the frames.
    obtain ⟨hm, hact, P, B, hP, -, -, -, -, -, hk⟩ := hs
    obtain ⟨hm', hkp⟩ := (hm.recordEv _).pres ((initialise_pres hst).trans ((reveal_pres hr).trans (volAbi_pres ha)))
    exact ⟨hm', hact.sk (Keep.sizeKeep hkp), P, B, hP, goodS_null, .inl hk⟩
  | initUB => trivial
  | initBFV =>
    obtain ⟨_, _, _, _, _, _, _, -, _, hc, _⟩ := hs
    exact hc.elim
  | initBFIndet =>
    obtain ⟨_, _, _, _, _, _, _, -, _, hc, _⟩ := hs
    exact hc.elim
  | initBFUB => trivial
  | initVolUB | initVolCplxUB => trivial
  | initNullptr _ _ _ hst =>
    obtain ⟨hm, hact, P, B, hP, -, -, -, -, -, hk⟩ := hs
    obtain ⟨hm', hkp⟩ := hm.pres (initialise_pres hst)
    exact ⟨hm', hact.sk (Keep.sizeKeep hkp), P, B, hP, goodS_null, .inl hk⟩
  | @initIndet x k a stk m b lv n blk hb hlv _ hblk _ _ =>
    obtain ⟨hm, hact, P, B, hP, -, hk⟩ := hs
    replace hk := goodK_of hk (by nostop)
    obtain ⟨hm', hkp⟩ := hm.pres (pres_update (blk' := Mem.setBytes blk 0 (List.replicate n .undef)) hblk
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl)
    exact ⟨hm', hact.sk (Keep.sizeKeep hkp), P, B, hP, goodS_null, .inl hk⟩
  | pragmaS =>
    obtain ⟨hm, hact, P, B, hP, -, hk⟩ := hs
    replace hk := goodK_of hk (by nostop)
    exact ⟨hm, hact, P, B, hP, goodS_null, .inl hk⟩
  | retNoreturnUB | initNullptrUB | extRetNoreturnUB => trivial
  | initAggV hcomp =>
    obtain ⟨_, _, _, _, _, _, _, -, _, hc, _⟩ := hs
    have h1 := hc.1; simp [accessOf, chunkOf, hcomp] at h1
  | initAggUB => trivial
  | exprAggUB => trivial
  -- Returns.
  | retInternal _ _ hp =>
    obtain ⟨⟨hw, hsc, hfr⟩, -⟩ := hs
    have hframe := hfr _ (List.mem_cons_self ..)
    have hm₁ : MemOKAt ⟨fl, vo, va, am, mem⟩ L _ (_ ++ _) _ bf := ⟨hw, by simpa [stkScopes_cons, Frame.scopes] using hsc,
      fun f hf => hfr f (List.mem_cons_of_mem _ hf)⟩
    obtain ⟨hm', hsk⟩ := MemOKAt.freeAll hm₁
    obtain ⟨hact, P, B, hP, rest⟩ := resume hp hframe
    exact ⟨hm', hact.sk hsk, P, B, hP, .inl rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, .inl rest.2.2.2.2.1, rest.2.2.2.2.2⟩
  | retInternalMem _ _ _ _ _ _ hst hp =>
    obtain ⟨⟨hw, hsc, hfr⟩, -⟩ := hs
    have hframe := hfr _ (List.mem_cons_self ..)
    have hm₀ : MemOKAt ⟨fl, vo, va, am, mem⟩ L _ (_ ++ _) _ bf := ⟨hw, by simpa [stkScopes_cons, Frame.scopes] using hsc,
      fun f hf => hfr f (List.mem_cons_of_mem _ hf)⟩
    obtain ⟨hm₁, hk₁⟩ := MemOKAt.pres hm₀ (storeAgg_pres hst)
    obtain ⟨hm', hsk⟩ := MemOKAt.freeAll hm₁
    obtain ⟨hact, P, B, hP, rest⟩ := resume hp (hframe.sk (Keep.sizeKeep hk₁))
    exact ⟨hm', hact.sk hsk, P, B, hP, .inl rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, .inl rest.2.2.2.2.1, rest.2.2.2.2.2⟩
  | retInternalMemMissing _ _ hp =>
    obtain ⟨⟨hw, hsc, hfr⟩, -⟩ := hs
    have hframe := hfr _ (List.mem_cons_self ..)
    have hm₁ : MemOKAt ⟨fl, vo, va, am, mem⟩ L _ (_ ++ _) _ bf := ⟨hw, by simpa [stkScopes_cons, Frame.scopes] using hsc,
      fun f hf => hfr f (List.mem_cons_of_mem _ hf)⟩
    obtain ⟨hm', hsk⟩ := MemOKAt.freeAll hm₁
    obtain ⟨hact, P, B, hP, rest⟩ := resume hp hframe
    exact ⟨hm', hact.sk hsk, P, B, hP, .inl rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, .inl rest.2.2.2.2.1, rest.2.2.2.2.2⟩
  | retIndetUB => trivial
  | retOut _ _ hto hcl hrs =>
    obtain ⟨hm₁, -⟩ := MemOKAt.pres hs.1 (toAbiRet_pres hto)
    obtain ⟨hm₂, -⟩ := MemOKAt.freeAll (bs := _) (cur := []) (by simpa using hm₁)
    obtain ⟨hm₃, -⟩ := hm₂.pres ((exposeClosure_pres hcl).trans (revealShared_pres hrs))
    exact (hm₃.recordEv _).recordRet
  | retOutRefused => trivial
  | retOutUB => trivial
  | retOutShareUB => trivial
  | retOutMem _ _ _ _ _ _ hst hf hto hcl hrs =>
    obtain ⟨hm₁, -⟩ := MemOKAt.pres hs.1 (((storeAgg_pres hst).trans (exposeFrags_pres hf)).trans (toAbi_pres hto))
    obtain ⟨hm₂, -⟩ := MemOKAt.freeAll (bs := _) (cur := []) (by simpa using hm₁)
    obtain ⟨hm₃, -⟩ := hm₂.pres ((exposeClosure_pres hcl).trans (revealShared_pres hrs))
    exact (hm₃.recordEv _).recordRet
  | retOutMemMissing _ _ hcl hrs =>
    obtain ⟨hm₂, -⟩ := MemOKAt.freeAll (bs := _) (cur := []) (by simpa using hs.1)
    obtain ⟨hm₃, -⟩ := hm₂.pres ((exposeClosure_pres hcl).trans (revealShared_pres hrs))
    exact (hm₃.recordEv _).recordRet
  | retOutMemRefused | retOutMemMissingRefused => trivial
  | retOutMemShareUB | retOutMemMissingShareUB => trivial
  | retOutMemGone => trivial
  | trap => trivial
  -- The environment.
  | @extRet _ _ _ _ _ _ _ _ _ _ _ _ m₁ m₂ _ _ _ _ hops hof' hp _ =>
    obtain ⟨hw, hsc, hfr⟩ := hs
    obtain ⟨hframe, hpo⟩ := hfr _ (List.mem_cons_self ..)
    have hm₁ : MemOKAt ⟨fl, vo, va, am, mem⟩ L _ _ _ bf := ⟨hw, by simpa [stkScopes_cons, Frame.scopes] using hsc,
      fun f hf => hfr f (List.mem_cons_of_mem _ hf)⟩
    obtain ⟨hact, P, B, hP, rest⟩ := resume hp hframe
    -- The result is read as `OfAbiRet` reads it, or, returned in memory,
    -- loaded from the call's temporary (`ExtRetVal`).
    have hpr : Pres m₁ m₂ := by
      rcases hpo with ⟨hod, -⟩ | ⟨bt, -, hrm, -⟩
      · exact ofAbiRet_pres (hof'.ofAbiRet_of_outDest hod)
      · unfold ExtRetVal at hof'
        rw [if_pos hrm] at hof'
        obtain ⟨-, _, _, _, _, _, _, -, -, -, hld, -⟩ := hof'
        exact loadAgg_pres hld
    have hpr' := ((envOps_pres hops).trans hpr).trans (popView_pres _)
    obtain ⟨hm', hkp⟩ := hm₁.pres hpr'
    exact ⟨hm', hact.sk (Keep.sizeKeep (hpr' hw).2), P, B, hP, .inl rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, .inl rest.2.2.2.2.1, rest.2.2.2.2.2⟩
  | callInVol _ ht _ hops hin hv hbind =>
    -- A callback into a function with volatile parameters, entered at
    -- `volEntry` (`entryS`), as `callIn`.
    obtain ⟨_, _, _, -, -, -, -, -, hdef, -⟩ := ht
    rw [← entryS_of_vol hv]
    cases hin with
    | scalar hrm hof =>
      obtain ⟨hm', -⟩ := hs.pres ((envOps_pres hops).trans (ofAbiList_pres hof))
      exact enter_fun hU hvv hdef (hm'.recordEv _) hbind hrm
    | mem hrm hof₀ _ _ _ _ _ _ hof =>
      obtain ⟨hm', -⟩ := hs.pres (((envOps_pres hops).trans (ofAbi_pres hof₀)).trans (ofAbiList_pres hof))
      exact enter_funMem hU hvv hdef (hm'.recordEv _) hbind hrm
  | callIn _ ht _ hops hin hnv hbind =>
    obtain ⟨_, _, _, -, -, -, -, -, hdef, -⟩ := ht
    rw [← entryS_of_noVol hnv]
    cases hin with
    | scalar hrm hof =>
      obtain ⟨hm', -⟩ := hs.pres ((envOps_pres hops).trans (ofAbiList_pres hof))
      exact enter_fun hU hvv hdef (hm'.recordEv _) hbind hrm
    | mem hrm hof₀ _ _ _ _ _ _ hof =>
      obtain ⟨hm', -⟩ := hs.pres (((envOps_pres hops).trans (ofAbi_pres hof₀)).trans (ofAbiList_pres hof))
      exact enter_funMem hU hvv hdef (hm'.recordEv _) hbind hrm
  | callInUB => trivial
  | exit => trivial
  | abort => trivial
  | envIdle => exact hs
  | envStep _ hops =>
    obtain ⟨hm', -⟩ := hs.pres (envOps_pres hops)
    exact hm'.recordEv (stk := .pending _ _ _ _ _ _ _ _ :: _) (.envStep _)
  | envBad => trivial
  | initZeroVolUB => trivial
  | initZeroBFUB => trivial
  | envPlaceUB => trivial
  -- Inline assembly: the units the invariant holds of have no `asm` (`Typed`).
  | asmS =>
    simp [SInvGR, SInvAt, GoodSAt, Typed.stmt] at hs
  | asmS0 =>
    simp [SInvGR, SInvAt, GoodSAt, Typed.stmt] at hs
  | asmNext =>
    simp [SInvGR, GoodCAt] at hs
  | asmEnter =>
    simp [SInvGR, GoodCAt] at hs
  | asmConflictUB => trivial
  | asmConflictTmpsUB => trivial
  | asmUB => trivial
  | asmVolUB => trivial
  | asmS0UB => trivial
  | asmPlaceUB => trivial
  | asmS0PlaceUB => trivial
  | asmRet => exact (hs.2.2 _ (List.mem_cons_self ..)).elim
  | asmStoreUB => trivial
  | asmRetVolUB => trivial
  | asmStep => exact (hs.2.2 _ (List.mem_cons_self ..)).elim
  | asmIdle => exact hs
  | asmBad | asmTrap => trivial
  | emitCons | emitNil => exact hs

/-- Preservation from a full expression of a statement expression at
statement position before its statements (`SEAt`). -/
theorem sePre_pres {log : List Event} {e : RExpr} {k : Cont} {a : Act} {stk : List Frame}
    {m : Mem} {l : Option Event} {s' : State} {P : Program} {B : List String} {E₀ : Ast.Expr} {body : Array Stmt}
    (h : Step L E log (.expr e .discard k a stk m) l s') (hm : MemOKAt ⟨fl, vo, va, am, mem⟩ L m k.scopes stk bf) (hact : ActOK L a m)
    (hP : L.units[a.unit]? = some P) (hpre : SEPre E₀ e) (hv : Stmt.voidStmtExpr? (.expr E₀) = some body)
    (hg : GoodSAt ⟨fl, vo, va, am, mem⟩ P a B (.expr E₀) bf) (hk : GoodKAt ⟨fl, vo, va, am, mem⟩ P a B k bf) : SInvAt ⟨fl, vo, va, am, mem⟩ L s' bf := by
  rcases sePre_step hpre hv h with rfl | ⟨-, e₂, rfl, hpre₂⟩ | ⟨-, e', rfl, hse⟩
  · trivial
  · exact ⟨hm, hact, P, B, hP, .inr ⟨rfl, E₀, body, hpre₂, hv, hg⟩, hpre₂.holes, fun _ => SEAt.nob ⟨rfl, E₀, body, hpre₂, hv, hg⟩,
      .inl rfl, .inl trivial, hk⟩
  · obtain ⟨hbody, hok⟩ := hg.view hv
    refine ⟨by simpa [Cont.scopes] using hm, hact, P, B, hP, goodS_null, .inl ⟨hbody, rfl, rfl, rfl, hse, hok, hk⟩⟩

/-- Preservation from a full expression of `return x;` of an activation
whose result is returned in memory (`RetMemAt`): each step is to the next
form of `RetMemE` (`retMem_step`), to undefined behaviour, or, from the
value, to the return (`Step.retV`), whose value is the result's bytes
(`RetMemOK`). -/
theorem retMem_pres (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) {log : List Event} {e : RExpr} {k : Cont} {a : Act} {stk : List Frame}
    {m : Mem} {l : Option Event} {s' : State} {P : Program} {B : List String}
    (h : Step L E log (.expr e .ret k a stk m) l s') (hm : MemOKAt ⟨fl, vo, va, am, mem⟩ L m k.scopes stk bf) (hact : ActOK L a m)
    (hP : L.units[a.unit]? = some P) (he : GRAt L a bf e) (hh : e.holes = 0) (hnb : bf = true → ¬ IsBfD e) (hl : NotLv e) (hsm : a.resDest.isSome)
    (hr : RetMemE L a e) (hk : GoodKAt ⟨fl, vo, va, am, mem⟩ P a B k bf) : SInvAt ⟨fl, vo, va, am, mem⟩ L s' bf := by
  have hcc : ∃ c, a.fn.type.ret.ty = .composite c :=
    comp_of_retInMem (by rw [← hact.resDest]; exact hsm)
  rcases retMem_step hr h with rfl | ⟨r, r', e', m', hp, hred, rfl⟩ | ⟨v, fp, rfl, rfl⟩
  · trivial
  · have hp' := hr.ok.plugRed hp
    obtain ⟨hm', hkp⟩ := hm.pres (red_pres hred)
    obtain ⟨hr₁, hr'⟩ := plugRed_GR hp he
    have h₃ := hp.holes_zero hh; have h₂ := red_holes hred h₃; have h₁ := hp.holes
    exact ⟨hm', hact.sk (Keep.sizeKeep hkp), P, B, hP, .inl (hr' (red_GR hred hr₁) (red_isLv hred) (red_notLv hred) (red_done hred)
      (.inr (red_earlyOk hred hr₁)) (fun _ => red_isBfD hred)),
      by omega, fun hbt h => hnb hbt (plugRed_isBfD hp (red_isBfD hred) h), .inr (plugRed_notLv hp hl (red_notLv hred)),
      .inr ⟨rfl, hsm, retMemE_red hr hcc hp' hred⟩, hk⟩
  · cases hr with
    | val hn hlen =>
      obtain ⟨hl', -, hal, -⟩ := act_memRes hU hact hsm
      obtain ⟨al, hal⟩ := Option.isSome_iff_exists.1 hal
      exact ⟨hm, .inr ⟨hsm, by rw [← hact.resDest]; exact hsm, hl', _, al, hn, hal, .inr ⟨_, rfl, hlen⟩⟩⟩

/-- **Preservation.** -/
theorem SInvAt.step (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) {log : List Event} {s s' : State} {l : Option Event} (h : Step L E log s l s') (hs : SInvAt ⟨fl, vo, va, am, mem⟩ L s bf)
    (hvv : va = true → vo = false ∧ am = false := by simp) : SInvAt ⟨fl, vo, va, am, mem⟩ L s' bf := by
  cases s with
  | expr e c k a stk m =>
    obtain ⟨hm, hact, P, B, hP, he | ⟨rfl, E₀, body, hpre, hv, hg⟩, hh, hnb, hn, hc | ⟨hc, hsm, hr⟩, hk⟩ := hs
    · exact SInvGR.step hU hvv h ⟨hm, hact, P, B, hP, he, hh, hnb, hn, hc, hk⟩
    · subst hc
      exact retMem_pres hU h hm hact hP he hh hnb (hn.resolve_left (by simp [ExprCont.base])) hsm hr hk
    · exact sePre_pres h hm hact hP hpre hv hg hk
    · cases hc
  | _ => exact SInvGR.step hU hvv h hs

/-- Every state reachable from one satisfying the invariant satisfies
it. -/
theorem SInvAt.star (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L bf) {s s' : State × List Event} {tr : List Event} (h : Star (openLTS L E) s tr s')
    (hs : SInvAt ⟨fl, vo, va, am, mem⟩ L s.1 bf) (hvv : va = true → vo = false ∧ am = false := by simp) : SInvAt ⟨fl, vo, va, am, mem⟩ L s'.1 bf := by
  induction h with
  | refl => exact hs
  | step h₁ _ ih => exact ih (SInvAt.step hU h₁.1 hs hvv)

/-- **A startup memory up to recorded placement facts**: with its recorded
comparisons dropped, `m` is a startup memory (`InitMem`), and some
placement respects them (`Mem.Consistent`). The statements' initial
memory, a startup memory with the image's placement of its blocks
recorded (`Main.pin`, `Main.ImageStart`), is one when some placement
respects the pins (for the compiled units, the bridge's placement,
`Main.Chain.refines'`); a hand-built link may pin a block where its
alignment fails, and then it is not. -/
def InitMemUpTo (L : Linked) (m : Mem) : Prop :=
  InitMem L { m with constraints := [] } ∧ ∃ pl, Mem.Consistent m pl

/-- A startup memory is one up to recorded placement facts (it records none). -/
theorem InitMemUpTo.of_initMem {m : Mem} (h : InitMem L m) : InitMemUpTo L m := by
  have e : ({ m with constraints := [] } : Mem) = m := by
    have hc := h.constraints
    cases m; simp only [Mem.mk.injEq] at hc ⊢; exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, hc.symm, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  exact ⟨e ▸ h, h.placed⟩

/-- A startup memory, up to recorded placement facts, satisfies the invariant. -/
theorem sInv_init {m₀ : Mem} (h' : InitMemUpTo L m₀) : SInvAt ⟨fl, vo, va, am, mem⟩ L (.wait [] m₀) bf := by
  obtain ⟨h, hpl⟩ := h'
  refine ⟨⟨h.noOther, fun b blk hb hal => ?_, hpl⟩, ⟨List.nodup_nil, fun _ h => by cases h⟩,
    fun _ h => by cases h⟩
  by_cases hs : b < L.syms.length
  · obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.1 (by simpa using hs : (L.syms[b]?).isSome)
    obtain ⟨blk', hb', -, -, -, hd⟩ := h.blocks b s hs'
    rw [hb] at hb'; cases hb'; exact hd
  · by_cases hst : b < L.syms.length + L.strs.length
    · have hle := Nat.le_of_not_lt hs
      obtain ⟨x, hx⟩ : ∃ x, L.strs[b - L.syms.length]? = some x :=
        ⟨_, List.getElem?_eq_getElem (Nat.sub_lt_left_of_lt_add hle hst)⟩
      obtain ⟨blk', hb', -, -, -, hd, -⟩ := h.strs _ x hx
      rw [Nat.add_sub_of_le hle, hb] at hb'; cases hb'; exact hd
    by_cases hn : b < m₀.next
    · obtain ⟨blk', hb', -, -, -, -, hd, -⟩ := h.envStatic b (Nat.le_of_not_lt hst) hn
      rw [hb] at hb'; cases hb'; exact hd
    · rw [h.noOther b (Nat.le_of_not_lt hn)] at hb; cases hb

end VerifiedCC.Proof.Progress
