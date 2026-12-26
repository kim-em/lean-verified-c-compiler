/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.DesigStep
import VerifiedCC.Proof.Lower.FrameAt
import VerifiedCC.Proof.CStep.Placed
import VerifiedCC.Proof.CStep.RetMem

/-!
# Step lemmas: the environment

The steps of `Lc` while the environment has control (`Lc.State.wait`),
against the C semantics' steps, in the terms of the overall relation
(`Rel.lean`): for each, C takes the step with the same label, to a state
that matches with the invariants, or to undefined behaviour or a
contract violation (`MatchedAt fl`, at the flag `fl` of the lowering).

* `envIdle_step`, `envStep_step`, `exit_step`,
  `abort_step`: the same operations on memories equal but for `extCalls`
  (`EnvOps.ext`); of the contract checks, `Lc` makes only the top-level
  caller's, so C's verdict implies `Lc`'s (`StkRAt.contractOK`, one
  way), and where C's library clause forbids the step
  (a forbidden `envStep` from a C99 pending call, say), C takes it as
  the environment's violation instead, which the proof matches by C's
  `envBad`;
* `envBad_step`: every contract violation of the environment in `Lc` is
  one in C (`envViolation_lc`);
* `extRet_step`: the innermost external call returns. On the ordinary
  path (`FrameRAt.pending`), C reads the ABI value at the call's C result
  type as `Lc` reads it at the lowered one (`ofAbiRetAt_lc`), and fills
  the suspended expression's hole with it; how the suspended expression
  then matches is the expression match's (`ResumesExt`, a hypothesis on
  `EMatch`). For a call returned in memory (`FrameRAt.pendingMem`,
  `extRetMem_step`), C reads the result object's bytes, while `Lc` reads
  INTEGER64 bits and discards them;
* `callIn_step`, `callInUB_step`: the environment calls a function by
  its address; the function block is the C definition's, whose lowering
  `Lc` runs (`funDefIn_of_funcInAt`); C reads the arguments as `Lc` does,
  and binds the parameters as `Lc` does (`actR_entry`). What this needs of
  each definition of the units (`DefOKAt fl`: its
  parameters' ABI types lowered alike, `AbiTyRAt fl`, bound as the
  lowering binds them, of positive sizes, in the ABI relation's domain,
  `DefOKAt.covered`) are facts of the first slice,
  a hypothesis here (`DefsOKAt fl`).

`wait_step` collects them: every step of a matching `Lc` state in which
the environment has control is matched.

The invariants of C's resulting state: `Progress.SInvAt` by its
preservation (`SInvAt.step`); `ObjPos` by the operations' (`objPos_envOps`,
`objPos_ofAbi`, `objPos_bindParams`, below).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

variable {mem : Bool}

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

/-! ### Live objects keep positive sizes -/

section
open VerifiedCC.C

theorem objPos_update {m : Mem} (hp : ObjPos m) {b : BlockId} {blk : Block}
    (h : blk.alive = true → blk.isObject = true → 0 < blk.size) : ObjPos (m.update b blk) := by
  intro b' blk' hb' hal hob
  rw [update_blocks] at hb'
  split at hb'
  · cases hb'; exact h hal hob
  · exact hp _ _ hb' hal hob

theorem objPos_expose {m m' : Mem} {b a} (h : Expose m b m' a) (hp : ObjPos m) : ObjPos m' := by
  cases h with
  | @mk m₁ blk _ hr hb =>
    have hp₁ := objPos_reveal hr hp
    exact objPos_update hp₁ fun hal hob => hp₁ _ blk hb hal hob

theorem objPos_share {m m' : Mem} {b a} (h : Share m b m' a) (hp : ObjPos m) : ObjPos m' := by
  cases h with
  | @mk m₁ blk _ hr hb =>
    have hp₁ := objPos_reveal hr hp
    exact objPos_update hp₁ fun hal hob => hp₁ _ blk hb hal hob

theorem objPos_ptrToInt {m m' : Mem} {p v} (h : PtrToInt m p m' v) (hp : ObjPos m) : ObjPos m' := by
  cases h with
  | blk _ _ h => exact objPos_expose h hp
  | addr => exact hp
  | amb h => exact objPos_expose h hp

theorem objPos_exposeFrags {m m' : Mem} {bs} (h : ExposeFrags m bs m') (hp : ObjPos m) : ObjPos m' := by
  induction h with
  | nil => exact hp
  | fragLive _ h _ ih => exact ih (objPos_ptrToInt h hp)
  | fragDead _ hd _ ih => exact ih (objPos_revealDead hd hp)
  | other _ _ ih => exact ih hp

/-- Recording a return's mask (`Mem.recordRet`) keeps `ObjPos`. -/
theorem objPos_recordRet {m : Mem} (h : ObjPos m) : ObjPos m.recordRet := h

theorem objPos_exposeClosure {roots} {m m' : Mem} (h : ExposeClosure roots m m') (hp : ObjPos m) : ObjPos m' := by
  induction h with
  | done => exact hp
  | step h _ ih =>
    cases h with
    | mk _ _ _ h => exact ih (objPos_share h hp)

theorem objPos_readOK {m m' : Mem} {a v} (h : ReadOK m a v m') (hp : ObjPos m) : ObjPos m' := by
  obtain ⟨_, _, _, _, _, h2, _, h4⟩ := h
  exact objPos_exposeClosure h4 (objPos_exposeFrags h2 hp)

theorem objPos_alloc {m : Mem} (hp : ObjPos m) {n al ty k o} {rl : Bool} (hn : 0 < n) : ObjPos (m.alloc n al ty k o rl).1 := by
  intro b blk hb hal hob
  rw [alloc_blocks] at hb
  split at hb
  · cases hb; exact hn
  · exact hp _ _ hb hal hob

theorem objPos_free {m : Mem} (hp : ObjPos m) {b blk} : ObjPos (m.free b blk) := by
  intro b' blk' hb' hal hob
  rw [free_blocks] at hb'
  split at hb'
  · cases hb'; cases hal
  · exact hp _ _ hb' hal hob

/-- **The environment's operations** keep live objects of positive size. -/
theorem objPos_envOps {A} {m m' : Mem} {ops} (h : EnvOps A m ops m') (hp : ObjPos m) : ObjPos m' := by
  induction h with
  | nil => exact hp
  | read h _ ih => exact ih (objPos_readOK h hp)
  | @write m _ _ _ _ b blk _ h1 _ _ ih =>
    exact ih (objPos_update hp fun hal hob => hp _ blk h1.1 hal hob)
  | @alloc m _ _ n _ blk hn _ hb _ _ _ ih =>
    refine ih (objPos_update (objPos_alloc hp hn) fun _ _ => ?_)
    rw [alloc_blocks] at hb; simp only [↓reduceIte, Option.some.injEq] at hb; subst hb; exact hn
  | free _ _ _ _ _ ih => exact ih (objPos_free hp)
  | @loaderWrite m _ _ _ _ _ b blk _ hb _ _ _ _ _ ih => exact ih (objPos_update hp fun hal hob => hp _ blk hb hal hob)
  | handoff _ _ _ ih => exact ih hp
  | output _ ih => exact ih hp
  | input _ ih => exact ih hp

theorem objPos_ofAbi {T : Target} {cs es} {m m' : Mem} {t a v} (h : OfAbi T cs es m t a m' v) (hp : ObjPos m) : ObjPos m' := by
  induction h with
  | int => exact hp
  | bool => exact hp
  | ptr => exact hp
  | funPtr => exact hp
  | f32 | f64 => exact hp
  | agg => exact hp
  | enum _ _ _ ih => exact ih

theorem objPos_ofAbiList {T : Target} {cs es} {m m' : Mem} {ts as vs} (h : OfAbiList T cs es m ts as m' vs) (hp : ObjPos m) :
    ObjPos m' := by
  induction h with
  | nil => exact hp
  | cons h _ ih => exact ih (objPos_ofAbi h hp)

theorem objPos_inArgs {L : Linked} {m m' : Mem} {u d body args vs dest} (h : InArgs L m u d body args m' vs dest)
    (hp : ObjPos m) : ObjPos m' := by
  cases h with
  | scalar _ h => exact objPos_ofAbiList h hp
  | mem _ ha _ _ _ _ _ _ h => exact objPos_ofAbiList h (objPos_ofAbi ha hp)

theorem objPos_ofAbiRet {L : Linked} {cs es} {m m' : Mem} {t r v} (h : OfAbiRet L cs es m t r m' v) (hp : ObjPos m) : ObjPos m' := by
  cases h with
  | void => exact hp
  | val h => exact objPos_ofAbi h hp

theorem objPos_initialise {m m' : Mem} {c al p v b off} (h : m.Initialise c al p v b off m') (hp : ObjPos m) :
    ObjPos m' := by
  cases h with
  | @mk blk _ _ hb _ =>
    have hp₁ : ObjPos (m.commit p true) := fun b blk h => hp b blk (by rwa [commit_blocks] at h)
    exact objPos_update hp₁ fun hal hob => hp _ blk hb hal hob

theorem objPos_initAgg {m m' : Mem} {n al p bs b off} (h : m.InitAgg n al p bs b off m') (hp : ObjPos m) :
    ObjPos m' := by
  cases h with
  | @mk blk _ hb _ =>
    have hp₁ : ObjPos (m.commit p true) := fun b blk h => hp b blk (by rwa [commit_blocks] at h)
    exact objPos_update hp₁ fun hal hob => hp _ blk hb hal hob

/-- Binding parameters of positive sizes. -/
theorem objPos_bindParams {L : Linked} {a a' : Act} {m m' : Mem} {ps : List Param} {vs bs}
    (h : BindParams L a m ps vs a' m' bs) (hpos : ∀ p ∈ ps, ∀ n, sizeOf L.target (L.enums a.unit) p.var.type.ty = some n → 0 < n)
    (hp : ObjPos m) : ObjPos m' := by
  induction h with
  | nil => exact hp
  | cons hsz _ _ hin _ ih =>
    exact ih (fun p hp' => hpos p (by simp [hp'])) (objPos_initialise hin (objPos_alloc hp (hpos _ (by simp) _ hsz)))
  | consFlt hsz _ _ _ _ _ _ _ _ hin _ ih =>
    exact ih (fun p hp' => hpos p (by simp [hp'])) (objPos_initialise hin (objPos_alloc hp (hpos _ (by simp) _ hsz)))
  | consAgg _ _ _ hn _ _ hin _ ih =>
    exact ih (fun p hp' => hpos p (by simp [hp'])) (objPos_initAgg hin (objPos_alloc hp hn))

end

/-! ### Hypotheses -/

/-- What the environment's calls need of a definition of the units and
its lowering (facts of the first slice), at the flag `fl` of the floats
slice: the ABI types of its parameters (as the
caller passes them) lower to the lowered parameters' types
(`AbiTyRAt fl`: at `true`, a floating type to its floating IR type), its
parameters are bound as the lowering binds them (`ParamOK`), have
positive sizes, and, if it is not variadic, it is in the ABI relation's
domain (`DefCovered`; `InSlice` checks a variadic one at its
named-parameter type, `Slice.namedType`, and the environment calls in
to no variadic definition, `callInTarget_variadic`). -/
structure DefOKAt (fl : Bool) (P : Program) (d : FunctionDecl) (body : FunctionBody) (fn : Lc.Func) : Prop where
  abi : Pw (AbiTyRAt P.enums fl Target.x86_64_linux) (body.params.toList.map (·.incoming.ty)) (fn.params.map (·.2))
  entry : EntryOK Target.x86_64_linux P d body fn
  pos : ∀ p ∈ body.params.toList, ∀ n, C.sizeOf Target.x86_64_linux P.enums p.var.type.ty = some n → 0 < n
  /-- It is in the ABI relation's domain (`slice.abi`), unless it is
  variadic: `Slice.checkCovered` asks it of the named-parameter type
  (`Slice.namedType`), and the environment calls in to no variadic
  definition (`C.CallInTarget`). -/
  covered : d.type.variadic = false → C.DefCovered Target.x86_64_linux P.composites P.enums d.type body = true
  /-- `Lc` reads its parameters from the ABI as C reads them: marked where
  the type the caller passes is a pointer to a function (`abiOf`). -/
  marks : fn.abiParams = abiOfs (body.params.toList.map (·.incoming.ty)) (fn.params.map (·.2))
  /-- Its result is no structure or union, so not returned in memory
  (`C.retInMem`): the call in has no result object. -/
  retNotComp : ∀ c, d.type.ret.ty ≠ .composite c
  /-- It has no temporary entry parameter (`func_resParam`). -/
  resNone : fn.resParam = none

theorem DefOKAt.paramTys {fl P d body fn} (h : DefOKAt fl P d body fn) :
    fn.paramTys = fn.params.map (·.2) := by
  simp [Lc.Func.paramTys, h.resNone]

theorem DefOKAt.slotArgs {fl P d body fn} (h : DefOKAt fl P d body fn) {α : Type} (vs : List α) :
    fn.slotArgs vs = vs := by
  simp [Lc.Func.slotArgs, h.resNone]

/-- `DefOKAt` without the floats slice. -/
abbrev DefOK := DefOKAt false

/-- Atomics: at either flag, the types the lowering gives an ABI type
are not atomic. -/
theorem abiTyR_nonAtomic {es : Array EnumInfo} {T : Target} {fl : Bool} : ∀ {cs : List CType} {ts : List Sty}, Pw (AbiTyRAt es fl T) cs ts →
    cs.map CType.nonAtomic = cs
  | [], [], .nil => rfl
  | c :: cs, _ :: _, .cons h hs => by
    rw [List.map_cons, abiTyR_nonAtomic hs]
    obtain ⟨h, -⟩ := h
    cases fl <;> cases c <;> first | rfl | simp [styOf?] at h

/-- Atomics: a result type the lowering accepts is not atomic. -/
theorem retTyR_nonAtomic {es : Array EnumInfo} {T : Target} {fl : Bool} {rt : QualType} {rt' : Option Sty} (h : RetTyRAt es fl T rt rt') :
    rt.ty.nonAtomic = rt.ty := by
  rcases h with ⟨h, -⟩ | ⟨t, -, h⟩
  · rw [h]; rfl
  · simpa using abiTyR_nonAtomic (T := T) (cs := [rt.ty]) (.cons h .nil)

/-- A result type the lowering reads in a register is returned in
registers (`styOf?` has no structure or union). -/
theorem retTyR_retInMem {T : Target} {cs : Array Composite} {es : Array LeanCFrontend.Ast.EnumInfo} {fl : Bool} {rt : QualType} {rt' : Option Sty}
    (h : RetTyRAt es fl T rt rt') : C.retInMem T cs es rt.ty = false := by
  refine C.retInMem_of_notComp fun c hc => ?_
  rcases h with ⟨h, -⟩ | ⟨t, -, h, -⟩
  · rw [hc] at h; cases h
  · rw [hc, styOf?_comp] at h; cases h

/-- Atomics: a definition the lowering accepts has no atomic incoming type. -/
theorem DefOKAt.incoming_nonAtomic {fl : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody} {fn : Lc.Func}
    (h : DefOKAt fl P d body fn) :
    body.params.toList.map (·.incoming.ty.nonAtomic) = body.params.toList.map (·.incoming.ty) := by
  have := abiTyR_nonAtomic h.abi
  simp only [List.map_map] at this
  exact this

theorem tyShape_of_styOf_false_ne {T : Target} {cs : Array LeanCFrontend.Ast.Composite}
    {es : Array LeanCFrontend.Ast.EnumInfo} {c : CType} {t : Sty} (h : styOf? es T c = some t)
    (hne : ∀ e, c ≠ .enum e) :
    C.tyShape T cs es c = some (Cfg.shapeOf t) := by
  cases t with
  | int w s =>
    obtain ⟨k, rfl⟩ : ∃ k, c = .int k := by
      cases c <;> first | exact ⟨_, rfl⟩ | exact absurd rfl (hne _) | simp [styOf?] at h
    have hnb := styOf_notBits h
    by_cases hk : k = .bool
    · subst hk
      unfold styOf? at h; dsimp only at h
      split at h
      · cases h; rfl
      · cases h
    · obtain ⟨hsz, hw, -⟩ := styOf_int_size h
      simp only [C.scalarSize] at hsz
      simp [C.tyShape, C.scalarSize, hk, hnb, C.abiWidth, hsz, Cfg.shapeOf, hw]
  | ptr => obtain ⟨q, rfl⟩ := styOf_ptr h; rfl
  | flt f => exact (styOf_flt h).elim

/-- `tyShape_of_styOf` without the floats slice: an enumerated type is
read at its compatible integer type's shape (`C.tyShape`, `styOf?_enum_inv`). -/
theorem tyShape_of_styOf_false {T : Target} {cs : Array LeanCFrontend.Ast.Composite}
    {es : Array LeanCFrontend.Ast.EnumInfo} {c : CType} {t : Sty} (h : styOf? es T c = some t) :
    C.tyShape T cs es c = some (Cfg.shapeOf t) := by
  by_cases he : ∃ e, c = .enum e
  · obtain ⟨e, rfl⟩ := he
    obtain ⟨info, hi, hc, -, hs'⟩ := styOf?_enum_inv h
    have hn : C.tyShape T cs es (.enum e) = C.tyShape T cs es (.int info.compatible) := by
      simp [C.tyShape, hi, hc]
    rw [hn]
    exact tyShape_of_styOf_false_ne hs' (fun _ h => nomatch h)
  · exact tyShape_of_styOf_false_ne h (fun e h' => he ⟨e, h'⟩)

/-- The shape the C semantics reads a type the lowering gives an ABI
type with (`C.tyShape`) is the lowered type's (`Cfg.shapeOf`), at the
flag `fl` of the lowering: at `true`, a `float` or `double` with an ABI
format (`C.noAbiTy`, which excludes `long double`) has the SSE shape of
its format. -/
theorem tyShape_of_styOf {T : Target} {cs : Array LeanCFrontend.Ast.Composite} {es : Array LeanCFrontend.Ast.EnumInfo}
    {fl : Bool} {c : CType} {t : Sty} (h : styOf? es T c fl = some t) (hn : C.noAbiTy T c = false) :
    C.tyShape T cs es c = some (Cfg.shapeOf t) := by
  cases fl with
  | false => exact tyShape_of_styOf_false h
  | true =>
    by_cases hc : ∃ k, c = .float k
    · obtain ⟨k, rfl⟩ := hc
      simp only [styOf?, Option.map_eq_some_iff] at h
      obtain ⟨f, hf, rfl⟩ := h
      have ha : C.abiFmt T k = some f := by
        cases k with
        | longDouble => simp [C.noAbiTy, C.abiFmt] at hn
        | _ => simpa [C.abiFmt] using hf
      cases f <;> simp [C.tyShape, ha, Cfg.shapeOf, C.FFmt.bits]
    · have h' : styOf? es T c false = some t := by
        rw [← styOf?_true (fun k hk => hc ⟨k, hk⟩)]; exact h
      exact tyShape_of_styOf_false h'

/-- The shapes of the ABI types the lowering accepts at the flag `fl`,
as `tyShape` reads them. -/
theorem abiTyR_shapes {es : Array EnumInfo} {T : Target} {tb : Array LeanCFrontend.Ast.Composite}
    {fl : Bool} : ∀ {cs : List CType} {ts : List Sty}, Pw (AbiTyRAt es fl T) cs ts →
      cs.map (fun c => C.tyShape T tb es c.nonAtomic) = ts.map (fun t => some (Cfg.shapeOf t))
  | [], [], .nil => rfl
  | c :: cs, t :: ts, .cons h hs => by
    have hna : c.nonAtomic = c := by simpa using abiTyR_nonAtomic (T := T) (cs := [c]) (.cons h .nil)
    simp only [List.map_cons, hna, tyShape_of_styOf h.1 h.2, abiTyR_shapes hs]

/-- The shape rule for a return in `Lc` gives C's. -/
theorem retShape_c {EM : EMatch} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {fl : Bool} {stk stk'}
    (hs : StkRAt EM ps us fl stk stk') {r : Option C.AbiVal} (h : Lc.RetShape stk' r) : C.RetShape (srcL ps) stk r := by
  have hnu : ∀ c w, r ≠ some (.unread c w) := by
    rintro c w rfl
    cases stk' with
    | nil => exact h
    | cons fr _ => cases fr <;> exact h
  cases hs with
  | nil => match r, hnu with
    | none, _ | some (.mk ..), _ | some (.sse ..), _ | some (.agg ..), _ => trivial
    | some (.unread ..), hnu => exact absurd rfl (hnu _ _)
  | cons hf _ =>
    cases hf with
    | internal | internalMem => match r, hnu with
      | none, _ | some (.mk ..), _ | some (.sse ..), _ | some (.agg ..), _ => trivial
      | some (.unread ..), hnu => exact absurd rfl (hnu _ _)
    | @pendingMem f args hist rt e c k bs a K a' P X L B _ _ _ _ _ _ _ _ _ _ hrm _ =>
      -- A result returned in memory: INTEGER bits of 64 in both.
      obtain ⟨t, ht⟩ := C.comp_of_retInMem hrm
      match r, hnu, h with
      | none, _, h => exact h.elim
      | some (.mk ..), _, h | some (.sse ..), _, h | some (.agg ..), _, h =>
        simp only [C.RetShape, ht, CType.nonAtomic]
        rw [← ht]; simp only [hrm, ↓reduceIte]; exact congrArg some h
      | some (.unread ..), hnu, _ => exact absurd rfl (hnu _ _)
    | @pending f args hist rt e c k a rt' dst K a' _ hr =>
      have hna := retTyR_nonAtomic hr
      have hr' := hr
      rcases hr with ⟨hv, rfl⟩ | ⟨t, rfl, ht⟩
      · match r, hnu, h with
        | none, _, _ => simp only [C.RetShape, hv]; exact trivial
        | some (.mk ..), _, h | some (.sse ..), _, h | some (.agg ..), _, h => exact h.elim
        | some (.unread ..), hnu, _ => exact absurd rfl (hnu _ _)
      · have hsh := tyShape_of_styOf (cs := (srcL ps).comps a.unit) (es := unitEnums ps a.unit) ht.1 ht.2
        have he : (srcL ps).enums a.unit = unitEnums ps a.unit := rfl
        match r, hnu, h with
        | none, _, h => exact h.elim
        | some (.mk ..), _, h | some (.sse ..), _, h | some (.agg ..), _, h =>
          simp only [C.RetShape, hna]
          rw [he]
          rw [if_neg (by rw [retTyR_retInMem hr']; decide), hsh]; exact congrArg some h
        | some (.unread ..), hnu, _ => exact absurd rfl (hnu _ _)

/-- The environment calls in to no variadic definition (`C.CallInTarget`). -/
theorem callInTarget_variadic {L : C.Linked} {m : C.Mem} {fa u : Nat} {d : FunctionDecl} {body : FunctionBody}
    (h : C.CallInTarget L m fa u d body) : d.type.variadic = false := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h⟩ := h; exact h

/-- A definition the lowering accepts that is not variadic is covered,
with the linked program's tables. -/
theorem DefOKAt.covered_src {fl : Bool} {ps : List Program} [Profiles ps] {u : Nat} {P : Program} {d : FunctionDecl} {body : FunctionBody}
    {fn : Lc.Func} (hP : ps[u]? = some P) (h : DefOKAt fl P d body fn) (hv : d.type.variadic = false) :
    C.DefCovered (srcL ps).target ((srcL ps).comps u) ((srcL ps).enums u) d.type body = true := by
  have hc : (srcL ps).comps u = P.composites := by simp [C.Linked.comps, hP]
  have he : (srcL ps).enums u = P.enums := by simp [C.Linked.enums, hP]
  rw [hc, he]; exact h.covered hv

/-- The parameters' shapes of a definition the lowering accepts, as C
reads them, are its lowering's. -/
theorem DefOKAt.shapes {fl : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} (h : DefOKAt fl P d body fn)
    {tb} {args : List C.AbiVal} (hfit : Cfg.ArgsFit (fn.params.map (·.2)) args) :
    body.params.toList.map (fun p => C.tyShape Target.x86_64_linux tb P.enums p.incoming.ty.nonAtomic) =
      args.map (fun a => some a.shape) := by
  have := abiTyR_shapes (tb := tb) h.abi
  simp only [List.map_map] at this
  rw [show (fun p : Param => C.tyShape Target.x86_64_linux tb P.enums p.incoming.ty.nonAtomic) =
    (fun c => C.tyShape Target.x86_64_linux tb P.enums c.nonAtomic) ∘ (·.incoming.ty) from rfl, this]
  have h2 := congrArg (List.map some) hfit
  simp only [List.map_map] at h2
  exact h2

/-- What the environment's calls need of a definition whose result is
returned in memory (`C.retInMem`; `Lower.funcMem`) and its lowering, as
`DefOKAt` for the others, with the result object's address before the
parameters (`C.InArgs.mem`): the ABI types of the parameters lower to
the lowered parameters', the entry binds the parameters as C binds them
and receives the address in `resTemp` (`EntryMemOK`), the parameters
have positive sizes, it is not variadic (`Lower.funcMem`
refuses a variadic one) and is in the ABI relation's domain, `Lc` reads
the result object's address as an unmarked pointer and the parameters
as C reads them. -/
structure DefMemOKAt (fl : Bool) (P : Program) (d : FunctionDecl) (body : FunctionBody) (fn : Lc.Func) : Prop where
  abi : Pw (AbiTyRAt P.enums fl Target.x86_64_linux) (body.params.toList.map (·.incoming.ty)) (fn.params.map (·.2))
  entry : EntryMemOK fl P body fn
  pos : ∀ p ∈ body.params.toList, ∀ n, C.sizeOf Target.x86_64_linux P.enums p.var.type.ty = some n → 0 < n
  covered : C.DefCovered Target.x86_64_linux P.composites P.enums d.type body = true
  variadic : d.type.variadic = false
  marks : fn.abiParams = ⟨.ptr, false⟩ :: abiOfs (body.params.toList.map (·.incoming.ty)) (fn.params.map (·.2))

/-- Every definition of the units is, with its lowering at `fl`,
`DefOKAt fl` if its result is not returned in memory, and `DefMemOKAt
fl` if it is. -/
def DefsOKAt (fl : Bool) (ps : List Program) [Profiles ps] : Prop :=
  ∀ u sym P d body fn, ps[u]? = some P → (srcL ps).funDefIn u sym = some (d, body) →
    Lower.func Target.x86_64_linux P.view d body fl = .ok fn →
      (C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty = false → DefOKAt fl P d body fn) ∧
      (C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty = true → DefMemOKAt fl P d body fn)

/-- `DefsOKAt` without the floats slice. -/
abbrev DefsOK := DefsOKAt false

theorem DefMemOKAt.incoming_nonAtomic {fl : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody} {fn : Lc.Func}
    (h : DefMemOKAt fl P d body fn) :
    body.params.toList.map (·.incoming.ty.nonAtomic) = body.params.toList.map (·.incoming.ty) := by
  have := abiTyR_nonAtomic h.abi
  simp only [List.map_map] at this
  exact this

theorem DefMemOKAt.covered_src {fl : Bool} {ps : List Program} [Profiles ps] {u : Nat} {P : Program} {d : FunctionDecl}
    {body : FunctionBody} {fn : Lc.Func} (hP : ps[u]? = some P) (h : DefMemOKAt fl P d body fn) :
    C.DefCovered (srcL ps).target ((srcL ps).comps u) ((srcL ps).enums u) d.type body = true := by
  have hc : (srcL ps).comps u = P.composites := by simp [C.Linked.comps, hP]
  have he : (srcL ps).enums u = P.enums := by simp [C.Linked.enums, hP]
  rw [hc, he]; exact h.covered

/-- The parameters' shapes of a definition whose result is returned in
memory, as C reads them, are its lowering's. -/
theorem DefMemOKAt.shapes {fl : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody} {fn : Lc.Func}
    (h : DefMemOKAt fl P d body fn) {tb} {args : List C.AbiVal} (hfit : Cfg.ArgsFit (fn.params.map (·.2)) args) :
    body.params.toList.map (fun p => C.tyShape Target.x86_64_linux tb P.enums p.incoming.ty.nonAtomic) =
      args.map (fun a => some a.shape) := by
  have := abiTyR_shapes (tb := tb) h.abi
  simp only [List.map_map] at this
  rw [show (fun p : Param => C.tyShape Target.x86_64_linux tb P.enums p.incoming.ty.nonAtomic) =
    (fun c => C.tyShape Target.x86_64_linux tb P.enums c.nonAtomic) ∘ (·.incoming.ty) from rfl, this]
  have h2 := congrArg (List.map some) hfit
  simp only [List.map_map] at h2
  exact h2

theorem fits_params {m m' : C.Mem} {fn : Lc.Func} {as vs} (h : Cfg.OfAbiList m fn.abiParams as m' vs) :
    Cfg.ArgsFit fn.paramTys as := by
  have := h.fits; rwa [Lc.Func.abiParams_ty] at this

theorem retVal_ofAbiRet {m m' : C.Mem} {t r v} (h : Cfg.OfAbiRet m t r m' v) : RetVal (t.map (·.ty)) v := by
  cases h with
  | void => rfl
  | val h =>
    cases h with
    | int => exact TyOK.int (intFits_bitvec _ _ _)
    | ptr | fnPtr => exact fun _ h => by cases h
    | f32 | f64 => simp [RetVal, TyOK]

/-- What the overall relation needs of the expression match at the
return of an external call: a suspended expression, its hole filled
with a value of the call's lowered result type, matches the code still
to run with that value in the call's destination. -/
def ResumesExt (EM : EMatch) : Prop :=
  ∀ X e c k a dst code B a' rt' fp e' v m mL, EM.susp X e c k a dst code B a' →
    C.PlugRet e (.hole fp) (.val v fp.settleCall) e' → RetVal rt' v → DstTy dst rt' → MemEq m mL →
      EM.cur X e' c k a m mL code B (a'.setDst dst v)

/-! ### The step lemmas -/

variable {EM : EMatch} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {fl : Bool} {vo : Bool}

theorem _root_.VerifiedCC.C.Mem.MemEq.envOps {A} {mC mL mL₁ : C.Mem} (hm : MemEq mC mL) {ops} (h : mL.EnvOps A ops mL₁) :
    mC.EnvOps A ops (mL₁.withExt mC.extCalls) := by
  rw [hm.eq_withExt]; exact h.ext _

theorem _root_.VerifiedCC.C.Mem.MemEq.envBadOps {A} {mC mL : C.Mem} (hm : MemEq mC mL) {ops} (h : mL.EnvBadOps A ops) : mC.EnvBadOps A ops := by
  rw [hm.eq_withExt]; exact h.ext _

theorem memEq_withExt (m : C.Mem) (d) : MemEq (m.withExt d) m := rfl

/-- Installing a variadic layout keeps every block's kind. -/
theorem funBlocks_vaInstall {L : C.Linked} {m : C.Mem} (hp : FunBlocks L m) (R O : C.BlockId) (lay : List C.VaSlot) :
    FunBlocks L (m.vaInstall R O lay) := by
  intro b blk hb uo x hk
  obtain ⟨blk₀, hb₀, e⟩ := CStep.vaInstall_blocks R O lay m b blk hb
  exact hp b blk₀ hb₀ uo x (by rw [e] at hk; exact hk)

/-- **Every step of the C semantics keeps the function blocks**
(`FunBlocks`), from a state satisfying the slice's invariant. -/
theorem funBlocks_step {am mem : Bool}
    {s s' : C.State} {l} (h : C.Step (srcL ps) E log s l s') {fl : Bool} (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps s) :
    ∀ m, memOf s' = some m → FunBlocks (srcL ps) m := by
  have hp : ∀ m, memOf s = some m → FunBlocks (srcL ps) m := hinv.funs
  intro m' hm'
  cases h with
  | nullEnd => cases hm'; exact funBlocks_freeAll _ (hp _ rfl)
  | block hal => cases hm'; exact funBlocks_allocLocals hal (hp _ rfl)
  | initZero _ _ _ _ hb => cases hm'; exact funBlocks_setBytes (hp _ rfl) hb _ _
  | initString _ _ _ _ _ _ _ hb => cases hm'; exact funBlocks_setBytes (hp _ rfl) hb _ _
  | initZeroBF _ _ hw => cases hm'; exact funBlocks_bfWrite hw (hp _ rfl)
  | initBFV _ _ hw => cases hm'; exact funBlocks_bfWrite hw (hp _ rfl)
  | initBFIndet _ _ _ hw => cases hm'; exact funBlocks_bfWrite hw (hp _ rfl)
  | initZeroVol _ _ _ _ hb _ _ _ hr => cases hm'; exact funBlocks_reveal hr (funBlocks_setBytes (hp _ rfl) hb _ _)
  | initAgg _ _ _ _ _ hb => cases hm'; exact funBlocks_setBytes (hp _ rfl) hb _ _
  | breakS => cases hm'; exact funBlocks_freeAll _ (hp _ rfl)
  | continueS => cases hm'; exact funBlocks_freeAll _ (hp _ rfl)
  | exprStep _ _ hr => cases hm'; exact funBlocks_red hr (hp _ rfl)
  | vol _ _ hv => cases hm'; exact funBlocks_volStep hv (hp _ rfl)
  | volRMW _ hpl hv =>
    -- Nor a volatile read-modify-write (`GR.not_volRMW`).
    obtain ⟨-, -, -, -, -, he | ⟨-, _, _, hse, -⟩, -⟩ := hinv.sinv
    · exact ((Progress.plug_GR hpl.plug he).1.not_volRMW hv).elim
    · have := (Progress.SEPre.ok hse).plug hpl.plug; cases hv <;> cases this
  | atomic _ _ _ ha => cases hm'; exact funBlocks_atomicStep ha (hp _ rfl)
  | atomicVol _ _ hv => cases hm'; exact funBlocks_atomicVolStep hv (hp _ rfl)
  | call _ hc =>
    cases hc with
    | internal _ _ _ _ _ _ _ hdef _ _ _ _ _ _ hb | internalVol _ _ _ _ _ _ _ hdef _ _ _ _ _ _ hb =>
      cases hm'; exact funBlocks_bindParams hb (hp _ rfl)
    | internalMem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hal _ hb | internalMemVol _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hal _ hb =>
      cases hm'
      have e := congrArg Prod.fst hal
      simp only at e
      subst e
      exact funBlocks_bindParams hb (funBlocks_alloc (hp _ rfl) (notFn_object _))
    | internalVa _ _ _ _ _ _ _ _ _ _ _ _ _ hb =>
      cases hm'
      exact funBlocks_vaInstall (funBlocks_alloc (funBlocks_alloc (funBlocks_bindParams hb (hp _ rfl))
        (notFn_object _)) (notFn_object _)) _ _ _
    | external _ _ _ _ _ _ _ _ _ _ _ ht _ hx hrs =>
      cases hm'
      exact funBlocks_pushView (funBlocks_recordExt (funBlocks_revealShared hrs (funBlocks_exposeClosure hx (funBlocks_toAbiList ht (hp _ rfl))))
        _ _ _)
    | placeRefused | placeMemRefused => cases hm'
    | externalMem _ _ _ _ _ _ _ _ _ _ _ ht _ hx hrs _ _ _ hal hrv hbt =>
      cases hm'
      have h₃ := funBlocks_revealShared hrs (funBlocks_exposeClosure hx (funBlocks_toAbiList ht (hp _ rfl)))
      have e := congrArg Prod.fst hal
      simp only at e
      subst e
      have h₄ := funBlocks_reveal hrv (funBlocks_alloc h₃ (notFn_object _))
      refine funBlocks_pushView (funBlocks_recordExt (funBlocks_update h₄ ?_) _ _ _)
      exact fun uo x hk => h₄ _ _ hbt uo x hk
  | initV _ _ hi => cases hm'; exact funBlocks_initialise hi (hp _ rfl)
  | initNullptr _ _ _ hi => cases hm'; exact funBlocks_initialise hi (hp _ rfl)
  | initIndet _ _ _ hb => cases hm'; exact funBlocks_setBytes (hp _ rfl) hb _ _
  | initAggV _ _ _ _ _ hi => cases hm'; exact funBlocks_initAgg hi (hp _ rfl)
  | initVol _ _ hi hr ha => cases hm'; exact funBlocks_volAbi ha (funBlocks_reveal hr (funBlocks_initialise hi (hp _ rfl)))
  | retInternal => cases hm'; exact funBlocks_freeAll _ (hp _ rfl)
  | retOutMem _ _ _ _ _ _ hst hef hto hx hrs =>
    cases hm'
    exact funBlocks_recordRet (funBlocks_revealShared hrs (funBlocks_exposeClosure hx (funBlocks_freeAll _
      (funBlocks_toAbi hto (funBlocks_exposeFrags hef (funBlocks_storeAgg hst (hp _ rfl)))))))
  | retOutMemMissing _ _ hx hrs =>
    cases hm'
    exact funBlocks_recordRet (funBlocks_revealShared hrs (funBlocks_exposeClosure hx (funBlocks_freeAll _ (hp _ rfl))))
  | retOutMemRefused | retOutMemMissingRefused => cases hm'
  | retOut _ _ hr hx hrs =>
    cases hm'
    exact funBlocks_recordRet (funBlocks_revealShared hrs
      (funBlocks_exposeClosure hx (funBlocks_freeAll _ (funBlocks_toAbiRet hr (hp _ rfl)))))
  | retOutRefused => cases hm'
  | extRet _ hops hv _ =>
    cases hm'
    exact funBlocks_popView (C.ExtRetVal.elim (P := fun m m' => FunBlocks (srcL ps) m → FunBlocks (srcL ps) m') hv funBlocks_ofAbiRet funBlocks_loadAgg
      (funBlocks_envOps hops (hp _ rfl)))
  | callIn _ ht _ hops hv _ hb | callInVol _ ht _ hops hv _ hb =>
    obtain ⟨_, _, _, _, _, _, _, _, hdef, _⟩ := ht
    cases hm'; exact funBlocks_bindParams hb (funBlocks_inArgs hv (funBlocks_envOps hops (hp _ rfl)))
  | envStep _ hops => cases hm'; exact funBlocks_envOps hops (hp _ rfl)
  | emitCons | emitNil => exact hp _ hm'
  | gotoLeave => cases hm'; exact funBlocks_freeAll _ (hp _ rfl)
  -- Variable length arrays and `alloca` are outside the slice.
  | vlaFreeS =>
    obtain ⟨-, -, P, B, -, hg, -⟩ := hinv.sinv
    simp [Progress.GoodSAt, Frontend.Typed.stmt] at hg
  | vlaBoundV =>
    obtain ⟨-, -, P, B, -, -, -, -, hc, -⟩ := hinv.sinv
    exact hc.elim (fun h => absurd h.1 (by simp)) (fun h => nomatch h.1)
  | vlaAllocV =>
    obtain ⟨-, -, P, B, -, -, -, -, hc, -⟩ := hinv.sinv
    exact hc.elim (fun h => h.elim) (fun h => nomatch h.1)
  | alloca _ hb _ hpl =>
    obtain ⟨-, -, -, -, -, he | ⟨-, _, _, hse, -⟩, -⟩ := hinv.sinv
    · exact (Progress.not_GR_alloca hb (Progress.plugRet_GR hpl he).1).elim
    · have := (Progress.SEPre.ok hse).plugRet hpl; cases this
  | gotoS _ _ _ hen =>
    cases hm'
    exact (Proof.CStep.Enter.allocs (P := fun a m => FunBlocks (srcL ps) m)
      (fun hal hpm => funBlocks_allocLocals hal hpm) hen (hp _ rfl))
  | switchV _ hen =>
    cases hm'
    exact (Proof.CStep.Enter.allocs (P := fun a m => FunBlocks (srcL ps) m)
      (fun hal hpm => funBlocks_allocLocals hal hpm) hen (hp _ rfl))
  | stmtExprS _ _ hal => cases hm'; exact funBlocks_allocLocals hal (hp _ rfl)
  | stmtExprVal | stmtExprLoc | stmtExprVoid | gotoInLeave | tmpsEnd | retInternalMemMissing =>
    cases hm'; exact funBlocks_freeAll _ (hp _ rfl)
  | retInternalMem _ _ _ _ _ _ hst _ => cases hm'; exact funBlocks_freeAll _ (funBlocks_storeAgg hst (hp _ rfl))
  | gotoInS _ _ _ hen =>
    cases hm'
    exact (Proof.CStep.Enter.allocs (P := fun a m => FunBlocks (srcL ps) m)
      (fun hal hpm => funBlocks_allocLocals hal hpm) hen (hp _ rfl))
  -- Inline assembly: the units the invariant holds of have no `asm` (`Typed`).
  | asmEnter | asmS0 | asmRet | asmStep =>
    have hs := hinv.sinv
    first
      | (simp [Progress.SInvAt, Progress.GoodSAt, VerifiedCC.Frontend.Typed.stmt] at hs; done)
      | (simp [Progress.SInvAt, Progress.GoodCAt, Progress.RetMemAt] at hs; done)
      | (simp [Progress.SInvAt, Progress.MemOKAt, Progress.FrameOKAt] at hs; done)
  | _ => first | (cases hm'; done) | (cases hm'; exact hp _ rfl) | (split at hm' <;> (cases hm'; exact hp _ rfl))

/-- **Every step of the C semantics keeps `ExpAddr`**, from a state
satisfying the slice's invariant. -/
theorem expAddr_step {am mem : Bool}
    {s s' : C.State} {l} (h : C.Step (srcL ps) E log s l s') {fl : Bool} (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps s) :
    ∀ m, memOf s' = some m → ExpAddr m := by
  have hp : ∀ m, memOf s = some m → ExpAddr m := hinv.expAddr
  intro m' hm'
  cases h with
  | nullEnd => cases hm'; exact expAddr_freeAll _ (hp _ rfl)
  | block hal => cases hm'; exact expAddr_allocLocals hal (hp _ rfl)
  | initZero _ _ _ _ hb => cases hm'; exact expAddr_setBytes (hp _ rfl) hb _ _
  | initString _ _ _ _ _ _ _ hb => cases hm'; exact expAddr_setBytes (hp _ rfl) hb _ _
  | initZeroBF _ _ hw => cases hm'; exact expAddr_bfWrite hw (hp _ rfl)
  | initBFV _ _ hw => cases hm'; exact expAddr_bfWrite hw (hp _ rfl)
  | initBFIndet _ _ _ hw => cases hm'; exact expAddr_bfWrite hw (hp _ rfl)
  | initZeroVol _ _ _ _ hb _ _ _ hr => cases hm'; exact expAddr_reveal hr (expAddr_setBytes (hp _ rfl) hb _ _)
  | initAgg _ _ _ _ _ hb => cases hm'; exact expAddr_setBytes (hp _ rfl) hb _ _
  | breakS => cases hm'; exact expAddr_freeAll _ (hp _ rfl)
  | continueS => cases hm'; exact expAddr_freeAll _ (hp _ rfl)
  | exprStep _ _ hr => cases hm'; exact expAddr_red hr (hp _ rfl)
  | vol _ _ hv => cases hm'; exact expAddr_volStep hv (hp _ rfl)
  | volRMW _ hpl hv =>
    -- Nor a volatile read-modify-write (`GR.not_volRMW`).
    obtain ⟨-, -, -, -, -, he | ⟨-, _, _, hse, -⟩, -⟩ := hinv.sinv
    · exact ((Progress.plug_GR hpl.plug he).1.not_volRMW hv).elim
    · have := (Progress.SEPre.ok hse).plug hpl.plug; cases hv <;> cases this
  | atomic _ _ _ ha => cases hm'; exact expAddr_atomicStep ha (hp _ rfl)
  | atomicVol _ _ hv => cases hm'; exact expAddr_atomicVolStep hv (hp _ rfl)
  | call _ hc =>
    cases hc with
    | internal _ _ _ _ _ _ _ hdef _ _ _ _ _ _ hb | internalVol _ _ _ _ _ _ _ hdef _ _ _ _ _ _ hb =>
      cases hm'; exact expAddr_bindParams hb (hp _ rfl)
    | internalMem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hal _ hb | internalMemVol _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hal _ hb =>
      cases hm'
      have e := congrArg Prod.fst hal
      simp only at e
      subst e
      exact expAddr_bindParams hb (expAddr_alloc (hp _ rfl))
    | internalVa _ _ _ _ _ _ _ _ _ _ _ _ _ hb =>
      cases hm'
      exact expAddr_vaInstall (expAddr_alloc (expAddr_alloc (expAddr_bindParams hb (hp _ rfl))
       )) _ _ _
    | external _ _ _ _ _ _ _ _ _ _ _ ht _ hx hrs =>
      cases hm'
      exact expAddr_pushView (expAddr_recordExt (expAddr_revealShared hrs (expAddr_exposeClosure hx (expAddr_toAbiList ht (hp _ rfl))))
        _ _ _)
    | placeRefused | placeMemRefused => cases hm'
    | externalMem _ _ _ _ _ _ _ _ _ _ _ ht _ hx hrs _ _ _ hal hrv hbt =>
      cases hm'
      have h₃ := expAddr_revealShared hrs (expAddr_exposeClosure hx (expAddr_toAbiList ht (hp _ rfl)))
      have e := congrArg Prod.fst hal
      simp only at e
      subst e
      have h₄ := expAddr_reveal hrv (expAddr_alloc h₃)
      refine expAddr_pushView (expAddr_recordExt (expAddr_update h₄ ?_) _ _ _)
      exact (h₄ _ _ hbt : EA _)
  | initV _ _ hi => cases hm'; exact expAddr_initialise hi (hp _ rfl)
  | initNullptr _ _ _ hi => cases hm'; exact expAddr_initialise hi (hp _ rfl)
  | initIndet _ _ _ hb => cases hm'; exact expAddr_setBytes (hp _ rfl) hb _ _
  | initAggV _ _ _ _ _ hi => cases hm'; exact expAddr_initAgg hi (hp _ rfl)
  | initVol _ _ hi hr ha => cases hm'; exact expAddr_volAbi ha (expAddr_reveal hr (expAddr_initialise hi (hp _ rfl)))
  | retInternal => cases hm'; exact expAddr_freeAll _ (hp _ rfl)
  | retOutMem _ _ _ _ _ _ hst hef hto hx hrs =>
    cases hm'
    exact expAddr_recordRet (expAddr_revealShared hrs (expAddr_exposeClosure hx (expAddr_freeAll _
      (expAddr_toAbi hto (expAddr_exposeFrags hef (expAddr_storeAgg hst (hp _ rfl)))))))
  | retOutMemMissing _ _ hx hrs =>
    cases hm'
    exact expAddr_recordRet (expAddr_revealShared hrs (expAddr_exposeClosure hx (expAddr_freeAll _ (hp _ rfl))))
  | retOutMemRefused | retOutMemMissingRefused => cases hm'
  | retOut _ _ hr hx hrs =>
    cases hm'
    exact expAddr_recordRet (expAddr_revealShared hrs
      (expAddr_exposeClosure hx (expAddr_freeAll _ (expAddr_toAbiRet hr (hp _ rfl)))))
  | retOutRefused => cases hm'
  | extRet _ hops hv _ =>
    cases hm'
    exact expAddr_popView (C.ExtRetVal.elim (P := fun m m' => ExpAddr m → ExpAddr m') hv expAddr_ofAbiRet expAddr_loadAgg
      (expAddr_envOps hops (hp _ rfl)))
  | callIn _ ht _ hops hv _ hb | callInVol _ ht _ hops hv _ hb =>
    obtain ⟨_, _, _, _, _, _, _, _, hdef, _⟩ := ht
    cases hm'; exact expAddr_bindParams hb (expAddr_inArgs hv (expAddr_envOps hops (hp _ rfl)))
  | envStep _ hops => cases hm'; exact expAddr_envOps hops (hp _ rfl)
  | emitCons | emitNil => exact hp _ hm'
  | gotoLeave => cases hm'; exact expAddr_freeAll _ (hp _ rfl)
  -- Variable length arrays and `alloca` are outside the slice.
  | vlaFreeS =>
    obtain ⟨-, -, P, B, -, hg, -⟩ := hinv.sinv
    simp [Progress.GoodSAt, Frontend.Typed.stmt] at hg
  | vlaBoundV =>
    obtain ⟨-, -, P, B, -, -, -, -, hc, -⟩ := hinv.sinv
    exact hc.elim (fun h => absurd h.1 (by simp)) (fun h => nomatch h.1)
  | vlaAllocV =>
    obtain ⟨-, -, P, B, -, -, -, -, hc, -⟩ := hinv.sinv
    exact hc.elim (fun h => h.elim) (fun h => nomatch h.1)
  | alloca _ hb _ hpl =>
    obtain ⟨-, -, -, -, -, he | ⟨-, _, _, hse, -⟩, -⟩ := hinv.sinv
    · exact (Progress.not_GR_alloca hb (Progress.plugRet_GR hpl he).1).elim
    · have := (Progress.SEPre.ok hse).plugRet hpl; cases this
  | gotoS _ _ _ hen =>
    cases hm'
    exact (Proof.CStep.Enter.allocs (P := fun a m => ExpAddr m)
      (fun hal hpm => expAddr_allocLocals hal hpm) hen (hp _ rfl))
  | switchV _ hen =>
    cases hm'
    exact (Proof.CStep.Enter.allocs (P := fun a m => ExpAddr m)
      (fun hal hpm => expAddr_allocLocals hal hpm) hen (hp _ rfl))
  | stmtExprS _ _ hal => cases hm'; exact expAddr_allocLocals hal (hp _ rfl)
  | stmtExprVal | stmtExprLoc | stmtExprVoid | gotoInLeave => cases hm'; exact expAddr_freeAll _ (hp _ rfl)
  | gotoInS _ _ _ hen =>
    cases hm'
    exact (Proof.CStep.Enter.allocs (P := fun a m => ExpAddr m)
      (fun hal hpm => expAddr_allocLocals hal hpm) hen (hp _ rfl))
  -- Inline assembly: the units the invariant holds of have no `asm` (`Typed`).
  | asmEnter | asmS0 | asmRet | asmStep =>
    have hs := hinv.sinv
    first
      | (simp [Progress.SInvAt, Progress.GoodSAt, VerifiedCC.Frontend.Typed.stmt] at hs; done)
      | (simp [Progress.SInvAt, Progress.GoodCAt, Progress.RetMemAt] at hs; done)
      | (simp [Progress.SInvAt, Progress.MemOKAt, Progress.FrameOKAt] at hs; done)
  | tmpsEnd | retInternalMemMissing => cases hm'; exact expAddr_freeAll _ (hp _ rfl)
  | retInternalMem _ _ _ _ _ _ hst _ =>
    cases hm'; exact expAddr_freeAll _ (expAddr_storeAgg hst (hp _ rfl))
  | _ => first | (cases hm'; done) | (cases hm'; exact hp _ rfl) | (split at hm' <;> (cases hm'; exact hp _ rfl))

theorem envMeets_withExt (m : C.Mem) (d) (lo hi : Nat) : (m.withExt d).EnvMeets lo hi ↔ m.EnvMeets lo hi := Iff.rfl

theorem retBreach_withExt (log : List C.Event) (m : C.Mem) (d) : C.RetBreach log (m.withExt d) ↔ C.RetBreach log m := by
  unfold C.RetBreach; split <;> exact Iff.rfl

/-- The invariants after a C step, given the positive sizes of its
memory's live objects. -/
theorem InvAt.step {am mem : Bool} (hU : Progress.UnitsAt ⟨fl, vo, false, am, mem⟩ (srcL ps)) (hV : ObjsVolOK ps)
    {s s' : C.State} {l} (hst : C.Step (srcL ps) E log s l s')
    (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps s) (hpos : ∀ m, memOf s' = some m → ObjPos m) :
    InvAt ⟨fl, vo, false, am, mem⟩ ps s' :=
  ⟨Progress.SInvAt.step hU hst hinv.1, hpos, ActsOK.step hst hinv.acts, TInvAt.cstep hU.typed hst hinv.1 hinv.typed,
    stateObjs_step hst hinv.objs, funBlocks_step hst hinv,
    volDeclOK_step hV hst hinv hinv.vdecl,
    globalTys_step hV hst hinv hinv.globalTys, volSyms_step hV hst hinv hinv.volSyms,
    stateDesig_step hst hinv.desig hinv.sinv, statePT_step hst hV.paths hinv.sinv hinv.paths, hinv.wf,
    expAddr_step hst hinv, resDests_step hV hst hinv, Progress.RInv.step hU hst hinv.1 hinv.intRes, localTys_step hV hst hinv⟩

theorem wait_memOK {am mem : Bool} {vo : Bool} {stk : List C.Frame} {m : C.Mem} (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.wait stk m)) :
    Progress.MemOKAt ⟨fl, vo, false, am, mem⟩ (srcL ps) m [] stk := hinv.1

theorem wait_objPos {am mem : Bool} {vo : Bool} {stk : List C.Frame} {m : C.Mem} (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.wait stk m)) : ObjPos m := hinv.2 m rfl

theorem stkR_pendHist {f args hist rt e c k a stk rt' dst K a' stk'}
    (hf : SuspRAt EM ps us fl e c k a dst K a') (hr : RetTyRAt (unitEnums ps a.unit) fl Target.x86_64_linux rt rt') (hs : StkRAt EM ps us fl stk stk')
    (ev : C.Event) :
    StkRAt EM ps us fl (.pending f args (hist ++ [ev]) rt e c k a :: stk)
      (.pending f args (hist ++ [ev]) (rt'.map (abiOf rt.ty)) dst K a' :: stk') :=
  .cons (.pending hf hr) hs

/-! ### Contract violations -/

theorem lc_ofAbiRet_back {es : Array EnumInfo} {m₁ m₂ : C.Mem} {d} {rt : QualType} {rt' : Option Sty} (hr : RetTyRAt es fl Target.x86_64_linux rt rt')
    {cs r v} (h : C.OfAbiRet (srcL ps) cs es (m₁.withExt d) rt.ty r m₂ v) :
    Cfg.OfAbiRet m₁ (rt'.map (abiOf rt.ty)) r (m₂.withExt m₁.extCalls) v := by
  have := (ofAbiRetAt_c hr h).ext m₁.extCalls
  simpa using this

/-- The function the environment calls, by its address: the C
definition of its block, whose lowering `Lc` runs. -/
theorem callInTarget_lc {am mem : Bool} (hl : LowersAt ⟨fl, vo, false, am, mem⟩ (Profiles.retained ps) ps us) (hD : DefsOKAt fl ps) {mC mL : C.Mem} (hm : MemEq mC mL)
    {f u fn} (h : Lc.CallInTarget us mL f u fn) :
    ∃ P d body, ps[u]? = some P ∧ C.CallInTarget (srcL ps) mC f u d body ∧
      Lower.func Target.x86_64_linux P.view d body fl = .ok fn ∧
      (C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty = false → DefOKAt fl P d body fn) ∧
      (C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty = true → DefMemOKAt fl P d body fn) := by
  obtain ⟨b, blk, sym, hb, hal, hsh, ha, hk, hfn, hva⟩ := h
  obtain ⟨P, d, body, hP, hdef, hf⟩ := funDefIn_of_funcInAt hl hfn
  have hok := hD u sym P d body fn hP hdef hf
  exact ⟨P, d, body, hP, ⟨b, blk, sym, by rw [hm.blocks]; exact hb, hal, hsh, ha, hk, hdef, (func_va_none hf).1 hva⟩,
    hf, hok⟩

/-- Where `Lc` has no function to call, C has none either. -/
theorem noTarget_c {am mem : Bool} (hl : LowersAt ⟨fl, vo, false, am, mem⟩ (Profiles.retained ps) ps us) {mC mL : C.Mem} (hm : MemEq mC mL) {f}
    (hno : ¬ ∃ u fn, Lc.CallInTarget us mL f u fn) : ¬ ∃ u d body, C.CallInTarget (srcL ps) mC f u d body := by
  rintro ⟨u, d, body, b, blk, sym, hb, hal, hsh, ha, hk, hdef, hv⟩
  obtain ⟨P, fn, -, hfn, hf⟩ := funcIn_of_funDefInAt hl hdef
  exact hno ⟨u, fn, b, blk, sym, by rw [← hm.blocks]; exact hb, hal, hsh, ha, hk, hfn, (func_va_none hf).2 hv⟩

/-- The shape rule for a call in, in `Lc`, gives C's: the callee and
its parameters' shapes are the same. -/
theorem callInShape_c {am mem : Bool} (hl : LowersAt ⟨fl, vo, false, am, mem⟩ (Profiles.retained ps) ps us) (hD : DefsOKAt fl ps) {mC mL : C.Mem} (hm : MemEq mC mL)
    {f args} (h : Lc.CallInShape us mL f args) : C.CallInShape (srcL ps) mC f args := by
  rcases h with hno | ⟨u, fn, ht, hfit⟩
  · exact .inl (noTarget_c hl hm hno)
  · obtain ⟨P, d, body, hP, ht', hf, hok⟩ := callInTarget_lc hl hD hm ht
    cases hrm : C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty
    · have hok := hok.1 hrm
      exact .inr ⟨u, d, body, ht', hok.covered_src hP (callInTarget_variadic ht'), by rw [C.inShapes_of_notComp hok.retNotComp, CStep.enums_of_unit (L := srcL ps) hP]; exact hok.shapes (hok.paramTys ▸ hfit)⟩
    · -- A result returned in memory: the result object's address first.
      have hok := hok.2 hrm
      rw [Lc.Func.paramTys, hok.entry.res.1, resTys_some, List.singleton_append] at hfit
      cases args with
      | nil => simp [Cfg.ArgsFit] at hfit
      | cons a args =>
        simp only [Cfg.ArgsFit, List.map_cons, List.cons.injEq] at hfit
        obtain ⟨ha, hfit⟩ := hfit
        refine .inr ⟨u, d, body, ht', hok.covered_src hP, ?_⟩
        unfold C.inShapes
        rw [CStep.comps_of_unit (L := srcL ps) hP, CStep.enums_of_unit (L := srcL ps) hP]
        have hrm' : C.retInMem (srcL ps).target P.composites P.enums d.type.ret.ty = true := hrm
        rw [hrm', if_pos rfl, List.map_cons, ← ha, ← CStep.comps_of_unit (L := srcL ps) hP, hok.shapes hfit]
        rfl


/-- C reads the address of a result object (a pointer to a structure or
union) from the ABI as `Lc` reads an unmarked pointer. -/
theorem ofAbi_resPtr_c {T : Target} {cs es} {m m' : C.Mem} {q : QualType} {c : Nat} (hc : q.ty = .composite c)
    {a v} (h : C.OfAbi T cs es m (.pointer q) a m' v) : Cfg.OfAbi m ⟨.ptr, false⟩ a m' v := by
  cases h with
  | ptr _ hp => exact .ptr hp
  | funPtr hf _ => rw [hc] at hf; cases hf

/-- Conversely: `Lc`'s unmarked pointer is C's address of a result object. -/
theorem ofAbi_resPtr_lc {T : Target} {cs es} {m m' : C.Mem} {q : QualType} {c : Nat} (hc : q.ty = .composite c)
    {a v} (h : Cfg.OfAbi m ⟨.ptr, false⟩ a m' v) : ∃ p, v = .ptr p ∧ C.OfAbi T cs es m (.pointer q) a m' (.ptr p) := by
  cases h with
  | ptr hp => exact ⟨_, rfl, .ptr (fun f hf => by rw [hc] at hf; cases hf) hp⟩

/-- C's reading of the address of a result object is the one `Lc` reads,
in a well-formed memory of objects of positive sizes (`intToPtr_det`). -/
theorem ofAbi_resPtr_det {T : Target} {cs es} {m m₀ m₀' : C.Mem} {q : QualType} {c : Nat} (hc : q.ty = .composite c)
    (hw : C.MInv m) (hpos : ObjPos m) {a p p'} (h : Cfg.OfAbi m ⟨.ptr, false⟩ a m₀ (.ptr p))
    (h' : C.OfAbi T cs es m (.pointer q) a m₀' (.ptr p')) : m₀' = m₀ ∧ p' = p := by
  cases h with
  | ptr hp =>
    cases h' with
    | ptr _ hp' =>
      obtain ⟨pl, hcon⟩ := hw.consistent
      exact ⟨rfl, intToPtr_det hcon hw.died hpos hp' hp⟩
    | funPtr hf _ => rw [hc] at hf; cases hf

/-- `Lc.ContractOK` sees the memory only through the shared views (at
the last handoff and now) and the projected history, which `extCalls`
does not change. -/
theorem MemEq.lcContractOK {mC mL : C.Mem} (h : MemEq mC mL) {E : C.EnvSpec} {log : List C.Event} {stk : List Lc.Frame}
    {ev : C.Event} : Lc.ContractOK E log mC stk ev ↔ Lc.ContractOK E log mL stk ev := by
  rw [← h]; exact Iff.rfl

/-- **Contract violations.** Every contract violation of the environment
in `Lc` is one in C. -/
theorem envViolation_lc {am mem : Bool} (hl : LowersAt ⟨fl, vo, false, am, mem⟩ (Profiles.retained ps) ps us) (hD : DefsOKAt fl ps) {stk stk' mC mL}
    (hs : StkRAt EM ps us fl stk stk') (hm : MemEq mC mL) {ev}
    (h : Lc.EnvViolation us E log stk' mL ev) : C.EnvViolation (srcL ps) E log stk mC ev := by
  cases ev with
  | extRet r ops =>
    unfold C.EnvViolation
    obtain ⟨hsh, h⟩ := h
    refine ⟨retShape_c hs hsh, ?_⟩
    rcases h with hb | ⟨m₁, hops, hnp | hc | ⟨f, args, hist, rt', dst, K, a', stk₀, rfl, hno⟩ | hbr⟩
    · exact .inl (hm.envBadOps hb)
    · exact .inr ⟨_, hm.envOps hops, .inl (hs.notPending hnp)⟩
    · exact .inr ⟨_, hm.envOps hops, .inr (.inl fun h => hc ((MemEq.lcContractOK hm).1 ((hs.contractOK _) h)))⟩
    · obtain ⟨rt, e, c, k, a, stk₁, rfl, hfr, _⟩ := hs.pending
      refine .inr ⟨_, hm.envOps hops, .inr (.inr (.inl ⟨f, args, hist, rt, e, c, k, a, stk₁, rfl, ?_⟩))⟩
      rintro ⟨m₂, v, hv⟩
      rcases hfr with ⟨_, rt₀, rfl, hr⟩ | ⟨rfl, rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrm, _⟩
      · exact hno ⟨_, v, lc_ofAbiRet_back hr (by rw [← retTyR_nonAtomic hr]; exact (C.extRetVal_iff_ofAbiRet (retTyR_retInMem (es := (srcL ps).enums a.unit) hr)).1 hv)⟩
      · -- A result returned in memory: `Lc` reads C's INTEGER bits.
        unfold C.ExtRetVal at hv
        simp only [hrm, ↓reduceIte] at hv
        obtain ⟨⟨w, rfl⟩, -⟩ := hv
        exact hno ⟨_, _, .val (.int (w := .b64) (s := false) (v := w))⟩
    · exact .inr ⟨_, hm.envOps hops, .inr (.inr (.inr ((retBreach_withExt _ _ _).2 hbr)))⟩
  | callIn f args ops =>
    unfold C.EnvViolation
    rcases h with ⟨hsh, hb⟩ | ⟨m₁, hops, hsh, h⟩
    · exact .inl ⟨callInShape_c hl hD hm hsh, hm.envBadOps hb⟩
    have hm₁ := memEq_withExt m₁ mC.extCalls
    refine .inr ⟨_, hm.envOps hops, callInShape_c hl hD hm₁ hsh, ?_⟩
    rcases h with hc | hno | ⟨u, fn, ht, hno⟩ | hbr
    · exact .inl fun h => hc ((MemEq.lcContractOK hm₁).1 ((hs.contractOK _) h))
    · exact .inr (.inl (noTarget_c hl hm₁ hno))
    · obtain ⟨P, d, body, hP, ht', -, hok⟩ := callInTarget_lc hl hD hm₁ ht
      refine .inr (.inr (.inl ⟨u, d, body, ht', fun ⟨m₂, vs, _, hin⟩ => ?_⟩))
      cases hrm : C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty
      · have hok := hok.1 hrm
        have hv := (hin.scalar_of_notComp hok.retNotComp).1
        rw [hok.incoming_nonAtomic, CStep.enums_of_unit (L := srcL ps) hP] at hv
        have hv' := (ofAbiListAt_c hok.abi hv).ext m₁.extCalls
        rw [← hok.marks] at hv'
        exact hno ⟨_, vs, by simpa using hv'⟩
      · -- A result returned in memory: `Lc` reads the result object's
        -- address as C does, then the parameters.
        have hok := hok.2 hrm
        obtain ⟨c, hcc⟩ := C.comp_of_retInMem hrm
        cases hin with
        | scalar h _ =>
          have h' : C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty = false := by
            rw [← CStep.comps_of_unit (L := srcL ps) hP]; exact h
          rw [hrm] at h'; cases h'
        | mem _ ha _ _ _ _ _ _ hl' =>
          rw [hok.incoming_nonAtomic, CStep.enums_of_unit (L := srcL ps) hP] at hl'
          have hv' := (Cfg.OfAbiList.cons (ofAbi_resPtr_c hcc ha) (ofAbiListAt_c hok.abi hl')).ext m₁.extCalls
          rw [← hok.marks] at hv'
          exact hno ⟨_, _, by simpa using hv'⟩
    · exact .inr (.inr (.inr ((envMeets_withExt _ _ _ _).2 hbr)))
  | callInUncovered => cases h
  | forbidden => cases h
  | exit st ops =>
    unfold C.EnvViolation
    rcases h with hb | ⟨m₁, hops, hc⟩
    · exact .inl (hm.envBadOps hb)
    · exact .inr ⟨_, hm.envOps hops, fun h => hc ((MemEq.lcContractOK hm).1 ((hs.contractOK _) h))⟩
  | abort ops =>
    unfold C.EnvViolation
    rcases h with hb | ⟨m₁, hops, hc⟩
    · exact .inl (hm.envBadOps hb)
    · exact .inr ⟨_, hm.envOps hops, fun h => hc ((MemEq.lcContractOK hm).1 ((hs.contractOK _) h))⟩
  | envStep ops =>
    unfold C.EnvViolation
    rcases h with hb | ⟨m₁, hops, hnp | hc⟩
    · exact .inl (hm.envBadOps hb)
    · exact .inr ⟨_, hm.envOps hops, .inl (hs.notPending hnp)⟩
    · exact .inr ⟨_, hm.envOps hops, .inr fun h => hc ((MemEq.lcContractOK hm).1 ((hs.contractOK _) h))⟩
  | extCall => cases h
  | retOut => cases h
  | vol => cases h
  | volRMW => cases h
  | asm => cases h
  | asmRet => cases h
  | asmStep => cases h

/-! ### The steps -/

/-- The environment broke its contract. -/
theorem envBad_step {am mem : Bool} (hl : LowersAt ⟨fl, vo, false, am, mem⟩ (Profiles.retained ps) ps us) (hD : DefsOKAt fl ps) {i stk m stk' m' ev}
    (hms : MSAt EM ps us fl i (.wait stk' m') (.wait stk m)) (h : Lc.EnvViolation us E log stk' m' ev) :
    MatchedAt EM ps us ⟨fl, vo, false, am, mem⟩ E log (.wait stk m) (some ev) .envWrong := by
  cases hms with
  | wait hs hdc hm => exact ⟨_, .envBad (envViolation_lc hl hD hs hm h), .inr (.inl rfl)⟩

/-- The environment computes silently (whatever the call's contract
says: `C.Step.envIdle`). -/
theorem envIdle_step {am mem : Bool} {i stk m stk' m' f args hist rt dst K a'}
    (hms : MSAt EM ps us fl i (.wait (.pending f args hist rt dst K a' :: stk') m') (.wait stk m)) (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.wait stk m)) :
    MatchedAt EM ps us ⟨fl, vo, false, am, mem⟩ E log (.wait stk m) none (.wait (.pending f args hist rt dst K a' :: stk') m') := by
  cases hms with
  | wait hs hdc hm =>
    obtain ⟨rt₀, e, c, k, a, stk₀, rfl, -, -⟩ := hs.pending_head
    exact ⟨_, .envIdle, .inr (.inr ⟨i, .wait hs hdc hm, hinv⟩)⟩

/-- The environment makes operations during a call: as its contract
allows, at the calling unit's edition, or C's environment breaks it. -/
theorem envStep_step {am : Bool} (hU : Progress.UnitsAt ⟨fl, vo, false, am, mem⟩ (srcL ps)) (hV : ObjsVolOK ps) {i stk m stk' m' f args hist rt dst K a' ops m₁}
    (hms : MSAt EM ps us fl i (.wait (.pending f args hist rt dst K a' :: stk') m') (.wait stk m))
    (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.wait stk m)) (hops : m'.EnvOps (E.area log) ops m₁) :
    MatchedAt EM ps us ⟨fl, vo, false, am, mem⟩ E log (.wait stk m) (some (.envStep ops))
      (.wait (.pending f args (hist ++ [.envStep ops]) rt dst K a' :: stk') m₁) := by
  cases hms with
  | wait hs hdc hm =>
    obtain ⟨rt₀, e, c, k, a, stk₀, rfl, hf, hs₀⟩ := hs.pending_head
    by_cases ha : C.ContractOK (srcL ps) E log m (.pending f args hist rt₀ e c k a :: stk₀) (.envStep ops)
    rotate_left
    · -- A response the call's contract, at the calling unit's edition, does not allow.
      exact ⟨_, .envBad (.inr ⟨_, hm.envOps hops, .inr ha⟩), .inr (.inl rfl)⟩
    have hst := C.Step.envStep (L := srcL ps) (E := E) (log := log) (rt := rt₀) (e := e) (c := c) (k := k) (a := a)
      (stk := stk₀) ha (hm.envOps hops)
    refine ⟨_, hst, .inr (.inr ⟨0, .wait (.cons hf.pendHist hs₀) (fun r => hdc r) (memEq_withExt _ _), ?_⟩)⟩
    exact InvAt.step hU hV hst hinv (fun m₂ h₂ => by
      cases h₂; exact objPos_envOps (hm.envOps hops) (wait_objPos hinv))

/-- The environment terminates the process, or, where its contract at
the pending call's edition forbids that (`C.ContractOK`, which `Lc` does
not check), C's environment breaks its contract (`C.Step.envBad`). -/
theorem exit_step {am : Bool} (hU : Progress.UnitsAt ⟨fl, vo, false, am, mem⟩ (srcL ps)) (hV : ObjsVolOK ps) {i stk m stk' m' st ops m₁}
    (hms : MSAt EM ps us fl i (.wait stk' m') (.wait stk m)) (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.wait stk m))
    (hops : m'.EnvOps (E.area log) ops m₁) :
    MatchedAt EM ps us ⟨fl, vo, false, am, mem⟩ E log (.wait stk m) (some (.exit st ops)) .halted := by
  cases hms with
  | wait hs hdc hm =>
    by_cases hc : C.ContractOK (srcL ps) E log m stk (.exit st ops)
    rotate_left
    · exact ⟨_, .envBad (.inr ⟨_, hm.envOps hops, hc⟩), .inr (.inl rfl)⟩
    have hst := C.Step.exit (L := srcL ps) hc (hm.envOps hops)
    exact ⟨_, hst, .inr (.inr ⟨0, .halted, InvAt.step hU hV hst hinv (fun _ h => by cases h)⟩)⟩

/-- The environment aborts the process, or breaks its contract in C, as
`exit_step`. -/
theorem abort_step {am : Bool} (hU : Progress.UnitsAt ⟨fl, vo, false, am, mem⟩ (srcL ps)) (hV : ObjsVolOK ps) {i stk m stk' m' ops m₁}
    (hms : MSAt EM ps us fl i (.wait stk' m') (.wait stk m)) (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.wait stk m))
    (hops : m'.EnvOps (E.area log) ops m₁) :
    MatchedAt EM ps us ⟨fl, vo, false, am, mem⟩ E log (.wait stk m) (some (.abort ops)) .halted := by
  cases hms with
  | wait hs hdc hm =>
    by_cases hc : C.ContractOK (srcL ps) E log m stk (.abort ops)
    rotate_left
    · exact ⟨_, .envBad (.inr ⟨_, hm.envOps hops, hc⟩), .inr (.inl rfl)⟩
    have hst := C.Step.abort (L := srcL ps) hc (hm.envOps hops)
    exact ⟨_, hst, .inr (.inr ⟨0, .halted, InvAt.step hU hV hst hinv (fun _ h => by cases h)⟩)⟩

/-- A suspended frame of the progress invariant has its call hole. -/
theorem pending_hole {am mem : Bool} {vo : Bool} {L : C.Linked} {m : C.Mem} {f args hist rt e c k a stk}
    (h : Progress.MemOKAt ⟨fl, vo, false, am, mem⟩ L m [] (.pending f args hist rt e c k a :: stk)) : ∃ fp, ∀ x, ∃ e', C.Plug e (.hole fp) x e' := by
  obtain ⟨-, -, hf⟩ := h
  obtain ⟨⟨-, P, B, -, -, hh, -⟩, -⟩ := hf _ (List.mem_cons_self ..)
  exact hole_plug e (by omega)

/-- A suspended full expression returning its value has no result
object: `GoodCAt .ret` (a return of a result in memory has no call). -/
theorem pending_retNone {am mem : Bool} {vo : Bool} {L : C.Linked} {m : C.Mem} {f args hist rt e c k a stk}
    (h : Progress.MemOKAt ⟨fl, vo, false, am, mem⟩ L m [] (.pending f args hist rt e c k a :: stk)) : c = .ret → a.resDest = none := by
  obtain ⟨-, -, hf⟩ := h
  obtain ⟨⟨-, P, B, -, -, -, -, hc, -⟩, -⟩ := hf _ (List.mem_cons_self ..)
  rintro rfl; exact hc

/-- **An external call returned in memory returns** (`FrameRAt.pendingMem`):
C reads the result from the object the call passed (`C.ExtRetVal`, which
`Lc`'s INTEGER bits do not decide). Where it reads none, or the calling
unit's contract does not allow the response, C's environment broke its
contract (`C.Step.envBad`). Otherwise the full expression resumes with
the value in the call's context (`MemCtx`), under its temporaries, and
`Lc` resumes at the code after the call (`MSAt.memExpr` at
`MemMRAt.done`), as after an internal return (`retMemRet_internalMem`).
The result object holds the value's bytes (`MemValAt`): it is the
pending call's result temporary (`Progress.PendOutAt`), an object with
no declared type (`Progress.PendTmpOK`). -/
theorem extRetMem_step {am : Bool} (hU : Progress.UnitsAt ⟨fl, vo, false, am, mem⟩ (srcL ps)) (hV : ObjsVolOK ps)
    {m stk' m' f args hist rt rt' dst K a' r ops m₁ m₂ v e c k a stk₀}
    (hs₀ : StkRAt EM ps us fl stk₀ stk') (hdc : ∀ r : Lc.Func, DstChain r (.pending f args hist rt' dst K a' :: stk'))
    (hm : MemEq m m')
    (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.wait (.pending f args hist rt e c k a :: stk₀) m))
    (hpm : MemPendRAt ps us fl rt e c k a rt' dst K a')
    (hops : m'.EnvOps (E.area log) ops m₁) (hv : Cfg.OfAbiRet m₁ rt' r m₂ v) (hbr : ¬ C.RetBreach log m₁) :
    MatchedAt EM ps us ⟨fl, vo, false, am, mem⟩ E log (.wait (.pending f args hist rt e c k a :: stk₀) m) (some (.extRet r ops))
      (.stmt .skip K (a'.setDst dst v) stk' m₂.popView) := by
  obtain ⟨rfl, rfl, k₀, bs, P, X, L, B, post, rfl, hA, htm, hbs, hX, hXv, ⟨W, fp, n₀, n₀', rfl, hW, hptr⟩, rfl, hk, hK,
    hrm, b₀, hod⟩ := hpm
  have hops' := hm.envOps hops
  have hsh : C.RetShape (srcL ps) (.pending f args hist rt (W.plug (.hole fp)) (.tmps bs .discard) (k₀.addBases bs) a :: stk₀) r := by
    obtain ⟨t, ht⟩ := C.comp_of_retInMem hrm
    have hf := hv.fits
    match r, hf with
    | some (.mk ..), hf | some (.sse ..), hf | some (.agg ..), hf =>
      simp only [C.RetShape, ht, CType.nonAtomic]
      rw [← ht]; simp only [hrm, ↓reduceIte]; exact congrArg some hf
  by_cases ha : C.ContractOK (srcL ps) E log m (.pending f args hist rt (W.plug (.hole fp)) (.tmps bs .discard) (k₀.addBases bs) a :: stk₀) (.extRet r ops)
  rotate_left
  · exact ⟨_, .envBad ⟨hsh, .inr ⟨_, hops', .inr (.inl ha)⟩⟩, .inr (.inl rfl)⟩
  by_cases hx : ∃ m₃ w, C.ExtRetVal (srcL ps) (m₁.withExt m.extCalls) a rt r m₃ w
  rotate_left
  · exact ⟨_, .envBad ⟨hsh, .inr ⟨_, hops', .inr (.inr (.inl ⟨f, args, hist, rt, _, _, _, a, stk₀, rfl, hx⟩))⟩⟩, .inr (.inl rfl)⟩
  obtain ⟨m₃, w, hx⟩ := hx
  have hst := C.Step.extRet (L := srcL ps) (E := E) (log := log) (c := .tmps bs .discard) (k := k₀.addBases bs) (a := a)
    (stk := stk₀) (fp := fp) ha hops' hx (W.plugRet _ _) (fun h => hbr ((retBreach_withExt _ _ _).1 h))
  -- Both reads preserve the memory after the environment operations; C's reads the result object's bytes.
  have hm₃ : m₃ = m₁.withExt m.extCalls ∧ ∃ blk, (m₁.withExt m.extCalls).blocks b₀ = some blk ∧
      ∀ bs', w = .agg bs' → (C.objSize (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) rt.ty =
        some bs'.length) ∧ bs' = C.Mem.getBytes blk 0 bs'.length := by
    unfold C.ExtRetVal at hx
    simp only [hrm, ↓reduceIte] at hx
    obtain ⟨-, p, n, al, b, off, bs', hp, hn, -, hl, rfl⟩ := hx
    rw [hod] at hp; cases hp
    cases hl with
    | @mk blk hres hblk =>
      cases hres with
      | blk hb _ _ hsz _ =>
        rw [hb] at hblk; cases hblk
        refine ⟨rfl, _, hb, fun bs'' h => ?_⟩
        cases h
        have hl : (C.Mem.getBytes blk 0 n).length = n := by simp [C.Mem.getBytes]
        rw [hl]; exact ⟨hn, rfl⟩
  obtain ⟨rfl, blk₀, hb₀, hw⟩ := hm₃
  obtain rfl : m₂ = m₁ := by
    cases hv with
    | val h => cases h; rfl
  have hA' : ActRAt fl ps us P { a with outDest := none } { a' with tmps := [] } :=
    ⟨hA.prog, hA.unit, hA.fn, hA.slots, hA.ok, hA.va, hA.res, hA.resVal, hA.tmps⟩
  -- The result object, for an assignment's `copy`.
  have hval : MemValAt a'.temps (m₂.withExt m.extCalls) bs post w := by
    cases hW with
    | top => simp [MemValAt]
    | assignR =>
      obtain ⟨bt, rfl, hpt⟩ := hptr
      obtain ⟨-, -, hfr⟩ := hinv.sinv
      obtain ⟨-, hpo⟩ := hfr _ (List.mem_cons_self ..)
      have hbt : b₀ = bt := by
        rcases hpo with ⟨h, -⟩ | ⟨b, hb, -, hmem, -⟩
        · rw [hod] at h; cases h
        · rw [hod] at hb; cases hb; simpa [C.ExprCont.tmpsOf] using hmem
      subst hbt
      obtain ⟨n₂, hn₂, hto⟩ := hinv.intRes.1 b₀ hod
      obtain ⟨-, blk', hb', hkd, hty, hsz⟩ := hto.mono (shk_envOps hops')
      rw [hb₀] at hb'; cases hb'
      intro bs' hbs'
      obtain ⟨hl, hg⟩ := hw bs' hbs'
      rw [hn₂] at hl; cases hl
      exact ⟨b₀, blk₀, rfl, hpt, hb₀, hkd, hty, hsz.symm, hg⟩
  obtain ⟨n₁, hle, hW'⟩ := hW.done
  refine ⟨_, hst, .inr (.inr ⟨meas .skip K, ?_, ?_⟩)⟩
  · refine .memExpr (a' := a') hA' htm hX hXv (.done (n := n₁) hle) hW' hval
      (.inr ⟨hbs, rfl⟩) hk ?_ (by exact memEq_withExt m₂.popView m.extCalls) (Nat.le_refl _) hs₀ (hdc a'.fn).2
    simp [cfg, flatS, hK]
  · exact InvAt.step hU hV hst hinv (fun m₄ h₄ => by
      cases h₄; have h₅ := objPos_envOps hops' (wait_objPos hinv); exact h₅)

/-- **The innermost external call returns.** On the ordinary path
(`FrameRAt.pending`), C reads the result at the call's C type as `Lc`
reads it at the lowered one, and fills the suspended expression's hole;
the expression match resumes (`ResumesExt`). For a call returned in
memory (`FrameRAt.pendingMem`), C reads the result object's bytes while
`Lc` reads INTEGER64 bits and discards them (`extRetMem_step`). Where the call's contract, at the calling unit's edition,
does not allow the response (`C.ContractOK`, which `Lc` does not check),
C's environment breaks its contract instead (`C.Step.envBad`). -/
theorem extRet_step {am : Bool} (hU : Progress.UnitsAt ⟨fl, vo, false, am, mem⟩ (srcL ps)) (hV : ObjsVolOK ps) (hres : ResumesExt EM)
    {i stk m stk' m' f args hist rt' dst K a' r ops m₁ m₂ v}
    (hms : MSAt EM ps us fl i (.wait (.pending f args hist rt' dst K a' :: stk') m') (.wait stk m))
    (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.wait stk m)) (hlr : LcRes (.wait (.pending f args hist rt' dst K a' :: stk') m'))
    (hops : m'.EnvOps (E.area log) ops m₁) (hv : Cfg.OfAbiRet m₁ rt' r m₂ v) (hbr : ¬ C.RetBreach log m₁) :
    MatchedAt EM ps us ⟨fl, vo, false, am, mem⟩ E log (.wait stk m) (some (.extRet r ops)) (.stmt .skip K (a'.setDst dst v) stk' m₂.popView) := by
  cases hms with
  | wait hs hdc hm =>
    obtain ⟨rt, e, c, k, a, stk₀, rfl, hfr, hs₀⟩ := hs.pending
    rcases hfr with ⟨⟨P, X, hA, hX, hXv, hsusp⟩, rt₀, rfl, hr⟩ | hpm
    rotate_left
    · exact extRetMem_step hU hV hs₀ hdc hm hinv hpm hops hv hbr
    obtain ⟨fp, hplug⟩ := pending_hole (wait_memOK hinv)
    obtain ⟨e₀, hpl₀⟩ := hplug (.val v fp.settleCall)
    obtain ⟨e', hpl⟩ := hpl₀.plugRet
    have hops' := hm.envOps hops
    by_cases ha : C.ContractOK (srcL ps) E log m (.pending f args hist rt e c k a :: stk₀) (.extRet r ops)
    rotate_left
    · -- A result the call's contract, at the calling unit's edition, does not allow.
      exact ⟨_, .envBad ⟨retShape_c hs (Lc.retShape_pending hv.fits), .inr ⟨_, hops', .inr (.inl ha)⟩⟩, .inr (.inl rfl)⟩
    rcases ofAbiRetAt_lc (ps := ps) hr (hv.ext m.extCalls) with hv' | hno
    rotate_left
    · -- A result C does not read (a `_Bool` neither 0 nor 1): the environment broke its contract.
      exact ⟨_, .envBad ⟨retShape_c hs (Lc.retShape_pending hv.fits), .inr ⟨_, hops', .inr (.inr (.inl ⟨f, args, hist, rt, e, c, k, a, stk₀, rfl,
        fun ⟨m₃, v₃, h₃⟩ => hno _ _ _ (by
          rw [← retTyR_nonAtomic hr]; exact (C.extRetVal_iff_ofAbiRet (retTyR_retInMem (es := (srcL ps).enums a.unit) hr)).1 h₃)⟩))⟩⟩, .inr (.inl rfl)⟩
    have hst := C.Step.extRet (L := srcL ps) (E := E) (log := log) (c := c) (k := k) (a := a) (stk := stk₀) ha hops'
      ((C.extRetVal_iff_ofAbiRet (retTyR_retInMem (es := (srcL ps).enums a.unit) hr)).2 (by rw [retTyR_nonAtomic hr]; exact hv')) hpl
      (fun h => hbr ((retBreach_withExt _ _ _).1 h))
    rw [C.Act.outDest_none_eq (pend_outDest_none_of ((wait_memOK hinv).2.2 _ (List.mem_cons_self ..)) (retTyR_retInMem hr))] at hst
    refine ⟨_, hst, .inr (.inr ⟨meas .skip K, .expr (hA.setDst dst v (hA.frameDst hlr.1)) hX hXv
      (hres X e c k a dst _ _ a' rt₀ fp e' v _ _ hsusp hpl (map_abiOf_ty rt₀ rt.ty ▸ retVal_ofAbiRet hv)
        (map_abiOf_ty rt₀ rt.ty ▸ (hdc a'.fn).1.resolve_right fun h => h.2.2 (by rw [← hA.tmps])) (by exact memEq_withExt m₂.popView m.extCalls))
      (Nat.le_refl _) hs₀ ((hdc a'.fn).2.setDst dst v) (pending_retNone (wait_memOK hinv)), ?_⟩)⟩
    exact InvAt.step hU hV hst hinv (fun m₃ h₃ => by
        cases h₃; have h₄ := objPos_ofAbiRet hv' (objPos_envOps hops' (wait_objPos hinv)); exact h₄)

/-- The arguments of a call read from the ABI need no conversion at
entry. -/
theorem entryIds {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {slotOf decls} :
    ∀ {params : List Param} {lps : List (SlotId × Sty)}, Pw (ParamOK T cs es slotOf decls) params lps →
      ∀ {cs' : Array Composite} {es} {m m' : C.Mem} {as vs}, C.OfAbiList T cs' es m (params.map (·.incoming.ty)) as m' vs → Pw (EntryId T es) params vs
  | [], [], .nil, _, _, _, _, _, _, h => by cases h; exact .nil
  | p :: _, _ :: _, .cons hp hps, _, _, _, _, _, _, h => by
    cases h with
    | cons h1 h2 =>
      refine .cons ?_ (entryIds hps h2)
      have := entryVal_ofAbi h1
      unfold EntryId; rw [hp.2.1]; exact this

/-- **The environment calls a function.** C calls the same one, reads
the arguments as `Lc` does and binds the parameters as `Lc` does; the
activations, and the function bodies with their continuations, match.
Where the contract of the pending call (or the top-level caller's)
forbids the call (`C.ContractOK`, which `Lc` checks only at top level),
C's environment breaks its contract instead (`C.Step.envBad`); where C
rejects an argument `Lc` accepts (an invalid `_Bool` value) or, for a
result returned in memory, the destination (`InArgs.mem`: unresolved,
too few writable bytes, misaligned or volatile), it does so too
(`.envWrong`). -/
theorem callIn_step {am : Bool} (hU : Progress.UnitsAt ⟨fl, vo, false, am, mem⟩ (srcL ps)) (hV : ObjsVolOK ps)
    (hl : LowersAt ⟨fl, vo, false, am, mem⟩ (Profiles.retained ps) ps us) (hD : DefsOKAt fl ps)
    {i stk m stk' m' f args ops lo top u fn m₁ m₂ vs σ' m₃ bs}
    (hms : MSAt EM ps us fl i (.wait stk' m') (.wait stk m)) (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.wait stk m))
    (ht : Lc.CallInTarget us m₁ f u fn)
    (hops : m'.EnvOps (E.area log) ops m₁) (hv : Cfg.OfAbiList m₁ fn.abiParams args m₂ vs)
    (hb : BindParams fn.slots (fn.tables.declTy u) (fun _ => none) m₂ fn.params (fn.slotArgs vs) σ' m₃ bs) (hbr : ¬ m₁.EnvMeets lo top) :
    MatchedAt EM ps us ⟨fl, vo, false, am, mem⟩ E log (.wait stk m) (some (.callIn f args ops lo top))
      (.stmt fn.body (.scope bs .stop) { Lc.Act.start u fn vs with slots := σ' } (Lc.recordEv stk' (.callIn f args ops lo top)) m₃) := by
  cases hms with
  | wait hs hdc hm =>
    have hm₁ := memEq_withExt m₁ m.extCalls
    obtain ⟨P, d, body, hP, ht', hf, hok⟩ := callInTarget_lc hl hD hm₁ ht
    have hops' := hm.envOps hops
    by_cases hc : C.ContractOK (srcL ps) E log (m₁.withExt m.extCalls) stk (.callIn f args ops lo top)
    rotate_left
    · -- A callback the pending call's contract, at the calling unit's edition, does not allow.
      exact ⟨_, .envBad (.inr ⟨_, hops', callInShape_c hl hD hm₁ (.inr ⟨u, fn, ht, fits_params hv⟩), .inl hc⟩), .inr (.inl rfl)⟩
    have hcs : (srcL ps).comps u = P.composites := CStep.comps_of_unit (L := srcL ps) hP
    cases hrm : C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty
    · have hok := hok.1 hrm
      rw [hok.slotArgs] at hb
      have hv'' : C.OfAbiList Target.x86_64_linux ((srcL ps).comps u) ((srcL ps).enums u) (m₁.withExt m.extCalls) (body.params.toList.map (·.incoming.ty)) args
          (m₂.withExt m.extCalls) vs ∨ NoReadList (body.params.toList.map (·.incoming.ty)) args := by
        have := ofAbiListAt_lc (tb := (srcL ps).comps u) (te := (srcL ps).enums u) ((CStep.enums_of_unit (L := srcL ps) hP).symm ▸ hok.abi) (hok.marks ▸ hv.ext m.extCalls); simpa [List.map_map] using this
      rcases hv'' with hv' | hno
      rotate_left
      · -- An argument C does not read (a `_Bool` neither 0 nor 1): the environment broke its contract.
        exact ⟨_, .envBad (.inr ⟨_, hops', callInShape_c hl hD hm₁ (.inr ⟨u, fn, ht, fits_params hv⟩), .inr (.inr (.inl ⟨u, d, body, ht',
          fun ⟨_, _, _, h₃⟩ => noReadList_none hno (by
            have h₃ := (h₃.scalar_of_notComp hok.retNotComp).1; rw [hok.incoming_nonAtomic] at h₃; exact h₃)⟩))⟩),
          .inr (.inl rfl)⟩
      obtain ⟨a', hb', hA, hbody⟩ := actR_entry (us := us) hP hf hok.entry (C.retInMem_of_notComp hok.retNotComp) (entryIds hok.entry.params hv') (hb.ext m.extCalls)
      -- C enters `entrySrc body`: the body (`callIn`) or `volEntry body` (`callInVol`).
      have hst := entrySrc_cases (P := fun s => C.Step (srcL ps) E log _ _ (.stmt s _ _ _ _))
        (fun hvp => C.Step.callIn (L := srcL ps) (E := E) (log := log) hc ht' (hok.covered_src hP (callInTarget_variadic ht')) hops'
          (.of_notComp hok.retNotComp (by rw [hok.incoming_nonAtomic]; exact hv')) hvp hb' (fun h => hbr ((envMeets_withExt _ _ _ _).1 h)))
        (fun hvp => C.Step.callInVol (L := srcL ps) (E := E) (log := log) hc ht' (hok.covered_src hP (callInTarget_variadic ht')) hops'
          (.of_notComp hok.retNotComp (by rw [hok.incoming_nonAtomic]; exact hv')) hvp hb' (fun h => hbr ((envMeets_withExt _ _ _ _).1 h)))
      obtain ⟨-, -, -, -, n, hS⟩ := func_inv hf (C.retInMem_of_notComp hok.retNotComp)
      replace hS := hS.src
      refine ⟨_, hst, .inr (.inr ⟨meas fn.body (.scope bs .stop), .stmt (X := funcCtx Target.x86_64_linux P body) hA
        (by rw [hbody]) (by rw [hbody]; rfl) (.run hS (LowKAt.endBlock (K := .stop) (.stop rfl rfl)) (by simp [cfg, kflat]) (memEq_withExt _ _)) (Nat.le_refl _)
        (hs.recordEv _) ((hdc _).recordEv _), ?_⟩)⟩
      exact InvAt.step hU hV hst hinv (fun m₄ h₄ => by
        cases h₄
        exact objPos_bindParams hb' (by rw [show (srcL ps).enums (C.Act.start u d body).unit = P.enums by simp [C.Linked.enums, C.Act.start, hP]]; exact hok.pos) (objPos_ofAbiList hv' (objPos_envOps hops' (wait_objPos hinv))))
    · -- A result returned in memory (`Lower.funcMem`): C reads the
      -- result object's address as `Lc` does, into `resTemp`, checks the
      -- object and binds the parameters.
      have hok := hok.2 hrm
      rw [Lc.Func.slotArgs, hok.entry.res.1, slotArgs_some] at hb
      obtain ⟨c, hcc⟩ := C.comp_of_retInMem hrm
      have hrm' : C.retInMem (srcL ps).target ((srcL ps).comps u) ((srcL ps).enums u) d.type.ret.ty = true := by rw [hcs]; exact hrm
      have hvE := hv.ext m.extCalls
      rw [hok.marks] at hvE
      cases hvE with
      | @cons _ m₀ _ _ _ a args' v vs' h0 htl =>
        obtain ⟨p, rfl, h0c⟩ := ofAbi_resPtr_lc (T := Target.x86_64_linux) (cs := (srcL ps).comps u)
          (es := (srcL ps).enums u) hcc h0
        have hwC : C.MInv (m₁.withExt m.extCalls) := (CStep.envOps_pres hops' (minv_of_sinv hinv.1 rfl)).1
        have hpC : ObjPos (m₁.withExt m.extCalls) := objPos_envOps hops' (wait_objPos hinv)
        have hsh : C.CallInShape (srcL ps) (m₁.withExt m.extCalls) f (a :: args') :=
          callInShape_c hl hD hm₁ (.inr ⟨u, fn, ht, fits_params hv⟩)
        rcases ofAbiListAt_lc (tb := (srcL ps).comps u) (te := (srcL ps).enums u) ((CStep.enums_of_unit (L := srcL ps) hP).symm ▸ hok.abi) htl with htl' | hno
        rotate_left
        · -- An argument C does not read: the environment broke its contract.
          refine ⟨_, .envBad (.inr ⟨_, hops', hsh, .inr (.inr (.inl ⟨u, d, body, ht', fun ⟨_, _, _, h₃⟩ => ?_⟩))⟩), .inr (.inl rfl)⟩
          cases h₃ with
          | scalar h _ => rw [hrm'] at h; cases h
          | mem _ _ _ _ _ _ _ _ hl₃ =>
            rw [hok.incoming_nonAtomic] at hl₃; exact noReadList_none hno hl₃
        by_cases hdst : ∃ n al b off blk, C.objSize (srcL ps).target ((srcL ps).comps u) ((srcL ps).enums u) d.type.ret.ty = some n ∧
            C.objAlign (srcL ps).target ((srcL ps).comps u) ((srcL ps).enums u) d.type.ret.ty = some al ∧
            C.Mem.Resolve m₀ (m₀.norm p) n al b off ∧ m₀.blocks b = some blk ∧ blk.WritableBytes off n ∧
            ¬ blk.VolBits off n (fun _ => 255)
        rotate_left
        · -- No object to return the result in: the environment broke its contract.
          refine ⟨_, .envBad (.inr ⟨_, hops', hsh, .inr (.inr (.inl ⟨u, d, body, ht', fun ⟨_, _, _, h₃⟩ => ?_⟩))⟩), .inr (.inl rfl)⟩
          cases h₃ with
          | scalar h _ => rw [hrm'] at h; cases h
          | mem _ ha h1 h2 h3 h4 h5 h6 _ =>
            obtain ⟨rfl, rfl⟩ := ofAbi_resPtr_det hcc hwC hpC h0 ha
            exact hdst ⟨_, _, _, _, _, h1, h2, h3, h4, h5, h6⟩
        obtain ⟨n, al, b, off, blk, h1, h2, h3, h4, h5, h6⟩ := hdst
        have hin : C.InArgs (srcL ps) (m₁.withExt m.extCalls) u d body (a :: args') (m₂.withExt m.extCalls) vs' (some p) :=
          .mem hrm' h0c h1 h2 h3 h4 h5 h6 (by rw [hok.incoming_nonAtomic]; exact htl')
        obtain ⟨a', hb', hA, hbody, -⟩ :=
          actR_entry_mem (us := us) hP hf hok.entry hrm (entryIds hok.entry.params htl') (hb.ext m.extCalls)
        have hst := entrySrc_cases (P := fun s => C.Step (srcL ps) E log _ _ (.stmt s _ _ _ _))
          (fun hvp => C.Step.callIn (L := srcL ps) (E := E) (log := log) hc ht' (hok.covered_src hP) hops' hin hvp hb'
            (fun h => hbr ((envMeets_withExt _ _ _ _).1 h)))
          (fun hvp => C.Step.callInVol (L := srcL ps) (E := E) (log := log) hc ht' (hok.covered_src hP) hops' hin hvp hb'
            (fun h => hbr ((envMeets_withExt _ _ _ _).1 h)))
        obtain ⟨-, n, hS⟩ := hok.entry.res
        replace hS := hS.src
        refine ⟨_, hst, .inr (.inr ⟨meas fn.body (.scope bs .stop), .stmt (X := funcCtx Target.x86_64_linux P body) hA
          (by rw [hbody]) (by rw [hbody]; rfl) (.run hS (LowKAt.endBlock (K := .stop) (.stop rfl rfl)) (by simp [cfg, kflat]) (memEq_withExt _ _)) (Nat.le_refl _)
          (hs.recordEv _) ((hdc _).recordEv _), ?_⟩)⟩
        exact InvAt.step hU hV hst hinv (fun m₄ h₄ => by
          cases h₄
          exact objPos_bindParams hb' (by rw [show (srcL ps).enums (C.Act.startIn u d body (some p)).unit = P.enums by simp [C.Linked.enums, C.Act.startIn, C.Act.start, hP]]; exact hok.pos) (objPos_inArgs hin hpC))

/-- A callback whose parameters cannot be placed,
in `Lc`, cannot be in C either (`.wrong`); or C's environment breaks its
contract (`C.ContractOK`) or passes an argument C cannot decode, or, for
a result returned in memory, a destination C rejects (unresolved, too
few writable bytes, misaligned or volatile). -/
theorem callInUB_step {am mem : Bool} (hl : LowersAt ⟨fl, vo, false, am, mem⟩ (Profiles.retained ps) ps us) (hD : DefsOKAt fl ps)
    {i stk m stk' m' f args ops lo top u fn m₁ m₂ vs}
    (hms : MSAt EM ps us fl i (.wait stk' m') (.wait stk m)) (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.wait stk m))
    (ht : Lc.CallInTarget us m₁ f u fn)
    (hops : m'.EnvOps (E.area log) ops m₁) (hv : Cfg.OfAbiList m₁ fn.abiParams args m₂ vs)
    (hno : ¬ ∃ σ' m₃ bs, BindParams fn.slots (fn.tables.declTy u) (fun _ => none) m₂ fn.params (fn.slotArgs vs) σ' m₃ bs) (hbr : ¬ m₁.EnvMeets lo top) :
    MatchedAt EM ps us ⟨fl, vo, false, am, mem⟩ E log (.wait stk m) (some (.callIn f args ops lo top)) .wrong := by
  cases hms with
  | wait hs hdc hm =>
    have hm₁ := memEq_withExt m₁ m.extCalls
    obtain ⟨P, d, body, hP, ht', hf, hok⟩ := callInTarget_lc hl hD hm₁ ht
    have hops' := hm.envOps hops
    by_cases hc : C.ContractOK (srcL ps) E log (m₁.withExt m.extCalls) stk (.callIn f args ops lo top)
    rotate_left
    · -- A callback the pending call's contract, at the calling unit's edition, does not allow.
      exact ⟨_, .envBad (.inr ⟨_, hops', callInShape_c hl hD hm₁ (.inr ⟨u, fn, ht, fits_params hv⟩), .inl hc⟩), .inr (.inl rfl)⟩
    have hcs : (srcL ps).comps u = P.composites := CStep.comps_of_unit (L := srcL ps) hP
    cases hrm : C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty
    · have hok := hok.1 hrm
      rw [hok.slotArgs] at hno
      have hv'' : C.OfAbiList Target.x86_64_linux ((srcL ps).comps u) ((srcL ps).enums u) (m₁.withExt m.extCalls) (body.params.toList.map (·.incoming.ty)) args
          (m₂.withExt m.extCalls) vs ∨ NoReadList (body.params.toList.map (·.incoming.ty)) args := by
        have := ofAbiListAt_lc (tb := (srcL ps).comps u) (te := (srcL ps).enums u) ((CStep.enums_of_unit (L := srcL ps) hP).symm ▸ hok.abi) (hok.marks ▸ hv.ext m.extCalls); simpa [List.map_map] using this
      rcases hv'' with hv' | hno
      rotate_left
      · exact ⟨_, .envBad (.inr ⟨_, hops', callInShape_c hl hD hm₁ (.inr ⟨u, fn, ht, fits_params hv⟩), .inr (.inr (.inl ⟨u, d, body, ht',
          fun ⟨_, _, _, h₃⟩ => noReadList_none hno (by
            have h₃ := (h₃.scalar_of_notComp hok.retNotComp).1; rw [hok.incoming_nonAtomic] at h₃; exact h₃)⟩))⟩),
          .inr (.inl rfl)⟩
      refine ⟨_, .callInUB (L := srcL ps) hc ht' (hok.covered_src hP (callInTarget_variadic ht')) hops'
        (.of_notComp hok.retNotComp (by rw [hok.incoming_nonAtomic]; exact hv')) ?_ (fun h => hbr ((envMeets_withExt _ _ _ _).1 h)), .inl rfl⟩
      rintro ⟨a', m₃, bs, hb⟩
      rw [C.Act.startIn_none] at hb
      have hcs : (srcL ps).comps (C.Act.start u d body).unit = P.composites := by simp [C.Linked.comps, C.Act.start, hP]
      have hes : (srcL ps).enums (C.Act.start u d body).unit = P.enums := by simp [C.Linked.enums, C.Act.start, hP]
      obtain ⟨σ', hb'⟩ := bindParams_c (σ := fun _ => none) hb (fun t => declTy_of_func hP hf t) (by rw [hcs, hes]; exact hok.entry.params)
        (entryIds hok.entry.params hv')
      exact hno ⟨σ', m₃.withExt m₂.extCalls, bs, by simpa using hb'.ext m₂.extCalls⟩
    · -- A result returned in memory: once C has decoded the arguments
      -- and accepted the destination, from the same decoded memory and
      -- values C binds the parameters exactly when `Lc` does.
      have hok := hok.2 hrm
      rw [Lc.Func.slotArgs, hok.entry.res.1, slotArgs_some] at hno
      obtain ⟨c, hcc⟩ := C.comp_of_retInMem hrm
      have hrm' : C.retInMem (srcL ps).target ((srcL ps).comps u) ((srcL ps).enums u) d.type.ret.ty = true := by rw [hcs]; exact hrm
      have hvE := hv.ext m.extCalls
      rw [hok.marks] at hvE
      cases hvE with
      | @cons _ m₀ _ _ _ a args' v vs' h0 htl =>
        obtain ⟨p, rfl, h0c⟩ := ofAbi_resPtr_lc (T := Target.x86_64_linux) (cs := (srcL ps).comps u)
          (es := (srcL ps).enums u) hcc h0
        have hwC : C.MInv (m₁.withExt m.extCalls) := (CStep.envOps_pres hops' (minv_of_sinv hinv.1 rfl)).1
        have hpC : ObjPos (m₁.withExt m.extCalls) := objPos_envOps hops' (wait_objPos hinv)
        have hsh : C.CallInShape (srcL ps) (m₁.withExt m.extCalls) f (a :: args') :=
          callInShape_c hl hD hm₁ (.inr ⟨u, fn, ht, fits_params hv⟩)
        rcases ofAbiListAt_lc (tb := (srcL ps).comps u) (te := (srcL ps).enums u) ((CStep.enums_of_unit (L := srcL ps) hP).symm ▸ hok.abi) htl with htl' | hnr
        rotate_left
        · refine ⟨_, .envBad (.inr ⟨_, hops', hsh, .inr (.inr (.inl ⟨u, d, body, ht', fun ⟨_, _, _, h₃⟩ => ?_⟩))⟩), .inr (.inl rfl)⟩
          cases h₃ with
          | scalar h _ => rw [hrm'] at h; cases h
          | mem _ _ _ _ _ _ _ _ hl₃ =>
            rw [hok.incoming_nonAtomic] at hl₃; exact noReadList_none hnr hl₃
        by_cases hdst : ∃ n al b off blk, C.objSize (srcL ps).target ((srcL ps).comps u) ((srcL ps).enums u) d.type.ret.ty = some n ∧
            C.objAlign (srcL ps).target ((srcL ps).comps u) ((srcL ps).enums u) d.type.ret.ty = some al ∧
            C.Mem.Resolve m₀ (m₀.norm p) n al b off ∧ m₀.blocks b = some blk ∧ blk.WritableBytes off n ∧
            ¬ blk.VolBits off n (fun _ => 255)
        rotate_left
        · refine ⟨_, .envBad (.inr ⟨_, hops', hsh, .inr (.inr (.inl ⟨u, d, body, ht', fun ⟨_, _, _, h₃⟩ => ?_⟩))⟩), .inr (.inl rfl)⟩
          cases h₃ with
          | scalar h _ => rw [hrm'] at h; cases h
          | mem _ ha h1 h2 h3 h4 h5 h6 _ =>
            obtain ⟨rfl, rfl⟩ := ofAbi_resPtr_det hcc hwC hpC h0 ha
            exact hdst ⟨_, _, _, _, _, h1, h2, h3, h4, h5, h6⟩
        obtain ⟨n, al, b, off, blk, h1, h2, h3, h4, h5, h6⟩ := hdst
        have hin : C.InArgs (srcL ps) (m₁.withExt m.extCalls) u d body (a :: args') (m₂.withExt m.extCalls) vs' (some p) :=
          .mem hrm' h0c h1 h2 h3 h4 h5 h6 (by rw [hok.incoming_nonAtomic]; exact htl')
        refine ⟨_, .callInUB (L := srcL ps) hc ht' (hok.covered_src hP) hops' hin ?_
          (fun h => hbr ((envMeets_withExt _ _ _ _).1 h)), .inl rfl⟩
        rintro ⟨a', m₃, bs, hb⟩
        obtain ⟨σ', hb'⟩ := bindParams_mem_c hP hf hok.entry (entryIds hok.entry.params htl') hb
        exact hno ⟨σ', m₃.withExt m₂.extCalls, bs, by simpa using hb'.ext m₂.extCalls⟩

/-- **The environment's steps.** Every step of a matching `Lc` state in
which the environment has control is matched. -/
theorem wait_step {am : Bool} (hU : Progress.UnitsAt ⟨fl, vo, false, am, mem⟩ (srcL ps)) (hV : ObjsVolOK ps)
    (hl : LowersAt ⟨fl, vo, false, am, mem⟩ (Profiles.retained ps) ps us) (hD : DefsOKAt fl ps)
    (hres : ResumesExt EM) {i stk m stk' m' l t'}
    (hms : MSAt EM ps us fl i (.wait stk' m') (.wait stk m)) (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.wait stk m))
    (hlr : LcRes (.wait stk' m'))
    (h : Lc.Step us E log (.wait stk' m') l t') : MatchedAt EM ps us ⟨fl, vo, false, am, mem⟩ E log (.wait stk m) l t' := by
  cases h with
  | extRet hops hv hbr => exact extRet_step hU hV hres hms hinv hlr hops hv hbr
  | callIn _ ht hops hv hb hbr => exact callIn_step hU hV hl hD hms hinv ht hops hv hb hbr
  | callInUB _ ht hops hv hno hbr => exact callInUB_step hl hD hms hinv ht hops hv hno hbr
  | exit_ _ hops => exact exit_step hU hV hms hinv hops
  | abort _ hops => exact abort_step hU hV hms hinv hops
  | envIdle => exact envIdle_step hms hinv
  | envStep hops => exact envStep_step hU hV hms hinv hops
  | envBad hv => exact envBad_step hl hD hms hv

end VerifiedCC.Proof.Lower
