/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Unit

/-!
# The entry of a function with volatile parameters

A function with a volatile parameter is entered at `C.volEntry`
(`C.CallStep.internalVol`, `C.CallStep.internalVa`, `C.Step.callInVol`):
the volatile parameters' initialisations from their bindings
(`C.paramRead`), then the body. Its facts:

- it is typed at `vol := true` when the function is (`volEntry_typed`);
- its initialisations declare, label and jump to nothing, so its block
  variables, `goto` targets, labels, `case` ranges and jumps are the
  body's (`blockVars_volEntry` and the rest), and it references only
  the body's symbols (`stmtRefs_volEntry`);
- its initialisations name only parameters, so it is scoped in the
  parameters whenever the body is (`scS_volEntry`), the body's own
  block-scope locals staying in their blocks' scope.

`entryS` is the statement a definition is entered at, either way, and
`entryS_facts` collects what its statement invariant reads. `GoodSAt`
(`enter_fun`) reads the typing, the scoping, the block variables, the
references (at the unit's level, `usedSyms`) and the `goto` targets,
which it checks against the labels of the original body. `JInv.step_gr`
reads the jumps (`fun_jumpsE`, `fun_jumpsV`, from `jumps_volEntry`). The
`case` ranges and the lowering's labels are for Lower's `entryStmt_succ`.

Owner: lane A.
-/

namespace VerifiedCC.Proof.Progress

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Frontend

/-- The statement a definition runs on entry, as C's calls choose it:
`C.volEntry` for a function with a volatile parameter, else its body. -/
def entryS (body : FunctionBody) : Stmt := if hasVolParam body then volEntry body else body.body

theorem entryS_of_noVol {body : FunctionBody} (h : hasVolParam body = false) : entryS body = body.body := by
  simp [entryS, h]

theorem entryS_of_vol {body : FunctionBody} (h : hasVolParam body = true) : entryS body = volEntry body := by
  simp [entryS, h]

/-- The volatile parameters' initialisations of `C.volEntry`. -/
def volInits (body : FunctionBody) : List Stmt :=
  body.params.toList.filterMap fun p =>
    if p.var.type.quals.volatile then some (.init p.var.name #[.store #[] (paramRead p)]) else none

theorem volEntry_block (body : FunctionBody) : volEntry body = .block #[] ⟨volInits body ++ [body.body]⟩ := by
  simp [volEntry, volInits]

theorem volInits_init {body : FunctionBody} {x : Stmt} (h : x ∈ volInits body) : ∃ n st, x = .init n st := by
  simp only [volInits, List.mem_filterMap] at h
  obtain ⟨p, -, hp⟩ := h
  split at hp <;> cases hp
  exact ⟨_, _, rfl⟩

/-! ### Labels, block variables, jumps and references -/

section
variable (s : Ast.Stmt)

theorem blockVarsList_inits : ∀ xs : List Ast.Stmt, (∀ x ∈ xs, ∃ n st, x = .init n st) →
    Typed.blockVarsList (xs ++ [s]) = Typed.blockVars s
  | [], _ => by simp [Typed.blockVarsList]
  | x :: xs, h => by
    obtain ⟨n, st, rfl⟩ := h x (by simp)
    simp only [List.cons_append, Typed.blockVarsList, Typed.blockVars,
      blockVarsList_inits xs (fun y hy => h y (by simp [hy])), List.nil_append]

theorem gotoNamesList_inits : ∀ xs : List Ast.Stmt, (∀ x ∈ xs, ∃ n st, x = .init n st) →
    Typed.gotoNamesList (xs ++ [s]) = Typed.gotoNames s
  | [], _ => by simp [Typed.gotoNamesList]
  | x :: xs, h => by
    obtain ⟨n, st, rfl⟩ := h x (by simp)
    simp only [List.cons_append, Typed.gotoNamesList, Typed.gotoNames,
      gotoNamesList_inits xs (fun y hy => h y (by simp [hy])), List.nil_append]

theorem labelNamesList_inits : ∀ xs : List Ast.Stmt, (∀ x ∈ xs, ∃ n st, x = .init n st) →
    Typed.labelNamesList (xs ++ [s]) = Typed.labelNames s
  | [], _ => by simp [Typed.labelNamesList]
  | x :: xs, h => by
    obtain ⟨n, st, rfl⟩ := h x (by simp)
    simp only [List.cons_append, Typed.labelNamesList, Typed.labelNames,
      labelNamesList_inits xs (fun y hy => h y (by simp [hy])), List.nil_append]

theorem caseRangesList_inits : ∀ xs : List Ast.Stmt, (∀ x ∈ xs, ∃ n st, x = .init n st) →
    Typed.caseRangesList (xs ++ [s]) = Typed.caseRanges s
  | [], _ => by simp [Typed.caseRangesList]
  | x :: xs, h => by
    obtain ⟨n, st, rfl⟩ := h x (by simp)
    simp only [List.cons_append, Typed.caseRangesList, Typed.caseRanges,
      caseRangesList_inits xs (fun y hy => h y (by simp [hy])), List.nil_append]

theorem jumpsList_inits (brk cont : Bool) : ∀ xs : List Ast.Stmt, (∀ x ∈ xs, ∃ n st, x = .init n st) →
    Typed.jumpsList brk cont (xs ++ [s]) = Typed.jumps brk cont s
  | [], _ => by simp [Typed.jumpsList]
  | x :: xs, h => by
    obtain ⟨n, st, rfl⟩ := h x (by simp)
    simp only [List.cons_append, Typed.jumpsList, Typed.jumps,
      jumpsList_inits brk cont xs (fun y hy => h y (by simp [hy])), Bool.true_and]
end


variable (body : FunctionBody)

theorem blockVars_volEntry : Typed.blockVars (volEntry body) = Typed.blockVars body.body := by
  rw [volEntry_block]; exact blockVarsList_inits _ _ fun _ => volInits_init

theorem gotoNames_volEntry : Typed.gotoNames (volEntry body) = Typed.gotoNames body.body := by
  rw [volEntry_block]; exact gotoNamesList_inits _ _ fun _ => volInits_init

theorem labelNames_volEntry : Typed.labelNames (volEntry body) = Typed.labelNames body.body := by
  rw [volEntry_block]; exact labelNamesList_inits _ _ fun _ => volInits_init

theorem caseRanges_volEntry : Typed.caseRanges (volEntry body) = Typed.caseRanges body.body := by
  rw [volEntry_block]; exact caseRangesList_inits _ _ fun _ => volInits_init

theorem jumps_volEntry (brk cont : Bool) :
    Typed.jumps brk cont (volEntry body) = Typed.jumps brk cont body.body := by
  rw [volEntry_block]; exact jumpsList_inits _ brk cont _ fun _ => volInits_init

/-- `C.volEntry`'s initialisations read locals only: its references are
the body's. -/
theorem stmtRefs_volEntry (b : FunctionBody) : ∀ x ∈ C.stmtRefs (C.volEntry b), x ∈ C.stmtRefs b.body := by
  have key : ∀ xs : List Ast.Stmt, (∀ y ∈ xs, C.stmtRefs y = []) →
      C.stmtListRefs (xs ++ [b.body]) = C.stmtRefs b.body := by
    intro xs hxs
    induction xs with
    | nil => simp [C.stmtListRefs]
    | cons y ys ih => simp [C.stmtListRefs, hxs y (by simp), ih (fun z hz => hxs z (by simp [hz]))]
  rw [volEntry_block]
  simp only [C.stmtRefs, C.stmtArrRefs]
  rw [key]
  · exact fun _ h => h
  · intro y hy
    simp only [volInits, List.mem_filterMap] at hy
    obtain ⟨p, -, hp⟩ := hy
    split at hp <;> cases hp
    rfl


theorem scSL_inits {es : Array EnumInfo} {B : List String} {s : Stmt} :
    ∀ xs : List Stmt, (∀ x ∈ xs, scS es B x = true ∧ Typed.vlaAllocs x = []) → scS es B s = true → scSL es B (xs ++ [s]) = true
  | [], _, h => by simp [scSL, h]
  | x :: xs, hx, h => by
    obtain ⟨h₁, h₂⟩ := hx x (by simp)
    rw [List.cons_append, scSL, h₁, h₂, List.nil_append, scSL_inits xs (fun y hy => hx y (by simp [hy])) h]; rfl

/-- **`C.volEntry` is scoped in the parameters when the body is**: its
generated initialisations name only parameters, and the body keeps its
own scoping (its block-scope locals in their blocks). -/
theorem scS_volEntry {es : Array EnumInfo} {body : FunctionBody} (h : scS es (pnames body) body.body = true) :
    scS es (pnames body) (volEntry body) = true := by
  rw [volEntry_block]
  simp only [scS, scSs, List.nil_append]
  refine scSL_inits _ (fun x hx => ?_) h
  simp only [volInits, List.mem_filterMap] at hx
  obtain ⟨p, hp, hx⟩ := hx
  split at hx <;> cases hx
  have hn : p.var.name ∈ pnames body := List.mem_map_of_mem hp
  simp [scS, scStep, paramRead, scE, scN, convOk, Typed.intConv, hn, Typed.vlaAllocs]

/-! ### Typing -/

/-- The qualifiers `sliceV?` admits are among `sliceQualsAt true`'s. -/
theorem sliceQualsAt_true_ofP {b : Bool} {q : Quals} (h : Slice.sliceQualsAt b q = true) :
    Slice.sliceQualsAt true q = true := by
  cases b <;> simp_all [Slice.sliceQualsAt]


theorem find?_name_of_nodup {v : LocalVar} :
    ∀ {l : List LocalVar}, (l.map (·.name)).Nodup → v ∈ l → l.find? (·.name == v.name) = some v
  | [], _, hv => nomatch hv
  | w :: l, hn, hv => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.1 hv with rfl | hv
    · simp
    · have hne : (w.name == v.name) = false := by
        simp only [beq_eq_false_iff_ne]; rintro h; exact hn.1 ⟨v, hv, h.symm⟩
      simp only [List.find?_cons, hne]; exact find?_name_of_nodup hn.2 hv

theorem stmtList_append {X : Typed.Ctx} {ret : QualType} {fl vl vo am bf mo : Bool} :
    ∀ {a b : List Stmt}, Typed.stmtList X ret (a ++ b) fl vl vo am bf mo = (Typed.stmtList X ret a fl vl vo am bf mo && Typed.stmtList X ret b fl vl vo am bf mo)
  | [], _ => by simp [Typed.stmtList]
  | s :: a, b => by
    simp only [List.cons_append, Typed.stmtList, stmtList_append (a := a), Bool.and_assoc]

theorem sigTyOk_true_isSome {es : Array EnumInfo} {q : QualType} (h : Typed.sigTyOk es q true = true) :
    (Slice.QualType.sliceV? es q).isSome = true := by
  simpa only [Typed.sigTyOk] using h

/-- The facts of `Typed.func` at `vol := true` that the entry of a
function with volatile parameters (`C.volEntry`) reads. -/
theorem func_volFacts {T : Target} {P : Program} {f : FunctionDecl} {b : FunctionBody} {fl am mem bf : Bool}
    (h : Typed.func T P f b fl false true am bf mem = true) :
    ((b.params.toList.map (·.var) ++ b.locals.toList).map (·.name)).Nodup ∧
      (∀ v ∈ b.params.toList.map (·.var) ++ b.locals.toList, (C.objSize T P.composites P.enums v.type.ty).isSome = true) ∧
      ∀ p ∈ b.params.toList, (Slice.QualType.sliceV? P.enums p.var.type).isSome = true ∨ (Slice.QualType.flt? p.var.type).isSome = true := by
  cases fl <;> simp only [Typed.func, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  · exact ⟨h.1.1.1.1.1.1.1.1.1.2, fun v hv => (h.1.1.1.1.1.1.1.1.2 v hv).1.1, fun p hp => .inl (sigTyOk_true_isSome (h.1.1.1.1.1.1.1.2 p hp))⟩
  · exact ⟨h.1.1.1.1.1.1.1.1.1.1.2, fun v hv => (h.1.1.1.1.1.1.1.1.1.2 v hv).1.1, fun p hp => (h.1.1.1.1.1.1.1.1.2 p hp).imp_left sigTyOk_true_isSome⟩

theorem flt?_volatile {q : QualType} (h : q.quals.volatile = true) : Slice.QualType.flt? q = none := by
  obtain ⟨t, qs, w⟩ := q
  simp only [QualType.quals] at h
  unfold Slice.QualType.flt?
  split <;> simp_all [Slice.sliceQuals]

theorem stmtList_of_forall {X : Typed.Ctx} {ret : QualType} {fl vl vo am bf mo : Bool} :
    ∀ {l : List Stmt}, (∀ s ∈ l, Typed.stmt X ret s fl vl vo am bf mo = true) → Typed.stmtList X ret l fl vl vo am bf mo = true
  | [], _ => by simp [Typed.stmtList]
  | s :: l, h => by
    simp only [Typed.stmtList, Bool.and_eq_true]
    exact ⟨h s (by simp), stmtList_of_forall fun s' hs' => h s' (List.mem_cons_of_mem _ hs')⟩

/-- A volatile parameter's read on entry (`C.paramRead`) is typed at
`vol := true`, of the parameter's slice type, and not floating. -/
theorem paramRead_typed {X : Typed.Ctx} {fl am bf : Bool} {p : Param} {τ : Slice.Ty}
    (hx : X.varTy p.var.name = some p.var.type) (hs : Slice.QualType.sliceV? X.P.enums p.var.type = some τ) :
    Typed.expr X (C.paramRead p) fl false true am bf = true ∧ Typed.tyOf X.P.enums (C.paramRead p) true = some τ ∧
      Slice.QualType.flt? (C.paramRead p).ty = none := by
  obtain ⟨t, qs, w, hq, ht⟩ := sliceV_tyP hs
  have hqs : Slice.sliceQualsAt true qs = true := by
    have h' := hs; rw [hq] at h'; simp only [Slice.QualType.sliceV?] at h'
    split at h'
    · exact sliceQualsAt_true_ofP ‹_›
    · cases h'
  obtain ⟨⟨x, src, ty, rest⟩, inc⟩ := p
  simp only at hq hx; subst hq
  simp only [Slice.sliceQualsAt, Bool.true_or, Bool.true_and, Bool.and_eq_true] at hqs
  rcases ctype_sliceVP ht with ⟨k, -, (rfl | ⟨e, rfl, he⟩), rfl⟩ | ⟨q', τ', rfl, rfl⟩ <;>
    cases fl <;> cases am <;> cases bf <;> simp_all [C.paramRead, Typed.expr, Typed.node', Typed.lvalue, Typed.isScalar, Typed.tyOf,
      Slice.QualType.sliceV?, Slice.sliceQualsAt, Typed.fltNode, Typed.isFlt, Typed.fltOf, Slice.QualType.flt?,
      QualType.ty, QualType.quals, QualType.written, Expr.ty]

/-- **The entry of a function with volatile parameters** (`C.volEntry`:
each volatile parameter's initialisation from its binding, then the body)
is typed at `vol := true` when the function is. -/
theorem volEntry_typed {P : Program} {f : FunctionDecl} {b : FunctionBody} {fl am mem bf : Bool}
    (h : Typed.func Target.x86_64_linux P f b fl false true am bf mem = true) :
    Typed.stmt { T := Target.x86_64_linux, P, vars := b.params.toList.map (·.var) ++ b.locals.toList } f.type.ret
      (C.volEntry b) fl false true am bf mem = true := by
  have hb : Typed.stmt { T := Target.x86_64_linux, P, vars := b.params.toList.map (·.var) ++ b.locals.toList }
      f.type.ret b.body fl false true am bf mem = true := by
    cases fl <;> simp only [Typed.func, Bool.and_eq_true] at h <;> exact h.1.1.1.2
  obtain ⟨hn, hsz, hp⟩ := func_volFacts h
  unfold C.volEntry
  simp only [Typed.stmt, List.all_nil, Bool.true_and]
  rw [show ∀ (l : List Stmt) (s : Stmt), l.toArray.push s = (l ++ [s]).toArray from fun l s => by simp]
  simp only [Typed.stmts, stmtList_append, Bool.and_eq_true]
  refine ⟨stmtList_of_forall fun s hs => ?_, by simp only [Typed.stmtList, hb, Bool.and_true]⟩
  obtain ⟨p, hpm, hps⟩ := List.mem_filterMap.1 hs
  split at hps
  · rename_i hv
    cases hps
    have hmem : p.var ∈ b.params.toList.map (·.var) ++ b.locals.toList :=
      List.mem_append_left _ (List.mem_map_of_mem hpm)
    have hx : Typed.Ctx.varTy { T := Target.x86_64_linux, P, vars := b.params.toList.map (·.var) ++ b.locals.toList }
        p.var.name = some p.var.type := by
      simp only [Typed.Ctx.varTy, find?_name_of_nodup hn hmem, Option.map_some]
    have hsv : (Slice.QualType.sliceV? P.enums p.var.type).isSome = true := by
      rcases hp p hpm with h' | h'
      · exact h'
      · rw [flt?_volatile hv] at h'; cases h'
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hsv
    obtain ⟨hte, hty, hfl⟩ := paramRead_typed (fl := fl) (am := am) (bf := bf) hx hτ
    obtain ⟨t, qs, w, hq, ht⟩ := sliceV_tyP hτ
    have hhc : C.holdsComp p.var.type.ty = false := by
      rw [hq]; rcases ctype_sliceVP ht with ⟨k, -, (rfl | ⟨e, rfl, -⟩), -⟩ | ⟨q', -, rfl, -⟩ <;> rfl
    obtain ⟨N, hN⟩ := Option.isSome_iff_exists.1 (hsz _ hmem)
    have hty' : Slice.QualType.sliceV? P.enums (C.paramRead p).ty = some τ := hty
    -- A parameter of a slice type is no `_Atomic` type: its non-atomic
    -- view (`Typed.atomView`) is itself.
    have hab : Typed.atomBase p.var.type = p.var.type := by
      rw [hq]; rcases ctype_sliceVP ht with ⟨k, -, (rfl | ⟨e, rfl, -⟩), -⟩ | ⟨q', -, rfl, -⟩ <;> rfl
    cases fl <;> cases am <;> cases bf <;>
      simp [Typed.stmt, hx, C.initPre, hhc, Typed.initStep, Typed.atomView, C.subobject, hτ, hte, hty', Typed.fits, hN, hab,
        Typed.sameVal, hfl, flt?_volatile hv, Typed.tyOf, C.inheritsVol, C.volAbove]
  · cases hps


/-! ### The entry statement of a definition -/

/-- **The facts of a definition's entry statement** (`entryS`) that its
statement invariant reads: typed as the body is (at `vol := false` a
typed function has no volatile parameter, `Typed.func_noVolParamAt`, so
its entry is its body), scoped in the parameters, with the body's block
variables, `goto` targets, labels and jumps, and referencing only
symbols the unit uses (`usedSyms P`; `stmtRefs_volEntry` gives the
inclusion in the body's own references). -/
theorem entryS_facts {fl vo am mem bf : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody}
    (facts : DefFactsAt fl vo P d body am mem bf) :
    Typed.stmt { P, vars := body.params.toList.map (·.var) ++ body.locals.toList } d.type.ret (entryS body) fl false vo am bf mem = true ∧
      scS P.enums (pnames body) (entryS body) = true ∧
      Typed.blockVars (entryS body) = Typed.blockVars body.body ∧
      (∀ r ∈ stmtRefs (entryS body), r ∈ usedSyms P) ∧
      Typed.gotoNames (entryS body) = Typed.gotoNames body.body ∧
      Typed.labelNames (entryS body) = Typed.labelNames body.body ∧
      ∀ brk cont, Typed.jumps brk cont (entryS body) = Typed.jumps brk cont body.body := by
  cases hv : hasVolParam body
  · rw [entryS_of_noVol hv]
    exact ⟨(func_facts facts.func).2.2.2, facts.scope, rfl, facts.refs, rfl, rfl, fun _ _ => rfl⟩
  · rw [entryS_of_vol hv]
    refine ⟨?_, scS_volEntry facts.scope, blockVars_volEntry body, fun r hr => facts.refs r (stmtRefs_volEntry body r hr),
      gotoNames_volEntry body, labelNames_volEntry body, jumps_volEntry body⟩
    cases vo
    · have := Typed.func_noVolParamAt facts.func
      rw [hv] at this; cases this
    · exact volEntry_typed facts.func

end VerifiedCC.Proof.Progress
