/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Call1

/-!
# A direct call with pure arguments, any number, up to the call

`f(e₁, …, eₙ)` for a function designator `f` (a variable, decayed:
`FnF`) and pure arguments `eᵢ`, integers that `pureVal` evaluates or
pointers that `ptrVal` does (`argVal`; `PE`, each: `PEs`), as it is
evaluated
(`CallN`), up to the call ready to be made (`readyN`, its arguments the
values of the `eᵢ`, `ArgVals`): every execution from its source reaches
it (`exec_callN`), with the memory unchanged. `Call1` is the case of one
integer argument (`exec_call1` asks its `pureVal`); a call of one pointer
argument, `f(p)`, is `exec_callN`'s.
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

/-- The call `f(e₁, …, eₙ)`. -/
abbrev callNE (r : VarRef) (t : QualType) (lv : SrcPos) (pT : QualType) (lf : SrcPos) (es : Array Ast.Expr)
    (fty : FunType) (gen : Bool) (ty : QualType) (cat : ValueCat) (l : SrcPos) : Ast.Expr :=
  .mk (.call (decayE r t lv pT lf) es fty gen) ty cat l

/-- The call ready to be made: `f`'s block `bf`, the arguments `kas`
evaluated (`ArgVals`). -/
abbrev readyN (r : VarRef) (t : QualType) (lv : SrcPos) (pT : QualType) (lf : SrcPos) (es : Array Ast.Expr)
    (fty : FunType) (gen : Bool) (ty : QualType) (bf : BlockId) (kas : List RExpr) : RExpr :=
  .op (.call (decayE r t lv pT lf) es fty gen) ty (.val (.ptr (.blk bf 0 .whole)) [] :: kas)

/-- **The value of a pure argument**: an integer (`pureVal`) or a
pointer (`ptrVal`). -/
def argVal (X : Ctx) (m : Mem) (e : Ast.Expr) : Option Val :=
  match pureVal X m e with
  | some v => some (.int v)
  | none => (ptrVal X m e).map .ptr

/-- The values of pure arguments, in order (`argVal`, each). -/
def argVals (X : Ctx) (m : Mem) : List Ast.Expr → Option (List Val)
  | [] => some []
  | e :: es => match argVal X m e, argVals X m es with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- The arguments `kas` are the values `vs`, each with a footprint of
reads. -/
inductive ArgVals : List RExpr → List Val → Prop
  | nil : ArgVals [] []
  | cons {fp v kas vs} : Reads fp → ArgVals kas vs → ArgVals (.val v fp :: kas) (v :: vs)

section
variable {X : Ctx} {m m' : Mem} {e : Ast.Expr}

theorem argVal_of_pureVal {v : Int} (h : pureVal X m e = some v) : argVal X m e = some (.int v) := by
  simp [argVal, h]

theorem argVal_of_ptrVal {q : Ptr} (h : ptrVal X m e = some q) : argVal X m e = some (.ptr q) := by
  cases hv : pureVal X m e with
  | none => simp [argVal, hv, h]
  | some v => exact (pureVal_ptrVal hv h).elim

theorem argVal_cases {w : Val} (h : argVal X m e = some w) :
    (∃ v, pureVal X m e = some v ∧ w = .int v) ∨ ∃ q, ptrVal X m e = some q ∧ w = .ptr q := by
  unfold argVal at h
  split at h
  · cases h; exact .inl ⟨_, ‹_›, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h; exact .inr ⟨q, hq, rfl⟩

theorem argVal_good {w : Val} (h : argVal X m e = some w) : Good X m e := by
  rcases argVal_cases h with ⟨v, hv, -⟩ | ⟨q, hq, -⟩
  · exact good_of_pureVal hv
  · exact good_of_ptrVal hq

theorem esz_of_argVal {w : Val} (h : argVal X m e = some w) : esz e = ew e := by
  rcases argVal_cases h with ⟨v, hv, -⟩ | ⟨q, hq, -⟩
  · exact esz_eq_ew (X := X) (m := m) (by simp [hv])
  · exact esz_eq_ew_ptr (X := X) (m := m) (by simp [hq])

theorem argVal_alike (hm : ReadsAlike X m' m) (e : Ast.Expr) : argVal X m' e = argVal X m e := by
  simp only [argVal, pureVal_alike hm e, ptrVal_alike hm e]

theorem argVals_alike (hm : ReadsAlike X m' m) (es : List Ast.Expr) : argVals X m' es = argVals X m es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [argVals, argVal_alike hm e, ih]

/-- **A string literal argument** `"…"` of type `char[n]`, decayed
(`Red.stringLit`, `Red.arrayDecay`; C17 6.4.5p6, 6.3.2.1p3) and converted
to the parameter's pointer type by only adding qualifiers (`addsQuals`:
`char *` to `const char *`, 6.3.2.3p2), as for `printf("hello\n")`: its
value is the start of the literal's block `b`, when that block is one
the decay accepts (`DecayOK`). -/
theorem ptrVal_strArg {s : String} {tA : QualType} {la : SrcPos} {cst₁ fe₁ : Bool} {rp₁ : List ConvKind}
    {td : QualType} {cat₁ : ValueCat} {loc₁ : SrcPos} {cst fe : Bool} {rp : List ConvKind} {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} {q₀ q : QualType} {b : BlockId} {blk : Block}
    (hrt : runtimeArray tA.ty = false) (hsb : X.L.strBlock X.act.unit s = some b) (hblk : m.blocks b = some blk)
    (hok : DecayOK blk (decayExtent X.L X.act m (.mk (.stringLit s) tA .lvalue la)).1
      (decayExtent X.L X.act m (.mk (.stringLit s) tA .lvalue la)).2)
    (htd : td.ty = .pointer q₀) (hty : ty.ty = .pointer q) (hq : addsQuals (.pointer q₀) q = true) :
    ptrVal X m (.mk (.conv .pointerToPointer
      (.mk (.conv .arrayDecay (.mk (.stringLit s) tA .lvalue la) cst₁ fe₁ rp₁) td cat₁ loc₁) cst fe rp) ty cat loc) =
      some (.blk b 0 .whole) := by
  simp only [ptrVal, decayPtr_stringLit hrt hsb hblk hok, Ast.Expr.ty, htd, hty]
  exact castPtr_of_addsQuals _ hq

/-- The value of a string literal argument (`ptrVal_strArg`) as an
argument (`argVal`). -/
theorem argVal_strArg {s : String} {tA : QualType} {la : SrcPos} {cst₁ fe₁ : Bool} {rp₁ : List ConvKind}
    {td : QualType} {cat₁ : ValueCat} {loc₁ : SrcPos} {cst fe : Bool} {rp : List ConvKind} {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} {q₀ q : QualType} {b : BlockId} {blk : Block}
    (hrt : runtimeArray tA.ty = false) (hsb : X.L.strBlock X.act.unit s = some b) (hblk : m.blocks b = some blk)
    (hok : DecayOK blk (decayExtent X.L X.act m (.mk (.stringLit s) tA .lvalue la)).1
      (decayExtent X.L X.act m (.mk (.stringLit s) tA .lvalue la)).2)
    (htd : td.ty = .pointer q₀) (hty : ty.ty = .pointer q) (hq : addsQuals (.pointer q₀) q = true) :
    argVal X m (.mk (.conv .pointerToPointer
      (.mk (.conv .arrayDecay (.mk (.stringLit s) tA .lvalue la) cst₁ fe₁ rp₁) td cat₁ loc₁) cst fe rp) ty cat loc) =
      some (.ptr (.blk b 0 .whole)) :=
  argVal_of_ptrVal (ptrVal_strArg hrt hsb hblk hok htd hty hq)

/-- A pure argument, done, is its value. -/
theorem PE.done_argVal {k : RExpr} (h : PE X m e k) (hd : k.done.isSome) {w : Val} (hv : argVal X m e = some w) :
    ∃ fp, Reads fp ∧ k = .val w fp := by
  rcases argVal_cases hv with ⟨v, hv', rfl⟩ | ⟨q, hq, rfl⟩
  · obtain ⟨v', fp, hv'', hfp, rfl⟩ := h.done_val hd (by simp [hv'])
    rw [hv'] at hv''; cases hv''; exact ⟨fp, hfp, rfl⟩
  · obtain ⟨q', fp, hq', hfp, rfl⟩ := h.done_ptr hd (by simp [hq])
    rw [hq] at hq'; cases hq'; exact ⟨fp, hfp, rfl⟩
end

/-- The values of a sole string literal argument (`argVal_strArg`), as
`exec_callN` asks them for `printf("hello\n")`. -/
theorem argVals_strArg {X : Ctx} {m : Mem} {s : String} {tA : QualType} {la : SrcPos} {cst₁ fe₁ : Bool}
    {rp₁ : List ConvKind} {td : QualType} {cat₁ : ValueCat} {loc₁ : SrcPos} {cst fe : Bool} {rp : List ConvKind}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {q₀ q : QualType} {b : BlockId} {blk : Block}
    (hrt : runtimeArray tA.ty = false) (hsb : X.L.strBlock X.act.unit s = some b) (hblk : m.blocks b = some blk)
    (hok : DecayOK blk (decayExtent X.L X.act m (.mk (.stringLit s) tA .lvalue la)).1
      (decayExtent X.L X.act m (.mk (.stringLit s) tA .lvalue la)).2)
    (htd : td.ty = .pointer q₀) (hty : ty.ty = .pointer q) (hq : addsQuals (.pointer q₀) q = true) :
    argVals X m [.mk (.conv .pointerToPointer
      (.mk (.conv .arrayDecay (.mk (.stringLit s) tA .lvalue la) cst₁ fe₁ rp₁) td cat₁ loc₁) cst fe rp) ty cat loc] =
      some [.ptr (.blk b 0 .whole)] := by
  simp [argVals, argVal_strArg hrt hsb hblk hok htd hty hq]

/-- Each of `kas` is the corresponding one of `es` partly evaluated. -/
inductive PEs (X : Ctx) (m : Mem) : List Ast.Expr → List RExpr → Prop
  | nil : PEs X m [] []
  | cons {e es k ks} : PE X m e k → PEs X m es ks → PEs X m (e :: es) (k :: ks)

/-! ### Lists of operands -/

theorem heldRead_call {f : Ast.Expr} {args : Array Ast.Expr} {fty : FunType} {gen : Bool} (kids : List RExpr) :
    heldRead (.call f args fty gen) kids = false := by
  unfold heldRead; split <;> simp [compoundLhs]

theorem plug_op {nd : ExprNode} {ty : QualType} {kids : List RExpr} {r₀ x r' : RExpr}
    (h : Plug (.op nd ty kids) r₀ x r') :
    (r₀ = .op nd ty kids ∧ r' = x) ∨ ∃ i k k', kids[i]? = some k ∧ Plug k r₀ x k' ∧ r' = .op nd ty (kids.set i k') := by
  cases h with
  | here => exact .inl ⟨rfl, rfl⟩
  | kid hk hp => exact .inr ⟨_, _, _, hk, hp, rfl⟩

theorem plugRet_op {nd : ExprNode} {ty : QualType} {kids : List RExpr} {r₀ x r' : RExpr}
    (h : PlugRet (.op nd ty kids) r₀ x r') :
    (r₀ = .op nd ty kids ∧ r' = x) ∨ ∃ i k k', kids[i]? = some k ∧ PlugRet k r₀ x k' ∧
      r' = .op nd ty (kids.set i k') := by
  cases h with
  | here => exact .inl ⟨rfl, rfl⟩
  | kid hk hp => exact .inr ⟨_, _, _, hk, hp, rfl⟩

section
variable {X : Ctx} {m m' : Mem}

theorem PEs.get {es : List Ast.Expr} {ks : List RExpr} (h : PEs X m es ks) {i : Nat} {k : RExpr}
    (hk : ks[i]? = some k) : ∃ e, es[i]? = some e ∧ PE X m e k := by
  induction h generalizing i with
  | nil => simp at hk
  | cons he _ ih =>
    cases i with
    | zero => simp at hk; subst hk; exact ⟨_, rfl, he⟩
    | succ i => simpa using ih (by simpa using hk)

theorem PEs.set {es : List Ast.Expr} {ks : List RExpr} (h : PEs X m es ks) {i : Nat} {e : Ast.Expr} {k' : RExpr}
    (he : es[i]? = some e) (hk' : PE X m e k') : PEs X m es (ks.set i k') := by
  induction h generalizing i with
  | nil => simp at he
  | cons he₀ hs ih =>
    cases i with
    | zero => simp at he; subst he; exact .cons hk' hs
    | succ i => exact .cons he₀ (ih (by simpa using he))

theorem PEs.length {es : List Ast.Expr} {ks : List RExpr} (h : PEs X m es ks) : ks.length = es.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem PEs.mem {es : List Ast.Expr} {ks : List RExpr} (h : PEs X m es ks) {k : RExpr} (hk : k ∈ ks) :
    ∃ e, PE X m e k := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hk
  obtain ⟨e, -, he⟩ := h.get hi
  exact ⟨e, he⟩

theorem PEs.reads {es : List Ast.Expr} {ks : List RExpr} (h : PEs X m es ks) : Reads (touchedList ks) := by
  induction h with
  | nil => exact reads_nil
  | cons he _ ih => simpa [touchedList] using reads_append he.reads ih

theorem PEs.rmwOpen {es : List Ast.Expr} {ks : List RExpr} (h : PEs X m es ks) : rmwOpenList ks = false := by
  induction h with
  | nil => rfl
  | cons he _ ih => simp [rmwOpenList, he.rmwOpen, ih]

theorem PEs.alike {es : List Ast.Expr} {ks : List RExpr} (hm : ReadsAlike X m' m) (h : PEs X m es ks) :
    PEs X m' es ks := by
  induction h with
  | nil => exact .nil
  | cons he _ ih => exact .cons (he.alike hm) ih

theorem PEs.agree {es : List Ast.Expr} {ks : List RExpr} (h : PEs X m es ks)
    (hag : ∀ e ∈ es, ∀ e₀, Sub e₀ e → ValsAgree X m' m e₀) : PEs X m' es ks := by
  induction h with
  | nil => exact .nil
  | cons he _ ih =>
    exact .cons (he.agree (hag _ (List.mem_cons_self ..))) (ih fun e hm => hag e (List.mem_cons_of_mem _ hm))

theorem PEs.src {es : List Ast.Expr} {vs : List Val} (hv : argVals X m es = some vs) : PEs X m es (es.map .src) := by
  induction es generalizing vs with
  | nil => exact .nil
  | cons e es ih =>
    simp only [argVals] at hv
    split at hv
    · exact .cons (.src (argVal_good ‹_›)) (ih ‹_›)
    · cases hv

theorem μl_src {es : List Ast.Expr} {vs : List Val} (hv : argVals X m es = some vs) :
    μl (es.map .src) = (es.map ew).sum := by
  induction es generalizing vs with
  | nil => rfl
  | cons e es ih =>
    simp only [argVals] at hv
    split at hv
    · rename_i v vs' he hes
      simp [μl, μ, esz_of_argVal he, ih hes]
    · cases hv

/-- Pure arguments, all done, are their values. -/
theorem PEs.done_vals {es : List Ast.Expr} {ks : List RExpr} (h : PEs X m es ks) {vs : List Val}
    (hv : argVals X m es = some vs) (hd : ∀ k ∈ ks, k.done.isSome) : ArgVals ks vs := by
  induction h generalizing vs with
  | nil => simp [argVals] at hv; subst hv; exact .nil
  | @cons e es k ks he _ ih =>
    simp only [argVals] at hv
    split at hv
    · rename_i v vs' hev hes
      cases hv
      obtain ⟨fp, hfp, rfl⟩ := he.done_argVal (hd k (by simp)) hev
      exact .cons hfp (ih hes fun k hk => hd k (by simp [hk]))
    · cases hv

/-- Pure arguments not all done have a step, at an argument not done. -/
theorem PEs.progress {es : List Ast.Expr} {ks : List RExpr} (h : PEs X m es ks) {vs : List Val}
    (hv : argVals X m es = some vs) :
    (∃ (i : Nat) (k r₀ x k' : RExpr), ks[i]? = some k ∧ Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red X r₀ m x m) ∨ ArgVals ks vs := by
  induction h generalizing vs with
  | nil => simp [argVals] at hv; subst hv; exact .inr .nil
  | @cons e es k ks he hs ih =>
    simp only [argVals] at hv
    split at hv
    · rename_i v vs' hev hes
      cases hv
      cases hdk : k.done with
      | none =>
        obtain ⟨r₀, x, k', hp, ⟨e₀, he₀⟩, hr⟩ := exists_red he hdk
        exact .inl ⟨0, k, r₀, x, k', rfl, hp, he₀.not_builtin, hr⟩
      | some f =>
        obtain ⟨fp, hfp, rfl⟩ := he.done_argVal (by simp [hdk]) hev
        rcases ih hes with ⟨i, k₁, r₀, x, k', hi, hp, hb, hr⟩ | hav
        · exact .inl ⟨i + 1, k₁, r₀, x, k', by simpa using hi, hp, hb, hr⟩
        · exact .inr (.cons hfp hav)
    · cases hv

theorem ArgVals.reads {ks : List RExpr} {vs : List Val} (h : ArgVals ks vs) : Reads (touchedList ks) := by
  induction h with
  | nil => exact reads_nil
  | cons hfp _ ih => simpa [touchedList, RExpr.touched] using reads_append hfp ih

theorem ArgVals.done {ks : List RExpr} {vs : List Val} (h : ArgVals ks vs) : ∀ k ∈ ks, k.done.isSome := by
  induction h with
  | nil => simp
  | cons _ _ ih =>
    intro k hk
    simp at hk; rcases hk with rfl | hk
    · simp [RExpr.done]
    · exact ih k hk

theorem ArgVals.mem {ks : List RExpr} {vs : List Val} (h : ArgVals ks vs) {k : RExpr} (hk : k ∈ ks) :
    ∃ v fp, k = .val v fp := by
  induction h with
  | nil => cases hk
  | cons _ _ ih =>
    simp at hk; rcases hk with rfl | hk
    · exact ⟨_, _, rfl⟩
    · exact ih hk

theorem ArgVals.rmwOpen {ks : List RExpr} {vs : List Val} (h : ArgVals ks vs) : rmwOpenList ks = false := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [rmwOpenList, RExpr.rmwOpen, ih]
end

section
variable (X : Ctx) (m : Mem) (r : VarRef) (t : QualType) (lv : SrcPos) (pT : QualType) (lf : SrcPos)
  (es : Array Ast.Expr) (fty : FunType) (gen : Bool) (ty : QualType) (cat : ValueCat) (l : SrcPos) (bf : BlockId)

/-- **The call `f(e₁, …, eₙ)` as it is evaluated in `m`**, before the
call. -/
inductive CallN : RExpr → Prop
  | src : CallN (.src (callNE r t lv pT lf es fty gen ty cat l))
  | op {kf kas} : FnF X m (.mk (.var r) t .lvalue lv) false false pT .rvalue lf bf kf → PEs X m es.toList kas →
      CallN (.op (.call (decayE r t lv pT lf) es fty gen) ty (kf :: kas))
end

section
variable {X : Ctx} {m m' : Mem} {r : VarRef} {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos}
  {es : Array Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos} {bf : BlockId}
  {vs : List Val}

theorem CallN.step {L : Linked} {a : Act} {k r₀ x k' : RExpr}
    (h : CallN ⟨L, a⟩ m r t lv pT lf es fty gen ty cat l bf k)
    (hb : refBlock ⟨L, a⟩ r = some bf) (hv : argVals ⟨L, a⟩ m es.toList = some vs)
    (hp : Plug k r₀ x k') (hi : Inert L a m r₀) (hr : Red ⟨L, a⟩ r₀ m x m') :
    m' = m ∧ CallN ⟨L, a⟩ m r t lv pT lf es fty gen ty cat l bf k' ∧ μ k' < μ k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    obtain ⟨rfl, rfl⟩ := red_call_src hr
    refine ⟨rfl, .op .src (PEs.src hv), ?_⟩
    simp only [List.map_cons, μ, μl, esz]
    rw [μl_src hv]; omega
  | @op kf kas hf ha =>
    rcases plug_op hp with ⟨rfl, rfl⟩ | ⟨i, k₁, k₁', hk, hp₁, rfl⟩
    · exact absurd rfl (hi.notCall _ _ _ _ _ _)
    · cases i with
      | zero =>
        simp at hk; subst hk
        obtain ⟨rfl, hf', hlt⟩ := hf.step hb hp₁ hr
        exact ⟨rfl, .op hf' ha, by simp only [List.set_cons_zero, μ, μl]; omega⟩
      | succ i =>
        simp at hk
        obtain ⟨e, he, hpe⟩ := ha.get hk
        obtain ⟨rfl, hpe', hlt⟩ := pe_plug_red hpe hp₁ hr
        refine ⟨rfl, .op hf (ha.set he hpe'), ?_⟩
        have := μl_set hk hlt
        simp only [List.set_cons_succ, μ, μl]; omega

theorem CallN.redexes {L : Linked} {a : Act} {k : RExpr} (h : CallN ⟨L, a⟩ m r t lv pT lf es fty gen ty cat l bf k) :
    Redexes L a m k := by
  cases h with
  | src => exact .src (by intros; simp)
  | @op kf kas hf ha =>
    refine .op (.inr ⟨_, _, _, _, _, _, rfl, fun i st r' => ?_⟩) (fun k hk => ?_)
    · cases i with
      | zero => simpa using hf.not_pend
      | succ i =>
        simp only [List.getElem?_cons_succ]
        intro hk
        obtain ⟨e, -, hpe⟩ := ha.get hk
        exact hpe.not_pend
    · simp at hk; rcases hk with rfl | hk
      · exact hf.redexes
      · obtain ⟨e, hpe⟩ := ha.mem hk
        exact .pe hpe

theorem CallN.reads {k : RExpr} (h : CallN X m r t lv pT lf es fty gen ty cat l bf k) : Reads k.touched := by
  cases h with
  | src => exact reads_nil
  | op hf ha => simpa [RExpr.touched, touchedList] using reads_append hf.reads ha.reads

theorem CallN.rmwOpen {k : RExpr} (h : CallN X m r t lv pT lf es fty gen ty cat l bf k) : k.rmwOpen = false := by
  cases h with
  | src => rfl
  | op hf ha => simp [RExpr.rmwOpen, heldRead_call, rmwOpenList, hf.rmwOpen, ha.rmwOpen]

theorem CallN.done {k : RExpr} (h : CallN X m r t lv pT lf es fty gen ty cat l bf k) : k.done = none := by
  cases h <;> rfl

theorem CallN.alike {k : RExpr} (hm : ReadsAlike X m' m) (h : CallN X m r t lv pT lf es fty gen ty cat l bf k) :
    CallN X m' r t lv pT lf es fty gen ty cat l bf k := by
  cases h with
  | src => exact .src
  | op hf ha => exact .op (hf.alike hm) (ha.alike hm)

theorem CallN.not_plugRet_hole {k y k' : RExpr} {fp : Footprint} (h : CallN X m r t lv pT lf es fty gen ty cat l bf k)
    (hp : PlugRet k (.hole fp) y k') : False := by
  cases h with
  | src => cases (plugRet_src hp).1
  | op hf ha =>
    rcases plugRet_op hp with ⟨he, -⟩ | ⟨i, k₁, k₁', hk, hp₁, -⟩
    · cases he
    · cases i with
      | zero => simp at hk; subst hk; exact hf.not_plugRet_hole hp₁
      | succ i =>
        simp at hk
        obtain ⟨e, -, hpe⟩ := ha.get hk
        obtain ⟨e₀, he₀⟩ := plugRet_PE hp₁ hpe; cases he₀

/-- A call with its operands done is the call node itself, ready. -/
theorem CallN.call_pos {k x k' : RExpr} {fn args fty' gen' ty' kids}
    (h : CallN X m r t lv pT lf es fty gen ty cat l bf k) (hv : argVals X m es.toList = some vs)
    (hp : Plug k (.op (.call fn args fty' gen') ty' kids) x k') (hd : ∀ kd ∈ kids, kd.done.isSome) :
    k' = x ∧ ∃ kas, ArgVals kas vs ∧ k = readyN r t lv pT lf es fty gen ty bf kas := by
  cases h with
  | src => cases (plug_src hp).1
  | @op kf kas hf ha =>
    rcases plug_op hp with ⟨he, rfl⟩ | ⟨i, k₁, k₁', hk, hp₁, -⟩
    · cases he
      have hdf := hd kf (by simp)
      obtain ⟨ff, hff⟩ := Option.isSome_iff_exists.mp hdf
      obtain ⟨rfl, rfl⟩ := hf.done hff
      exact ⟨rfl, kas, ha.done_vals hv fun k hk => hd k (by simp [hk]), rfl⟩
    · cases i with
      | zero => simp at hk; subst hk; exact (hf.not_plug_call hp₁).elim
      | succ i =>
        simp at hk
        obtain ⟨e, -, hpe⟩ := ha.get hk
        obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe; cases he₀

/-- The call not yet ready has a step. -/
theorem CallN.progress {k : RExpr} (h : CallN X m r t lv pT lf es fty gen ty cat l bf k)
    (hv : argVals X m es.toList = some vs) :
    (∃ r₀ x k', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red X r₀ m x m) ∨
      ∃ kas, ArgVals kas vs ∧ k = readyN r t lv pT lf es fty gen ty bf kas := by
  cases h with
  | src => exact .inl ⟨_, _, _, .here, rfl, .unfold rfl⟩
  | @op kf kas hf ha =>
    cases hdf : kf.done with
    | none =>
      obtain ⟨r₀, x, k', hp, hb, hr⟩ := hf.progress hdf
      exact .inl ⟨r₀, x, _, .kid (i := 0) rfl hp, hb, hr⟩
    | some ff =>
      obtain ⟨rfl, rfl⟩ := hf.done hdf
      rcases ha.progress hv with ⟨i, k₁, r₀, x, k', hi, hp, hb, hr⟩ | hav
      · exact .inl ⟨r₀, x, _, .kid (i := i + 1) (by simpa using hi) hp, hb, hr⟩
      · exact .inr ⟨kas, hav, rfl⟩
end

/-- **Up to the call**: from the call's state in any form (`CallN`), in
a continuation not in an `asm` (`NotAsm`), its designator resolving to
`bf`, whose arguments have the pure values `vs` (`argVals`), every
execution reaches the call ready to be made, its arguments' values
`vs`, the memory unchanged. -/
theorem exec_callN {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {r : VarRef}
    {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos} {es : Array Ast.Expr} {fty : FunType} {gen : Bool}
    {ty : QualType} {cat : ValueCat} {l : SrcPos} {bf : BlockId} {c : ExprCont} {kk : Cont} {stk : List Frame}
    {vs : List Val}
    (hc : NotAsm c) (hb : refBlock ⟨L, a⟩ r = some bf) (hv : argVals ⟨L, a⟩ m es.toList = some vs) :
    ∀ k, CallN ⟨L, a⟩ m r t lv pT lf es fty gen ty cat l bf k →
      Exec L E log (fun s => ∃ kas, ArgVals kas vs ∧ s = .expr (readyN r t lv pT lf es fty gen ty bf kas) c kk a stk m)
        (.expr k c kk a stk m) := by
  intro k
  induction hμ : μ k using Nat.strongRecOn generalizing k with
  | _ n ih =>
    intro hk
    by_cases hrd : ∃ kas, ArgVals kas vs ∧ k = readyN r t lv pT lf es fty gen ty bf kas
    · obtain ⟨kas, hav, rfl⟩ := hrd
      exact .done ⟨kas, hav, rfl⟩
    have hx := hk.redexes
    have hnc := not_exprConflict_of_reads hk.reads
    have hcs : ∀ fn args fty' gen' ty' kids x e', Plug k (.op (.call fn args fty' gen') ty' kids) x e' →
        (∀ kd ∈ kids, kd.done.isSome) → k.rmwOpen = false → ∃ l s, CallStep L E log k c kk a stk m l s := by
      intro fn args fty' gen' ty' kids x e' hp hd _
      obtain ⟨-, he⟩ := hk.call_pos hv hp hd
      exact absurd he hrd
    have hpre : PreOK L E log k a m :=
      ⟨fun _ _ _ _ _ kids _ _ _ _ _ _ _ _ _ _ _ hp hvs => absurd (hk.call_pos hv hp (valsOf_done hvs)).2 hrd,
        fun _ _ _ _ _ kids _ _ _ _ _ _ _ _ hp hvs => absurd (hk.call_pos hv hp (valsOf_done hvs)).2 hrd⟩
    have hcls := fun {l s} (hs : Step L E log (.expr k c kk a stk m) l s) =>
      step_callsP hpre hx.plug hx.plugRet hnc hk.done hc hcs hs
    rcases hk.progress hv with ⟨r₀, x, k', hp₀, hbi, hr₀⟩ | he
    · refine .step ⟨_, .exprStep hnc (by unfold PlugRed; simp only [hbi]; exact hp₀) hr₀⟩ (fun l s hs => ?_)
        fun s hs => ?_
      · rcases hcls hs with ⟨hl, -⟩ | hcs'
        · exact hl
        · exfalso
          obtain ⟨fn, args, fty', gen', ty', kids, x, e', hp, hd, -⟩ := callStep_plug hcs'
          exact hrd (hk.call_pos hv hp hd).2
      · rcases hcls hs with ⟨-, r₁, x₁, k₁, m₁, hp₁, hi₁, hr₁, rfl⟩ | hcs'
        · obtain ⟨rfl, hk', hlt⟩ := hk.step hb hv hp₁ hi₁ hr₁
          exact ih _ (hμ ▸ hlt) k₁ rfl hk'
        · exfalso
          obtain ⟨fn, args, fty', gen', ty', kids, x, e', hp, hd, -⟩ := callStep_plug hcs'
          exact hrd (hk.call_pos hv hp hd).2
    · exact absurd he hrd

/-! ### The call ready to be made -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {r : VarRef} {t : QualType}
  {lv : SrcPos} {pT : QualType} {lf : SrcPos} {es : Array Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType}
  {bf : BlockId} {vs : List Val} {kas : List RExpr} {c : ExprCont} {kk : Cont} {stk : List Frame}

theorem readyN_plug (hav : ArgVals kas vs) {r₀ x r' : RExpr} (hp : Plug (readyN r t lv pT lf es fty gen ty bf kas) r₀ x r') :
    (r₀ = readyN r t lv pT lf es fty gen ty bf kas ∧ r' = x) ∨ ∃ w fp, r₀ = .val w fp := by
  rcases plug_op hp with ⟨rfl, rfl⟩ | ⟨i, k₁, k₁', hk, hp₁, -⟩
  · exact .inl ⟨rfl, rfl⟩
  · cases i with
    | zero => simp at hk; subst hk; obtain ⟨rfl, -⟩ := plug_val hp₁; exact .inr ⟨_, _, rfl⟩
    | succ i =>
      simp at hk
      obtain ⟨w, fp, rfl⟩ := hav.mem (List.mem_of_getElem? hk)
      obtain ⟨rfl, -⟩ := plug_val hp₁; exact .inr ⟨_, _, rfl⟩

theorem readyN_redexes (hav : ArgVals kas vs) : Redexes L a m (readyN r t lv pT lf es fty gen ty bf kas) :=
  .op (.inr ⟨_, _, _, _, _, _, rfl, fun i st r' => by
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.getElem?_cons_succ]
        intro hk
        obtain ⟨w, fp, he⟩ := hav.mem (List.mem_of_getElem? hk)
        cases he⟩)
    (fun k hk => by
      simp at hk; rcases hk with rfl | hk
      · exact .val
      · obtain ⟨w, fp, rfl⟩ := hav.mem hk; exact .val)

theorem readyN_reads (hav : ArgVals kas vs) : Reads (readyN r t lv pT lf es fty gen ty bf kas).touched := by
  simpa [RExpr.touched, touchedList] using reads_append reads_nil hav.reads

theorem readyN_rmwOpen (hav : ArgVals kas vs) : (readyN r t lv pT lf es fty gen ty bf kas).rmwOpen = false := by
  simp [RExpr.rmwOpen, heldRead_call, rmwOpenList, hav.rmwOpen]

/-- **The steps of a call ready to be made** are its call steps, given
that every precondition holds (`E.PreTrue`, so no `Step.callPreUB`), a
continuation not in an `asm` (`NotAsm`), values for the arguments
(`ArgVals`) and a call step from it (`hcs`, so no `Step.callUB`). -/
theorem step_readyN [E.PreTrue] (hc : NotAsm c) (hav : ArgVals kas vs)
    (hcs : ∃ l s, CallStep L E log (readyN r t lv pT lf es fty gen ty bf kas) c kk a stk m l s)
    {l : Option Event} {s : State} (hs : Step L E log (.expr (readyN r t lv pT lf es fty gen ty bf kas) c kk a stk m) l s) :
    CallStep L E log (readyN r t lv pT lf es fty gen ty bf kas) c kk a stk m l s := by
  have hx := readyN_redexes (L := L) (a := a) (m := m) (r := r) (t := t) (lv := lv) (pT := pT) (lf := lf) (es := es)
    (fty := fty) (gen := gen) (ty := ty) (bf := bf) hav
  rcases step_calls hx.plug hx.plugRet (not_exprConflict_of_reads (readyN_reads hav)) rfl hc
      (fun _ _ _ _ _ _ _ _ _ _ _ => hcs) hs with ⟨-, r₀, x, r', m', hp, hi, hr, -⟩ | h
  · rcases readyN_plug hav hp with ⟨rfl, -⟩ | ⟨w, fp, rfl⟩
    · exact absurd rfl (hi.notCall _ _ _ _ _ _)
    · cases hr
  · exact h

/-- A call step of the ready call gives a step. -/
theorem step_of_readyN [E.PreTrue] (hav : ArgVals kas vs) {l : Option Event} {s : State}
    (hcs : CallStep L E log (readyN r t lv pT lf es fty gen ty bf kas) c kk a stk m l s) :
    Step L E log (.expr (readyN r t lv pT lf es fty gen ty bf kas) c kk a stk m) l s :=
  .call (not_exprConflict_of_reads (readyN_reads hav)) hcs (readyN_rmwOpen hav)
end

end VerifiedCC.Logic
