/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.CallArg
import TrackerTheorems.Logic.Cast

/-!
# A call whose callee changes the caller's memory, converted

`CalleeSpec` asks the memory a callee returns in to keep the caller's
(`Keeps`): no object of the caller's changes. A function that updates a
static object (C17 6.2.4p3: one whose lifetime is the whole execution,
such as a block-scope `static` variable) changes an object that existed
before the call. `CalleeSpecR` is `CalleeSpec` with the relation between
the memory of the call and the memory of the return a parameter `R`
(`CalleeSpec.toR`: `Keeps` is one).

(Sketch; the definition is normative.) The expressions here are the cast
`(T)g(e₁, …, eₙ)` of such a call between integer types (C17 6.5.4p5,
6.3.1.3), its arguments pure (`CallN`): as it is evaluated before the
call (`CastC`, in the memory of the call), or after it (`CastV`: the
node over the call's value, or the converted value, in any memory), and

* `f((T)g(e₁, …, eₙ))`, a direct call whose one argument is that cast
  (`C1C` before the call of `g`, `C1V` after it): every execution from
  its source makes the call of `g` and reaches the call of `f` ready to
  be made, its argument the converted value, in a memory that `R`
  relates to the memory of the call of `g` (`exec_call1CastR`).

The forms after the call are those of the memory they are in: the
designator of `f`, a variable, reads nothing (`FnF.mem`, `PE.var_mem`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

/-! ### Callees that change the caller's memory -/

/-- **`CalleeSpec` with the return relation `R`**: as `CalleeSpec`, but
the memory the call returns in is one that `R` relates to the memory of
the call (for `CalleeSpec`, `Keeps`). -/
structure CalleeSpecR (L : Linked) (E : EnvSpec) (log : List Event) (a : Act) (I : Mem → Prop)
    (R : Mem → Mem → Prop) (bg : BlockId) (es : Array Ast.Expr) (fty : FunType) (vs : List Val) (w : Val) : Prop where
  internal : ∀ {m : Mem} {blk : Block}, MemOK m → I m → m.blocks bg = some blk →
    ∃ u sym d body, blk.kind = .function (some u) sym ∧ L.funDefIn u sym = some (d, body) ∧
      d.type.variadic = false ∧ hasVolParam body = false ∧
      retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty = false
  step : ∀ {m : Mem} {r : RExpr} {c : ExprCont} {k : Cont} {stk : List Frame} {fn : Ast.Expr} {gen : Bool}
    {ty : QualType} {kas : List RExpr} {x e' : RExpr}, MemOK m → I m →
    Plug r (.op (.call fn es fty gen) ty (.val (.ptr (.blk bg 0 .whole)) [] :: kas)) x e' → ArgVals kas vs →
    ∃ s, CallStep L E log r c k a stk m none s
  ret : ∀ {Q : State → Prop} {m : Mem} {e : RExpr} {c : ExprCont} {k : Cont} {stk : List Frame} {blk : Block}
    {u : Nat} {sym : String} {d : FunctionDecl} {body : FunctionBody} {a' : Act} {m' : Mem} {bs : List BlockId},
    MemOK m → I m → m.blocks bg = some blk → blk.kind = .function (some u) sym →
    L.funDefIn u sym = some (d, body) → BindParams L (Act.start u d body) m body.params.toList vs a' m' bs →
    (∃ fp e', PlugRet e (.hole fp) (.val w fp.settleCall) e') →
    (∀ M fp e', R m M → MemOK M → PlugRet e (.hole fp) (.val w fp.settleCall) e' →
      Exec L E log Q (.expr e' c k a stk M)) →
    Exec L E log Q (.stmt body.body (.endBlock bs .stop) a' (.internal e c k a :: stk) m')

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {I : Mem → Prop} {R : Mem → Mem → Prop}
  {bg : BlockId} {es : Array Ast.Expr} {fty : FunType} {vs : List Val} {w : Val}

/-- A callee that keeps the caller's memory meets `CalleeSpecR` for `Keeps`. -/
theorem CalleeSpec.toR (hs : CalleeSpec L E log a I bg es fty vs w) : CalleeSpecR L E log a I Keeps bg es fty vs w where
  internal := hs.internal
  step := hs.step
  ret := hs.ret

/-- **`CalleeSpec.exec` with the return relation `R`**: the continuation
is given a memory that `R` relates to the memory of the call. -/
theorem CalleeSpecR.exec (hs : CalleeSpecR L E log a I R bg es fty vs w) {Q : State → Prop} {r : RExpr}
    {c : ExprCont} {k : Cont} {stk : List Frame} {m : Mem} (hok : MemOK m) (hI : I m)
    (hpos : ∀ fn args fty' gen ty kids x e', Plug r (.op (.call fn args fty' gen) ty kids) x e' →
      (∀ kd ∈ kids, kd.done.isSome) → ∃ fn' gen' ty' kas, ArgVals kas vs ∧
        RExpr.op (.call fn args fty' gen) ty kids = .op (.call fn' es fty gen') ty' (.val (.ptr (.blk bg 0 .whole)) [] :: kas))
    (hk : ∀ fn gen ty kas f e', ArgVals kas vs →
      Plug r (.op (.call fn es fty gen) ty (.val (.ptr (.blk bg 0 .whole)) [] :: kas)) (.hole f) e' → Reads f →
      (∃ fp e'', PlugRet e' (.hole fp) (.val w fp.settleCall) e'') ∧
      ∀ M fp e'', R m M → MemOK M → PlugRet e' (.hole fp) (.val w fp.settleCall) e'' →
        Exec L E log Q (.expr e'' c k a stk M))
    {l : Option Event} {s : State} (hcs : CallStep L E log r c k a stk m l s) : l = none ∧ Exec L E log Q s := by
  have hint : CallsInternal L m r := by
    intro fn args fty' gen ty kids x e' p vs' fps b blk hp hv hn hb
    obtain ⟨fn', gen', ty', kas, hav, he⟩ := hpos _ _ _ _ _ _ _ _ hp (valsOf_done hv)
    cases he
    obtain ⟨fps₀, hv₀, -⟩ := hav.valsOf
    simp [C.valsOf, hv₀] at hv
    obtain ⟨⟨rfl, -⟩, -⟩ := hv
    simp [Mem.norm] at hn; subst hn
    exact hs.internal hok hI hb
  obtain ⟨rfl, fn, args, fty', gen, ty, kids, e', p, vs', fps, b, blk, u, sym, d, body, a', m', bs, hplug, hv, hn, hb,
    hkd, hdef, hbind, rfl⟩ := callStep_internal hint hcs
  refine ⟨rfl, ?_⟩
  obtain ⟨fn', gen', ty', kas, hav, he⟩ := hpos _ _ _ _ _ _ _ _ hplug (valsOf_done hv)
  cases he
  obtain ⟨fps₀, hv₀, hfr⟩ := hav.valsOf
  simp [C.valsOf, hv₀] at hv
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
  simp [Mem.norm] at hn; subst hn
  have hr : Reads ([] :: fps₀).flatten := by simpa using reads_flatten hfr
  obtain ⟨hex, hk'⟩ := hk _ _ _ _ _ _ hav hplug hr
  exact hs.ret hok hI hb hkd hdef hbind hex hk'
end

/-! ### Variables read nothing -/

section
variable {X : Ctx} {m M : Mem} {r : VarRef} {t : QualType} {lv : SrcPos}

/-- A variable as it is evaluated is so in every memory: it designates
its block, read in none. -/
theorem PE.var_mem {k : RExpr} (h : PE X m (.mk (.var r) t .lvalue lv) k) : PE X M (.mk (.var r) t .lvalue lv) k := by
  cases h with
  | src hg =>
    refine .src (.inr (.inl ?_))
    rcases hg with hv | h | hv | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩
    · simp [pureVal] at hv
    · exact h
    · simp [ptrVal] at hv
    · cases h
    · cases h
    · cases h
  | val hv => simp [pureVal] at hv
  | loc hb => exact .loc hb
  | ptr hp => simp [ptrVal] at hp

/-- The designator of a function, a variable, as it is evaluated is so
in every memory. -/
theorem FnF.mem {cst fe : Bool} {pT : QualType} {cat : ValueCat} {l : SrcPos} {b : BlockId} {k : RExpr}
    (h : FnF X m (.mk (.var r) t .lvalue lv) cst fe pT cat l b k) : FnF X M (.mk (.var r) t .lvalue lv) cst fe pT cat l b k := by
  cases h with
  | src => exact .src
  | op hk => exact .op hk.var_mem
  | val => exact .val
end

/-! ### The cast of a call -/

/-- `(T)g(e₁, …, eₙ)`: the cast's node. -/
abbrev castCN (rg : VarRef) (tg : QualType) (lvg : SrcPos) (pTg : QualType) (lfg : SrcPos) (es : Array Ast.Expr)
    (ftyg : FunType) (geng : Bool) (tyg : QualType) (catg : ValueCat) (lg : SrcPos) (fe : Bool) : ExprNode :=
  .conv .cast (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) true fe []

/-- `(T)g(e₁, …, eₙ)`. -/
abbrev castCE (rg : VarRef) (tg : QualType) (lvg : SrcPos) (pTg : QualType) (lfg : SrcPos) (es : Array Ast.Expr)
    (ftyg : FunType) (geng : Bool) (tyg : QualType) (catg : ValueCat) (lg : SrcPos) (fe : Bool) (tyc : QualType)
    (catc : ValueCat) (lc : SrcPos) : Ast.Expr :=
  .mk (castCN rg tg lvg pTg lfg es ftyg geng tyg catg lg fe) tyc catc lc

section
variable (X : Ctx) (m : Mem) (rg : VarRef) (tg : QualType) (lvg : SrcPos) (pTg : QualType) (lfg : SrcPos)
  (es : Array Ast.Expr) (ftyg : FunType) (geng : Bool) (tyg : QualType) (catg : ValueCat) (lg : SrcPos)
  (bg : BlockId) (fe : Bool) (tyc : QualType) (catc : ValueCat) (lc : SrcPos)

/-- **The cast `(T)g(e₁, …, eₙ)` before the call**, in the memory `m` of
the call: its source, or its node over the call as it is evaluated
(`CallN`). -/
inductive CastC : RExpr → Prop
  | src : CastC (.src (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe tyc catc lc))
  | op {k} : CallN X m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg k →
      CastC (.op (castCN rg tg lvg pTg lfg es ftyg geng tyg catg lg fe) tyc [k])
end

section
variable (nd : ExprNode) (tyc : QualType) (w w' : Int)

/-- **The cast after the call**: its node over the call's value `w`, or
its value `w'`. -/
inductive CastV : RExpr → Prop
  | op {fp} : Reads fp → CastV (.op nd tyc [.val (.int w) fp])
  | val {fp} : Reads fp → CastV (.val (.int w') fp)
end

section
variable {X : Ctx} {m m' : Mem} {rg : VarRef} {tg : QualType} {lvg : SrcPos} {pTg : QualType} {lfg : SrcPos}
  {es : Array Ast.Expr} {ftyg : FunType} {geng : Bool} {tyg : QualType} {catg : ValueCat} {lg : SrcPos}
  {bg : BlockId} {fe : Bool} {tyc : QualType} {catc : ValueCat} {lc : SrcPos} {vs : List Val}

theorem CastC.step {L : Linked} {a : Act} {k r₀ x k' : RExpr}
    (h : CastC ⟨L, a⟩ m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg fe tyc catc lc k)
    (hbg : refBlock ⟨L, a⟩ rg = some bg) (hv : argVals ⟨L, a⟩ m es.toList = some vs)
    (hp : Plug k r₀ x k') (hi : Inert L a m r₀) (hr : Red ⟨L, a⟩ r₀ m x m') :
    m' = m ∧ CastC ⟨L, a⟩ m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg fe tyc catc lc k' ∧ μ k' < μ k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    obtain ⟨rfl, rfl⟩ := red_cast_src hr
    exact ⟨rfl, .op .src, by simp [μ, μl, esz]⟩
  | op hc =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · cases hr with
      | conv hcv => cases hc <;> cases hcv
      | pendLift _ hi' =>
        rcases List.getElem?_eq_some_iff.mp hi' with ⟨hlt, hget⟩
        simp at hlt; subst hlt
        simp at hget; subst hget; cases hc
      | _ => cases hc <;> simp_all [storeLhs, Ast.Expr.ty]
    · obtain ⟨rfl, hc', hlt⟩ := hc.step hbg hv hp₁ hi hr
      exact ⟨rfl, .op hc', by simp only [μ, μl]; omega⟩

theorem CastC.redexes {L : Linked} {a : Act} {k : RExpr} {k₁ k₂ : IntKind} (htg : tyg.ty = .int k₁)
    (htc : tyc.ty = .int k₂) (h : CastC ⟨L, a⟩ m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg fe tyc catc lc k) :
    Redexes L a m k := by
  cases h with
  | src => exact .src (by intros; simp)
  | op hc =>
    refine .op (.inl (inert_cast_op (k₁ := k₁) (k₂ := k₂) (by cases hc <;> simp) (by intro v fp he; cases hc <;> cases he)
      (by cases hc <;> simp) htg htc)) fun k hk => ?_
    simp at hk; subst hk; exact hc.redexes

theorem CastC.reads {k : RExpr} (h : CastC X m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg fe tyc catc lc k) :
    Reads k.touched := by
  cases h with
  | src => exact reads_nil
  | op hc => simpa [RExpr.touched, touchedList] using hc.reads

theorem CastC.rmwOpen {k : RExpr} (h : CastC X m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg fe tyc catc lc k) :
    k.rmwOpen = false := by
  cases h with
  | src => rfl
  | op hc => simp [RExpr.rmwOpen, heldRead, rmwOpenList, hc.rmwOpen]

theorem CastC.done {k : RExpr} (h : CastC X m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg fe tyc catc lc k) :
    k.done = none := by
  cases h <;> rfl

theorem CastC.not_pend {k : RExpr} (h : CastC X m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg fe tyc catc lc k) :
    ∀ st r, k ≠ .pend st r := by
  cases h <;> simp

theorem CastC.not_loc {k : RExpr} (h : CastC X m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg fe tyc catc lc k) :
    ∀ p fp, k ≠ .loc p fp := by
  cases h <;> simp

theorem CastC.not_val {k : RExpr} (h : CastC X m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg fe tyc catc lc k) :
    ∀ v fp, k ≠ .val v fp := by
  cases h <;> simp

theorem CastC.not_plugRet_hole {k y k' : RExpr} {fp : Footprint}
    (h : CastC X m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg fe tyc catc lc k) (hp : PlugRet k (.hole fp) y k') :
    False := by
  cases h with
  | src => cases (plugRet_src hp).1
  | op hc =>
    rcases plugRet_single hp with he | ⟨k₁, hp₁⟩
    · cases he
    · exact hc.not_plugRet_hole hp₁

/-- A call node with its operands done in the cast is the call of `g`,
ready. -/
theorem CastC.call_pos {k x k' : RExpr} {fn args fty' gen' ty' kids}
    (h : CastC X m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg fe tyc catc lc k)
    (hv : argVals X m es.toList = some vs)
    (hp : Plug k (.op (.call fn args fty' gen') ty' kids) x k') (hd : ∀ kd ∈ kids, kd.done.isSome) :
    ∃ kas, ArgVals kas vs ∧
      k = .op (castCN rg tg lvg pTg lfg es ftyg geng tyg catg lg fe) tyc [readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas] ∧
      k' = .op (castCN rg tg lvg pTg lfg es ftyg geng tyg catg lg fe) tyc [x] ∧
      RExpr.op (.call fn args fty' gen') ty' kids = readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas := by
  cases h with
  | src => cases (plug_src hp).1
  | op hc =>
    rcases plug_single hp with ⟨he, -⟩ | ⟨k₁, hp₁, rfl⟩
    · cases he
    · obtain ⟨rfl, kas, hav, rfl⟩ := hc.call_pos hv hp₁ hd
      refine ⟨kas, hav, rfl, rfl, ?_⟩
      rcases readyN_plug hav hp₁ with ⟨he, -⟩ | ⟨_, _, he⟩
      · exact he
      · cases he

/-- The cast before the call has a step, or the call ready. -/
theorem CastC.progress {k : RExpr} (h : CastC X m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg fe tyc catc lc k)
    (hv : argVals X m es.toList = some vs) :
    (∃ r₀ x k', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red X r₀ m x m) ∨
      ∃ kas, ArgVals kas vs ∧
        k = .op (castCN rg tg lvg pTg lfg es ftyg geng tyg catg lg fe) tyc [readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas] := by
  cases h with
  | src => exact .inl ⟨_, _, _, .here, rfl, .unfold rfl⟩
  | op hc =>
    rcases hc.progress hv with ⟨r₀, x, k', hp, hb, hr⟩ | ⟨kas, hav, rfl⟩
    · exact .inl ⟨r₀, x, _, .kid (i := 0) rfl hp, hb, hr⟩
    · exact .inr ⟨kas, hav, rfl⟩
end

section
variable {X : Ctx} {m m' : Mem} {e : Ast.Expr} {fe : Bool} {tyc : QualType} {w w' : Int}

theorem CastV.step {k r₀ x k' : RExpr} {k₁ k₂ : IntKind} (he : e.ty.ty = .int k₁) (htc : tyc.ty = .int k₂)
    (hw : convInt X.L.target k₂ w = w') (h : CastV (.conv .cast e true fe []) tyc w w' k) (hp : Plug k r₀ x k')
    (hr : Red X r₀ m x m') : m' = m ∧ CastV (.conv .cast e true fe []) tyc w w' k' ∧ μ k' < μ k := by
  cases h with
  | op hf =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₁', hp₁, rfl⟩
    · obtain ⟨v, fp, he', rfl, rfl⟩ := red_cast_op (by simp) he htc hr
      cases he'
      exact ⟨rfl, hw ▸ .val hf, by simp [μ, μl]⟩
    · obtain ⟨rfl, rfl⟩ := plug_val hp₁; cases hr
  | val => obtain ⟨rfl, rfl⟩ := plug_val hp; cases hr

theorem CastV.redexes {L : Linked} {a : Act} {k : RExpr} {k₁ k₂ : IntKind} (he : e.ty.ty = .int k₁)
    (htc : tyc.ty = .int k₂) (h : CastV (.conv .cast e true fe []) tyc w w' k) : Redexes L a m k := by
  cases h with
  | op =>
    refine .op (.inl (inert_cast_op (k₁ := k₁) (k₂ := k₂) (by simp) (by intro v fp he; cases he; exact ⟨_, rfl⟩)
      (by simp) he htc)) fun k hk => ?_
    simp at hk; subst hk; exact .val
  | val => exact .val

theorem CastV.reads {nd : ExprNode} {k : RExpr} (h : CastV nd tyc w w' k) : Reads k.touched := by
  cases h with
  | op hf => simpa [RExpr.touched, touchedList] using hf
  | val hf => exact hf

theorem CastV.rmwOpen {nd : ExprNode} {k : RExpr} (h : CastV nd tyc w w' k) : k.rmwOpen = false := by
  cases h with
  | op => simp [RExpr.rmwOpen, heldRead, rmwOpenList]
  | val => rfl

theorem CastV.not_pend {nd : ExprNode} {k : RExpr} (h : CastV nd tyc w w' k) : ∀ st r, k ≠ .pend st r := by
  cases h <;> simp

theorem CastV.not_loc {nd : ExprNode} {k : RExpr} (h : CastV nd tyc w w' k) : ∀ p fp, k ≠ .loc p fp := by
  cases h <;> simp

theorem CastV.done {nd : ExprNode} {k : RExpr} {fp : Footprint} (h : CastV nd tyc w w' k) (hd : k.done = some fp) :
    k = .val (.int w') fp ∧ Reads fp := by
  cases h with
  | op => simp [RExpr.done] at hd
  | val hf => simp [RExpr.done] at hd; subst hd; exact ⟨rfl, hf⟩

theorem CastV.not_plug_call {nd : ExprNode} {k x k' : RExpr} {fn args fty gen ty kids} (hn : ∀ f a t g, nd ≠ .call f a t g)
    (h : CastV nd tyc w w' k) (hp : Plug k (.op (.call fn args fty gen) ty kids) x k') : False := by
  cases h with
  | op =>
    rcases plug_single hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩
    · cases he; exact hn _ _ _ _ rfl
    · cases (plug_val hp₁).1
  | val => cases (plug_val hp).1

theorem CastV.not_plug_builtin {nd : ExprNode} {k x k' : RExpr} {b args nm fe ty kids}
    (hn : ∀ b a s f, nd ≠ .builtin b a s f)
    (h : CastV nd tyc w w' k) (hp : Plug k (.op (.builtin b args nm fe) ty kids) x k') : False := by
  cases h with
  | op =>
    rcases plug_single hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩
    · cases he; exact hn _ _ _ _ rfl
    · cases (plug_val hp₁).1
  | val => cases (plug_val hp).1

theorem CastV.not_plugRet_hole {nd : ExprNode} {k y k' : RExpr} {fp : Footprint} (h : CastV nd tyc w w' k)
    (hp : PlugRet k (.hole fp) y k') : False := by
  cases h with
  | op =>
    rcases plugRet_single hp with he | ⟨k₁, hp₁⟩
    · cases he
    · cases (plugRet_val hp₁).1
  | val => cases (plugRet_val hp).1

theorem CastV.progress {k : RExpr} {k₁ k₂ : IntKind} (he : e.ty.ty = .int k₁) (htc : tyc.ty = .int k₂)
    (h : CastV (.conv .cast e true fe []) tyc w w' k) (hd : k.done = none) :
    ∃ r₀ x k', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red X r₀ m x m := by
  cases h with
  | op => exact ⟨_, _, _, .here, rfl, .conv (.int (.inr (.inr (.inr (.inr rfl)))) (by rw [he]; rfl) (by rw [htc]; rfl))⟩
  | val => simp [RExpr.done] at hd
end

/-! ### `f((T)g(e₁, …, eₙ))` -/

section
variable (X : Ctx) (m : Mem) (r : VarRef) (t : QualType) (lv : SrcPos) (pT : QualType) (lf : SrcPos)
  (fty : FunType) (gen : Bool) (ty : QualType) (cat : ValueCat) (l : SrcPos) (bf : BlockId)
  (rg : VarRef) (tg : QualType) (lvg : SrcPos) (pTg : QualType) (lfg : SrcPos) (es : Array Ast.Expr)
  (ftyg : FunType) (geng : Bool) (tyg : QualType) (catg : ValueCat) (lg : SrcPos) (bg : BlockId)
  (fe : Bool) (tyc : QualType) (catc : ValueCat) (lc : SrcPos) (w w' : Int)

/-- **`f((T)g(e₁, …, eₙ))` before the call of `g`**, in the memory of
that call: its source, or its node over the designator of `f` (`FnF`) and
the cast (`CastC`). -/
inductive C1C : RExpr → Prop
  | src : C1C (.src (call1E r t lv pT lf (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe tyc catc lc) fty gen ty
      cat l))
  | op {kf ka} : FnF X m (.mk (.var r) t .lvalue lv) false false pT .rvalue lf bf kf →
      CastC X m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg fe tyc catc lc ka →
      C1C (.op (.call (decayE r t lv pT lf) #[castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe tyc catc lc] fty gen)
        ty [kf, ka])

/-- **`f((T)g(e₁, …, eₙ))` after the call of `g`**, which returned `w`,
in the memory `m`: the designator of `f` (`FnF`) and the cast after the
call (`CastV`). -/
inductive C1V : RExpr → Prop
  | op {kf ka} : FnF X m (.mk (.var r) t .lvalue lv) false false pT .rvalue lf bf kf →
      CastV (castCN rg tg lvg pTg lfg es ftyg geng tyg catg lg fe) tyc w w' ka →
      C1V (.op (.call (decayE r t lv pT lf) #[castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe tyc catc lc] fty gen)
        ty [kf, ka])
end

section
variable {X : Ctx} {m m' : Mem} {r : VarRef} {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos}
  {fty : FunType} {gen : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos} {bf : BlockId}
  {rg : VarRef} {tg : QualType} {lvg : SrcPos} {pTg : QualType} {lfg : SrcPos} {es : Array Ast.Expr}
  {ftyg : FunType} {geng : Bool} {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {bg : BlockId}
  {fe : Bool} {tyc : QualType} {catc : ValueCat} {lc : SrcPos} {w w' : Int} {vs : List Val}

/-- The call of `f` ready, its argument `w'`. -/
abbrev C1Stop (r : VarRef) (t : QualType) (lv : SrcPos) (pT : QualType) (lf : SrcPos) (e : Ast.Expr) (fty : FunType)
    (gen : Bool) (ty : QualType) (bf : BlockId) (w' : Int) (k : RExpr) : Prop :=
  ∃ fpa, Reads fpa ∧ k = ready1 r t lv pT lf e fty gen ty bf w' fpa

theorem C1C.step {L : Linked} {a : Act} {k r₀ x k' : RExpr}
    (h : C1C ⟨L, a⟩ m r t lv pT lf fty gen ty cat l bf rg tg lvg pTg lfg es ftyg geng tyg catg lg bg fe tyc catc lc k)
    (hbf : refBlock ⟨L, a⟩ r = some bf) (hbg : refBlock ⟨L, a⟩ rg = some bg)
    (hv : argVals ⟨L, a⟩ m es.toList = some vs) (hp : Plug k r₀ x k') (hi : Inert L a m r₀)
    (hr : Red ⟨L, a⟩ r₀ m x m') :
    m' = m ∧ C1C ⟨L, a⟩ m r t lv pT lf fty gen ty cat l bf rg tg lvg pTg lfg es ftyg geng tyg catg lg bg fe tyc catc lc k' ∧
      μc k' < μc k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    obtain ⟨rfl, rfl⟩ := red_call_src hr
    exact ⟨rfl, .op .src .src, by simp [μc, μ, μl, esz]⟩
  | op hf ha =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · exact absurd rfl (hi.notCall _ _ _ _ _ _)
    · obtain ⟨rfl, hf', hlt⟩ := hf.step hbf hp₁ hr
      exact ⟨rfl, .op hf' ha, by simp only [μc, μ, μl]; omega⟩
    · obtain ⟨rfl, ha', hlt⟩ := ha.step hbg hv hp₁ hi hr
      exact ⟨rfl, .op hf ha', by simp only [μc, μ, μl]; omega⟩

theorem C1C.redexes {L : Linked} {a : Act} {k : RExpr} {k₁ k₂ : IntKind} (htg : tyg.ty = .int k₁)
    (htc : tyc.ty = .int k₂)
    (h : C1C ⟨L, a⟩ m r t lv pT lf fty gen ty cat l bf rg tg lvg pTg lfg es ftyg geng tyg catg lg bg fe tyc catc lc k) :
    Redexes L a m k := by
  cases h with
  | src => exact .src (by intros; simp)
  | op hf ha =>
    refine .op (.inr ⟨_, _, _, _, _, _, rfl, fun i st r => ?_⟩) (fun k hk => ?_)
    · match i with
      | 0 => simpa using hf.not_pend
      | 1 => simp; rintro rfl; exact ha.not_pend _ _ rfl
      | _ + 2 => simp
    · simp at hk; rcases hk with rfl | rfl
      · exact hf.redexes
      · exact ha.redexes htg htc

theorem C1C.reads {k : RExpr}
    (h : C1C X m r t lv pT lf fty gen ty cat l bf rg tg lvg pTg lfg es ftyg geng tyg catg lg bg fe tyc catc lc k) :
    Reads k.touched := by
  cases h with
  | src => exact reads_nil
  | op hf ha => simpa [RExpr.touched, touchedList] using reads_append hf.reads ha.reads

theorem C1C.rmwOpen {k : RExpr}
    (h : C1C X m r t lv pT lf fty gen ty cat l bf rg tg lvg pTg lfg es ftyg geng tyg catg lg bg fe tyc catc lc k) :
    k.rmwOpen = false := by
  cases h with
  | src => rfl
  | op hf ha => simp [RExpr.rmwOpen, heldRead_call, rmwOpenList, hf.rmwOpen, ha.rmwOpen]

theorem C1C.done {k : RExpr}
    (h : C1C X m r t lv pT lf fty gen ty cat l bf rg tg lvg pTg lfg es ftyg geng tyg catg lg bg fe tyc catc lc k) :
    k.done = none := by
  cases h <;> rfl

/-- A call node with its operands done in `f((T)g(…))` before the call
of `g` is the call of `g`, ready. -/
theorem C1C.call_pos {k x k' : RExpr} {fn args fty' gen' ty' kids}
    (h : C1C X m r t lv pT lf fty gen ty cat l bf rg tg lvg pTg lfg es ftyg geng tyg catg lg bg fe tyc catc lc k)
    (hv : argVals X m es.toList = some vs)
    (hp : Plug k (.op (.call fn args fty' gen') ty' kids) x k') (hd : ∀ kd ∈ kids, kd.done.isSome) :
    ∃ kf kas, FnF X m (.mk (.var r) t .lvalue lv) false false pT .rvalue lf bf kf ∧ ArgVals kas vs ∧
      RExpr.op (.call fn args fty' gen') ty' kids = readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas ∧
      k = .op (.call (decayE r t lv pT lf) #[castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe tyc catc lc] fty gen) ty
        [kf, .op (castCN rg tg lvg pTg lfg es ftyg geng tyg catg lg fe) tyc [readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas]] ∧
      k' = .op (.call (decayE r t lv pT lf) #[castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe tyc catc lc] fty gen) ty
        [kf, .op (castCN rg tg lvg pTg lfg es ftyg geng tyg catg lg fe) tyc [x]] := by
  cases h with
  | src => cases (plug_src hp).1
  | @op kf ka hf ha =>
    rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, rfl⟩
    · cases he
      obtain ⟨fa, hfa⟩ := Option.isSome_iff_exists.mp (hd ka (by simp))
      rw [ha.done] at hfa; cases hfa
    · exact (hf.not_plug_call hp₁).elim
    · obtain ⟨kas, hav, rfl, rfl, he⟩ := ha.call_pos hv hp₁ hd
      exact ⟨kf, kas, hf, hav, he, rfl, rfl⟩

/-- Before the call of `g`, the expression has a step, or the call of
`g` ready. -/
theorem C1C.progress {k : RExpr}
    (h : C1C X m r t lv pT lf fty gen ty cat l bf rg tg lvg pTg lfg es ftyg geng tyg catg lg bg fe tyc catc lc k)
    (hv : argVals X m es.toList = some vs) :
    (∃ r₀ x k', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red X r₀ m x m) ∨
      ∃ kas x k', ArgVals kas vs ∧ Plug k (readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas) x k' := by
  cases h with
  | src => exact .inl ⟨_, _, _, .here, rfl, .unfold rfl⟩
  | @op kf ka hf ha =>
    cases hdf : kf.done with
    | none =>
      obtain ⟨r₀, x, k', hp, hb, hr⟩ := hf.progress hdf
      exact .inl ⟨r₀, x, _, .kid (i := 0) rfl hp, hb, hr⟩
    | some ff =>
      rcases ha.progress hv with ⟨r₀, x, k', hp, hb, hr⟩ | ⟨kas, hav, rfl⟩
      · exact .inl ⟨r₀, x, _, .kid (i := 1) rfl hp, hb, hr⟩
      · exact .inr ⟨kas, .hole [], _, hav, .kid (i := 1) rfl (.kid (i := 0) rfl .here)⟩

theorem C1V.step {L : Linked} {a : Act} {k r₀ x k' : RExpr} {k₁ k₂ : IntKind} (htg : tyg.ty = .int k₁)
    (htc : tyc.ty = .int k₂) (hw : convInt L.target k₂ w = w')
    (h : C1V ⟨L, a⟩ m r t lv pT lf fty gen ty bf rg tg lvg pTg lfg es ftyg geng tyg catg lg fe tyc catc lc w w' k)
    (hbf : refBlock ⟨L, a⟩ r = some bf) (hp : Plug k r₀ x k') (hi : Inert L a m r₀) (hr : Red ⟨L, a⟩ r₀ m x m') :
    m' = m ∧ C1V ⟨L, a⟩ m r t lv pT lf fty gen ty bf rg tg lvg pTg lfg es ftyg geng tyg catg lg fe tyc catc lc w w' k' ∧
      μc k' < μc k := by
  cases h with
  | op hf ha =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · exact absurd rfl (hi.notCall _ _ _ _ _ _)
    · obtain ⟨rfl, hf', hlt⟩ := hf.step hbf hp₁ hr
      exact ⟨rfl, .op hf' ha, by simp only [μc, μ, μl]; omega⟩
    · obtain ⟨rfl, ha', hlt⟩ := ha.step (X := ⟨L, a⟩) (e := callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) htg htc hw hp₁ hr
      exact ⟨rfl, .op hf ha', by simp only [μc, μ, μl]; omega⟩

theorem C1V.redexes {L : Linked} {a : Act} {k : RExpr} {k₁ k₂ : IntKind} (htg : tyg.ty = .int k₁)
    (htc : tyc.ty = .int k₂)
    (h : C1V ⟨L, a⟩ m r t lv pT lf fty gen ty bf rg tg lvg pTg lfg es ftyg geng tyg catg lg fe tyc catc lc w w' k) :
    Redexes L a m k := by
  cases h with
  | op hf ha =>
    refine .op (.inr ⟨_, _, _, _, _, _, rfl, fun i st r => ?_⟩) (fun k hk => ?_)
    · match i with
      | 0 => simpa using hf.not_pend
      | 1 => simp; rintro rfl; exact ha.not_pend _ _ rfl
      | _ + 2 => simp
    · simp at hk; rcases hk with rfl | rfl
      · exact hf.redexes
      · exact ha.redexes (e := callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) htg htc

theorem C1V.reads {k : RExpr}
    (h : C1V X m r t lv pT lf fty gen ty bf rg tg lvg pTg lfg es ftyg geng tyg catg lg fe tyc catc lc w w' k) :
    Reads k.touched := by
  cases h with
  | op hf ha => simpa [RExpr.touched, touchedList] using reads_append hf.reads ha.reads

theorem C1V.rmwOpen {k : RExpr}
    (h : C1V X m r t lv pT lf fty gen ty bf rg tg lvg pTg lfg es ftyg geng tyg catg lg fe tyc catc lc w w' k) :
    k.rmwOpen = false := by
  cases h with
  | op hf ha => simp [RExpr.rmwOpen, heldRead_call, rmwOpenList, hf.rmwOpen, ha.rmwOpen]

theorem C1V.done {k : RExpr}
    (h : C1V X m r t lv pT lf fty gen ty bf rg tg lvg pTg lfg es ftyg geng tyg catg lg fe tyc catc lc w w' k) :
    k.done = none := by
  cases h; rfl

/-- After the call of `g`, a call node with its operands done is the
call of `f`, ready. -/
theorem C1V.call_pos {k x k' : RExpr} {fn args fty' gen' ty' kids}
    (h : C1V X m r t lv pT lf fty gen ty bf rg tg lvg pTg lfg es ftyg geng tyg catg lg fe tyc catc lc w w' k)
    (hp : Plug k (.op (.call fn args fty' gen') ty' kids) x k') (hd : ∀ kd ∈ kids, kd.done.isSome) :
    C1Stop r t lv pT lf (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe tyc catc lc) fty gen ty bf w' k := by
  cases h with
  | @op kf ka hf ha =>
    rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
    · cases he
      obtain ⟨ff, hff⟩ := Option.isSome_iff_exists.mp (hd kf (by simp))
      obtain ⟨rfl, rfl⟩ := hf.done hff
      obtain ⟨fa, hfa⟩ := Option.isSome_iff_exists.mp (hd ka (by simp))
      obtain ⟨rfl, hra⟩ := ha.done hfa
      exact ⟨fa, hra, rfl⟩
    · exact (hf.not_plug_call hp₁).elim
    · exact (ha.not_plug_call (by intros; simp) hp₁).elim

theorem C1V.progress {k : RExpr} {k₁ k₂ : IntKind} (htg : tyg.ty = .int k₁) (htc : tyc.ty = .int k₂)
    (h : C1V X m r t lv pT lf fty gen ty bf rg tg lvg pTg lfg es ftyg geng tyg catg lg fe tyc catc lc w w' k)
    (hS : ¬ C1Stop r t lv pT lf (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe tyc catc lc) fty gen ty bf w' k) :
    ∃ r₀ x k', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red X r₀ m x m := by
  cases h with
  | @op kf ka hf ha =>
    cases hdf : kf.done with
    | none =>
      obtain ⟨r₀, x, k', hp, hb, hr⟩ := hf.progress hdf
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, hb, hr⟩
    | some ff =>
      obtain ⟨rfl, rfl⟩ := hf.done hdf
      cases hda : ka.done with
      | none =>
        obtain ⟨r₀, x, k', hp, hb, hr⟩ := ha.progress (e := callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) htg htc hda
        exact ⟨r₀, x, _, .kid (i := 1) rfl hp, hb, hr⟩
      | some fa =>
        obtain ⟨rfl, hra⟩ := ha.done hda
        exact absurd ⟨fa, hra, rfl⟩ hS
end

/-- **Up to the call of `f` in `f((T)g(e₁, …, eₙ))`**: from the call's
source, in a continuation not in an `asm` (`NotAsm`), with `f`'s
designator resolving to `bf` and `g`'s to `bg`, `g`'s arguments having
the values `vs` (`argVals`), the cast from `g`'s integer type to an
integer type of kind `k₂`, and `g` meeting `CalleeSpecR` for its return
value `w` from the sound memory `m₀` (`I m₀`), every execution makes
the call of `g` and reaches the call of `f` ready to be made, its
argument `w` converted (`convInt`, C17 6.3.1.3), in a sound memory that
`R` relates to `m₀`. -/
theorem exec_call1CastR {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {a : Act} {I : Mem → Prop}
    {R : Mem → Mem → Prop} {r : VarRef} {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos} {fty : FunType}
    {gen : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos} {bf : BlockId} {rg : VarRef} {tg : QualType}
    {lvg : SrcPos} {pTg : QualType} {lfg : SrcPos} {es : Array Ast.Expr} {ftyg : FunType} {geng : Bool}
    {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {bg : BlockId} {fe : Bool} {tyc : QualType} {catc : ValueCat}
    {lc : SrcPos} {k₁ k₂ : IntKind} {w : Int} {vs : List Val} {c : ExprCont} {kk : Cont} {stk : List Frame} {m₀ : Mem}
    (hc : NotAsm c) (hs : CalleeSpecR L E log a I R bg es ftyg vs (.int w)) (hI : I m₀) (hok₀ : MemOK m₀)
    (hbf : refBlock ⟨L, a⟩ r = some bf) (hbg : refBlock ⟨L, a⟩ rg = some bg)
    (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs) (htg : tyg.ty = .int k₁) (htc : tyc.ty = .int k₂) :
    Exec L E log (fun s => ∃ M fpa, R m₀ M ∧ MemOK M ∧ Reads fpa ∧
        s = .expr (ready1 r t lv pT lf (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe tyc catc lc) fty gen ty bf
          (convInt L.target k₂ w) fpa) c kk a stk M)
      (.expr (.src (call1E r t lv pT lf (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe tyc catc lc) fty gen ty
        cat l)) c kk a stk m₀) := by
  refine exec_calls_stop (L := L) (E := E) (log := log) (c := c) (k := kk) (a := a) (stk := stk)
    (fun M k => (M = m₀ ∧
        C1C ⟨L, a⟩ m₀ r t lv pT lf fty gen ty cat l bf rg tg lvg pTg lfg es ftyg geng tyg catg lg bg fe tyc catc lc k) ∨
      (R m₀ M ∧ MemOK M ∧ C1V ⟨L, a⟩ M r t lv pT lf fty gen ty bf rg tg lvg pTg lfg es ftyg geng tyg catg lg fe tyc
        catc lc w (convInt L.target k₂ w) k))
    (fun _ k => C1Stop r t lv pT lf (castCE rg tg lvg pTg lfg es ftyg geng tyg catg lg fe tyc catc lc) fty gen ty bf
      (convInt L.target k₂ w) k)
    μc hc ?_ ?_ ?_ ?_ ?_ m₀ _ (.inl ⟨rfl, .src⟩)
  · rintro M k (⟨rfl, hf⟩ | ⟨hR, hok, hf⟩) (hd | ⟨fpa, hfa, rfl⟩)
    · rw [hf.done] at hd; cases hd
    · obtain ⟨⟩ | ⟨-, ha⟩ := hf; exact (ha.not_val _ _ rfl).elim
    · rw [hf.done] at hd; cases hd
    · exact .done ⟨M, fpa, hR, hok, hfa, rfl⟩
  · rintro M k (⟨rfl, hf⟩ | ⟨hR, hok, hf⟩) hd hS
    · have hrd := hf.redexes htg htc
      refine ⟨hrd.plug, hrd.plugRet, not_exprConflict_of_reads hf.reads, ?_⟩
      intro fn args fty' gen' ty' kids x e' hplug hkd _
      obtain ⟨kf, kas, -, hav, he, -, -⟩ := hf.call_pos hv hplug hkd
      rw [he] at hplug
      obtain ⟨s, hs'⟩ := hs.step hok₀ hI hplug hav
      exact ⟨none, s, hs'⟩
    · have hrd := hf.redexes htg htc
      refine ⟨hrd.plug, hrd.plugRet, not_exprConflict_of_reads hf.reads, ?_⟩
      intro fn args fty' gen' ty' kids x e' hplug hkd _
      exact absurd (hf.call_pos hplug hkd) hS
  · rintro M k (⟨rfl, hf⟩ | ⟨hR, hok, hf⟩) hd hS
    · have hnc := not_exprConflict_of_reads hf.reads
      rcases hf.progress hv with ⟨r₀, x, r', hp₀, hb, hr⟩ | ⟨kas, x, r', hav, hp₀⟩
      · exact ⟨_, .exprStep hnc (by unfold PlugRed; simp only [hb]; exact hp₀) hr⟩
      · obtain ⟨s, hs'⟩ := hs.step hok₀ hI hp₀ hav
        exact ⟨s, .call hnc hs' hf.rmwOpen⟩
    · have hnc := not_exprConflict_of_reads hf.reads
      obtain ⟨r₀, x, r', hp₀, hb, hr⟩ := hf.progress htg htc hS
      exact ⟨_, .exprStep hnc (by unfold PlugRed; simp only [hb]; exact hp₀) hr⟩
  · rintro M k (⟨rfl, hf⟩ | ⟨hR, hok, hf⟩) hd hS r₀ x r' m' hp₀ hin hr
    · obtain ⟨rfl, hf', hlt⟩ := hf.step hbf hbg hv hp₀ hin hr
      exact ⟨.inl ⟨rfl, hf'⟩, hlt⟩
    · obtain ⟨rfl, hf', hlt⟩ := hf.step htg htc rfl hbf hp₀ hin hr
      exact ⟨.inr ⟨hR, hok, hf'⟩, hlt⟩
  · rintro M k (⟨rfl, hf⟩ | ⟨hR, hok, hf⟩) hd hS l' s hcs'
    · refine hs.exec hok₀ hI (fun fn args fty' gen' ty' kids x e' hp hkd => ?_)
        (fun fn gen' ty' kas f e' hav hp hfr => ?_) hcs'
      · obtain ⟨kf, kas, -, hav, he, -, -⟩ := hf.call_pos hv hp hkd
        exact ⟨_, _, _, kas, hav, he⟩
      · have hkd : ∀ kd ∈ RExpr.val (.ptr (.blk bg 0 .whole)) [] :: kas, kd.done.isSome := by
          intro kd hkd; simp at hkd; rcases hkd with rfl | hkd
          · simp [RExpr.done]
          · exact hav.done kd hkd
        obtain ⟨kf, kas', hff, hav', he, rfl, rfl⟩ := hf.call_pos hv hp hkd
        cases he
        refine ⟨⟨f, _, .kid (i := 1) rfl (.kid (i := 0) rfl .here)⟩, fun M' fp e'' hR' hok' hpr => ?_⟩
        rcases plugRet_pair_eq hpr with ⟨he, -⟩ | ⟨k₁, hpr₁, rfl⟩ | ⟨k₂, hpr₂, rfl⟩
        · cases he
        · exact (hff.not_plugRet_hole hpr₁).elim
        rcases plugRet_single_eq hpr₂ with ⟨he, -⟩ | ⟨k₃, hpr₃, rfl⟩
        · cases he
        obtain ⟨he, rfl⟩ := plugRet_hole hpr₃
        cases he
        refine .done (.inr ⟨M', _, rfl, .inr ⟨hR', hok', .op hff.mem (.op (reads_settleCall hfr))⟩, ?_⟩)
        simp [μc, μ, μl]
    · obtain ⟨fn, args, fty', gen', ty', kids, x, e', hp, hkd, -⟩ := callStep_plug hcs'
      exact absurd (hf.call_pos hp hkd) hS

end VerifiedCC.Logic
