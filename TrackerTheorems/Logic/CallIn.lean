/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Internal
import TrackerTheorems.Logic.CallStop
import TrackerTheorems.Logic.MemOK
import TrackerTheorems.Logic.Keeps
import TrackerTheorems.Logic.Nodes

/-!
# A call with pure arguments inside a larger expression

The call `g(e₁, …, eₙ)` of a function of the units, its arguments pure
(`CallN`), as an operand of a larger expression: as it is evaluated, or,
once it has returned, its value `w` (`CallV`). The larger expressions:

* `f(g(e₁, …, eₙ))`, a direct call whose one argument is the call
  (`Call1C`): every execution from its source makes the call of `g` and
  reaches the call of `f` ready to be made, its argument `w`
  (`exec_call1Call`);
* `x = p ∘ g(e₁, …, eₙ)`, an assignment to an integer variable of an
  integer operation whose left operand `p` is pure (`AsgC`): every
  execution makes the call and stores the result (`exec_asgCall`).

What they assume of `g` (`CalleeSpec`): its block, a definition of the
units with no volatile parameter and not variadic, a call step from
every ready call of it, and, from the state that step enters, every
execution returns `w` into the caller's expression, in a memory with the
caller's invariant `I` that reads the caller's variables alike
(`ReadsAlike`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

/-! ### Arithmetic of any integer kind over operands that are values once done -/

/-- The node of `a ∘ b` (any integer arithmetic) over operands that are
values once done: integers whose result exists. -/
theorem inert_arith_int {L : Linked} {a₀ : Act} {m : Mem} {o : ArithOp} {kd : ArithKind} {a b : Ast.Expr}
    {fe : Bool} {ty : QualType} {k₁ k₂ : RExpr} {sg : Bool} {w : Nat} (hk : arithIntOf kd = some (sg, w))
    (h₁ : ∀ st r, k₁ ≠ .pend st r) (h₂ : ∀ st r, k₂ ≠ .pend st r)
    (hv : ∀ f₁ f₂, k₁.done = some f₁ → k₂.done = some f₂ → ∃ x y z, k₁ = .val (.int x) f₁ ∧ k₂ = .val (.int y) f₂ ∧
      NoConflict [f₁, f₂] ∧ intArith o sg w x y = some z) :
    Inert L a₀ m (.op (.arith o kd a b fe) ty [k₁, k₂]) where
  notBuiltin := rfl
  notCall := by intros; simp
  notVol := by intro _ _ _ _ h; cases h
  notVolRedex := by simp [VolRedex]
  notAtomic := by intro _ _ _ _ _ h; cases h
  notAtomicVol := by intro _ _ _ _ _ h; cases h
  notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
  notAtomicUBSome := by intro _ _ h; cases h
  notAgg := by intro _ _ _ h; cases h; simp [AggNodeIn]
  notStmtExpr := by intros; simp
  notVolRMW := by intro _ _ _ _ _ _ h; cases h
  notVolRMWRedex := by simp [VolRMWRedex]
  notUB := by
    have hred : ∀ m₁, RedInSlice L.target (.op (.arith o kd a b fe) ty [k₁, k₂]) →
        ∃ r' m', Red ⟨L, a₀⟩ (.op (.arith o kd a b fe) ty [k₁, k₂]) m₁ r' m' := by
      intro m₁ hs
      simp only [RedInSlice, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hs
      obtain ⟨⟨hd₁, hd₂⟩, -⟩ := hs
      obtain ⟨f₁, hf₁⟩ := Option.isSome_iff_exists.mp hd₁
      obtain ⟨f₂, hf₂⟩ := Option.isSome_iff_exists.mp hd₂
      obtain ⟨x, y, z, rfl, rfl, hnc, hz⟩ := hv f₁ f₂ hf₁ hf₂
      exact ⟨_, _, .arith hk hnc hz⟩
    intro h
    cases h with
    | placed _ hs hn => exact hn (hred _ hs)
    | picked _ _ _ hs hn => exact hn (hred _ hs)
    | bitField _ hbf => cases hbf
    | _ => simp_all [NullptrRedex, accessed, bfAccessed, vaAccessed, compoundLhs]
  slice hs := by
    simp only [RedInSlice, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hs
    obtain ⟨⟨hd₁, hd₂⟩, -⟩ := hs
    obtain ⟨f₁, hf₁⟩ := Option.isSome_iff_exists.mp hd₁
    obtain ⟨f₂, hf₂⟩ := Option.isSome_iff_exists.mp hd₂
    obtain ⟨x, y, z, rfl, rfl, hnc, hz⟩ := hv f₁ f₂ hf₁ hf₂
    exact ⟨_, _, .arith hk hnc hz⟩

/-- The steps of an integer arithmetic node whose operands are integers
once they are values. -/
theorem red_arith_int {X : Ctx} {m m' : Mem} {o : ArithOp} {kd : ArithKind} {a b : Ast.Expr} {fe : Bool}
    {ty : QualType} {k₁ k₂ x : RExpr} {sg : Bool} {w : Nat} (hk : arithIntOf kd = some (sg, w))
    (h₁ : ∀ st r, k₁ ≠ .pend st r) (h₂ : ∀ st r, k₂ ≠ .pend st r)
    (hv₁ : ∀ v f, k₁ = .val v f → ∃ x, v = .int x) (hv₂ : ∀ v f, k₂ = .val v f → ∃ x, v = .int x)
    (h : Red X (.op (.arith o kd a b fe) ty [k₁, k₂]) m x m') :
    ∃ x₁ f₁ y₁ f₂ z, k₁ = .val (.int x₁) f₁ ∧ k₂ = .val (.int y₁) f₂ ∧ intArith o sg w x₁ y₁ = some z ∧
      x = .val (.int z) (f₁ ++ f₂) ∧ m' = m := by
  cases h with
  | arith hk' _ hz => rw [hk] at hk'; cases hk'; exact ⟨_, _, _, _, _, rfl, rfl, hz, rfl, rfl⟩
  | farith =>
    obtain ⟨_, rfl⟩ := hv₁ _ _ rfl
    cases ‹FltArith _ _ _ _ _›
  | carith => exfalso; cases kd <;> simp_all [arithIntOf, cplxArithOf]
  | @pendLift _ _ _ i _ _ _ _ hi =>
    match i, hi with
    | 0, hi => simp at hi; exact (h₁ _ _ hi).elim
    | 1, hi => simp at hi; exact (h₂ _ _ hi).elim
  | _ => simp_all [vmStride, storeLhs, compoundLhs]

/-! ### The call, or its value -/

section
variable (X : Ctx) (m : Mem) (r : VarRef) (t : QualType) (lv : SrcPos) (pT : QualType) (lf : SrcPos)
  (es : Array Ast.Expr) (fty : FunType) (gen : Bool) (ty : QualType) (cat : ValueCat) (l : SrcPos) (bf : BlockId)
  (w : Int)

/-- **The call `g(e₁, …, eₙ)` as an operand**: as it is evaluated, before
the call (`CallN`), or, once it has returned, its value `w`. -/
inductive CallV : RExpr → Prop
  | call {k} : CallN X m r t lv pT lf es fty gen ty cat l bf k → CallV k
  | val {fp} : Reads fp → CallV (.val (.int w) fp)
end

section
variable {X : Ctx} {m m' : Mem} {r : VarRef} {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos}
  {es : Array Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos} {bf : BlockId}
  {w : Int} {vs : List Int}

theorem CallV.step {L : Linked} {a : Act} {k r₀ x k' : RExpr}
    (h : CallV ⟨L, a⟩ m r t lv pT lf es fty gen ty cat l bf w k)
    (hb : refBlock ⟨L, a⟩ r = some bf) (hv : pureVals ⟨L, a⟩ m es.toList = some vs)
    (hp : Plug k r₀ x k') (hi : Inert L a m r₀) (hr : Red ⟨L, a⟩ r₀ m x m') :
    m' = m ∧ CallV ⟨L, a⟩ m r t lv pT lf es fty gen ty cat l bf w k' ∧ μ k' < μ k := by
  cases h with
  | call hc =>
    obtain ⟨rfl, hc', hlt⟩ := hc.step hb hv hp hi hr
    exact ⟨rfl, .call hc', hlt⟩
  | val => obtain ⟨rfl, rfl⟩ := plug_val hp; cases hr

theorem CallV.redexes {L : Linked} {a : Act} {k : RExpr} (h : CallV ⟨L, a⟩ m r t lv pT lf es fty gen ty cat l bf w k) :
    Redexes L a m k := by
  cases h with
  | call hc => exact hc.redexes
  | val => exact .val

theorem CallV.reads {k : RExpr} (h : CallV X m r t lv pT lf es fty gen ty cat l bf w k) : Reads k.touched := by
  cases h with
  | call hc => exact hc.reads
  | val hf => exact hf

theorem CallV.rmwOpen {k : RExpr} (h : CallV X m r t lv pT lf es fty gen ty cat l bf w k) : k.rmwOpen = false := by
  cases h with
  | call hc => exact hc.rmwOpen
  | val => rfl

theorem CallV.alike {k : RExpr} (hm : ReadsAlike X m' m) (h : CallV X m r t lv pT lf es fty gen ty cat l bf w k) :
    CallV X m' r t lv pT lf es fty gen ty cat l bf w k := by
  cases h with
  | call hc => exact .call (hc.alike hm)
  | val hf => exact .val hf

theorem CallV.not_pend {k : RExpr} (h : CallV X m r t lv pT lf es fty gen ty cat l bf w k) : ∀ st r, k ≠ .pend st r := by
  cases h with
  | call hc => cases hc <;> simp
  | val => simp

theorem CallV.not_loc {k : RExpr} (h : CallV X m r t lv pT lf es fty gen ty cat l bf w k) : ∀ p fp, k ≠ .loc p fp := by
  cases h with
  | call hc => cases hc <;> simp
  | val => simp

theorem CallV.int {k : RExpr} (h : CallV X m r t lv pT lf es fty gen ty cat l bf w k) :
    ∀ v f, k = .val v f → ∃ x, v = .int x := by
  intro v f he
  cases h with
  | call hc => cases hc <;> cases he
  | val => cases he; exact ⟨_, rfl⟩

theorem CallV.done {k : RExpr} {fp : Footprint} (h : CallV X m r t lv pT lf es fty gen ty cat l bf w k)
    (hd : k.done = some fp) : k = .val (.int w) fp ∧ Reads fp := by
  cases h with
  | call hc => rw [hc.done] at hd; cases hd
  | val hf => simp [RExpr.done] at hd; subst hd; exact ⟨rfl, hf⟩

theorem CallV.not_plugRet_hole {k y k' : RExpr} {fp : Footprint} (h : CallV X m r t lv pT lf es fty gen ty cat l bf w k)
    (hp : PlugRet k (.hole fp) y k') : False := by
  cases h with
  | call hc => exact hc.not_plugRet_hole hp
  | val => cases (plugRet_val hp).1

/-- A call node with its operands done in the operand is the call of `g`,
ready. -/
theorem CallV.call_pos {k x k' : RExpr} {fn args fty' gen' ty' kids}
    (h : CallV X m r t lv pT lf es fty gen ty cat l bf w k) (hv : pureVals X m es.toList = some vs)
    (hp : Plug k (.op (.call fn args fty' gen') ty' kids) x k') (hd : ∀ kd ∈ kids, kd.done.isSome) :
    k' = x ∧ ∃ kas, ArgVals kas vs ∧ k = readyN r t lv pT lf es fty gen ty bf kas := by
  cases h with
  | call hc => exact hc.call_pos hv hp hd
  | val => cases (plug_val hp).1

/-- The operand not yet a value has a step, or is the call ready. -/
theorem CallV.progress {k : RExpr} (h : CallV X m r t lv pT lf es fty gen ty cat l bf w k)
    (hv : pureVals X m es.toList = some vs) (hd : k.done = none) :
    (∃ r₀ x k', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red X r₀ m x m) ∨
      ∃ kas, ArgVals kas vs ∧ k = readyN r t lv pT lf es fty gen ty bf kas := by
  cases h with
  | call hc => exact hc.progress hv
  | val => simp [RExpr.done] at hd

end

/-! ### Memories that keep the caller's -/

/-- The variables of `X` read alike in a memory that keeps `m`, whose
blocks they are below. -/
theorem readsAlike_of_keeps {X : Ctx} {m M : Mem} (hX : ∀ r b, refBlock X r = some b → b < m.next) (hk : Keeps m M) :
    ReadsAlike X M m :=
  readsAlike_of_blocks fun r b hr => hk.old b (hX r b hr)

theorem pureVals_alike {X : Ctx} {m' m : Mem} (h : ReadsAlike X m' m) (es : List Ast.Expr) :
    pureVals X m' es = pureVals X m es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [pureVals, pureVal_alike h e, ih]

/-! ### What a caller assumes of the callee -/

/-- **What a caller in the activation `a` assumes of the function `g`**,
whose block is `bg`, called with the arguments `es` (values `vs`) at the
type `fty`, from a memory sound (`MemOK`) with the callee's
precondition `I`: its block is a definition of the units, not variadic,
with no volatile parameter (`internal`); a ready call of it in an
expression has a call step (`step`); and from the state that step
enters, every execution returns `w` into the caller's expression, in a
memory that keeps the caller's (`Keeps`) and is sound (`ret`). -/
structure CalleeSpec (L : Linked) (E : EnvSpec) (log : List Event) (a : Act) (I : Mem → Prop) (bg : BlockId)
    (es : Array Ast.Expr) (fty : FunType) (vs : List Int) (w : Int) : Prop where
  internal : ∀ {m : Mem} {blk : Block}, MemOK m → I m → m.blocks bg = some blk →
    ∃ u sym d body, blk.kind = .function (some u) sym ∧ L.funDefIn u sym = some (d, body) ∧
      d.type.variadic = false ∧ hasVolParam body = false
  step : ∀ {m : Mem} {r : RExpr} {c : ExprCont} {k : Cont} {stk : List Frame} {fn : Ast.Expr} {gen : Bool}
    {ty : QualType} {kas : List RExpr} {x e' : RExpr}, MemOK m → I m →
    Plug r (.op (.call fn es fty gen) ty (.val (.ptr (.blk bg 0)) [] :: kas)) x e' → ArgVals kas vs →
    ∃ s, CallStep L E log r c k a stk m none s
  ret : ∀ {Q : State → Prop} {m : Mem} {e : RExpr} {c : ExprCont} {k : Cont} {stk : List Frame} {blk : Block}
    {u : Nat} {sym : String} {d : FunctionDecl} {body : FunctionBody} {a' : Act} {m' : Mem} {bs : List BlockId},
    MemOK m → I m → m.blocks bg = some blk → blk.kind = .function (some u) sym →
    L.funDefIn u sym = some (d, body) → BindParams L (Act.start u d body) m body.params.toList (vs.map Val.int) a' m' bs →
    (∃ fp e', PlugRet e (.hole fp) (.val (.int w) fp.settleCall) e') →
    (∀ M fp e', Keeps m M → MemOK M → PlugRet e (.hole fp) (.val (.int w) fp.settleCall) e' →
      Exec L E log Q (.expr e' c k a stk M)) →
    Exec L E log Q (.stmt body.body (.endBlock bs .stop) a' (.internal e c k a :: stk) m')

theorem reads_flatten {fps : List Footprint} (h : ∀ f ∈ fps, Reads f) : Reads fps.flatten := by
  intro t ht
  obtain ⟨f, hf, ht⟩ := List.mem_flatten.mp ht
  exact h f hf t ht

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {I : Mem → Prop} {bg : BlockId}
  {es : Array Ast.Expr} {fty : FunType} {vs : List Int} {w : Int}

/-- **A call step of an expression whose only ready calls are of `g`**
(`hpos`) is the call of `g`, silent, and every execution from it returns
`w` into the expression; the continuation (`hk`) goes on from the
expression with the value in the hole the call left. -/
theorem CalleeSpec.exec (hs : CalleeSpec L E log a I bg es fty vs w) {Q : State → Prop} {r : RExpr} {c : ExprCont}
    {k : Cont} {stk : List Frame} {m : Mem} (hok : MemOK m) (hI : I m)
    (hpos : ∀ fn args fty' gen ty kids x e', Plug r (.op (.call fn args fty' gen) ty kids) x e' →
      (∀ kd ∈ kids, kd.done.isSome) → ∃ fn' gen' ty' kas, ArgVals kas vs ∧
        RExpr.op (.call fn args fty' gen) ty kids = .op (.call fn' es fty gen') ty' (.val (.ptr (.blk bg 0)) [] :: kas))
    (hk : ∀ fn gen ty kas f e', ArgVals kas vs →
      Plug r (.op (.call fn es fty gen) ty (.val (.ptr (.blk bg 0)) [] :: kas)) (.hole f) e' → Reads f →
      (∃ fp e'', PlugRet e' (.hole fp) (.val (.int w) fp.settleCall) e'') ∧
      ∀ M fp e'', Keeps m M → MemOK M → PlugRet e' (.hole fp) (.val (.int w) fp.settleCall) e'' →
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

/-! ### `f(g(e₁, …, eₙ))` -/

/-- The work left in a call whose argument is a call: its source counts
the argument as it evaluates (`esz`, where `μ` counts a call's arguments
as pure, `ew`). -/
def μc : RExpr → Nat
  | .src (.mk (.call f args _ _) _ _ _) => esz f + (args.toList.map esz).sum + 3
  | r => μ r

section
variable (X : Ctx) (m : Mem) (r : VarRef) (t : QualType) (lv : SrcPos) (pT : QualType) (lf : SrcPos)
  (fty : FunType) (gen : Bool) (ty : QualType) (cat : ValueCat) (l : SrcPos) (bf : BlockId)
  (rg : VarRef) (tg : QualType) (lvg : SrcPos) (pTg : QualType) (lfg : SrcPos) (es : Array Ast.Expr)
  (ftyg : FunType) (geng : Bool) (tyg : QualType) (catg : ValueCat) (lg : SrcPos) (bg : BlockId) (w : Int)

/-- **The call `f(g(e₁, …, eₙ))` as it is evaluated in `m`**, before the
call of `f`: its designator (`FnF`), and the call of `g` or its value
`w` (`CallV`). -/
inductive Call1C : RExpr → Prop
  | src : Call1C (.src (call1E r t lv pT lf (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) fty gen ty cat l))
  | op {kf kg} : FnF X m (.mk (.var r) t .lvalue lv) false false pT .rvalue lf bf kf →
      CallV X m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w kg →
      Call1C (.op (.call (decayE r t lv pT lf) #[callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg] fty gen) ty [kf, kg])
end

section
variable {X : Ctx} {m m' : Mem} {r : VarRef} {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos}
  {fty : FunType} {gen : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos} {bf : BlockId}
  {rg : VarRef} {tg : QualType} {lvg : SrcPos} {pTg : QualType} {lfg : SrcPos} {es : Array Ast.Expr}
  {ftyg : FunType} {geng : Bool} {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {bg : BlockId} {w : Int}
  {vs : List Int}

theorem Call1C.step {L : Linked} {a : Act} {k r₀ x k' : RExpr}
    (h : Call1C ⟨L, a⟩ m r t lv pT lf fty gen ty cat l bf rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w k)
    (hbf : refBlock ⟨L, a⟩ r = some bf) (hbg : refBlock ⟨L, a⟩ rg = some bg)
    (hv : pureVals ⟨L, a⟩ m es.toList = some vs) (hp : Plug k r₀ x k') (hi : Inert L a m r₀)
    (hr : Red ⟨L, a⟩ r₀ m x m') :
    m' = m ∧ Call1C ⟨L, a⟩ m r t lv pT lf fty gen ty cat l bf rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w k' ∧
      μc k' < μc k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    obtain ⟨rfl, rfl⟩ := red_call_src hr
    exact ⟨rfl, .op .src (.call .src), by simp [μc, μ, μl, esz]⟩
  | op hf hg =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · exact absurd rfl (hi.notCall _ _ _ _ _ _)
    · obtain ⟨rfl, hf', hlt⟩ := hf.step hbf hp₁ hr
      exact ⟨rfl, .op hf' hg, by simp only [μc, μ, μl]; omega⟩
    · obtain ⟨rfl, hg', hlt⟩ := hg.step hbg hv hp₁ hi hr
      exact ⟨rfl, .op hf hg', by simp only [μc, μ, μl]; omega⟩

theorem Call1C.redexes {L : Linked} {a : Act} {k : RExpr}
    (h : Call1C ⟨L, a⟩ m r t lv pT lf fty gen ty cat l bf rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w k) :
    Redexes L a m k := by
  cases h with
  | src => exact .src (by intros; simp)
  | op hf hg =>
    refine .op (.inr ⟨_, _, _, _, _, _, rfl, fun i st r => ?_⟩) (fun k hk => ?_)
    · match i with
      | 0 => simpa using hf.not_pend
      | 1 => simp; rintro rfl; exact hg.not_pend _ _ rfl
      | _ + 2 => simp
    · simp at hk; rcases hk with rfl | rfl
      · exact hf.redexes
      · exact hg.redexes

theorem Call1C.reads {k : RExpr}
    (h : Call1C X m r t lv pT lf fty gen ty cat l bf rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w k) :
    Reads k.touched := by
  cases h with
  | src => exact reads_nil
  | op hf hg => simpa [RExpr.touched, touchedList] using reads_append hf.reads hg.reads

theorem Call1C.rmwOpen {k : RExpr}
    (h : Call1C X m r t lv pT lf fty gen ty cat l bf rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w k) :
    k.rmwOpen = false := by
  cases h with
  | src => rfl
  | op hf hg => simp [RExpr.rmwOpen, heldRead_call, rmwOpenList, hf.rmwOpen, hg.rmwOpen]

theorem Call1C.done {k : RExpr}
    (h : Call1C X m r t lv pT lf fty gen ty cat l bf rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w k) :
    k.done = none := by
  cases h <;> rfl

theorem Call1C.alike {k : RExpr} (hm : ReadsAlike X m' m)
    (h : Call1C X m r t lv pT lf fty gen ty cat l bf rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w k) :
    Call1C X m' r t lv pT lf fty gen ty cat l bf rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w k := by
  cases h with
  | src => exact .src
  | op hf hg => exact .op (hf.alike hm) (hg.alike hm)

/-- A call node with its operands done in `f(g(…))` is the call of `f`
ready, or the call of `g` ready. -/
theorem Call1C.call_pos {k x k' : RExpr} {fn args fty' gen' ty' kids}
    (h : Call1C X m r t lv pT lf fty gen ty cat l bf rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w k)
    (hv : pureVals X m es.toList = some vs)
    (hp : Plug k (.op (.call fn args fty' gen') ty' kids) x k') (hd : ∀ kd ∈ kids, kd.done.isSome) :
    (∃ fpa, Reads fpa ∧ k = ready1 r t lv pT lf (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) fty gen ty bf w fpa) ∨
    ∃ kf kas, FnF X m (.mk (.var r) t .lvalue lv) false false pT .rvalue lf bf kf ∧ ArgVals kas vs ∧
      RExpr.op (.call fn args fty' gen') ty' kids = readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas ∧
      k = .op (.call (decayE r t lv pT lf) #[callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg] fty gen) ty
        [kf, readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas] ∧
      k' = .op (.call (decayE r t lv pT lf) #[callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg] fty gen) ty [kf, x] := by
  cases h with
  | src => cases (plug_src hp).1
  | @op kf kg hf hg =>
    rcases plug_pair hp with ⟨he, rfl⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, rfl⟩
    · cases he
      obtain ⟨ff, hff⟩ := Option.isSome_iff_exists.mp (hd kf (by simp))
      obtain ⟨rfl, rfl⟩ := hf.done hff
      obtain ⟨fg, hfg⟩ := Option.isSome_iff_exists.mp (hd kg (by simp))
      obtain ⟨rfl, hrg⟩ := hg.done hfg
      exact .inl ⟨fg, hrg, rfl⟩
    · exact (hf.not_plug_call hp₁).elim
    · obtain ⟨rfl, kas, hav, rfl⟩ := hg.call_pos hv hp₁ hd
      rcases readyN_plug hav hp₁ with ⟨he, -⟩ | ⟨_, _, he⟩
      · exact .inr ⟨kf, kas, hf, hav, he, rfl, rfl⟩
      · cases he

/-- The call not ready has a step, or a ready call of `g`. -/
theorem Call1C.progress {k : RExpr}
    (h : Call1C X m r t lv pT lf fty gen ty cat l bf rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w k)
    (hv : pureVals X m es.toList = some vs)
    (hS : ¬ ∃ fpa, Reads fpa ∧ k = ready1 r t lv pT lf (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) fty gen ty bf w fpa) :
    (∃ r₀ x k', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red X r₀ m x m) ∨
      ∃ kas x k', ArgVals kas vs ∧ Plug k (readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas) x k' := by
  cases h with
  | src => exact .inl ⟨_, _, _, .here, rfl, .unfold rfl⟩
  | @op kf kg hf hg =>
    cases hdf : kf.done with
    | none =>
      obtain ⟨r₀, x, k', hp, hb, hr⟩ := hf.progress hdf
      exact .inl ⟨r₀, x, _, .kid (i := 0) rfl hp, hb, hr⟩
    | some ff =>
      obtain ⟨rfl, rfl⟩ := hf.done hdf
      cases hdg : kg.done with
      | none =>
        rcases hg.progress hv hdg with ⟨r₀, x, k', hp, hb, hr⟩ | ⟨kas, hav, rfl⟩
        · exact .inl ⟨r₀, x, _, .kid (i := 1) rfl hp, hb, hr⟩
        · exact .inr ⟨kas, .hole [], _, hav, .kid (i := 1) rfl .here⟩
      | some fg =>
        obtain ⟨rfl, hrg⟩ := hg.done hdg
        exact absurd ⟨fg, hrg, rfl⟩ hS
end

/-- **Up to the call of `f` in `f(g(e₁, …, eₙ))`**: from the call's
source, in a continuation not in an `asm` (`NotAsm`), with `f`'s
designator resolving to `bf` and `g`'s to `bg`, `g`'s arguments having
the values `vs` (`pureVals`) and `g` meeting `CalleeSpec` for its
return value `w` in every memory that keeps `m₀` (`hI`), from a sound
memory `m₀` the caller's variables are in (`hX`), every execution makes
the call of `g` and reaches the call of `f` ready to be made, its
argument `w`, in a sound memory that keeps `m₀`. -/
theorem exec_call1Call {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {a : Act} {I : Mem → Prop}
    {r : VarRef} {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos} {fty : FunType} {gen : Bool}
    {ty : QualType} {cat : ValueCat} {l : SrcPos} {bf : BlockId} {rg : VarRef} {tg : QualType} {lvg : SrcPos}
    {pTg : QualType} {lfg : SrcPos} {es : Array Ast.Expr} {ftyg : FunType} {geng : Bool} {tyg : QualType}
    {catg : ValueCat} {lg : SrcPos} {bg : BlockId} {w : Int} {vs : List Int} {c : ExprCont} {kk : Cont}
    {stk : List Frame} {m₀ : Mem}
    (hc : NotAsm c) (hs : CalleeSpec L E log a I bg es ftyg vs w) (hI : ∀ M, Keeps m₀ M → MemOK M → I M)
    (hok₀ : MemOK m₀) (hX : ∀ x b, refBlock ⟨L, a⟩ x = some b → b < m₀.next)
    (hbf : refBlock ⟨L, a⟩ r = some bf) (hbg : refBlock ⟨L, a⟩ rg = some bg)
    (hv : pureVals ⟨L, a⟩ m₀ es.toList = some vs) :
    Exec L E log (fun s => ∃ M fpa, Keeps m₀ M ∧ MemOK M ∧ Reads fpa ∧
        s = .expr (ready1 r t lv pT lf (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) fty gen ty bf w fpa) c kk a stk M)
      (.expr (.src (call1E r t lv pT lf (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) fty gen ty cat l)) c kk a
        stk m₀) := by
  have hpv : ∀ {M}, Keeps m₀ M → pureVals ⟨L, a⟩ M es.toList = some vs := fun hk => by
    rw [pureVals_alike (readsAlike_of_keeps hX hk)]; exact hv
  refine exec_calls_stop (L := L) (E := E) (log := log) (c := c) (k := kk) (a := a) (stk := stk)
    (fun M k => (Keeps m₀ M ∧ MemOK M) ∧
      Call1C ⟨L, a⟩ M r t lv pT lf fty gen ty cat l bf rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w k)
    (fun _ k => ∃ fpa, Reads fpa ∧
      k = ready1 r t lv pT lf (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) fty gen ty bf w fpa)
    μc hc ?_ ?_ ?_ ?_ ?_ m₀ _ ⟨⟨Keeps.refl hok₀.fresh, hok₀⟩, .src⟩
  · rintro M k ⟨⟨hk, hok⟩, hf⟩ (hd | ⟨fpa, hfa, rfl⟩)
    · rw [hf.done] at hd; cases hd
    · exact .done ⟨M, fpa, hk, hok, hfa, rfl⟩
  · rintro M k ⟨⟨hk, hok⟩, hf⟩ hd hS
    have hrd := hf.redexes
    refine ⟨hrd.plug, hrd.plugRet, not_exprConflict_of_reads hf.reads, ?_⟩
    intro fn args fty' gen' ty' kids x e' hplug hkd _
    rcases hf.call_pos (hpv hk) hplug hkd with hS' | ⟨kf, kas, -, hav, he, -, -⟩
    · exact absurd hS' hS
    · rw [he] at hplug
      obtain ⟨s, hs'⟩ := hs.step hok (hI M hk hok) hplug hav
      exact ⟨none, s, hs'⟩
  · rintro M k ⟨⟨hk, hok⟩, hf⟩ hd hS
    have hnc := not_exprConflict_of_reads hf.reads
    rcases hf.progress (hpv hk) hS with ⟨r₀, x, r', hp₀, hb, hr⟩ | ⟨kas, x, r', hav, hp₀⟩
    · exact ⟨_, .exprStep hnc (by unfold PlugRed; simp only [hb]; exact hp₀) hr⟩
    · obtain ⟨s, hs'⟩ := hs.step hok (hI M hk hok) hp₀ hav
      exact ⟨s, .call hnc hs' hf.rmwOpen⟩
  · rintro M k ⟨⟨hk, hok⟩, hf⟩ hd hS r₀ x r' m' hp₀ hin hr
    obtain ⟨rfl, hf', hlt⟩ := hf.step hbf hbg (hpv hk) hp₀ hin hr
    exact ⟨⟨⟨hk, hok⟩, hf'⟩, hlt⟩
  · rintro M k ⟨⟨hk, hok⟩, hf⟩ hd hS l' s hcs'
    refine hs.exec hok (hI M hk hok) (fun fn args fty' gen' ty' kids x e' hp hkd => ?_)
      (fun fn gen' ty' kas f e' hav hp hfr => ?_) hcs'
    · rcases hf.call_pos (hpv hk) hp hkd with hS' | ⟨kf, kas, -, hav, he, -, -⟩
      · exact absurd hS' hS
      · exact ⟨_, _, _, kas, hav, he⟩
    · have hkd : ∀ kd ∈ RExpr.val (.ptr (.blk bg 0)) [] :: kas, kd.done.isSome := by
        intro kd hkd; simp at hkd; rcases hkd with rfl | hkd
        · simp [RExpr.done]
        · exact hav.done kd hkd
      rcases hf.call_pos (hpv hk) hp hkd with hS' | ⟨kf, kas', hff, hav', he, rfl, rfl⟩
      · exact absurd hS' hS
      cases he
      refine ⟨⟨f, _, .kid (i := 1) rfl .here⟩, fun M' fp e'' hk' hok' hpr => ?_⟩
      rcases plugRet_pair_eq hpr with ⟨he, -⟩ | ⟨k₁, hpr₁, rfl⟩ | ⟨k₂, hpr₂, rfl⟩
      · cases he
      · exact (hff.not_plugRet_hole hpr₁).elim
      obtain ⟨he, rfl⟩ := plugRet_hole hpr₂
      cases he
      have hX' : ∀ x b, refBlock ⟨L, a⟩ x = some b → b < M.next := fun x b hb =>
        Nat.lt_of_lt_of_le (hX x b hb) hk.next_le
      refine .done (.inr ⟨M', _, rfl, ⟨⟨hk.trans hk', hok'⟩,
        .op (hff.alike (readsAlike_of_keeps hX' hk')) (.val (reads_settleCall hfr))⟩, ?_⟩)
      simp [μc, μ, μl]

end VerifiedCC.Logic
