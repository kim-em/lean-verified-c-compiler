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
* `x = p ∘ g(e₁, …, eₙ)`, an assignment to an integer variable
  (`AsgVar`: a non-volatile integer variable with a cell) of an integer
  operation whose left operand `p` is pure (`OpC`, the operation's forms;
  `AsgC`, the assignment's): every execution makes the call and stores
  the result (`exec_asgCall`).

Each form has a measure of the work left outside the call (`μc` for
`Call1C`, `μa` for `AsgC`), which every step outside the callee
decreases.

What they assume of `g` (`CalleeSpec`): its block, a definition of the
units with no volatile parameter and not variadic, a call step from
every ready call of it, and, from the state that step enters, every
execution returns `w` into the caller's expression. `I` is a
precondition of the call, asked of the memory it is made in; at the
return the memory is `Keeps` of that one (so it reads the caller's
variables alike, `ReadsAlike`) and `MemOK`, and need not satisfy `I`
again.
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
  notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
  notVolRMWRedex := by simp [VolRMWRedex]
  notUB := by
    have hred : ∀ m₁, RedInSlice L.target (L.enums a₀.unit) (.op (.arith o kd a b fe) ty [k₁, k₂]) →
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
  (w : Val)

/-- **The call `g(e₁, …, eₙ)` as an operand**: as it is evaluated, before
the call (`CallN`), or, once it has returned, its value `w`. -/
inductive CallV : RExpr → Prop
  | call {k} : CallN X m r t lv pT lf es fty gen ty cat l bf k → CallV k
  | val {fp} : Reads fp → CallV (.val w fp)
end

section
variable {X : Ctx} {m m' : Mem} {r : VarRef} {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos}
  {es : Array Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos} {bf : BlockId}
  {w : Val} {vs : List Val}

theorem CallV.step {L : Linked} {a : Act} {k r₀ x k' : RExpr}
    (h : CallV ⟨L, a⟩ m r t lv pT lf es fty gen ty cat l bf w k)
    (hb : refBlock ⟨L, a⟩ r = some bf) (hv : argVals ⟨L, a⟩ m es.toList = some vs)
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

theorem CallV.int {k : RExpr} {w : Int} (h : CallV X m r t lv pT lf es fty gen ty cat l bf (.int w) k) :
    ∀ v f, k = .val v f → ∃ x, v = .int x := by
  intro v f he
  cases h with
  | call hc => cases hc <;> cases he
  | val => cases he; exact ⟨_, rfl⟩

theorem CallV.done {k : RExpr} {fp : Footprint} (h : CallV X m r t lv pT lf es fty gen ty cat l bf w k)
    (hd : k.done = some fp) : k = .val w fp ∧ Reads fp := by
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
    (h : CallV X m r t lv pT lf es fty gen ty cat l bf w k) (hv : argVals X m es.toList = some vs)
    (hp : Plug k (.op (.call fn args fty' gen') ty' kids) x k') (hd : ∀ kd ∈ kids, kd.done.isSome) :
    k' = x ∧ ∃ kas, ArgVals kas vs ∧ k = readyN r t lv pT lf es fty gen ty bf kas := by
  cases h with
  | call hc => exact hc.call_pos hv hp hd
  | val => cases (plug_val hp).1

/-- The operand not yet a value has a step, or is the call ready. -/
theorem CallV.progress {k : RExpr} (h : CallV X m r t lv pT lf es fty gen ty cat l bf w k)
    (hv : argVals X m es.toList = some vs) (hd : k.done = none) :
    (∃ r₀ x k', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red X r₀ m x m) ∨
      ∃ kas, ArgVals kas vs ∧ k = readyN r t lv pT lf es fty gen ty bf kas := by
  cases h with
  | call hc => exact hc.progress hv
  | val => simp [RExpr.done] at hd

end

/-! ### Memories that keep the caller's -/

/-- The pure expressions of `X` read alike in a memory that keeps a
fresh `m` (`Keeps.liveAlike`). -/
theorem readsAlike_of_keeps {X : Ctx} {m M : Mem} (hf : Mem.Fresh m) (hk : Keeps m M) : ReadsAlike X M m :=
  hk.liveAlike hf

/-! ### What a caller assumes of the callee -/

/-- **What a caller in the activation `a` assumes of the function `g`**,
whose block is `bg`, called with the arguments `es` (values `vs`, integers or pointers) at the
type `fty`, from a memory sound (`MemOK`) with the callee's
precondition `I`: its block is a definition of the units, not variadic,
with no volatile parameter (`internal`); a ready call of it in an
expression has a call step (`step`); and from the state that step
enters, every execution returns `w` (an integer or a pointer) into the caller's expression, in a
memory that keeps the caller's (`Keeps`) and is sound (`ret`). -/
structure CalleeSpec (L : Linked) (E : EnvSpec) (log : List Event) (a : Act) (I : Mem → Prop) (bg : BlockId)
    (es : Array Ast.Expr) (fty : FunType) (vs : List Val) (w : Val) : Prop where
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
    (∀ M fp e', Keeps m M → MemOK M → PlugRet e (.hole fp) (.val w fp.settleCall) e' →
      Exec L E log Q (.expr e' c k a stk M)) →
    Exec L E log Q (.stmt body.body (.endBlock bs .stop) a' (.internal e c k a :: stk) m')

theorem reads_flatten {fps : List Footprint} (h : ∀ f ∈ fps, Reads f) : Reads fps.flatten := by
  intro t ht
  obtain ⟨f, hf, ht⟩ := List.mem_flatten.mp ht
  exact h f hf t ht

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {I : Mem → Prop} {bg : BlockId}
  {es : Array Ast.Expr} {fty : FunType} {vs : List Val} {w : Val}

/-- **A call step of an expression whose only ready calls are of `g`**
(`hpos`) is the call of `g`, silent, and every execution from it returns
`w` into the expression; the continuation (`hk`) goes on from the
expression with the value in the hole the call left. -/
theorem CalleeSpec.exec (hs : CalleeSpec L E log a I bg es fty vs w) {Q : State → Prop} {r : RExpr} {c : ExprCont}
    {k : Cont} {stk : List Frame} {m : Mem} (hok : MemOK m) (hI : I m)
    (hpos : ∀ fn args fty' gen ty kids x e', Plug r (.op (.call fn args fty' gen) ty kids) x e' →
      (∀ kd ∈ kids, kd.done.isSome) → ∃ fn' gen' ty' kas, ArgVals kas vs ∧
        RExpr.op (.call fn args fty' gen) ty kids = .op (.call fn' es fty gen') ty' (.val (.ptr (.blk bg 0 .whole)) [] :: kas))
    (hk : ∀ fn gen ty kas f e', ArgVals kas vs →
      Plug r (.op (.call fn es fty gen) ty (.val (.ptr (.blk bg 0 .whole)) [] :: kas)) (.hole f) e' → Reads f →
      (∃ fp e'', PlugRet e' (.hole fp) (.val w fp.settleCall) e'') ∧
      ∀ M fp e'', Keeps m M → MemOK M → PlugRet e' (.hole fp) (.val w fp.settleCall) e'' →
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

/-! ### Callees that compare pointers -/

/-- **`CalleeSpec` for a callee that may compare pointers**: as
`CalleeSpec`, but the memory it returns in keeps the caller's only up to
its list of placement constraints (`KeepsP`, which says nothing of that
list: a caller needing an earlier placement fact needs a callee proof
that keeps it). Every `CalleeSpec` is one (`CalleeSpec.toP`). -/
structure CalleeSpecP (L : Linked) (E : EnvSpec) (log : List Event) (a : Act) (I : Mem → Prop) (bg : BlockId)
    (es : Array Ast.Expr) (fty : FunType) (vs : List Val) (w : Val) : Prop where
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
    (∀ M fp e', KeepsP m M → MemOK M → PlugRet e (.hole fp) (.val w fp.settleCall) e' →
      Exec L E log Q (.expr e' c k a stk M)) →
    Exec L E log Q (.stmt body.body (.endBlock bs .stop) a' (.internal e c k a :: stk) m')

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {I : Mem → Prop} {bg : BlockId}
  {es : Array Ast.Expr} {fty : FunType} {vs : List Val} {w : Val}

/-- A callee that keeps the caller's memory keeps it up to constraints. -/
theorem CalleeSpec.toP (hs : CalleeSpec L E log a I bg es fty vs w) : CalleeSpecP L E log a I bg es fty vs w where
  internal := hs.internal
  step := hs.step
  ret hok hI hb hkd hdef hbind hex hk :=
    hs.ret hok hI hb hkd hdef hbind hex fun M fp e' hk' hok' hpr => hk M fp e' (KeepsP.of_keeps hk') hok' hpr

/-- **`CalleeSpec.exec` for a callee that may compare pointers**: the
continuation is given a memory kept up to constraints (`KeepsP`). -/
theorem CalleeSpecP.exec (hs : CalleeSpecP L E log a I bg es fty vs w) {Q : State → Prop} {r : RExpr}
    {c : ExprCont} {k : Cont} {stk : List Frame} {m : Mem} (hok : MemOK m) (hI : I m)
    (hpos : ∀ fn args fty' gen ty kids x e', Plug r (.op (.call fn args fty' gen) ty kids) x e' →
      (∀ kd ∈ kids, kd.done.isSome) → ∃ fn' gen' ty' kas, ArgVals kas vs ∧
        RExpr.op (.call fn args fty' gen) ty kids = .op (.call fn' es fty gen') ty' (.val (.ptr (.blk bg 0 .whole)) [] :: kas))
    (hk : ∀ fn gen ty kas f e', ArgVals kas vs →
      Plug r (.op (.call fn es fty gen) ty (.val (.ptr (.blk bg 0 .whole)) [] :: kas)) (.hole f) e' → Reads f →
      (∃ fp e'', PlugRet e' (.hole fp) (.val w fp.settleCall) e'') ∧
      ∀ M fp e'', KeepsP m M → MemOK M → PlugRet e' (.hole fp) (.val w fp.settleCall) e'' →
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
      CallV X m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg (.int w) kg →
      Call1C (.op (.call (decayE r t lv pT lf) #[callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg] fty gen) ty [kf, kg])
end

section
variable {X : Ctx} {m m' : Mem} {r : VarRef} {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos}
  {fty : FunType} {gen : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos} {bf : BlockId}
  {rg : VarRef} {tg : QualType} {lvg : SrcPos} {pTg : QualType} {lfg : SrcPos} {es : Array Ast.Expr}
  {ftyg : FunType} {geng : Bool} {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {bg : BlockId} {w : Int}
  {vs : List Val}

theorem Call1C.step {L : Linked} {a : Act} {k r₀ x k' : RExpr}
    (h : Call1C ⟨L, a⟩ m r t lv pT lf fty gen ty cat l bf rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w k)
    (hbf : refBlock ⟨L, a⟩ r = some bf) (hbg : refBlock ⟨L, a⟩ rg = some bg)
    (hv : argVals ⟨L, a⟩ m es.toList = some vs) (hp : Plug k r₀ x k') (hi : Inert L a m r₀)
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
    (hv : argVals X m es.toList = some vs)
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
    (hv : argVals X m es.toList = some vs)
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
the values `vs` (`argVals`) and `g` meeting `CalleeSpec` for its
return value `w` in every memory that keeps `m₀` (`hI`), from a sound
memory `m₀`, every execution makes
the call of `g` and reaches the call of `f` ready to be made, its
argument `w`, in a sound memory that keeps `m₀`. -/
theorem exec_call1Call {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {a : Act} {I : Mem → Prop}
    {r : VarRef} {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos} {fty : FunType} {gen : Bool}
    {ty : QualType} {cat : ValueCat} {l : SrcPos} {bf : BlockId} {rg : VarRef} {tg : QualType} {lvg : SrcPos}
    {pTg : QualType} {lfg : SrcPos} {es : Array Ast.Expr} {ftyg : FunType} {geng : Bool} {tyg : QualType}
    {catg : ValueCat} {lg : SrcPos} {bg : BlockId} {w : Int} {vs : List Val} {c : ExprCont} {kk : Cont}
    {stk : List Frame} {m₀ : Mem}
    (hc : NotAsm c) (hs : CalleeSpec L E log a I bg es ftyg vs (.int w)) (hI : ∀ M, Keeps m₀ M → MemOK M → I M)
    (hok₀ : MemOK m₀) (hbf : refBlock ⟨L, a⟩ r = some bf) (hbg : refBlock ⟨L, a⟩ rg = some bg)
    (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs) :
    Exec L E log (fun s => ∃ M fpa, Keeps m₀ M ∧ MemOK M ∧ Reads fpa ∧
        s = .expr (ready1 r t lv pT lf (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) fty gen ty bf w fpa) c kk a stk M)
      (.expr (.src (call1E r t lv pT lf (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) fty gen ty cat l)) c kk a
        stk m₀) := by
  have hpv : ∀ {M}, Keeps m₀ M → argVals ⟨L, a⟩ M es.toList = some vs := fun hk => by
    rw [argVals_alike (readsAlike_of_keeps hok₀.fresh hk)]; exact hv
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
    · have hkd : ∀ kd ∈ RExpr.val (.ptr (.blk bg 0 .whole)) [] :: kas, kd.done.isSome := by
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
      refine .done (.inr ⟨M', _, rfl, ⟨⟨hk.trans hk', hok'⟩,
        .op (hff.alike (readsAlike_of_keeps hk.fresh hk')) (.val (reads_settleCall hfr))⟩, ?_⟩)
      simp [μc, μ, μl]

/-! ### An assignment whose right operand is not pure -/

/-- The left operand of `lhs = …`: a non-volatile integer variable whose
object is the cell `b`, read with chunk `.int n s` and alignment `al`
(`Asg`, without the right operand's value). -/
structure AsgVar (X : Ctx) (m : Mem) (lhs : Ast.Expr) (b n : Nat) (s : Bool) (al : Nat) : Prop where
  var : ∃ r t l, lhs = .mk (.var r) t .lvalue l ∧ refBlock X r = some b ∧ intTy t = true ∧ declVol X r = false ∧
    accessOf X.L.target (X.L.enums X.act.unit) t = some (.int n s, al)
  cell : CellAt m b n al

/-- The right operand of an assignment as it is evaluated: not a pending
store, and, once done, the integer `v` with a footprint of reads. -/
def RhsV (v : Int) (kr : RExpr) : Prop :=
  (∀ st e, kr ≠ .pend st e) ∧ ∀ f, kr.done = some f → kr = .val (.int v) f ∧ Reads f

/-- The constant `v`. -/
abbrev constE (v : Int) : Ast.Expr := .mk (.intConst v) (.mk (.int .int) {} none) .rvalue default

section
variable {X : Ctx} {m : Mem} {lhs rhs : Ast.Expr} {b n : Nat} {s : Bool} {al : Nat} {v : Int}

/-- The assignment of `v` itself (`Asg`, its right operand the constant
`v`): the pending store's lemmas apply. -/
theorem AsgVar.asg (h : AsgVar X m lhs b n s al) : Asg X m lhs (constE v) b n s al v :=
  ⟨h.var, h.cell, rfl⟩

theorem AsgVar.of_blocks {m' : Mem} (h : AsgVar X m lhs b n s al) (hb : m'.blocks b = m.blocks b) :
    AsgVar X m' lhs b n s al :=
  ⟨h.var, by obtain ⟨blk, hb', hok⟩ := h.cell; exact ⟨blk, hb.trans hb', hok⟩⟩

theorem AsgVar.red_val (h : AsgVar X m lhs b n s al) {ty : QualType} {kl kr : RExpr} (hl : PE X m lhs kl)
    (hr : RhsV v kr) {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red X (.op (.assign lhs rhs) ty [kl, kr]) m (.val v' fp') m') :
    v' = .int v ∧ m' = storeMem m b n v ∧ fp'.getLast? = some (asgTouch lhs b n s) ∧ Reads fp'.dropLast := by
  have hcell := h.cell
  obtain ⟨r, t, l, rfl, hb, hit, hdv, ha⟩ := h.var
  obtain ⟨ik, htk, hkb, htv⟩ := intTy_ty hit
  cases hred
  all_goals first
    | (simp [Ast.Expr.ty, htv] at *; done)
    | (simp [Ast.Expr.ty, htk] at *; done)
    | (cases hl; done)
    | skip
  have hacc := ‹accessOf X.L.target (X.L.enums X.act.unit) (Expr.mk _ t _ _).ty = some _›
  have hst := ‹m.Store _ _ _ _ _ _ _›
  simp only [Ast.Expr.ty, ha, Option.some.injEq, Prod.mk.injEq] at hacc
  obtain ⟨rfl, rfl⟩ := hacc
  obtain ⟨b'', hb'', hkl⟩ := hl.var_done (by simp [RExpr.done])
  rw [hb] at hb''; cases hb''; cases hkl
  obtain ⟨hkr, hf⟩ := hr.2 _ rfl
  cases hkr
  obtain ⟨rfl, rfl, rfl⟩ := store_cell_inv hcell hst
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp [asgTouch, Chunk.size, MemberRepr, memberPath, touchKindAt, rootedLv]
  · simpa using hf

/-- **The steps of the node**: the store, made or deferred. -/
theorem AsgVar.red_node (h : AsgVar X m lhs b n s al) {ty : QualType} {kl kr : RExpr} (hl : PE X m lhs kl)
    (hr : RhsV v kr) {r' : RExpr} {m' : Mem} (hred : Red X (.op (.assign lhs rhs) ty [kl, kr]) m r' m') :
    (∃ fp, r' = .val (.int v) fp ∧ m' = storeMem m b n v) ∨
      (∃ fp, r' = .pend (asgPend b n v) (.val (.int v) fp) ∧ m' = m) := by
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨rfl, rfl, -⟩ := h.red_val hl hr hred
    exact .inl ⟨fp', rfl, rfl⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f ks m₀ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨rfl, rfl, hl', -⟩ := h.red_val hl hr hin
      rw [hl'] at hlast
      cases hlast
      refine .inr ⟨fp₀, ?_, ?_⟩
      · obtain ⟨blk, hb, hok⟩ := h.cell
        simp only [asgTouch] at hb₁ hb₂ ⊢
        rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
        simp [storeMem, hb, Mem.update] at hb₂
        subst hb₂
        have hlen : ((bytesOfInt n v).map VerifiedCC.C.AByte.int).length = n := by simp [bytesOfInt]
        have := getBytes_setBytes blk ((bytesOfInt n v).map VerifiedCC.C.AByte.int)
        rw [hlen] at this
        simp [asgPend, this, rmwNode]
      · obtain ⟨blk, hb, hok⟩ := h.cell
        simp only [asgTouch] at hb₁ hb₂ ⊢
        rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
        have hb₂' := hb₂
        simp [storeMem, hb, Mem.update] at hb₂'
        subst hb₂'
        exact storeMem_revert hb
    | @pendLift _ _ _ i _ _ _ _ hk =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; exact absurd hl PE.not_pend
      | 1, hk => simp at hk; exact (hr.1 _ _ hk).elim
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .op _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)

/-- The node with its operands done has a step, in any memory where the
cell is one. -/
theorem AsgVar.red_exists (h : AsgVar X m lhs b n s al) {ty : QualType} {kl kr : RExpr} (hl : PE X m lhs kl)
    (hr : RhsV v kr) (hdl : kl.done.isSome) (hdr : kr.done.isSome) {m₁ : Mem} (hc : CellAt m₁ b n al) :
    ∃ r' m', Red X (.op (.assign lhs rhs) ty [kl, kr]) m₁ r' m' := by
  obtain ⟨r, t, l, rfl, hb, hit, hdv, ha⟩ := h.var
  obtain ⟨ik, htk, hkb, htv⟩ := intTy_ty hit
  obtain ⟨b', hb', rfl⟩ := hl.var_done hdl
  rw [hb] at hb'; cases hb'
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hdr
  obtain ⟨rfl, hfr⟩ := hr.2 f hf
  exact ⟨_, _, .assign (by simpa [Ast.Expr.ty] using htv) (by simpa [Ast.Expr.ty] using ha)
    (noConflict_reads (by simp [reads_nil, hfr])) (store_cell hc v) (not_writeClash_reads (by simpa using hfr) _)⟩

/-- **The node is not undefined.** -/
theorem AsgVar.not_redUB (h : AsgVar X m lhs b n s al) {ty : QualType} {kl kr : RExpr} (hl : PE X m lhs kl)
    (hr : RhsV v kr) : ¬ RedUB X (.op (.assign lhs rhs) ty [kl, kr]) m := by
  have hcell := h.cell
  obtain ⟨r, t, l, rfl, hb, hit, hdv, ha⟩ := h.var
  obtain ⟨ik, htk, hkb, htv⟩ := intTy_ty hit
  intro hu
  cases hu with
  | placed hrm hs hn =>
    exact hn (h.red_exists hl hr (hs.1 _ (by simp)) (hs.1 _ (by simp)) (cellAt_revealMore hrm hcell))
  | picked _ hrc =>
    obtain ⟨_, _, _, _, hrt, -⟩ := hrc
    simp [readTarget] at hrt
  | volObj hacc htv' hen hva hres hb₁ hvt hs =>
    rcases hl.var_cases with rfl | ⟨b', hb', rfl⟩
    · simp [accessed] at hacc
    rw [hb] at hb'; cases hb'
    cases kr <;> simp only [accessed, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    obtain ⟨hbe, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
    subst hbe
    obtain ⟨blk, hbk, hok⟩ := hcell
    rw [hbk] at hb₁; cases hb₁
    exact not_volTouch (by simpa using namedObj_var hdv) hok.2.2.2.2.2.2.1 hvt
  | volCplxStore hvol => simp [Ast.Expr.ty, htv] at hvol
  | nullptrAccess hn =>
    rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> cases kr <;> simp [NullptrRedex, Ast.Expr.ty, htk] at hn
  | bitField _ hbf => cases hbf; cases hl
  | volBitField hba => rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [bfAccessed] at hba
  | volAgg hacc _ _ htc =>
    rcases hl.var_cases with rfl | ⟨_, _, rfl⟩
    · simp [accessed] at hacc
    cases kr <;> simp only [accessed, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    simp [Ast.Expr.ty, htk] at htc
  | earlyRead hl' => simp [compoundLhs] at hl'
  | earlyVolObj hl' => simp [compoundLhs] at hl'
  | volVa hva => simp [vaAccessed] at hva

theorem AsgVar.inert_node {L : Linked} {a : Act} (h : AsgVar ⟨L, a⟩ m lhs b n s al) {ty : QualType} {kl kr : RExpr}
    (hl : PE ⟨L, a⟩ m lhs kl) (hr : RhsV v kr) : Inert L a m (.op (.assign lhs rhs) ty [kl, kr]) := by
  have h' := h
  obtain ⟨r, t, l, rfl, hb, hit, hdv, ha⟩ := h.var
  obtain ⟨ik, htk, hkb, htv⟩ := intTy_ty hit
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by
      intro _ _ _ _ hv
      cases hv with
      | store hvol => simp [Ast.Expr.ty, htv] at hvol
    notVolRedex := by
      rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> cases kr <;> simp [VolRedex, Ast.Expr.ty, htv]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      simp [AggNodeIn, Ast.Expr.ty, htk] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := h'.not_redUB hl hr
    slice := fun hs => h'.red_exists hl hr (hs.1 _ (by simp)) (hs.1 _ (by simp)) h'.cell }
end

/-! ### `p ∘ g(e₁, …, eₙ)` -/

/-- The integer operation `p ∘ g(e₁, …, eₙ)`. -/
abbrev opCE (o : ArithOp) (kd : ArithKind) (p : Ast.Expr) (fe : Bool) (tyo : QualType) (cato : ValueCat) (lo : SrcPos)
    (rg : VarRef) (tg : QualType) (lvg : SrcPos) (pTg : QualType) (lfg : SrcPos) (es : Array Ast.Expr)
    (ftyg : FunType) (geng : Bool) (tyg : QualType) (catg : ValueCat) (lg : SrcPos) : Ast.Expr :=
  .mk (.arith o kd p (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) fe) tyo cato lo

section
variable (X : Ctx) (m : Mem) (o : ArithOp) (kd : ArithKind) (p : Ast.Expr) (fe : Bool) (tyo : QualType)
  (cato : ValueCat) (lo : SrcPos)
  (rg : VarRef) (tg : QualType) (lvg : SrcPos) (pTg : QualType) (lfg : SrcPos) (es : Array Ast.Expr)
  (ftyg : FunType) (geng : Bool) (tyg : QualType) (catg : ValueCat) (lg : SrcPos) (bg : BlockId) (w z : Int)

/-- **The operation `p ∘ g(e₁, …, eₙ)` as it is evaluated in `m`**, for
a pure `p`: the operands partly evaluated (`PE`, `CallV`), or its value
`z`. -/
inductive OpC : RExpr → Prop
  | src : OpC (.src (opCE o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg))
  | op {kp kg} : PE X m p kp → CallV X m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg (.int w) kg →
      OpC (.op (.arith o kd p (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) fe) tyo [kp, kg])
  | val {fp} : Reads fp → OpC (.val (.int z) fp)
end

section
variable {X : Ctx} {m m' : Mem} {o : ArithOp} {kd : ArithKind} {p : Ast.Expr} {fe : Bool} {tyo : QualType}
  {cato : ValueCat} {lo : SrcPos}
  {rg : VarRef} {tg : QualType} {lvg : SrcPos} {pTg : QualType} {lfg : SrcPos} {es : Array Ast.Expr}
  {ftyg : FunType} {geng : Bool} {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {bg : BlockId} {w z : Int}
  {vs : List Val} {sg : Bool} {wd : Nat} {x : Int}

theorem PE.int_of_pureVal {e : Ast.Expr} {k : RExpr} (h : PE X m e k) (hx : pureVal X m e = some x) :
    ∀ v f, k = .val v f → ∃ y, v = .int y := by
  rintro v f rfl
  obtain ⟨y, f', -, -, he⟩ := h.done_val (by simp [RExpr.done]) (by simp [hx])
  cases he; exact ⟨_, rfl⟩

theorem OpC.step {L : Linked} {a : Act} {k r₀ x' k' : RExpr}
    (h : OpC ⟨L, a⟩ m o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w z k)
    (hbg : refBlock ⟨L, a⟩ rg = some bg) (hv : argVals ⟨L, a⟩ m es.toList = some vs)
    (hk : arithIntOf kd = some (sg, wd)) (hx : pureVal ⟨L, a⟩ m p = some x) (hz : intArith o sg wd x w = some z)
    (hp : Plug k r₀ x' k') (hi : Inert L a m r₀) (hr : Red ⟨L, a⟩ r₀ m x' m') :
    m' = m ∧ OpC ⟨L, a⟩ m o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w z k' ∧ μ k' < μ k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    obtain ⟨rfl, rfl⟩ := red_arith_src hr
    exact ⟨rfl, .op (.src (.inl (by simp [hx]))) (.call .src), by simp [μ, μl, esz]⟩
  | @op kp kg hpe hg =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · obtain ⟨x₁, f₁, y₁, f₂, z', rfl, rfl, hz', rfl, rfl⟩ := red_arith_int hk
        (fun st r h => by subst h; exact hpe.not_pend) (hg.not_pend) (hpe.int_of_pureVal hx) hg.int hr
      obtain ⟨x₂, f₁', hx₂, hf₁, he⟩ := hpe.done_val (by simp [RExpr.done]) (by simp [hx])
      cases he; rw [hx] at hx₂; cases hx₂
      obtain ⟨he, hf₂⟩ := hg.done (fp := f₂) rfl
      cases he; rw [hz] at hz'; cases hz'
      exact ⟨rfl, .val (reads_append hf₁ hf₂), by simp [μ]⟩
    · obtain ⟨rfl, hpe', hlt⟩ := pe_plug_red hpe hp₁ hr
      exact ⟨rfl, .op hpe' hg, by simp only [μ, μl]; omega⟩
    · obtain ⟨rfl, hg', hlt⟩ := hg.step hbg hv hp₁ hi hr
      exact ⟨rfl, .op hpe hg', by simp only [μ, μl]; omega⟩
  | val =>
    obtain ⟨rfl, rfl⟩ := plug_val hp
    cases hr

theorem OpC.redexes {L : Linked} {a : Act} {k : RExpr}
    (h : OpC ⟨L, a⟩ m o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w z k)
    (hk : arithIntOf kd = some (sg, wd)) (hx : pureVal ⟨L, a⟩ m p = some x) (hz : intArith o sg wd x w = some z) :
    Redexes L a m k := by
  cases h with
  | src => exact .src (by intros; simp)
  | @op kp kg hpe hg =>
    refine .op (.inl (inert_arith_int hk (fun st r h => by subst h; exact hpe.not_pend) hg.not_pend ?_))
      (fun k hk => ?_)
    · intro f₁ f₂ hd₁ hd₂
      obtain ⟨x₂, f₁', hx₂, hf₁, he⟩ := hpe.done_val (by simp [hd₁]) (by simp [hx])
      rw [hx] at hx₂; cases hx₂
      obtain ⟨rfl, hf₂⟩ := hg.done hd₂
      subst he; simp [RExpr.done] at hd₁; subst hd₁
      exact ⟨_, _, _, rfl, rfl, noConflict_reads (by simp [hf₁, hf₂]), hz⟩
    · simp at hk; rcases hk with rfl | rfl
      · exact .pe hpe
      · exact hg.redexes
  | val => exact .val

theorem OpC.reads {k : RExpr}
    (h : OpC X m o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w z k) : Reads k.touched := by
  cases h with
  | src => exact reads_nil
  | op hpe hg => simpa [RExpr.touched, touchedList] using reads_append hpe.reads hg.reads
  | val hf => exact hf

theorem OpC.rmwOpen {k : RExpr}
    (h : OpC X m o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w z k) : k.rmwOpen = false := by
  cases h with
  | src => rfl
  | op hpe hg => simp [RExpr.rmwOpen, heldRead, rmwOpenList, hpe.rmwOpen, hg.rmwOpen]
  | val => rfl

theorem OpC.alike {k : RExpr} (hm : ReadsAlike X m' m)
    (h : OpC X m o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w z k) :
    OpC X m' o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w z k := by
  cases h with
  | src => exact .src
  | op hpe hg => exact .op (hpe.alike hm) (hg.alike hm)
  | val hf => exact .val hf

theorem OpC.rhsV {k : RExpr}
    (h : OpC X m o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w z k) : RhsV z k := by
  cases h with
  | src => exact ⟨by simp, by simp [RExpr.done]⟩
  | op => exact ⟨by simp, by simp [RExpr.done]⟩
  | val hf => exact ⟨by simp, fun f hd => by simp [RExpr.done] at hd; subst hd; exact ⟨rfl, hf⟩⟩

/-- A call node with its operands done in `p ∘ g(…)` is the call of `g`,
ready. -/
theorem OpC.call_pos {k y k' : RExpr} {fn args fty' gen' ty' kids}
    (h : OpC X m o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w z k)
    (hv : argVals X m es.toList = some vs)
    (hp : Plug k (.op (.call fn args fty' gen') ty' kids) y k') (hd : ∀ kd ∈ kids, kd.done.isSome) :
    ∃ kp kas, PE X m p kp ∧ ArgVals kas vs ∧
      RExpr.op (.call fn args fty' gen') ty' kids = readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas ∧
      k = .op (.arith o kd p (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) fe) tyo
        [kp, readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas] ∧
      k' = .op (.arith o kd p (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) fe) tyo [kp, y] := by
  cases h with
  | src => cases (plug_src hp).1
  | @op kp kg hpe hg =>
    rcases plug_pair hp with ⟨he, rfl⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, rfl⟩
    · cases he
    · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe; cases he₀
    · obtain ⟨rfl, kas, hav, rfl⟩ := hg.call_pos hv hp₁ hd
      rcases readyN_plug hav hp₁ with ⟨he, -⟩ | ⟨_, _, he⟩
      · exact ⟨kp, kas, hpe, hav, he, rfl, rfl⟩
      · cases he
  | val => cases (plug_val hp).1

/-- The operation not done has a step, or a ready call of `g`. -/
theorem OpC.progress {k : RExpr}
    (h : OpC X m o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w z k)
    (hv : argVals X m es.toList = some vs) (hk : arithIntOf kd = some (sg, wd)) (hx : pureVal X m p = some x)
    (hz : intArith o sg wd x w = some z) (hd : k.done = none) :
    (∃ r₀ x' k', Plug k r₀ x' k' ∧ r₀.isBuiltin = false ∧ Red X r₀ m x' m) ∨
      ∃ kas y k', ArgVals kas vs ∧ Plug k (readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas) y k' := by
  cases h with
  | src => exact .inl ⟨_, _, _, .here, rfl, .unfold rfl⟩
  | @op kp kg hpe hg =>
    cases hdp : kp.done with
    | none =>
      obtain ⟨r₀, x', k', hp, ⟨e₀, he₀⟩, hr⟩ := exists_red hpe hdp
      exact .inl ⟨r₀, x', _, .kid (i := 0) rfl hp, he₀.not_builtin, hr⟩
    | some fp =>
      obtain ⟨x₂, f₁, hx₂, hf₁, rfl⟩ := hpe.done_val (by simp [hdp]) (by simp [hx])
      rw [hx] at hx₂; cases hx₂
      cases hdg : kg.done with
      | none =>
        rcases hg.progress hv hdg with ⟨r₀, x', k', hp, hb, hr⟩ | ⟨kas, hav, rfl⟩
        · exact .inl ⟨r₀, x', _, .kid (i := 1) rfl hp, hb, hr⟩
        · exact .inr ⟨kas, .hole [], _, hav, .kid (i := 1) rfl .here⟩
      | some fg =>
        obtain ⟨rfl, hf₂⟩ := hg.done hdg
        exact .inl ⟨_, _, _, .here, rfl, .arith hk (noConflict_reads (by simp [hf₁, hf₂])) hz⟩
  | val => simp [RExpr.done] at hd
end

/-! ### `x = p ∘ g(e₁, …, eₙ)` -/

section
variable (X : Ctx) (lhs : Ast.Expr) (o : ArithOp) (kd : ArithKind) (p : Ast.Expr) (fe : Bool) (tyo : QualType)
  (cato : ValueCat) (lo : SrcPos)
  (rg : VarRef) (tg : QualType) (lvg : SrcPos) (pTg : QualType) (lfg : SrcPos) (es : Array Ast.Expr)
  (ftyg : FunType) (geng : Bool) (tyg : QualType) (catg : ValueCat) (lg : SrcPos) (bg : BlockId) (w : Int)
  (ty : QualType) (cat : ValueCat) (loc : SrcPos) (b n : Nat) (v : Int)

/-- **The assignment `x = p ∘ g(e₁, …, eₙ)` as it is evaluated** from
the memory `M`, in the memory given last: the source; the node with its
operands partly evaluated (`PE`, `OpC`); the pending store of `v`; or
the value `v`, stored. -/
inductive AsgC : Mem → RExpr → Mem → Prop
  | src {M} : AsgC M (.src (.mk (.assign lhs (opCE o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg))
      ty cat loc)) M
  | node {M kl kr} : PE X M lhs kl → OpC X M o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w v kr →
      AsgC M (.op (.assign lhs (opCE o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg)) ty [kl, kr]) M
  | pend {M fp} : AsgC M (.pend (asgPend b n v) (.val (.int v) fp)) M
  | done {M fp} : AsgC M (.val (.int v) fp) (storeMem M b n v)
end

/-- The work left in an assignment whose right operand calls (`μ`
counts a source assignment as 1). -/
def μa : RExpr → Nat
  | .src (.mk (.assign lhs rhs) _ _ _) => esz lhs + esz rhs + 3
  | .op (.assign _ _) _ kids => μl kids + 2
  | .pend _ _ => 1
  | r => μ r

/-- **`x = p ∘ g(e₁, …, eₙ)` stores its value**: for an integer variable
`x` whose object is the cell `b` (`AsgVar`), a pure `p` of value `x₀`,
an integer operation (`arithIntOf`) whose value on `x₀` and `g`'s return
value `w` is `v`, and `g` with its arguments as in `exec_call1Call`
(`CalleeSpec`), from a sound memory `m₀` the caller's variables are in,
every execution makes the call of `g` and stores `v` in the cell, in a
sound memory `M` that keeps `m₀` (`storeMem M b n v`), the assignment's
value `v`. -/
theorem exec_asgCall {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {a : Act} {I : Mem → Prop}
    {lhs : Ast.Expr} {o : ArithOp} {kd : ArithKind} {p : Ast.Expr} {fe : Bool} {tyo : QualType} {cato : ValueCat}
    {lo : SrcPos} {rg : VarRef} {tg : QualType} {lvg : SrcPos} {pTg : QualType} {lfg : SrcPos} {es : Array Ast.Expr}
    {ftyg : FunType} {geng : Bool} {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {bg : BlockId} {w : Int}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {b n : Nat} {sg : Bool} {al : Nat} {v : Int} {vs : List Val}
    {x₀ : Int} {sgo : Bool} {wd : Nat} {c : ExprCont} {kk : Cont} {stk : List Frame} {m₀ : Mem}
    (hc : NotAsm c) (hs : CalleeSpec L E log a I bg es ftyg vs (.int w)) (hI : ∀ M, Keeps m₀ M → MemOK M → I M)
    (hok₀ : MemOK m₀) (hX : ∀ x b, refBlock ⟨L, a⟩ x = some b → b < m₀.next)
    (hl : AsgVar ⟨L, a⟩ m₀ lhs b n sg al) (hbg : refBlock ⟨L, a⟩ rg = some bg)
    (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs) (hkd : arithIntOf kd = some (sgo, wd))
    (hx : pureVal ⟨L, a⟩ m₀ p = some x₀) (hz : intArith o sgo wd x₀ w = some v) :
    Exec L E log (fun s => ∃ M fp, Keeps m₀ M ∧ MemOK M ∧ s = .expr (.val (.int v) fp) c kk a stk (storeMem M b n v))
      (.expr (.src (.mk (.assign lhs (opCE o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg)) ty cat loc))
        c kk a stk m₀) := by
  have hbl : b < m₀.next := by obtain ⟨r, t, l, -, hb, -⟩ := hl.var; exact hX r b hb
  have hgl : Good ⟨L, a⟩ m₀ lhs := by
    obtain ⟨r, t, l, he, hb, -⟩ := hl.var
    subst he; exact .inr (.inl ⟨r, t, l, rfl, by simp [hb]⟩)
  have hRA : ∀ {M}, Keeps m₀ M → ReadsAlike ⟨L, a⟩ M m₀ := fun hk => readsAlike_of_keeps hok₀.fresh hk
  have hpv : ∀ {M}, Keeps m₀ M → argVals ⟨L, a⟩ M es.toList = some vs := fun hk => by
    rw [argVals_alike (hRA hk)]; exact hv
  have hpx : ∀ {M}, Keeps m₀ M → pureVal ⟨L, a⟩ M p = some x₀ := fun hk => by
    rw [pureVal_alike (hRA hk)]; exact hx
  have hlv : ∀ {M}, Keeps m₀ M → AsgVar ⟨L, a⟩ M lhs b n sg al := fun hk => hl.of_blocks (hk.old b hbl)
  have hgood : ∀ {M}, Keeps m₀ M → Good ⟨L, a⟩ M lhs := fun hk => by
    obtain ⟨r, t, l, he, hb, -⟩ := hl.var
    subst he; exact .inr (.inl ⟨r, t, l, rfl, by simp [hb]⟩)
  have hkids : ∀ {kas : List RExpr}, ArgVals kas vs → ∀ kd ∈ RExpr.val (.ptr (.blk bg 0 .whole)) [] :: kas, kd.done.isSome := by
    intro kas hav kd hkd; simp at hkd; rcases hkd with rfl | hkd
    · simp [RExpr.done]
    · exact hav.done kd hkd
  clear hgl
  refine exec_calls (L := L) (E := E) (log := log) (c := c) (k := kk) (a := a) (stk := stk)
    (fun M' k => ∃ M, (Keeps m₀ M ∧ MemOK M) ∧
      AsgC ⟨L, a⟩ lhs o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w ty cat loc b n v M k M')
    μa hc ?_ ?_ ?_ ?_ ?_ m₀ _ ⟨m₀, ⟨Keeps.refl hok₀.fresh, hok₀⟩, .src⟩
  · rintro M' k ⟨M, ⟨hk, hok⟩, h⟩ hd
    cases h with
    | done => exact .done ⟨M, _, hk, hok, rfl⟩
    | _ => simp [RExpr.done] at hd
  · rintro M' k ⟨M, ⟨hk, hok⟩, h⟩ hd
    cases h with
    | src =>
      have hrd : Redexes L a M' (.src (.mk (.assign lhs (opCE o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg
          catg lg)) ty cat loc)) := .src (by intros; simp)
      refine ⟨hrd.plug, hrd.plugRet, not_exprConflict_src, ?_⟩
      intro fn args fty' gen' ty' kids y e' hp
      cases (plug_src hp).1
    | @node kl kr hpe hop =>
      have hrd : Redexes L a M' (.op (.assign lhs (opCE o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg))
          ty [kl, kr]) :=
        .op (.inl ((hlv hk).inert_node hpe hop.rhsV)) (fun k hk' => by
          simp at hk'; rcases hk' with rfl | rfl
          · exact .pe hpe
          · exact hop.redexes hkd (hpx hk) hz)
      refine ⟨hrd.plug, hrd.plugRet,
        not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hpe.reads hop.reads), ?_⟩
      intro fn args fty' gen' ty' kids y e' hp hkd' _
      rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
      · cases he
      · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe; cases he₀
      · obtain ⟨kp, kas, -, hav, he, -, -⟩ := hop.call_pos (hpv hk) hp₁ hkd'
        rw [he] at hp
        obtain ⟨s, hs'⟩ := hs.step hok (hI M' hk hok) hp hav
        exact ⟨none, s, hs'⟩
    | @pend fp =>
      have hpi : Inert L a M' (.pend (asgPend b n v) (.val (.int v) fp)) := (hlv hk).asg.inert_pend
      refine ⟨fun r₀ y r' hp => ?_, fun r₀ y r' hp => ?_, not_exprConflict_pend, ?_⟩
      · cases hp with
        | here => exact .inl hpi
        | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact .inl inert_val
      · cases hp with
        | here => exact .inl hpi
        | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact .inl inert_val
      · intro fn args fty' gen' ty' kids y e' hp
        cases hp with
        | pend hp' => cases (plug_val hp').1
    | done => simp [RExpr.done] at hd
  · rintro M' k ⟨M, ⟨hk, hok⟩, h⟩ hd
    cases h with
    | src => exact step_of_red not_exprConflict_src rfl .here (.unfold rfl)
    | @node kl kr hpe hop =>
      have hnc : ¬ ExprConflict (.op (.assign lhs (opCE o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg))
          ty [kl, kr]) :=
        not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hpe.reads hop.reads)
      cases hdl : kl.done with
      | none =>
        obtain ⟨r₀, y, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hpe hdl
        exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
      | some _ =>
        cases hdr : kr.done with
        | none =>
          rcases hop.progress (hpv hk) hkd (hpx hk) hz hdr with ⟨r₀, y, r', hp, hb, hred⟩ | ⟨kas, y, r', hav, hp⟩
          · exact step_of_red hnc hb (.kid (i := 1) rfl hp) hred
          · obtain ⟨s, hs'⟩ := hs.step hok (hI M' hk hok)
              (.kid (i := 1) (n := .assign lhs (opCE o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg))
                (ty := ty) (kids := [kl, kr]) rfl hp) hav
            exact ⟨s, .call hnc hs' (by simp [RExpr.rmwOpen, heldRead, rmwOpenList, hpe.rmwOpen, hop.rmwOpen])⟩
        | some _ =>
          obtain ⟨r', m'', hred⟩ := (hlv hk).red_exists (ty := ty) hpe hop.rhsV (by simp [hdl]) (by simp [hdr])
            (hlv hk).cell
          exact step_of_red hnc rfl .here hred
    | pend =>
      obtain ⟨blk, hb, hokc⟩ := (hlv hk).cell
      exact step_of_red not_exprConflict_pend rfl .here (.pendFire (by simpa [asgPend] using hb) hokc.2.1)
    | done => simp [RExpr.done] at hd
  · rintro M' k ⟨M, ⟨hk, hok⟩, h⟩ hd r₀ y r' m' hp hin hred
    cases h with
    | src =>
      obtain ⟨rfl, rfl⟩ := plug_src hp
      cases hred with
      | unfold hk' =>
        simp [kidsOf] at hk'; subst hk'
        exact ⟨⟨_, ⟨hk, hok⟩, .node (.src (hgood hk)) .src⟩, by simp [μa, μ, μl]⟩
      | vmUnfold hk' => simp [vmKids] at hk'
    | @node kl kr hpe hop =>
      rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl', hp', rfl⟩ | ⟨kr', hp', rfl⟩
      · rcases (hlv hk).red_node hpe hop.rhsV hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
        · exact ⟨⟨_, ⟨hk, hok⟩, .done⟩, by simp [μa, μ, μl]⟩
        · exact ⟨⟨_, ⟨hk, hok⟩, .pend⟩, by simp [μa, μl]⟩
      · obtain ⟨rfl, hpe', hlt⟩ := pe_plug_red hpe hp' hred
        exact ⟨⟨_, ⟨hk, hok⟩, .node hpe' hop⟩, by simp only [μa, μl]; omega⟩
      · obtain ⟨rfl, hop', hlt⟩ := hop.step hbg (hpv hk) hkd (hpx hk) hz hp' hin hred
        exact ⟨⟨_, ⟨hk, hok⟩, .node hpe hop'⟩, by simp only [μa, μl]; omega⟩
    | pend =>
      cases hp with
      | here =>
        obtain ⟨rfl, rfl⟩ := (hlv hk).asg.red_pend (hlv hk).cell rfl hred
        exact ⟨⟨_, ⟨hk, hok⟩, .done⟩, by simp [μa, μ]⟩
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
    | done => simp [RExpr.done] at hd
  · rintro M' k ⟨M, ⟨hk, hok⟩, h⟩ hd l' s hcs'
    cases h with
    | src =>
      exfalso
      obtain ⟨fn, args, fty', gen', ty', kids, y, e', hp, -, -⟩ := callStep_plug hcs'
      cases (plug_src hp).1
    | pend =>
      exfalso
      obtain ⟨fn, args, fty', gen', ty', kids, y, e', hp, -, -⟩ := callStep_plug hcs'
      cases hp with
      | pend hp' => cases (plug_val hp').1
    | done => simp [RExpr.done] at hd
    | @node kl kr hpe hop =>
      refine hs.exec hok (hI M' hk hok) (fun fn args fty' gen' ty' kids y e' hp hkd' => ?_)
        (fun fn gen' ty' kas f e' hav hp hfr => ?_) hcs'
      · rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
        · cases he
        · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe; cases he₀
        · obtain ⟨kp, kas, -, hav, he, -, -⟩ := hop.call_pos (hpv hk) hp₁ hkd'
          exact ⟨_, _, _, kas, hav, he⟩
      · rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, rfl⟩
        · cases he
        · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe; cases he₀
        obtain ⟨kp, kas', hpp, hav', he, rfl, rfl⟩ := hop.call_pos (hpv hk) hp₁ (hkids hav)
        cases he
        refine ⟨⟨f, _, .kid (i := 1) rfl (.kid (i := 1) rfl .here)⟩, fun M₂ fp e'' hk₂ hok₂ hpr => ?_⟩
        rcases plugRet_pair_eq hpr with ⟨he, -⟩ | ⟨k₁, hpr₁, -⟩ | ⟨k₂, hpr₂, rfl⟩
        · cases he
        · obtain ⟨e₀, he₀⟩ := plugRet_PE hpr₁ hpe; cases he₀
        rcases plugRet_pair_eq hpr₂ with ⟨he, -⟩ | ⟨k₃, hpr₃, -⟩ | ⟨k₄, hpr₄, rfl⟩
        · cases he
        · obtain ⟨e₀, he₀⟩ := plugRet_PE hpr₃ hpp; cases he₀
        obtain ⟨he, rfl⟩ := plugRet_hole hpr₄
        cases he
        have hra := readsAlike_of_keeps (X := ⟨L, a⟩) hk.fresh hk₂
        refine .done (.inr ⟨M₂, _, rfl, ⟨M₂, ⟨hk.trans hk₂, hok₂⟩,
          .node (hpe.alike hra) (.op (hpp.alike hra) (.val (reads_settleCall hfr)))⟩, ?_⟩)
        simp [μa, μ, μl]

end VerifiedCC.Logic
