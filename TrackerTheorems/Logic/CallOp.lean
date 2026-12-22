/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.CallArg

/-!
# `(p ∘ g(e₁, …, eₙ)) ∘' q`, a whole expression

The integer operation `(p ∘ g(e₁, …, eₙ)) ∘' q` for pure `p` and `q`
and the call `g(e₁, …, eₙ)` of a function of the units with pure
arguments (`CalleeSpec`), its left operand the operation `p ∘ g(…)` of
`CallArg.lean` (`OpC`): as it is evaluated (`OpCQ`: the source; the node
over the left operand as `OpC` has it and `q` as it is evaluated, `PE`;
or the value). Every execution from its source, in a continuation not in
an `asm` (`NotAsm`), makes the call and reaches its value, in a sound
memory that keeps the caller's (`exec_opCallQ`). The operands of a
binary operator are unsequenced (C17 6.5p3): `q`, pure, may be read
before or after the call, with the same value in a memory that keeps
the caller's (`readsAlike_of_keeps`). `lcm`'s `return a / gcd(a, b) *
b;` is one.
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

/-- `(p ∘ g(e₁, …, eₙ)) ∘' q`. -/
abbrev opCQE (o : ArithOp) (kd : ArithKind) (p : Ast.Expr) (fe : Bool) (tyo : QualType) (cato : ValueCat) (lo : SrcPos)
    (rg : VarRef) (tg : QualType) (lvg : SrcPos) (pTg : QualType) (lfg : SrcPos) (es : Array Ast.Expr)
    (ftyg : FunType) (geng : Bool) (tyg : QualType) (catg : ValueCat) (lg : SrcPos) (o₂ : ArithOp) (kd₂ : ArithKind)
    (q : Ast.Expr) (fe₂ : Bool) (ty₂ : QualType) (cat₂ : ValueCat) (l₂ : SrcPos) : Ast.Expr :=
  .mk (.arith o₂ kd₂ (opCE o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg) q fe₂) ty₂ cat₂ l₂

section
variable (X : Ctx) (m : Mem) (o : ArithOp) (kd : ArithKind) (p : Ast.Expr) (fe : Bool) (tyo : QualType)
  (cato : ValueCat) (lo : SrcPos)
  (rg : VarRef) (tg : QualType) (lvg : SrcPos) (pTg : QualType) (lfg : SrcPos) (es : Array Ast.Expr)
  (ftyg : FunType) (geng : Bool) (tyg : QualType) (catg : ValueCat) (lg : SrcPos) (bg : BlockId) (w z : Int)
  (o₂ : ArithOp) (kd₂ : ArithKind) (q : Ast.Expr) (fe₂ : Bool) (ty₂ : QualType) (cat₂ : ValueCat) (l₂ : SrcPos)
  (z₂ : Int)

/-- **`(p ∘ g(e₁, …, eₙ)) ∘' q` as it is evaluated in `m`**: the
source, the node over its operands partly evaluated (`OpC`, `PE`), or
its value `z₂`. -/
inductive OpCQ : RExpr → Prop
  | src : OpCQ (.src (opCQE o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg o₂ kd₂ q fe₂ ty₂ cat₂ l₂))
  | op {ki kq} : OpC X m o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w z ki → PE X m q kq →
      OpCQ (.op (.arith o₂ kd₂ (opCE o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg) q fe₂) ty₂
        [ki, kq])
  | val {fp} : Reads fp → OpCQ (.val (.int z₂) fp)
end

section
variable {X : Ctx} {m m' : Mem} {o : ArithOp} {kd : ArithKind} {p : Ast.Expr} {fe : Bool} {tyo : QualType}
  {cato : ValueCat} {lo : SrcPos}
  {rg : VarRef} {tg : QualType} {lvg : SrcPos} {pTg : QualType} {lfg : SrcPos} {es : Array Ast.Expr}
  {ftyg : FunType} {geng : Bool} {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {bg : BlockId} {w z : Int}
  {o₂ : ArithOp} {kd₂ : ArithKind} {q : Ast.Expr} {fe₂ : Bool} {ty₂ : QualType} {cat₂ : ValueCat} {l₂ : SrcPos}
  {z₂ : Int} {vs : List Val} {sg sg₂ : Bool} {wd wd₂ : Nat} {x y : Int}

theorem OpCQ.step {L : Linked} {a : Act} {k r₀ x' k' : RExpr}
    (h : OpCQ ⟨L, a⟩ m o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w z o₂ kd₂ q fe₂ ty₂ cat₂ l₂
      z₂ k)
    (hbg : refBlock ⟨L, a⟩ rg = some bg) (hv : argVals ⟨L, a⟩ m es.toList = some vs)
    (hk : arithIntOf kd = some (sg, wd)) (hx : pureVal ⟨L, a⟩ m p = some x) (hz : intArith o sg wd x w = some z)
    (hk₂ : arithIntOf kd₂ = some (sg₂, wd₂)) (hy : pureVal ⟨L, a⟩ m q = some y)
    (hz₂ : intArith o₂ sg₂ wd₂ z y = some z₂)
    (hp : Plug k r₀ x' k') (hi : Inert L a m r₀) (hr : Red ⟨L, a⟩ r₀ m x' m') :
    m' = m ∧ OpCQ ⟨L, a⟩ m o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w z o₂ kd₂ q fe₂ ty₂
      cat₂ l₂ z₂ k' ∧ μ k' < μ k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    obtain ⟨rfl, rfl⟩ := red_arith_src hr
    exact ⟨rfl, .op .src (.src (.inl (by simp [hy]))), by simp [μ, μl, esz]⟩
  | @op ki kq hop hq =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · have hrv := hop.rhsV
      have hi₁ : ∀ v f, ki = .val v f → ∃ x, v = .int x := by
        rintro v f rfl
        obtain ⟨he', -⟩ := hrv.2 f (by simp [RExpr.done]); cases he'; exact ⟨_, rfl⟩
      obtain ⟨x₁, f₁, y₁, f₂, z', rfl, rfl, hz', rfl, rfl⟩ := red_arith_int hk₂ hrv.1
        (fun st r h => by subst h; exact hq.not_pend) hi₁ (hq.int_of_pureVal hy) hr
      obtain ⟨he₁, hf₁⟩ := hrv.2 f₁ (by simp [RExpr.done])
      cases he₁
      obtain ⟨y₂, f₂', hy₂, hf₂, he⟩ := hq.done_val (by simp [RExpr.done]) (by simp [hy])
      cases he; rw [hy] at hy₂; cases hy₂
      rw [hz₂] at hz'; cases hz'
      exact ⟨rfl, .val (reads_append hf₁ hf₂), by simp [μ]⟩
    · obtain ⟨rfl, hop', hlt⟩ := hop.step hbg hv hk hx hz hp₁ hi hr
      exact ⟨rfl, .op hop' hq, by simp only [μ, μl]; omega⟩
    · obtain ⟨rfl, hq', hlt⟩ := pe_plug_red hq hp₁ hr
      exact ⟨rfl, .op hop hq', by simp only [μ, μl]; omega⟩
  | val =>
    obtain ⟨rfl, rfl⟩ := plug_val hp
    cases hr

theorem OpCQ.redexes {L : Linked} {a : Act} {k : RExpr}
    (h : OpCQ ⟨L, a⟩ m o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w z o₂ kd₂ q fe₂ ty₂ cat₂ l₂
      z₂ k)
    (hk : arithIntOf kd = some (sg, wd)) (hx : pureVal ⟨L, a⟩ m p = some x) (hz : intArith o sg wd x w = some z)
    (hk₂ : arithIntOf kd₂ = some (sg₂, wd₂)) (hy : pureVal ⟨L, a⟩ m q = some y)
    (hz₂ : intArith o₂ sg₂ wd₂ z y = some z₂) :
    Redexes L a m k := by
  cases h with
  | src => exact .src (by intros; simp)
  | @op ki kq hop hq =>
    refine .op (.inl (inert_arith_int hk₂ hop.rhsV.1 (fun st r h => by subst h; exact hq.not_pend) ?_))
      (fun k hk' => ?_)
    · intro f₁ f₂ hd₁ hd₂
      obtain ⟨rfl, hf₁⟩ := hop.rhsV.2 f₁ hd₁
      obtain ⟨y₂, f₂', hy₂, hf₂, he⟩ := hq.done_val (by simp [hd₂]) (by simp [hy])
      rw [hy] at hy₂; cases hy₂
      subst he; simp [RExpr.done] at hd₂; subst hd₂
      exact ⟨_, _, _, rfl, rfl, noConflict_reads (by simp [hf₁, hf₂]), hz₂⟩
    · simp at hk'; rcases hk' with rfl | rfl
      · exact hop.redexes hk hx hz
      · exact .pe hq
  | val => exact .val

theorem OpCQ.reads {k : RExpr}
    (h : OpCQ X m o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w z o₂ kd₂ q fe₂ ty₂ cat₂ l₂ z₂ k) :
    Reads k.touched := by
  cases h with
  | src => exact reads_nil
  | op hop hq => simpa [RExpr.touched, touchedList] using reads_append hop.reads hq.reads
  | val hf => exact hf

theorem OpCQ.rmwOpen {k : RExpr}
    (h : OpCQ X m o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w z o₂ kd₂ q fe₂ ty₂ cat₂ l₂ z₂ k) :
    k.rmwOpen = false := by
  cases h with
  | src => rfl
  | op hop hq => simp [RExpr.rmwOpen, heldRead, rmwOpenList, hop.rmwOpen, hq.rmwOpen]
  | val => rfl

theorem OpCQ.alike {k : RExpr} (hm : ReadsAlike X m' m)
    (h : OpCQ X m o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w z o₂ kd₂ q fe₂ ty₂ cat₂ l₂ z₂ k) :
    OpCQ X m' o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w z o₂ kd₂ q fe₂ ty₂ cat₂ l₂ z₂ k := by
  cases h with
  | src => exact .src
  | op hop hq => exact .op (hop.alike hm) (hq.alike hm)
  | val hf => exact .val hf

/-- A call node with its operands done in `(p ∘ g(…)) ∘' q` is the call
of `g`, ready, in the left operand. -/
theorem OpCQ.call_pos {k y' k' : RExpr} {fn args fty' gen' ty' kids}
    (h : OpCQ X m o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w z o₂ kd₂ q fe₂ ty₂ cat₂ l₂ z₂ k)
    (hv : argVals X m es.toList = some vs)
    (hp : Plug k (.op (.call fn args fty' gen') ty' kids) y' k') (hd : ∀ kd ∈ kids, kd.done.isSome) :
    ∃ kp kq kas, PE X m p kp ∧ PE X m q kq ∧ ArgVals kas vs ∧
      RExpr.op (.call fn args fty' gen') ty' kids = readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas ∧
      k = .op (.arith o₂ kd₂ (opCE o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg) q fe₂) ty₂
        [.op (.arith o kd p (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) fe) tyo
          [kp, readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas], kq] ∧
      k' = .op (.arith o₂ kd₂ (opCE o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg) q fe₂) ty₂
        [.op (.arith o kd p (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) fe) tyo [kp, y'], kq] := by
  cases h with
  | src => cases (plug_src hp).1
  | @op ki kq hop hq =>
    rcases plug_pair hp with ⟨he, rfl⟩ | ⟨k₁, hp₁, rfl⟩ | ⟨k₁, hp₁, -⟩
    · cases he
    · obtain ⟨kp, kas, hpp, hav, he, rfl, rfl⟩ := hop.call_pos hv hp₁ hd
      exact ⟨kp, kq, kas, hpp, hq, hav, he, rfl, rfl⟩
    · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hq; cases he₀
  | val => cases (plug_val hp).1

/-- The operation not done has a step, or a ready call of `g`. -/
theorem OpCQ.progress {k : RExpr}
    (h : OpCQ X m o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w z o₂ kd₂ q fe₂ ty₂ cat₂ l₂ z₂ k)
    (hv : argVals X m es.toList = some vs) (hk : arithIntOf kd = some (sg, wd)) (hx : pureVal X m p = some x)
    (hz : intArith o sg wd x w = some z) (hk₂ : arithIntOf kd₂ = some (sg₂, wd₂)) (hy : pureVal X m q = some y)
    (hz₂ : intArith o₂ sg₂ wd₂ z y = some z₂) (hd : k.done = none) :
    (∃ r₀ x' k', Plug k r₀ x' k' ∧ r₀.isBuiltin = false ∧ Red X r₀ m x' m) ∨
      ∃ kas y' k', ArgVals kas vs ∧ Plug k (readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas) y' k' := by
  cases h with
  | src => exact .inl ⟨_, _, _, .here, rfl, .unfold rfl⟩
  | @op ki kq hop hq =>
    cases hdi : ki.done with
    | none =>
      rcases hop.progress hv hk hx hz hdi with ⟨r₀, x', k', hp, hb, hr⟩ | ⟨kas, y', k', hav, hp⟩
      · exact .inl ⟨r₀, x', _, .kid (i := 0) rfl hp, hb, hr⟩
      · exact .inr ⟨kas, y', _, hav, .kid (i := 0) rfl hp⟩
    | some fi =>
      obtain ⟨rfl, hf₁⟩ := hop.rhsV.2 fi hdi
      cases hdq : kq.done with
      | none =>
        obtain ⟨r₀, x', k', hp, ⟨e₀, he₀⟩, hr⟩ := exists_red hq hdq
        exact .inl ⟨r₀, x', _, .kid (i := 1) rfl hp, he₀.not_builtin, hr⟩
      | some fq =>
        obtain ⟨y₂, f₂, hy₂, hf₂, rfl⟩ := hq.done_val (by simp [hdq]) (by simp [hy])
        rw [hy] at hy₂; cases hy₂
        exact .inl ⟨_, _, _, .here, rfl, .arith hk₂ (noConflict_reads (by simp [hf₁, hf₂])) hz₂⟩
  | val => simp [RExpr.done] at hd
end

/-- **`(p ∘ g(e₁, …, eₙ)) ∘' q` reaches its value** (module
documentation): for pure `p` and `q` of values `x` and `y`, integer
operations (`arithIntOf`) whose value on `x` and `g`'s return value `w`
is `z` and on `z` and `y` is `z₂`, and `g` with its arguments as in
`exec_call1Call` (`CalleeSpec`), from a sound memory `m₀`, every
execution makes the call of `g` and reaches the value `z₂`, in a sound
memory that keeps `m₀`. -/
theorem exec_opCallQ {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {a : Act} {I : Mem → Prop}
    {o : ArithOp} {kd : ArithKind} {p : Ast.Expr} {fe : Bool} {tyo : QualType} {cato : ValueCat}
    {lo : SrcPos} {rg : VarRef} {tg : QualType} {lvg : SrcPos} {pTg : QualType} {lfg : SrcPos} {es : Array Ast.Expr}
    {ftyg : FunType} {geng : Bool} {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {bg : BlockId} {w z : Int}
    {o₂ : ArithOp} {kd₂ : ArithKind} {q : Ast.Expr} {fe₂ : Bool} {ty₂ : QualType} {cat₂ : ValueCat} {l₂ : SrcPos}
    {z₂ : Int} {vs : List Val} {x y : Int} {sg sg₂ : Bool} {wd wd₂ : Nat} {c : ExprCont} {kk : Cont}
    {stk : List Frame} {m₀ : Mem}
    (hc : NotAsm c) (hs : CalleeSpec L E log a I bg es ftyg vs (.int w)) (hI : ∀ M, Keeps m₀ M → MemOK M → I M)
    (hok₀ : MemOK m₀) (hbg : refBlock ⟨L, a⟩ rg = some bg) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (hk : arithIntOf kd = some (sg, wd)) (hx : pureVal ⟨L, a⟩ m₀ p = some x) (hz : intArith o sg wd x w = some z)
    (hk₂ : arithIntOf kd₂ = some (sg₂, wd₂)) (hy : pureVal ⟨L, a⟩ m₀ q = some y)
    (hz₂ : intArith o₂ sg₂ wd₂ z y = some z₂) :
    Exec L E log (fun s => ∃ M fp, Keeps m₀ M ∧ MemOK M ∧ s = .expr (.val (.int z₂) fp) c kk a stk M)
      (.expr (.src (opCQE o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg o₂ kd₂ q fe₂ ty₂ cat₂ l₂))
        c kk a stk m₀) := by
  have hRA : ∀ {M}, Keeps m₀ M → ReadsAlike ⟨L, a⟩ M m₀ := fun hk' => readsAlike_of_keeps hok₀.fresh hk'
  have hpv : ∀ {M}, Keeps m₀ M → argVals ⟨L, a⟩ M es.toList = some vs := fun hk' => by
    rw [argVals_alike (hRA hk')]; exact hv
  have hpx : ∀ {M}, Keeps m₀ M → pureVal ⟨L, a⟩ M p = some x := fun hk' => by
    rw [pureVal_alike (hRA hk')]; exact hx
  have hpy : ∀ {M}, Keeps m₀ M → pureVal ⟨L, a⟩ M q = some y := fun hk' => by
    rw [pureVal_alike (hRA hk')]; exact hy
  have hkids : ∀ {kas : List RExpr}, ArgVals kas vs → ∀ kd ∈ RExpr.val (.ptr (.blk bg 0 .whole)) [] :: kas, kd.done.isSome := by
    intro kas hav kd hkd; simp at hkd; rcases hkd with rfl | hkd
    · simp [RExpr.done]
    · exact hav.done kd hkd
  refine exec_calls (L := L) (E := E) (log := log) (c := c) (k := kk) (a := a) (stk := stk)
    (fun M k => (Keeps m₀ M ∧ MemOK M) ∧
      OpCQ ⟨L, a⟩ M o kd p fe tyo cato lo rg tg lvg pTg lfg es ftyg geng tyg catg lg bg w z o₂ kd₂ q fe₂ ty₂ cat₂ l₂ z₂ k)
    μ hc ?_ ?_ ?_ ?_ ?_ m₀ _ ⟨⟨Keeps.refl hok₀.fresh, hok₀⟩, .src⟩
  · rintro M k ⟨⟨hk', hok⟩, h⟩ hd
    cases h with
    | val => exact .done ⟨M, _, hk', hok, rfl⟩
    | _ => simp [RExpr.done] at hd
  · rintro M k ⟨⟨hk', hok⟩, h⟩ hd
    have hrd := h.redexes hk (hpx hk') hz hk₂ (hpy hk') hz₂
    refine ⟨hrd.plug, hrd.plugRet, not_exprConflict_of_reads h.reads, ?_⟩
    intro fn args fty' gen' ty' kids y' e' hp hkd' _
    obtain ⟨kp, kq, kas, -, -, hav, he, -, -⟩ := h.call_pos (hpv hk') hp hkd'
    rw [he] at hp
    obtain ⟨s, hs'⟩ := hs.step hok (hI M hk' hok) hp hav
    exact ⟨none, s, hs'⟩
  · rintro M k ⟨⟨hk', hok⟩, h⟩ hd
    have hnc := not_exprConflict_of_reads h.reads
    rcases h.progress (hpv hk') hk (hpx hk') hz hk₂ (hpy hk') hz₂ hd with ⟨r₀, x', r', hp, hb, hr⟩ |
        ⟨kas, y', r', hav, hp⟩
    · exact step_of_red hnc hb hp hr
    · obtain ⟨s, hs'⟩ := hs.step hok (hI M hk' hok) hp hav
      exact ⟨s, .call hnc hs' h.rmwOpen⟩
  · rintro M k ⟨⟨hk', hok⟩, h⟩ hd r₀ y' r' m' hp hin hred
    obtain ⟨rfl, h', hlt⟩ := h.step hbg (hpv hk') hk (hpx hk') hz hk₂ (hpy hk') hz₂ hp hin hred
    exact ⟨⟨⟨hk', hok⟩, h'⟩, hlt⟩
  · rintro M k ⟨⟨hk', hok⟩, h⟩ hd l' s hcs'
    refine hs.exec hok (hI M hk' hok) (fun fn args fty' gen' ty' kids y' e' hp hkd' => ?_)
      (fun fn gen' ty' kas f e' hav hp hfr => ?_) hcs'
    · obtain ⟨kp, kq, kas, -, -, hav, he, -, -⟩ := h.call_pos (hpv hk') hp hkd'
      exact ⟨_, _, _, kas, hav, he⟩
    · obtain ⟨kp, kq, kas', hpp, hq, hav', he, rfl, rfl⟩ := h.call_pos (hpv hk') hp (hkids hav)
      cases he
      refine ⟨⟨f, _, .kid (i := 0) rfl (.kid (i := 1) rfl .here)⟩, fun M₂ fp e'' hk₂' hok₂ hpr => ?_⟩
      rcases plugRet_pair_eq hpr with ⟨he, -⟩ | ⟨k₁, hpr₁, rfl⟩ | ⟨k₂, hpr₂, -⟩
      · cases he
      · rcases plugRet_pair_eq hpr₁ with ⟨he, -⟩ | ⟨k₃, hpr₃, -⟩ | ⟨k₄, hpr₄, rfl⟩
        · cases he
        · obtain ⟨e₀, he₀⟩ := plugRet_PE hpr₃ hpp; cases he₀
        obtain ⟨he, rfl⟩ := plugRet_hole hpr₄
        cases he
        have hra := readsAlike_of_keeps (X := ⟨L, a⟩) hk'.fresh hk₂'
        refine .done (.inr ⟨M₂, _, rfl, ⟨⟨hk'.trans hk₂', hok₂⟩,
          .op (.op (hpp.alike hra) (.val (reads_settleCall hfr))) (hq.alike hra)⟩, ?_⟩)
        simp [μ, μl]
      · obtain ⟨e₀, he₀⟩ := plugRet_PE hpr₂ hq; cases he₀

end VerifiedCC.Logic
