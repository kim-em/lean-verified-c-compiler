/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.CatchUp
import VerifiedCC.Proof.Lower.Combined

/-!
# The match relation, full expressions

What the lowered code does with the value of a full expression, against
the C semantics' `ExprCont`. `FullR G rt X c k r n tail B` says: a full
expression of a function of lowered result type `rt`, lowered (from some
fresh temporary) to a result `r`, ending at fresh temporary `n`,
evaluated in the C context `c` with statement continuation `k`, is
followed in the lowered code by the statements
`tail` and then the boundary `B` (`MatchCont.lean`):

* `discard` (an expression statement): the continuation's statements;
* `ite t e`: the truth value (`CondR`: for a pointer, its `ptrTruth`),
  then the lowered `ite` of the two branches, then the continuation;
* `whileCond`, `forCond`: the truth value, the loop test's `ite`
  (`exit 0` when false), the body's `block` (and the `for` step), in the
  loop's `loop`;
* `doCond`: the truth value and the test's `ite`, in the loop's `loop`;
* `forStep`: nothing, before the next iteration of the loop;
* `ret`: the lowered `ret` of the result, of the function's lowered result
  type `rt` (`RetR`);
* `init b off ty`: the address of the subobject (`OffR`) and the
  initialising store (`Instr.init`);
* `switchCond body`: the lowered `switch` on the integer result.

`FullRAt fl` is the relation at the flag `fl` of the lowering, of the
statement relations at that flag (`LowSAt`, `LowKAt`, `CondRAt`);
`FullR` is its `false` instance.

The step lemmas once the expression's own code has run: the C
expression catches up on what has no lowered code (`CU`), then takes its
full-expression step (`full_discard`, `full_cond`, `full_forStep`,
`full_ret`, `full_ret_none`, `full_init`); `ptrTruth_ready` is the truth value of a pointer condition,
which C takes in the same step as the branch (`TruthAgree`).

`return` of an expression with no lowered result is `full_ret_none`:
the lowered `ret none` returns `.void`, which is C's value of it
(`ValR`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep VerifiedCC.Sem

/-- **The conversions of a typed compound assignment** are `Typed`'s
(`CompTy.conv`). -/
theorem compoundConv_of_srcT {fe : Bool} {Y : Frontend.Typed.Ctx} {o k l r ct tc fc ty c lc}
    (h : SrcT Y (.mk (.compoundAssign o k l r ct tc fc fe) ty c lc)) : Frontend.Typed.compoundConv tc fc = true := by
  rcases h with h | h | h
  · simp only [Frontend.Typed.expr, Frontend.Typed.node', Bool.and_eq_true] at h
    exact h.2.1
  · simp [Frontend.Typed.lvalue] at h
  · simp [Frontend.Typed.callee] at h

/-- The lowered test of a loop condition: branch out of the loop when
false. -/
def testIte (cv : (w : Bits) × (s : Bool) × Expr (.int w s)) : St := .ite cv.2.2 .skip (.exit 0)

/-- The lowered result `r` of `return e` has the function's lowered
result type `rt`: none for a `void` result, a value of type `t` for
`some t`. -/
def RetR (r : Option AExpr) (rt : Option Sty) : Prop := r.map (·.1) = rt

/-- **The full-expression relation**, in a function of lowered result
type `rt`. -/
inductive FullRAt (fl : Bool) (G : Cfg.Ctx) (rt : Option Sty) : SCtx → C.ExprCont → C.Cont → Option AExpr → Nat → List St → Lc.Cont → Prop
  | discard {X k r n L B} : LowKAt fl X k L B → FullRAt fl G rt X .discard k r n L B
  | ite {X t e k v n cc cv n₁ st n₂ se n₃ L B} : CondRAt fl v n cc cv n₁ → LowSAt fl X t n₁ st n₂ → LowSAt fl X e n₂ se n₃ →
      LowKAt fl X k L B → FullRAt fl G rt X (.ite t e) k (some v) n (cc ++ [.ite cv.2.2 st se] ++ L) B
  /-- `while (c) body`, lowered to `loop (seq test (block b))`, `test` the
  code of `c`, its truth value and `testIte`. -/
  | whileCond {X c body k n₀ code v n cc cv n₁ b n₂ K} : LowRAt X.E fl c n₀ code (some v) n → CondRAt fl v n cc cv n₁ →
      LowSAt fl X.loopBody body n₁ b n₂ → LowKAt fl X k (kflat K).1 (kflat K).2 →
      FullRAt fl G rt X.loopBody (.whileCond c body) k (some v) n (cc ++ [testIte cv, .block b])
        (.loop (.seq (.seq (seqList (code ++ cc)) (testIte cv)) (.block b)) K)
  /-- `do body while (c)`, lowered to `loop (seq (block b) test)`. -/
  | doCond {X body c k n₀ b n code v n₁ cc cv n₂ K} : LowSAt fl X.loopBody body n₀ b n → LowRAt X.E fl c n code (some v) n₁ →
      CondRAt fl v n₁ cc cv n₂ → LowKAt fl X k (kflat K).1 (kflat K).2 →
      FullRAt fl G rt X.loopBody (.doCond body c) k (some v) n₁ (cc ++ [testIte cv])
        (.loop (.seq (.block b) (.seq (seqList (code ++ cc)) (testIte cv))) K)
  /-- `for (; c; step) body`, lowered to `loop (seq test (seq (block b) st))`. -/
  | forCond {X c step body k n₀ code v n cc cv n₁ b n₂ st n₃ K fi} : LowRAt X.E fl c n₀ code (some v) n →
      CondRAt fl v n cc cv n₁ → LowSAt fl X.loopBody body n₁ b n₂ → LowStepAt fl X step n₂ st n₃ →
      LowKAt fl X k (kflat K).1 (kflat K).2 →
      FullRAt fl G rt X.loopBody (.forCond (some c) step body fi) k (some v) n (cc ++ [testIte cv, .block b] ++ flatS st)
        (.loop (.seq (.seq (seqList (code ++ cc)) (testIte cv)) (.seq (.block b) st)) K)
  /-- The step of `for (; c; e) body`: the next iteration of the loop
  the `for` is lowered to follows. -/
  | forStep {X cond e body k r n n₀ body' n' K fi} : LowSAt fl X (.for cond (some e) body fi) n₀ (.loop body') n' →
      LowKAt fl X k (kflat K).1 (kflat K).2 → FullRAt fl G rt X (.forStep cond (some e) body fi) k r n [] (.loop body' K)
  /-- `return e`, whose result has the function's result type. -/
  | ret {X k r n L B} : RetR r rt → LowKAt fl X k L B → FullRAt fl G rt X .ret k r n (.ret r :: L) B
  /-- An initialiser of the subobject at `off` of the object in slot `s`
  (whose block is `b`), of a type the slice stores to (`initTy`): its
  address, then the initialising store (`Instr.init`), then the object's
  remaining initialisation steps, in the same slot (`LowIs`), and the
  continuation. -/
  | init {X b off ty k s t al v n co addr n₁ ty₀ rest n₂ sts n₃ L B} : G.slot s = some b →
      styOf? X.E.T ty.ty fl = some t → C.alignOf X.E.T ty.ty = some al → OffR (.slot s) off n co addr n₁ →
      LowIsAt fl X s ty₀ rest n₂ sts n₃ → LowKAt fl X k L B → initTy fl ty = true →
      FullRAt fl G rt X (.init b off ty) (.initRest b ty₀ rest k) (some ⟨t, v⟩) n
        (co ++ [.instr (.init addr v al)] ++ (sts.flatMap flatS ++ L)) B
  /-- The controlling expression of `switch (e) body`, of integer result
  `x`: the lowered `switch` on `x` (`SwV`), then the continuation. -/
  | switchCond {X body k w sg x n b n₁ L B} : LowSAt fl X.switchBody body n b n₁ → LowKAt fl X k L B →
      FullRAt fl G rt X (.switchCond body) k (some ⟨.int w sg, x⟩) n (.switch x b :: L) B

/-- `FullRAt` without the floats slice. -/
abbrev FullR := FullRAt false

/-! ### Truth values -/

/-- The integer the lowered `ite` branches on has, in memory `m`, the
truth value of the C value of the condition. -/
def TruthAgree (G : Cfg.Ctx) (ρ : Cfg.Temps) (m : C.Mem) (r : AExpr)
    (cv : (w : Bits) × (s : Bool) × Expr (.int w s)) : Prop :=
  ∀ w, ValR G ρ w (some r) → ∀ v b, cv.2.2.eval G ρ = some v → C.truth m v = some b → C.truth m w = some b

/-- An integer condition is its own truth value. -/
theorem truthAgree_int {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {w s} {e : Expr (.int w s)} :
    TruthAgree G ρ m ⟨.int w s, e⟩ ⟨w, s, e⟩ := by
  intro v hv v' b he ht
  rw [hv.1] at he; cases he; exact ht

/-- **The truth value of a pointer condition** (`ptrTruth`): the lowered
instruction computes what the C branch will. -/
theorem ptrTruth_ready {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {m m' : C.Mem} {p : Expr .ptr} {n : Nat}
    (hp : ReadsBelow n p) (h : InstrStep G ρ (.ptrTruth ⟨n⟩ p) m ρ' m') :
    m' = m ∧ AgreeBelow n ρ ρ' ∧ TruthAgree G ρ' m ⟨.ptr, p⟩ ⟨.b32, true, .temp ⟨n⟩⟩ := by
  cases h with
  | @ptrTruth _ _ _ v₀ b₀ he ht =>
    refine ⟨rfl, agree_set (Nat.le_refl _) _, ?_⟩
    intro w hw v b hv hb
    have hag : AgreeBelow n ρ (ρ.set ⟨.int .b32 true, ⟨n⟩⟩ (.int (if b₀ then 1 else 0))) :=
      agree_set (Nat.le_refl _) _
    have h₁ := hw.1
    rw [← eval_agree hag _ hp, he] at h₁
    cases h₁
    rw [eval_temp_set] at hv; cases hv
    cases b₀ <;> cases b <;> simp_all [C.truth]

/-! ### Full-expression steps -/

section
variable {L : C.Linked} {E : C.EnvSpec} {a : C.Act} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem}
  {stk : List C.Frame} {log : List C.Event}

/-- The C state after a condition of truth value `b`. -/
def condNext (c : C.ExprCont) (b : Bool) (k : C.Cont) (a : C.Act) (stk : List C.Frame) (m : C.Mem) : C.State :=
  match c with
  | .ite t e => .stmt (if b then t else e) k a stk m
  | .whileCond c body => if b then .stmt body (.loopWhile c body k) a stk m else .stmt .null k a stk m
  | .doCond body c => if b then .stmt (.doWhile body c) k a stk m else .stmt .null k a stk m
  | .forCond cond step body i => if b then .stmt body (.loopFor cond step body i k) a stk m else .stmt .null k a stk m
  | _ => .wrong

/-- A controlling expression. -/
def IsCond : C.ExprCont → Prop
  | .ite .. | .whileCond .. | .doCond .. | .forCond .. => True
  | _ => False

theorem cond_step {c : C.ExprCont} (hc : IsCond c) {v : C.Val} {fp : C.Footprint} {k : C.Cont} {b : Bool}
    (ht : C.truth m v = some b) :
    C.Step L E log (.expr (.val v fp) c k a stk m) none (condNext c b k a stk m) := by
  cases c <;> simp only [IsCond] at hc
  · exact .iteV ht
  · exact .whileV ht
  · exact .doV ht
  · exact .forV ht

/-- C catches up on the expression, then takes one more step to `s'`. -/
theorem cu_then {e : C.RExpr} {r : Option AExpr} {c : C.ExprCont} {k : C.Cont} {s' : C.State}
    (hcu : CU L a G ρ e m r)
    (h : ∀ v fp, ValR G ρ v r → C.Step L E log (.expr (.val v fp) c k a stk m) none s' ∨
      C.Step L E log (.expr (.val v fp) c k a stk m) none .wrong) :
    Plus (C.openLTS L E) (.expr e c k a stk m, log) [] (s', log) ∨
      SilentBad (C.openLTS L E) (.expr e c k a stk m, log) := by
  rcases CU.run (E := E) (K := fun x => x) IsCtx.id (c := c) (kk := k) (stk := stk) (log := log) hcu with
    ⟨v, fp, hv, hs⟩ | hb
  · rcases h v fp hv with h | h
    · exact .inl (by simpa using Star.trans_plus hs (Plus.step (l := none) ⟨h, by simp⟩ (.refl _)))
    · exact .inr ⟨(.wrong, log), hs.trans (Star.single (l := none) ⟨h, by simp⟩), .inl trivial⟩
  · exact .inr hb

/-- **An expression statement**: C discards the value and runs the
continuation, which the lowered code runs next. -/
theorem full_discard {e : C.RExpr} {r : Option AExpr} {k : C.Cont} (hcu : CU L a G ρ e m r) :
    Plus (C.openLTS L E) (.expr e .discard k a stk m, log) [] (.stmt .null k a stk m, log) ∨
      SilentBad (C.openLTS L E) (.expr e .discard k a stk m, log) :=
  cu_then hcu fun _ _ _ => .inl .discardV

/-- **A condition**: the lowered `ite` branches on `cv` as C branches on
the value. -/
theorem full_cond {e : C.RExpr} {r : AExpr} {cv : (w : Bits) × (s : Bool) × Expr (.int w s)} {c : C.ExprCont}
    (hc : IsCond c) {k : C.Cont} (hcu : CU L a G ρ e m (some r)) (hta : TruthAgree G ρ m r cv) {v : C.Val} {b : Bool}
    (hv : cv.2.2.eval G ρ = some v) (hb : C.truth m v = some b) :
    Plus (C.openLTS L E) (.expr e c k a stk m, log) [] (condNext c b k a stk m, log) ∨
      SilentBad (C.openLTS L E) (.expr e c k a stk m, log) :=
  cu_then hcu fun _ _ hw => .inl (cond_step hc (hta _ hw _ _ hv hb))

/-- **The step of a `for`**: C runs the loop statement again. -/
theorem full_forStep {fi : ForInit} {e : C.RExpr} {r : Option AExpr} {cond st : Option Ast.Expr} {body : Stmt} {k : C.Cont}
    (hcu : CU L a G ρ e m r) :
    Plus (C.openLTS L E) (.expr e (.forStep cond st body fi) k a stk m, log) [] (.stmt (.for cond st body fi) k a stk m, log) ∨
      SilentBad (C.openLTS L E) (.expr e (.forStep cond st body fi) k a stk m, log) :=
  cu_then hcu fun _ _ _ => .inl .forStepV

/-- **`return e`** with a value: the lowered `ret` returns what C does,
or C returns a missing value, which is undefined. -/
theorem full_ret {e : C.RExpr} {r : AExpr} {k : C.Cont} {v : C.Val} (hcu : CU L a G ρ e m (some r))
    (hv : r.2.eval G ρ = some v) :
    Plus (C.openLTS L E) (.expr e .ret k a stk m, log) [] (.ret v k a stk m, log) ∨
      SilentBad (C.openLTS L E) (.expr e .ret k a stk m, log) :=
  cu_then hcu fun w _ hw => by
    have h₁ := hw.1
    rw [hv] at h₁; cases h₁
    by_cases hvd : v = .void
    · subst hvd
      by_cases hr : C.isVoid a.fn.type.ret.ty = true
      · exact .inl (.retV fun _ => hr)
      · exact .inr (.retMissingUB (by simpa using hr))
    · exact .inl (.retV fun h => absurd h hvd)

/-- **`return e`** of an expression with no lowered result (a `void`
one): the lowered `ret none` returns `.void`, the value C returns
(`ValR`), or C returns it from a non-`void` function, which is
undefined. -/
theorem full_ret_none {e : C.RExpr} {k : C.Cont} (hcu : CU L a G ρ e m none) :
    Plus (C.openLTS L E) (.expr e .ret k a stk m, log) [] (.ret .void k a stk m, log) ∨
      SilentBad (C.openLTS L E) (.expr e .ret k a stk m, log) :=
  cu_then hcu fun w _ hw => by
    change w = .void at hw
    subst hw
    by_cases hr : C.isVoid a.fn.type.ret.ty = true
    · exact .inl (.retV fun _ => hr)
    · exact .inr (.retMissingUB (by simpa using hr))

/-- **An initialiser**: the lowered initialising store into the
subobject is C's initialisation of it with the value. -/
theorem full_init {e : C.RExpr} {t : Sty} {v : Expr t} {k : C.Cont} {b : C.BlockId} {off : Nat}
    {ty : QualType} {al : Nat} {x : C.Val} {m' : C.Mem} (hcu : CU L a G ρ e m (some ⟨t, v⟩))
    (hacc : C.accessOf L.target ty = some (Cfg.chunkOf t, al)) (hnv : ty.quals.volatile = false)
    (hv : v.eval G ρ = some x) (hst : m.Initialise (Cfg.chunkOf t) al (.blk b off) x b off m') :
    Plus (C.openLTS L E) (.expr e (.init b off ty) k a stk m, log) [] (.stmt .null k a stk m', log) ∨
      SilentBad (C.openLTS L E) (.expr e (.init b off ty) k a stk m, log) :=
  cu_then hcu fun w _ hw => by
    have h₁ := hw.1
    rw [hv] at h₁; cases h₁
    exact .inl (.initV hacc hnv hst)

end

end VerifiedCC.Proof.Lower
