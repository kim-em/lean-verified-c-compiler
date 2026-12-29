/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachCore

/-!
# Reach statement rules: expressions, tests, loops, declarations

The twins of the rules of `VerifiedCCLogic/Rules.lean` (and
`DoWhile.lean`) under a state-and-trace invariant `I` kept by the changes
of memory that keep the protected blocks `K` (`IKeep`), and rules with no
`Exec` counterpart, lifted directly from a step (`reach_continue`). Each
twin takes `hIK` first, then the `Exec` rule's premises, then `¬ K b` for
the block it stores into, then `I` at its first state, and gives its
continuations `I` at theirs. The loop cuts (`reach_loopStmt`, `reach_loop`,
`reach_loopFor`) are the exception: they take no `hIK`, since the
invariant they cut at is the caller's.

* `reach_exprInv`: an expression state predicate with the memory each
  state has, as the `Exec` expression lemmas use (`IS`, `CS`, ...), whose
  memories keep `K`; `reach_PE`, `reach_pure`, `reach_incDec`,
  `reach_compound` are its instances.
* Statements: `reach_label`, `reach_while`, `reach_for`, `reach_break`,
  `reach_incDecStmt`, `reach_compoundStmt`, `reach_init`, the `for` steps
  (`reach_nullForStep`, `reach_nullForIncDec`, `reach_nullForCompound`),
  `do` (`reach_doWhile`, `reach_nullDo`) and the `_auto` forms.
* `reach_continue`: no `Exec` twin; the direct lifting of the step
  `Step.continueS`.
* Loops: `reach_loopStmt` (with `reach_loop`, `reach_loopFor`), cut at a
  statement under an invariant of the memory and the trace.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}

/-! ### Expressions -/

/-- **An expression's evaluation under `I`**: the states `.expr r c k a stk
m'` with `Inv r m'`, each done or with a silent step (`hex`) and silent
steps only (`hstep`), each to another such state with a smaller measure, and every memory `m'` keeping `K` of `m₀`,
the memory of a state `s₀` where `I` holds. -/
theorem reach_exprInv (hIK : IKeep I K) {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame}
    {s₀ : State} {m₀ : Mem} (hm₀ : memOf s₀ = some m₀) (Inv : RExpr → Mem → Prop) (μ : RExpr → Nat)
    (hkept : ∀ r m', Inv r m' → Kept K m₀ m')
    (hex : ∀ r m', Inv r m' → r.done = none → ∃ s, Step L E log (.expr r c k a stk m') none s)
    (hstep : ∀ r m', Inv r m' → r.done = none → ∀ l s, Step L E log (.expr r c k a stk m') l s →
      l = none ∧ ∃ r' m'', s = .expr r' c k a stk m'' ∧ Inv r' m'' ∧ μ r' < μ r)
    (hI : I (s₀, log))
    (hk : ∀ r m', Inv r m' → r.done.isSome → I (.expr r c k a stk m', log) →
      Reach (openLTS L E) I W Q (.expr r c k a stk m', log)) :
    ∀ r m', Inv r m' → Reach (openLTS L E) I W Q (.expr r c k a stk m', log) := by
  intro r m' h
  refine reach_cutK hIK hm₀ hI (fun s => ∃ r m', s = .expr r c k a stk m' ∧ Inv r m')
    (fun s => ∃ r m', s = .expr r c k a stk m' ∧ r.done.isSome)
    (fun s => match s with | .expr r .. => μ r | _ => 0) ?_ ?_ ?_ ?_ _ ⟨r, m', rfl, h⟩
  · rintro _ ⟨r, m', rfl, h⟩; exact ⟨m', rfl, hkept r m' h⟩
  · rintro _ ⟨r, m', rfl, h⟩ hn
    exact hex r m' h (Option.not_isSome_iff_eq_none.mp fun hd => hn ⟨r, m', rfl, hd⟩)
  · rintro _ ⟨r, m', rfl, h⟩ hn l s hs
    obtain ⟨hl, r', m'', rfl, h', hlt⟩ :=
      hstep r m' h (Option.not_isSome_iff_eq_none.mp fun hd => hn ⟨r, m', rfl, hd⟩) l s hs
    exact ⟨hl, ⟨r', m'', rfl, h'⟩, hlt⟩
  · rintro _ ⟨r, m', rfl, h⟩ ⟨_, _, he, hd⟩ hI'
    cases he
    exact hk r m' h hd hI'

/-- **A partly evaluated pure expression** runs to its value (`exec_PE`),
in the same memory. -/
theorem reach_PE (hIK : IKeep I K) {e : Ast.Expr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame}
    {m : Mem} (hc : NotAsm c) (hv : (pureVal ⟨L, a⟩ m e).isSome) {r : RExpr} (h : PE ⟨L, a⟩ m e r)
    (hI : I (.expr r c k a stk m, log))
    (hk : ∀ s, ValOut L a m e c k stk s → I (s, log) → Reach (openLTS L E) I W Q (s, log)) :
    Reach (openLTS L E) I W Q (.expr r c k a stk m, log) := by
  refine reach_exprInv hIK (s₀ := .expr r c k a stk m) rfl (fun r m' => m' = m ∧ PE ⟨L, a⟩ m e r)
    VerifiedCC.Logic.W ?_ ?_ ?_ hI ?_ r m ⟨rfl, h⟩
  · rintro r m' ⟨rfl, -⟩; exact Kept.refl _
  · rintro r m' ⟨rfl, h⟩ hd; exact step_PE_exists h hd
  · rintro r m' ⟨rfl, h⟩ hd l s hs
    obtain ⟨hl, r', rfl, h', hw⟩ := step_PE h hd hc hs
    exact ⟨hl, r', m', rfl, ⟨rfl, h'⟩, hw⟩
  · rintro r m' ⟨rfl, h⟩ hd hI'
    obtain ⟨v, fp, hv', hf, rfl⟩ := h.done_val hd hv
    exact hk _ ⟨v, fp, hv', hf, rfl⟩ hI'

/-- **A pure expression** from the source (`exec_pure`). -/
theorem reach_pure (hIK : IKeep I K) {e : Ast.Expr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame}
    {m : Mem} (hc : NotAsm c) (hv : (pureVal ⟨L, a⟩ m e).isSome) (hI : I (.expr (.src e) c k a stk m, log))
    (hk : ∀ s, ValOut L a m e c k stk s → I (s, log) → Reach (openLTS L E) I W Q (s, log)) :
    Reach (openLTS L E) I W Q (.expr (.src e) c k a stk m, log) :=
  reach_PE hIK hc hv (.src (.inl hv)) hI hk

/-- **A pure test**: from a state whose only successor evaluates `e` in
the same memory, to the value's only successor, `s₁` or `s₂` as the
value is nonzero or zero, in the same memory. -/
theorem reach_test (hIK : IKeep I K) {e : Ast.Expr} {cn : ExprCont} {k : Cont} {a : Act} {stk : List Frame}
    {m : Mem} {s s₁ s₂ : State} {x : Int} (hc : NotAsm cn) (hv : pureVal ⟨L, a⟩ m e = some x)
    (h₀ : Only L E log s (.expr (.src e) cn k a stk m)) (hs : memOf s = some m)
    (hV : ∀ fp, Only L E log (.expr (.val (.int x) fp) cn k a stk m) (if x ≠ 0 then s₁ else s₂))
    (h₁ : memOf s₁ = some m) (h₂ : memOf s₂ = some m) (hI : I (s, log))
    (ht : x ≠ 0 → I (s₁, log) → Reach (openLTS L E) I W Q (s₁, log))
    (hf : x = 0 → I (s₂, log) → Reach (openLTS L E) I W Q (s₂, log)) :
    Reach (openLTS L E) I W Q (s, log) := by
  refine Only.reachSame hIK h₀ hs rfl hI fun hI₀ => reach_pure hIK hc (by simp [hv]) hI₀ ?_
  rintro _ ⟨v, fp, hv', -, rfl⟩ hI₁
  rw [hv] at hv'; cases hv'
  refine Only.reachSame hIK (hV fp) rfl (by split <;> assumption) hI₁ fun hI₂ => ?_
  by_cases hx : x = 0
  · simp only [hx, ne_eq, not_true_eq_false, ↓reduceIte] at hI₂ ⊢; exact hf hx hI₂
  · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte] at hI₂ ⊢; exact ht hx hI₂

/-- **An increment or decrement** evaluates silently to its value, storing
into its cell (`exec_incDec`), a block not protected. -/
theorem reach_incDec (hIK : IKeep I K) {a : Act} {m : Mem} {lhs : Ast.Expr} {inc : Bool} {kd : ArithKind}
    {ct : QualType} {b n : Nat} {s : Bool} {al : Nat} {x r : Int} {kl : IntKind}
    (ha : Inc ⟨L, a⟩ m lhs inc kd ct b n s al x r kl) {pre fe : Bool}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {c : ExprCont} {kc : Cont} {stk : List Frame} (hc : NotAsm c)
    (hK : ¬ K b) (hI : I (.expr (.src (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) c kc a stk m, log))
    (hk : ∀ fp, I (.expr (.val (.int (incVal L.target pre kl x r)) fp) c kc a stk
        (storeMem m b n (convInt L.target kl r)), log) →
      Reach (openLTS L E) I W Q (.expr (.val (.int (incVal L.target pre kl x r)) fp) c kc a stk
        (storeMem m b n (convInt L.target kl r)), log)) :
    Reach (openLTS L E) I W Q (.expr (.src (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) c kc a stk m, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) c kc a stk m) rfl
    (IS ⟨L, a⟩ m pre inc lhs kd ct fe ty cat loc b n (incVal L.target pre kl x r) (convInt L.target kl r))
    (incW lhs) ?_ ?_ ?_ hI ?_ _ _ .src
  · intro r m' h; cases h <;> first | exact Kept.refl _ | exact Kept.storeMem hK _ _
  · intro r m' h hd; exact step_IS_exists ha h hd
  · intro r m' h hd l s hs; exact step_IS ha h hd hc hs
  · intro r m' h hd hI'
    cases h with
    | done => exact hk _ hI'
    | _ => simp [RExpr.done] at hd

/-- **A compound assignment** evaluates silently to its value, storing
into its cell (`exec_compound`), a block not protected. -/
theorem reach_compound (hIK : IKeep I K) {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {o : ArithOp} {kd : ArithKind}
    {ct : QualType} {tc fc : ConvKind} {b n : Nat} {s : Bool} {al : Nat} {x y z : Int} {kl : IntKind}
    (ha : Cpd ⟨L, a⟩ m lhs rhs o kd ct tc fc b n s al x y z kl)
    {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {c : ExprCont} {kc : Cont} {stk : List Frame}
    (hc : NotAsm c) (hK : ¬ K b)
    (hI : I (.expr (.src (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) c kc a stk m, log))
    (hk : ∀ fp, I (.expr (.val (.int (convInt L.target kl z)) fp) c kc a stk
        (storeMem m b n (convInt L.target kl z)), log) →
      Reach (openLTS L E) I W Q (.expr (.val (.int (convInt L.target kl z)) fp) c kc a stk
        (storeMem m b n (convInt L.target kl z)), log)) :
    Reach (openLTS L E) I W Q
      (.expr (.src (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) c kc a stk m, log) := by
  refine reach_exprInv hIK
    (s₀ := .expr (.src (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) c kc a stk m) rfl
    (CS ⟨L, a⟩ m (.compoundAssign o kd lhs rhs ct tc fc fe) lhs rhs ty cat loc b n (convInt L.target kl z))
    (cpdW lhs rhs) ?_ ?_ ?_ hI ?_ _ _ .src
  · intro r m' h; cases h <;> first | exact Kept.refl _ | exact Kept.storeMem hK _ _
  · intro r m' h hd; exact step_CS_exists ha h hd
  · intro r m' h hd l s hs; exact step_CS ha h hd hc hs
  · intro r m' h hd hI'
    cases h with
    | done => exact hk _ hI'
    | _ => simp [RExpr.done] at hd

/-! ### Statements -/

theorem reach_label (hIK : IKeep I K) {lb : String} {s : Stmt} {k a stk m} (hI : I (.stmt (.label lb s) k a stk m, log))
    (h : I (.stmt s k a stk m, log) → Reach (openLTS L E) I W Q (.stmt s k a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt (.label lb s) k a stk m, log) :=
  Only.reachSame hIK only_labelS rfl rfl hI h

/-- **`break`**: the blocks of the scopes it leaves are freed. -/
theorem reach_break (hIK : IKeep I K) {k k' : Cont} {bs : List BlockId} {a stk m} (hb : k.breakOut = some (bs, k'))
    (hI : I (.stmt .break k a stk m, log))
    (h : I (.stmt .null k' a stk (m.freeAll bs), log) →
      Reach (openLTS L E) I W Q (.stmt .null k' a stk (m.freeAll bs), log)) :
    Reach (openLTS L E) I W Q (.stmt .break k a stk m, log) :=
  Only.reachI hIK ⟨.breakS hb, by intro l s hs; cases hs; simp_all⟩ rfl rfl (Kept.freeAll m bs) hI h

/-- **`continue`**: the blocks of the scopes it leaves are freed, and the
innermost loop continues as at the end of its body (`Cont.continueAt`). -/
theorem reach_continue (hIK : IKeep I K) {k k' : Cont} {bs : List BlockId} {a stk m}
    (hc : k.continueAt = some (bs, k'))
    (hI : I (.stmt .continue k a stk m, log))
    (h : I (.stmt .null k' a stk (m.freeAll bs), log) →
      Reach (openLTS L E) I W Q (.stmt .null k' a stk (m.freeAll bs), log)) :
    Reach (openLTS L E) I W Q (.stmt .continue k a stk m, log) :=
  Only.reachI hIK ⟨.continueS hc, by intro l s hs; cases hs; simp_all⟩ rfl rfl (Kept.freeAll m bs) hI h

/-- **A `while` loop's test**, split on the condition's value. -/
theorem reach_while (hIK : IKeep I K) {c : Ast.Expr} {body k a stk m} {x : Int} (hv : pureVal ⟨L, a⟩ m c = some x)
    (hI : I (.stmt (.while c body) k a stk m, log))
    (ht : x ≠ 0 → I (.stmt body (.loopWhile c body k) a stk m, log) →
      Reach (openLTS L E) I W Q (.stmt body (.loopWhile c body k) a stk m, log))
    (hf : x = 0 → I (.stmt .null k a stk m, log) → Reach (openLTS L E) I W Q (.stmt .null k a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt (.while c body) k a stk m, log) :=
  reach_test hIK notAsm_whileCond hv only_whileS rfl (fun _ => only_whileV) rfl rfl hI ht hf

/-- **A `for` loop's test**, split on the condition's value. -/
theorem reach_for (hIK : IKeep I K) {c : Ast.Expr} {st : Option Ast.Expr} {body : Stmt} {i : ForInit} {k a stk m}
    {x : Int} (hv : pureVal ⟨L, a⟩ m c = some x) (hI : I (.stmt (.for (some c) st body i) k a stk m, log))
    (ht : x ≠ 0 → I (.stmt body (.loopFor (some c) st body i k) a stk m, log) →
      Reach (openLTS L E) I W Q (.stmt body (.loopFor (some c) st body i k) a stk m, log))
    (hf : x = 0 → I (.stmt .null k a stk m, log) → Reach (openLTS L E) I W Q (.stmt .null k a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt (.for (some c) st body i) k a stk m, log) :=
  reach_test hIK notAsm_forCond hv only_forS rfl (fun _ => only_forV) rfl rfl hI ht hf

/-- **A `do` statement runs its body first.** -/
theorem reach_doWhile (hIK : IKeep I K) {body : Stmt} {c : Ast.Expr} {k a stk m}
    (hI : I (.stmt (.doWhile body c) k a stk m, log))
    (h : I (.stmt body (.loopDo body c k) a stk m, log) →
      Reach (openLTS L E) I W Q (.stmt body (.loopDo body c k) a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt (.doWhile body c) k a stk m, log) :=
  Only.reachSame hIK only_doS rfl rfl hI h

/-- **The end of a `do` statement's body**: the test, split on its value. -/
theorem reach_nullDo (hIK : IKeep I K) {body : Stmt} {c : Ast.Expr} {k a stk m} {x : Int}
    (hv : pureVal ⟨L, a⟩ m c = some x) (hI : I (.stmt .null (.loopDo body c k) a stk m, log))
    (ht : x ≠ 0 → I (.stmt (.doWhile body c) k a stk m, log) →
      Reach (openLTS L E) I W Q (.stmt (.doWhile body c) k a stk m, log))
    (hf : x = 0 → I (.stmt .null k a stk m, log) → Reach (openLTS L E) I W Q (.stmt .null k a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt .null (.loopDo body c k) a stk m, log) :=
  reach_test hIK notAsm_doCond hv only_nullDo rfl (fun _ => only_doV) rfl rfl hI ht hf

/-- **An increment or decrement statement** (`i++;`), into a block not protected. -/
theorem reach_incDecStmt (hIK : IKeep I K) {lhs : Ast.Expr} {pre inc fe : Bool} {kd : ArithKind} {ct ty cat loc}
    {k a stk m} {b n s al x r kl} (ha : Inc ⟨L, a⟩ m lhs inc kd ct b n s al x r kl) (hK : ¬ K b)
    (hI : I (.stmt (.expr (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) k a stk m, log))
    (h : I (.stmt .null k a stk (storeMem m b n (convInt L.target kl r)), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (storeMem m b n (convInt L.target kl r)), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) k a stk m, log) :=
  Only.reachSame hIK only_exprS rfl rfl hI fun hI₀ =>
    reach_incDec hIK ha notAsm_discard hK hI₀ fun _ hI₁ => Only.reachSame hIK only_discardV rfl rfl hI₁ h

/-- **A compound assignment statement** (`x += e;`), into a block not protected. -/
theorem reach_compoundStmt (hIK : IKeep I K) {lhs rhs : Ast.Expr} {o : ArithOp} {kd : ArithKind} {ct : QualType}
    {tc fc : ConvKind} {fe : Bool} {ty cat loc} {k a stk m} {b n s al x y z kl}
    (ha : Cpd ⟨L, a⟩ m lhs rhs o kd ct tc fc b n s al x y z kl) (hK : ¬ K b)
    (hI : I (.stmt (.expr (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) k a stk m, log))
    (h : I (.stmt .null k a stk (storeMem m b n (convInt L.target kl z)), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (storeMem m b n (convInt L.target kl z)), log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) k a stk m, log) :=
  Only.reachSame hIK only_exprS rfl rfl hI fun hI₀ =>
    reach_compound hIK ha notAsm_discard hK hI₀ fun _ hI₁ => Only.reachSame hIK only_discardV rfl rfl hI₁ h

/-- **The end of a pass through a `for` body with a step**: the step to
the evaluation of the `for` step expression (`hs`, from its first state).
`reach_nullForStepR` composes the evaluation to its value, the value
discarded and the return to the loop head. -/
theorem reach_nullForStep (hIK : IKeep I K) {c : Option Ast.Expr} {e : Ast.Expr} {body : Stmt} {i : ForInit}
    {k a stk m} (hI : I (.stmt .null (.loopFor c (some e) body i k) a stk m, log))
    (hs : I (.expr (.src e) (.forStep c (some e) body i) k a stk m, log) →
      Reach (openLTS L E) I W Q (.expr (.src e) (.forStep c (some e) body i) k a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt .null (.loopFor c (some e) body i k) a stk m, log) :=
  Only.reachSame hIK ⟨.nullForStep, by intro l s hs; cases hs <;> simp_all⟩ rfl rfl hI hs

/-- **The end of a pass through a `for` body with a step**, composed
(`exec_nullForStep`): the step's evaluation (`hs`, a derivation to the
states `R`), each of which is a value of the step, with `I`, from which,
the value discarded, the loop returns to its head (`hR`). The evaluation may
make events. -/
theorem reach_nullForStepR (hIK : IKeep I K) {c : Option Ast.Expr} {e : Ast.Expr} {body : Stmt} {i : ForInit}
    {k a stk m} {R : State × List Event → Prop} (hI : I (.stmt .null (.loopFor c (some e) body i k) a stk m, log))
    (hs : I (.expr (.src e) (.forStep c (some e) body i) k a stk m, log) →
      Reach (openLTS L E) I W R (.expr (.src e) (.forStep c (some e) body i) k a stk m, log))
    (hR : ∀ q, R q → ∃ v fp m' log', q = (.expr (.val v fp) (.forStep c (some e) body i) k a stk m', log') ∧ I q ∧
      (I (.stmt (.for c (some e) body i) k a stk m', log') →
        Reach (openLTS L E) I W Q (.stmt (.for c (some e) body i) k a stk m', log'))) :
    Reach (openLTS L E) I W Q (.stmt .null (.loopFor c (some e) body i k) a stk m, log) :=
  reach_nullForStep hIK hI fun hI₀ => (hs hI₀).bind fun q hq => by
    obtain ⟨v, fp, m', log', rfl, hIq, hk⟩ := hR q hq
    exact Only.reachSame hIK only_forStepV rfl rfl hIq hk

/-- **A `for` step that is an increment or decrement** (`i++`), into a block not protected. -/
theorem reach_nullForIncDec (hIK : IKeep I K) {c : Option Ast.Expr} {lhs : Ast.Expr} {pre inc fe : Bool}
    {kd : ArithKind} {ct ty cat loc} {body : Stmt} {i : ForInit} {k a stk m} {b n s al x r kl}
    (ha : Inc ⟨L, a⟩ m lhs inc kd ct b n s al x r kl) (hK : ¬ K b)
    (hI : I (.stmt .null (.loopFor c (some (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) body i k) a stk m, log))
    (h : I (.stmt (.for c (some (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) body i) k a stk
        (storeMem m b n (convInt L.target kl r)), log) →
      Reach (openLTS L E) I W Q (.stmt (.for c (some (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) body i) k a stk
        (storeMem m b n (convInt L.target kl r)), log)) :
    Reach (openLTS L E) I W Q
      (.stmt .null (.loopFor c (some (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) body i k) a stk m, log) :=
  reach_nullForStep hIK hI fun hI₀ =>
    reach_incDec hIK ha notAsm_forStep hK hI₀ fun _ hI₁ => Only.reachSame hIK only_forStepV rfl rfl hI₁ h

/-- **A `for` step that is a compound assignment** (`i += 4`), into a block not protected. -/
theorem reach_nullForCompound (hIK : IKeep I K) {c : Option Ast.Expr} {lhs rhs : Ast.Expr} {o : ArithOp}
    {kd : ArithKind} {ct : QualType} {tc fc : ConvKind} {fe : Bool} {ty cat loc} {body : Stmt} {i : ForInit}
    {k a stk m} {b n s al x y z kl} (ha : Cpd ⟨L, a⟩ m lhs rhs o kd ct tc fc b n s al x y z kl) (hK : ¬ K b)
    (hI : I (.stmt .null (.loopFor c (some (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) body i k)
      a stk m, log))
    (h : I (.stmt (.for c (some (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) body i) k a stk
        (storeMem m b n (convInt L.target kl z)), log) →
      Reach (openLTS L E) I W Q (.stmt (.for c (some (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) body i)
        k a stk (storeMem m b n (convInt L.target kl z)), log)) :
    Reach (openLTS L E) I W Q
      (.stmt .null (.loopFor c (some (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) body i k) a stk m,
        log) :=
  reach_nullForStep hIK hI fun hI₀ =>
    reach_compound hIK ha notAsm_forStep hK hI₀ fun _ hI₁ => Only.reachSame hIK only_forStepV rfl rfl hI₁ h

/-! ### Declarations -/

/-- **A declaration with a pure initialiser** of an integer object,
`int x = e;`, a block not protected. -/
theorem reach_init (hIK : IKeep I K) {x : String} {e : Ast.Expr} {k a stk m} {b : BlockId} {lv : LocalVar} {n : Nat}
    {s : Bool} {al : Nat} {v : Int} (hb : a.locals x = some b) (hlv : a.localVar x = some lv)
    (hcomp : holdsComp lv.type.ty = false) (hbf : bfSubobject L.target (L.comps a.unit) (L.enums a.unit) lv.type [] = none)
    (hacc : accessOf L.target (L.enums a.unit) lv.type = some (.int n s, al)) (hvol : lv.type.quals.volatile = false)
    (hc : CellAt m b n al) (hv : pureVal ⟨L, a⟩ m e = some v) (hK : ¬ K b)
    (hI : I (.stmt (.init x #[.store #[] e]) k a stk m, log))
    (h : I (.stmt .null k a stk (storeMem m b n v), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (storeMem m b n v), log)) :
    Reach (openLTS L E) I W Q (.stmt (.init x #[.store #[] e]) k a stk m, log) := by
  have hbf' : bfSubobject L.target (L.comps a.unit) (L.enums a.unit) lv.type (#[] : Array SubobjectStep).toList = none :=
    hbf
  refine Only.reachSame hIK ⟨.initS hb hlv (.inl hcomp), ?_⟩ rfl rfl hI fun hI₁ => ?_
  · intro l st hs
    cases hs with
    | initS hb' hlv' => rw [hb] at hb'; cases hb'; rw [hlv] at hlv'; cases hlv'; exact ⟨rfl, rfl⟩
    | initAgg hb' hlv' hc' => rw [hlv] at hlv'; cases hlv'; simp [hcomp] at hc'
  have hsub : subobject L.target (L.comps a.unit) (L.enums a.unit) lv.type (#[] : Array SubobjectStep).toList =
      some (0, lv.type) := rfl
  have hiv : inheritVol (L.comps a.unit) lv.type (#[] : Array SubobjectStep).toList lv.type = lv.type := by
    simp [inheritVol, inheritsVol, volAbove]
  refine Only.reachSame hIK ⟨.initStore hsub, ?_⟩ rfl rfl hI₁ fun hI₂ => ?_
  · intro l st hs
    cases hs with
    | initStore hs' => rw [hsub] at hs'; cases hs'; exact ⟨rfl, rfl⟩
    | initStoreBF hs' => rw [hbf'] at hs'; cases hs'
  rw [hiv] at hI₂ ⊢
  refine reach_pure hIK notAsm_init (by simp [hv]) hI₂ ?_
  rintro _ ⟨v', fp, hv', -, rfl⟩ hI₃
  rw [hv] at hv'; cases hv'
  have hinit := initialise_cell (s := s) hc v
  refine Only.reachI hIK ⟨.initV hacc hvol hinit, ?_⟩ rfl rfl (Kept.storeMem hK _ _) hI₃ fun hI₄ => ?_
  · intro l st hs
    cases hs
    all_goals first | (exfalso; val_generic) | skip
    case initV =>
      rename_i c' al' m'' _ hacc' hin
      rw [hacc] at hacc'; cases hacc'
      exact ⟨rfl, by rw [initialise_cell_inv hc hin]⟩
    all_goals exfalso
    case initAggUB => simp_all [holdsComp]
    all_goals (have hnp : lv.type.ty = .nullptr := ‹_›; simp [accessOf, chunkOf, hnp] at hacc)
  exact Only.reachSame hIK ⟨.initNil, by intro l st hs; cases hs <;> simp_all⟩ rfl rfl hI₄ h

/-! ### Loops -/

/-- A return to the loop head `.stmt s k a stk`, with `I`, in a memory and
trace that keep the invariant `inv` and in a memory that has decreased
the variant `μ` from `m`'s: the back edge of a pass (`reach_loopStmt`). -/
def LoopBackI (I : State × List Event → Prop) (s : Stmt) (k : Cont) (a : Act) (stk : List Frame)
    (inv : Mem → List Event → Prop) (μ : Mem → Nat) (m : Mem) (c : State × List Event) : Prop :=
  ∃ m' log', c = (.stmt s k a stk m', log') ∧ inv m' log' ∧ I c ∧ μ m' < μ m

/-- **A loop cut at a statement** (`exec_loopStmt`): an invariant `inv` of
the memory and the trace, preserved, with `I`, by each pass back to the
statement while the variant `μ` decreases. The pass may make events.
The back edge (`LoopBackI`) returns to the same statement under the same
activation `a`, continuation `k` and stack `stk`: a pass that allocates
and rebinds a block local, returning with a different activation, is
not a back edge of this rule (as for `exec_loopStmt`). -/
theorem reach_loopStmt {s : Stmt} {k a stk} (inv : Mem → List Event → Prop) (μ : Mem → Nat)
    (h : ∀ m log, inv m log → I (.stmt s k a stk m, log) →
      Reach (openLTS L E) I W (fun c => Q c ∨ LoopBackI I s k a stk inv μ m c) (.stmt s k a stk m, log)) :
    ∀ m log, inv m log → I (.stmt s k a stk m, log) → Reach (openLTS L E) I W Q (.stmt s k a stk m, log) := by
  intro m log hm hI
  refine reach_cut (fun c => ∃ m log, c = (.stmt s k a stk m, log) ∧ inv m log ∧ I c)
    (fun c => match c.1 with | .stmt _ _ _ _ m => μ m | _ => 0) ?_ _ ⟨m, log, rfl, hm, hI⟩
  rintro _ ⟨m, log, rfl, hm, hI⟩
  refine (h m log hm hI).mono ?_
  rintro c (hq | ⟨m', log', rfl, hm', hI', hlt⟩)
  · exact .inl hq
  · exact .inr ⟨⟨m', log', rfl, hm', hI'⟩, hlt⟩

/-- **A `while` loop cut at its test** (`exec_loop`). -/
theorem reach_loop {c : Ast.Expr} {body k a stk} (inv : Mem → List Event → Prop) (μ : Mem → Nat)
    (h : ∀ m log, inv m log → I (.stmt (.while c body) k a stk m, log) →
      Reach (openLTS L E) I W (fun c' => Q c' ∨ LoopBackI I (.while c body) k a stk inv μ m c')
        (.stmt (.while c body) k a stk m, log)) :
    ∀ m log, inv m log → I (.stmt (.while c body) k a stk m, log) →
      Reach (openLTS L E) I W Q (.stmt (.while c body) k a stk m, log) :=
  reach_loopStmt inv μ h

/-- **A `for` loop cut at its loop head** (`exec_loopFor`; the head of
`for (;;)`, `c = none`, has no test). -/
theorem reach_loopFor {c : Option Ast.Expr} {st : Option Ast.Expr} {body : Stmt} {i : ForInit} {k a stk}
    (inv : Mem → List Event → Prop) (μ : Mem → Nat)
    (h : ∀ m log, inv m log → I (.stmt (.for c st body i) k a stk m, log) →
      Reach (openLTS L E) I W (fun c' => Q c' ∨ LoopBackI I (.for c st body i) k a stk inv μ m c')
        (.stmt (.for c st body i) k a stk m, log)) :
    ∀ m log, inv m log → I (.stmt (.for c st body i) k a stk m, log) →
      Reach (openLTS L E) I W Q (.stmt (.for c st body i) k a stk m, log) :=
  reach_loopStmt inv μ h

/-! ### The forms with computed values (`valOf`, `cellOf`, `incOf`, `cpdOf`) -/

theorem reach_while_auto (hIK : IKeep I K) {c : Ast.Expr} {body k a stk m} (hv : (pureVal ⟨L, a⟩ m c).isSome)
    (hI : I (.stmt (.while c body) k a stk m, log))
    (ht : valOf L a m c ≠ 0 → I (.stmt body (.loopWhile c body k) a stk m, log) →
      Reach (openLTS L E) I W Q (.stmt body (.loopWhile c body k) a stk m, log))
    (hf : valOf L a m c = 0 → I (.stmt .null k a stk m, log) → Reach (openLTS L E) I W Q (.stmt .null k a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt (.while c body) k a stk m, log) :=
  reach_while hIK (pureVal_valOf hv) hI ht hf

theorem reach_for_auto (hIK : IKeep I K) {c : Ast.Expr} {st : Option Ast.Expr} {body : Stmt} {i : ForInit}
    {k a stk m} (hv : (pureVal ⟨L, a⟩ m c).isSome) (hI : I (.stmt (.for (some c) st body i) k a stk m, log))
    (ht : valOf L a m c ≠ 0 → I (.stmt body (.loopFor (some c) st body i k) a stk m, log) →
      Reach (openLTS L E) I W Q (.stmt body (.loopFor (some c) st body i k) a stk m, log))
    (hf : valOf L a m c = 0 → I (.stmt .null k a stk m, log) → Reach (openLTS L E) I W Q (.stmt .null k a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt (.for (some c) st body i) k a stk m, log) :=
  reach_for hIK (pureVal_valOf hv) hI ht hf

theorem reach_incDecStmt_auto (hIK : IKeep I K) {lhs : Ast.Expr} {pre inc fe : Bool} {kd : ArithKind}
    {ct ty cat loc} {k a stk m} {r : VarRef} {t : QualType} {l : SrcPos} {b n s al kl kc sg w}
    (hl : lhs = .mk (.var r) t .lvalue l) (hb : refBlock ⟨L, a⟩ r = some b) (ht : intTy t = true)
    (hd : declVol ⟨L, a⟩ r = false) (hacc : accessOf L.target (L.enums a.unit) t = some (.int n s, al))
    (htk : t.ty = .int kl) (hct : ct.ty = .int kc) (hk : arithIntOf kd = some (sg, w)) (hc : (cellVal m b n s al).isSome)
    (hr : (intArith (if inc then .add else .sub) sg w (convInt L.target kc (cellOf m b n s al)) 1).isSome)
    (hK : ¬ K b) (hI : I (.stmt (.expr (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) k a stk m, log))
    (h : I (.stmt .null k a stk
        (storeMem m b n (convInt L.target kl (incOf L.target inc sg w kc (cellOf m b n s al)))), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk
        (storeMem m b n (convInt L.target kl (incOf L.target inc sg w kc (cellOf m b n s al)))), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) k a stk m, log) :=
  reach_incDecStmt hIK (inc_auto hl hb ht hd hacc htk hct hk hc hr) hK hI h

theorem reach_nullForIncDec_auto (hIK : IKeep I K) {c : Option Ast.Expr} {lhs : Ast.Expr} {pre inc fe : Bool}
    {kd : ArithKind} {ct ty cat loc} {body : Stmt} {i : ForInit} {k a stk m} {r : VarRef} {t : QualType} {l : SrcPos}
    {b n s al kl kc sg w} (hl : lhs = .mk (.var r) t .lvalue l)
    (hb : refBlock ⟨L, a⟩ r = some b) (ht : intTy t = true) (hd : declVol ⟨L, a⟩ r = false)
    (hacc : accessOf L.target (L.enums a.unit) t = some (.int n s, al)) (htk : t.ty = .int kl) (hct : ct.ty = .int kc)
    (hk : arithIntOf kd = some (sg, w)) (hc : (cellVal m b n s al).isSome)
    (hr : (intArith (if inc then .add else .sub) sg w (convInt L.target kc (cellOf m b n s al)) 1).isSome)
    (hK : ¬ K b)
    (hI : I (.stmt .null (.loopFor c (some (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) body i k) a stk m, log))
    (h : I (.stmt (.for c (some (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) body i) k a stk
        (storeMem m b n (convInt L.target kl (incOf L.target inc sg w kc (cellOf m b n s al)))), log) →
      Reach (openLTS L E) I W Q (.stmt (.for c (some (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) body i) k a stk
        (storeMem m b n (convInt L.target kl (incOf L.target inc sg w kc (cellOf m b n s al)))), log)) :
    Reach (openLTS L E) I W Q
      (.stmt .null (.loopFor c (some (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) body i k) a stk m, log) :=
  reach_nullForIncDec hIK (inc_auto hl hb ht hd hacc htk hct hk hc hr) hK hI h

theorem reach_compoundStmt_auto (hIK : IKeep I K) {lhs rhs : Ast.Expr} {o : ArithOp} {kd : ArithKind}
    {ct : QualType} {tc fc : ConvKind} {fe : Bool} {ty cat loc} {k a stk m} {r : VarRef} {t : QualType} {l : SrcPos}
    {b n s al kl kc sg w} (hl : lhs = .mk (.var r) t .lvalue l) (hb : refBlock ⟨L, a⟩ r = some b)
    (ht : intTy t = true) (hd : declVol ⟨L, a⟩ r = false) (hacc : accessOf L.target (L.enums a.unit) t = some (.int n s, al))
    (htk : t.ty = .int kl) (hct : ct.ty = .int kc) (htc : intConvKind tc = true) (hfc : intConvKind fc = true)
    (hk : arithIntOf kd = some (sg, w)) (hc : (cellVal m b n s al).isSome) (hv : (pureVal ⟨L, a⟩ m rhs).isSome)
    (hr : (intArith o sg w (convInt L.target kc (cellOf m b n s al)) (valOf L a m rhs)).isSome) (hK : ¬ K b)
    (hI : I (.stmt (.expr (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) k a stk m, log))
    (h : I (.stmt .null k a stk
        (storeMem m b n (convInt L.target kl (cpdOf L.target o sg w kc (cellOf m b n s al) (valOf L a m rhs)))), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk
        (storeMem m b n (convInt L.target kl (cpdOf L.target o sg w kc (cellOf m b n s al) (valOf L a m rhs)))), log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) k a stk m, log) :=
  reach_compoundStmt hIK (cpd_auto hl hb ht hd hacc htk hct htc hfc hk hc hv hr) hK hI h

theorem reach_nullForCompound_auto (hIK : IKeep I K) {c : Option Ast.Expr} {lhs rhs : Ast.Expr} {o : ArithOp}
    {kd : ArithKind} {ct : QualType} {tc fc : ConvKind} {fe : Bool} {ty cat loc} {body : Stmt} {i : ForInit}
    {k a stk m} {r : VarRef} {t : QualType} {l : SrcPos} {b n s al kl kc sg w} (hl : lhs = .mk (.var r) t .lvalue l)
    (hb : refBlock ⟨L, a⟩ r = some b) (ht : intTy t = true) (hd : declVol ⟨L, a⟩ r = false)
    (hacc : accessOf L.target (L.enums a.unit) t = some (.int n s, al)) (htk : t.ty = .int kl) (hct : ct.ty = .int kc)
    (htc : intConvKind tc = true) (hfc : intConvKind fc = true) (hk : arithIntOf kd = some (sg, w))
    (hc : (cellVal m b n s al).isSome) (hv : (pureVal ⟨L, a⟩ m rhs).isSome)
    (hr : (intArith o sg w (convInt L.target kc (cellOf m b n s al)) (valOf L a m rhs)).isSome) (hK : ¬ K b)
    (hI : I (.stmt .null (.loopFor c (some (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) body i k)
      a stk m, log))
    (h : I (.stmt (.for c (some (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) body i) k a stk
        (storeMem m b n (convInt L.target kl (cpdOf L.target o sg w kc (cellOf m b n s al) (valOf L a m rhs)))), log) →
      Reach (openLTS L E) I W Q (.stmt (.for c (some (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) body i)
        k a stk
        (storeMem m b n (convInt L.target kl (cpdOf L.target o sg w kc (cellOf m b n s al) (valOf L a m rhs)))), log)) :
    Reach (openLTS L E) I W Q
      (.stmt .null (.loopFor c (some (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) body i k) a stk m,
        log) :=
  reach_nullForCompound hIK (cpd_auto hl hb ht hd hacc htk hct htc hfc hk hc hv hr) hK hI h

theorem reach_init_auto (hIK : IKeep I K) {x : String} {e : Ast.Expr} {k a stk m} {b : BlockId} {lv : LocalVar}
    {n : Nat} {s : Bool} {al : Nat} (hb : a.locals x = some b) (hlv : a.localVar x = some lv)
    (hcomp : holdsComp lv.type.ty = false) (hbf : bfSubobject L.target (L.comps a.unit) (L.enums a.unit) lv.type [] = none)
    (hacc : accessOf L.target (L.enums a.unit) lv.type = some (.int n s, al)) (hvol : lv.type.quals.volatile = false)
    (hc : CellAt m b n al) (hv : (pureVal ⟨L, a⟩ m e).isSome) (hK : ¬ K b)
    (hI : I (.stmt (.init x #[.store #[] e]) k a stk m, log))
    (h : I (.stmt .null k a stk (storeMem m b n (valOf L a m e)), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (storeMem m b n (valOf L a m e)), log)) :
    Reach (openLTS L E) I W Q (.stmt (.init x #[.store #[] e]) k a stk m, log) :=
  reach_init hIK hb hlv hcomp hbf hacc hvol hc (pureVal_valOf hv) hK hI h

end

end VerifiedCC.Logic.VCG
