/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.Compound

/-!
# The rules of `c_exec`

Each rule reduces `Exec Q` of a statement state to `Exec Q` of the
states its executions reach: every execution (there may be several, an
assignment's store made at once or deferred, `int x;` keeping or
resetting its bytes) reaches a state the rule's premises cover. The side
conditions are the value of a pure expression (`pureVal`), the
cell an assignment, an increment or a compound assignment writes (`Asg`, `Inc`, `Cpd`), the objects a block allocates
(`AllocLocals`). A loop is cut at its `while` with an invariant and a
variant (`exec_loop`), and a condition splits on its value
(`exec_while`, `exec_ite`).
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop}

theorem notAsm_discard : NotAsm .discard := by intro _ _ _ _ _ h; cases h
theorem notAsm_ret : NotAsm .ret := by intro _ _ _ _ _ h; cases h
theorem notAsm_whileCond {c body} : NotAsm (.whileCond c body) := by intro _ _ _ _ _ h; cases h
theorem notAsm_ite {t e} : NotAsm (.ite t e) := by intro _ _ _ _ _ h; cases h
theorem notAsm_init {b off ty} : NotAsm (.init b off ty) := by intro _ _ _ _ _ h; cases h
theorem notAsm_forCond {c st body i} : NotAsm (.forCond c st body i) := by intro _ _ _ _ _ h; cases h
theorem notAsm_forStep {c st body i} : NotAsm (.forStep c st body i) := by intro _ _ _ _ _ h; cases h

/-! ### Sequencing -/

theorem exec_nullSeq {s : Stmt} {rest k a stk m} (h : Exec L E log Q (.stmt s (.seq rest k) a stk m)) :
    Exec L E log Q (.stmt .null (.seq (s :: rest) k) a stk m) := only_nullSeq.exec h

theorem exec_nullSeqEnd {k a stk m} (h : Exec L E log Q (.stmt .null k a stk m)) :
    Exec L E log Q (.stmt .null (.seq [] k) a stk m) := only_nullSeqEnd.exec h

theorem exec_nullEnd {bs k a stk m} (h : Exec L E log Q (.stmt .null k a stk (m.freeAll bs))) :
    Exec L E log Q (.stmt .null (.endBlock bs k) a stk m) := only_nullEnd.exec h

theorem exec_nullWhile {c body k a stk m} (h : Exec L E log Q (.stmt (.while c body) k a stk m)) :
    Exec L E log Q (.stmt .null (.loopWhile c body k) a stk m) := only_nullWhile.exec h

theorem only_labelS {lb s k a stk m} : Only L E log (.stmt (.label lb s) k a stk m) (.stmt s k a stk m) :=
  ⟨.labelS, by intro l s'' hs; cases hs <;> simp_all⟩

theorem exec_label {lb s k a stk m} (h : Exec L E log Q (.stmt s k a stk m)) :
    Exec L E log Q (.stmt (.label lb s) k a stk m) := only_labelS.exec h

/-! ### Blocks -/

theorem allocLocals_det {a m xs a₁ m₁ bs₁ a₂ m₂ bs₂} (h₁ : AllocLocals L a m xs a₁ m₁ bs₁)
    (h₂ : AllocLocals L a m xs a₂ m₂ bs₂) : a₁ = a₂ ∧ m₁ = m₂ ∧ bs₁ = bs₂ := by
  induction h₁ generalizing a₂ m₂ bs₂ with
  | nil => cases h₂; exact ⟨rfl, rfl, rfl⟩
  | cons hlv hn _ _ ih =>
    cases h₂ with
    | cons hlv' hn' _ h' =>
      rw [hlv] at hlv'; cases hlv'
      rw [hn] at hn'; cases hn'
      obtain ⟨rfl, rfl, rfl⟩ := ih h'
      exact ⟨rfl, rfl, rfl⟩

/-- A block of one object allocates it at the next block. -/
theorem allocLocals_one {a m x a' m' bs} (h : AllocLocals L a m [x] a' m' bs) :
    ∃ lv n, a.localVar x = some lv ∧ objSize L.target (L.comps a.unit) (L.enums a.unit) lv.type.ty = some n ∧
      a' = a.bind x m.next ∧ bs = [m.next] ∧
      m' = (m.alloc n (localAlign L.target (L.comps a.unit) (L.enums a.unit) lv) (L.declTy a.unit lv.type)
        (.object true) .unit (regLikeIn a.body lv)).1 := by
  cases h with
  | cons hlv hn _ h' => cases h'; exact ⟨_, _, hlv, hn, rfl, rfl, rfl⟩

/-- **Entering a block**, which allocates its objects (`AllocLocals`;
the premise is the room to place them). -/
theorem exec_block {xs body k a stk m a' m' bs} (hal : AllocLocals L a m xs.toList a' m' bs)
    (h : Exec L E log Q (.stmt .null (.seq body.toList (.endBlock bs k)) a' stk m')) :
    Exec L E log Q (.stmt (.block xs body) k a stk m) := by
  refine Exec.det (.block hal) ?_ h
  intro l s hs
  cases hs with
  | block hal' => obtain ⟨rfl, rfl, rfl⟩ := allocLocals_det hal hal'; exact ⟨rfl, rfl⟩
  | blockUB _ hn => exact absurd ⟨_, _, _, hal⟩ hn

/-! ### Expressions in statements -/

/-- **An assignment statement.** -/
theorem exec_assignStmt {lhs rhs : Ast.Expr} {ty cat loc} {k a stk m} {b n s al v}
    (ha : Asg ⟨L, a⟩ m lhs rhs b n s al v) (h : Exec L E log Q (.stmt .null k a stk (storeMem m b n v))) :
    Exec L E log Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k a stk m) :=
  only_exprS.exec <| (exec_assign ha notAsm_discard).bind fun _ ⟨_, he⟩ => he ▸ only_discardV.exec h

/-- **An increment or decrement statement** (`i++;`, `--i;`). -/
theorem exec_incDecStmt {lhs : Ast.Expr} {pre inc fe : Bool} {kd : ArithKind} {ct ty cat loc} {k a stk m}
    {b n s al x r kl} (ha : Inc ⟨L, a⟩ m lhs inc kd ct b n s al x r kl)
    (h : Exec L E log Q (.stmt .null k a stk (storeMem m b n (convInt L.target kl r)))) :
    Exec L E log Q (.stmt (.expr (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) k a stk m) :=
  only_exprS.exec <| (exec_incDec ha notAsm_discard).bind fun _ ⟨_, he⟩ => he ▸ only_discardV.exec h

/-- **A compound assignment statement** (`x += e;`). -/
theorem exec_compoundStmt {lhs rhs : Ast.Expr} {o : ArithOp} {kd : ArithKind} {ct : QualType} {tc fc : ConvKind}
    {fe : Bool} {ty cat loc} {k a stk m} {b n s al x y z kl}
    (ha : Cpd ⟨L, a⟩ m lhs rhs o kd ct tc fc b n s al x y z kl)
    (h : Exec L E log Q (.stmt .null k a stk (storeMem m b n (convInt L.target kl z)))) :
    Exec L E log Q (.stmt (.expr (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) k a stk m) :=
  only_exprS.exec <| (exec_compound ha notAsm_discard).bind fun _ ⟨_, he⟩ => he ▸ only_discardV.exec h

/-- **A `while` loop's test**, split on the condition's value. -/
theorem exec_while {c : Ast.Expr} {body k a stk m} {x : Int} (hv : pureVal ⟨L, a⟩ m c = some x)
    (ht : x ≠ 0 → Exec L E log Q (.stmt body (.loopWhile c body k) a stk m))
    (hf : x = 0 → Exec L E log Q (.stmt .null k a stk m)) :
    Exec L E log Q (.stmt (.while c body) k a stk m) := by
  refine only_whileS.exec <| (exec_pure notAsm_whileCond (by simp [hv])).bind ?_
  rintro _ ⟨v, fp, hv', -, rfl⟩
  rw [hv] at hv'; cases hv'
  refine only_whileV.exec ?_
  by_cases hx : x = 0
  · simpa [hx] using hf hx
  · simpa [hx] using ht hx

/-- **An `if` statement**, split on the condition's value. -/
theorem exec_ite {c : Ast.Expr} {t e : Stmt} {k a stk m} {x : Int} (hv : pureVal ⟨L, a⟩ m c = some x)
    (ht : x ≠ 0 → Exec L E log Q (.stmt t k a stk m)) (hf : x = 0 → Exec L E log Q (.stmt e k a stk m)) :
    Exec L E log Q (.stmt (.ite c t e) k a stk m) := by
  refine Exec.det .iteS (by intro l s hs; cases hs <;> simp_all) ?_
  refine (exec_pure notAsm_ite (by simp [hv])).bind ?_
  rintro _ ⟨v, fp, hv', -, rfl⟩
  rw [hv] at hv'; cases hv'
  refine only_iteV.exec ?_
  by_cases hx : x = 0
  · simpa [hx] using hf hx
  · simpa [hx] using ht hx

/-- **`return e`** of a pure expression. -/
theorem exec_ret {e : Ast.Expr} {k a stk m} {x : Int} (hv : pureVal ⟨L, a⟩ m e = some x)
    (h : Exec L E log Q (.ret (.int x) k a stk m)) : Exec L E log Q (.stmt (.ret (some e)) k a stk m) := by
  refine only_retSome.exec <| (exec_pure notAsm_ret (by simp [hv])).bind ?_
  rintro _ ⟨v, fp, hv', -, rfl⟩
  rw [hv] at hv'; cases hv'
  exact only_retV.exec h

/-! ### Loops -/

/-- A return to the loop head `.stmt s k a stk`, in a memory that keeps
the invariant `inv` and has decreased the variant `μ` from `m`'s: the
back edge of a pass (`exec_loopStmt`). -/
abbrev LoopBack (s : Stmt) (k : Cont) (a : Act) (stk : List Frame) (inv : Mem → Prop) (μ : Mem → Nat) (m : Mem)
    (st : State) : Prop :=
  ∃ m', st = .stmt s k a stk m' ∧ inv m' ∧ μ m' < μ m

/-- **A loop cut at its test**: an invariant `inv` of the memory that
each pass through the body, from the test back to it, preserves while
it decreases the variant `μ`, unless it reaches `Q`. -/
theorem exec_loop {c : Ast.Expr} {body k a stk} (inv : Mem → Prop) (μ : Mem → Nat)
    (h : ∀ m, inv m → Exec L E log (fun st => Q st ∨ LoopBack (.while c body) k a stk inv μ m st)
      (.stmt (.while c body) k a stk m)) :
    ∀ m, inv m → Exec L E log Q (.stmt (.while c body) k a stk m) := by
  intro m hm
  refine Exec.cut (fun st => ∃ m, st = .stmt (.while c body) k a stk m ∧ inv m)
    (fun st => match st with | .stmt _ _ _ _ m => μ m | _ => 0) ?_ _ ⟨m, rfl, hm⟩
  rintro _ ⟨m, rfl, hm⟩
  refine (h m hm).mono ?_
  rintro st (hq | ⟨m', rfl, hm', hlt⟩)
  · exact .inl hq
  · exact .inr ⟨⟨m', rfl, hm'⟩, hlt⟩

/-- **A loop cut at a statement** (`exec_loop` at a `while`,
`exec_loopFor` at a `for`): an invariant of the memory, preserved by each
pass back to the statement while the variant `μ` decreases. The pass
returns with the activation `a` it started from, so a body that declares
locals (bound in the activation by `AllocLocals`) is not covered. -/
theorem exec_loopStmt {s : Stmt} {k a stk} (inv : Mem → Prop) (μ : Mem → Nat)
    (h : ∀ m, inv m → Exec L E log (fun st => Q st ∨ LoopBack s k a stk inv μ m st)
      (.stmt s k a stk m)) :
    ∀ m, inv m → Exec L E log Q (.stmt s k a stk m) := by
  intro m hm
  refine Exec.cut (fun st => ∃ m, st = .stmt s k a stk m ∧ inv m)
    (fun st => match st with | .stmt _ _ _ _ m => μ m | _ => 0) ?_ _ ⟨m, rfl, hm⟩
  rintro _ ⟨m, rfl, hm⟩
  refine (h m hm).mono ?_
  rintro st (hq | ⟨m', rfl, hm', hlt⟩)
  · exact .inl hq
  · exact .inr ⟨⟨m', rfl, hm'⟩, hlt⟩

/-! ### `for` loops

A `for` with a first clause is, as the frontend gives it, a block whose
statements before the `for` run that clause (`.expr (i = 0)` before
`.for c step body i`); the `for` itself has the condition, the step and
the body. -/

theorem only_forS {c st body i k a stk m} :
    Only L E log (.stmt (.for (some c) st body i) k a stk m) (.expr (.src c) (.forCond (some c) st body i) k a stk m) :=
  ⟨.forS, by intro l s'' hs; cases hs <;> simp_all⟩

theorem only_forV {x : Int} {fp c st body i k a stk m} :
    Only L E log (.expr (.val (.int x) fp) (.forCond c st body i) k a stk m)
      (if x ≠ 0 then .stmt body (.loopFor c st body i k) a stk m else .stmt .null k a stk m) := by
  refine ⟨?_, ?_⟩
  · have := Step.forV (L := L) (E := E) (log := log) (fp := fp) (cond := c) (step := st) (body := body) (i := i)
      (k := k) (a := a) (stk := stk) (m := m) (v := .int x) (b := x != 0) rfl
    by_cases hx : x = 0 <;> simp_all
  · intro l s hs
    cases hs
    all_goals first | (exfalso; val_generic) | skip
    rename_i b hb
    simp [truth] at hb; subst hb
    by_cases hx : x = 0 <;> simp_all

theorem only_forStepV {v : Val} {fp c st body i k a stk m} :
    Only L E log (.expr (.val v fp) (.forStep c st body i) k a stk m) (.stmt (.for c st body i) k a stk m) := by
  refine ⟨.forStepV, ?_⟩
  intro l s hs
  cases hs
  all_goals first | (exact ⟨rfl, rfl⟩) | (exfalso; val_generic)

/-- **A `for` loop's test**, split on the condition's value. -/
theorem exec_for {c : Ast.Expr} {st : Option Ast.Expr} {body : Stmt} {i : ForInit} {k a stk m} {x : Int}
    (hv : pureVal ⟨L, a⟩ m c = some x)
    (ht : x ≠ 0 → Exec L E log Q (.stmt body (.loopFor (some c) st body i k) a stk m))
    (hf : x = 0 → Exec L E log Q (.stmt .null k a stk m)) :
    Exec L E log Q (.stmt (.for (some c) st body i) k a stk m) := by
  refine only_forS.exec <| (exec_pure notAsm_forCond (by simp [hv])).bind ?_
  rintro _ ⟨v, fp, hv', -, rfl⟩
  rw [hv] at hv'; cases hv'
  refine only_forV.exec ?_
  by_cases hx : x = 0
  · simpa [hx] using hf hx
  · simpa [hx] using ht hx

/-- **A `for` loop with no condition** enters its body. -/
theorem exec_forNone {st : Option Ast.Expr} {body : Stmt} {i : ForInit} {k a stk m}
    (h : Exec L E log Q (.stmt body (.loopFor none st body i k) a stk m)) :
    Exec L E log Q (.stmt (.for none st body i) k a stk m) :=
  Exec.det .forNone (by intro l s hs; cases hs <;> simp_all) h

/-- **The end of a pass through a `for` body with a step**: the step is
evaluated (`hs`, for example `exec_assign`), its value discarded, and the
loop tested again. -/
theorem exec_nullForStep {c : Option Ast.Expr} {e : Ast.Expr} {body : Stmt} {i : ForInit} {k a stk m}
    {R : State → Prop}
    (hs : Exec L E log R (.expr (.src e) (.forStep c (some e) body i) k a stk m))
    (hR : ∀ st, R st → ∃ v fp m', st = .expr (.val v fp) (.forStep c (some e) body i) k a stk m' ∧
      Exec L E log Q (.stmt (.for c (some e) body i) k a stk m')) :
    Exec L E log Q (.stmt .null (.loopFor c (some e) body i k) a stk m) := by
  refine Exec.det .nullForStep (by intro l s hs; cases hs <;> simp_all) (hs.bind ?_)
  intro st hst
  obtain ⟨v, fp, m', rfl, h⟩ := hR st hst
  exact only_forStepV.exec h

/-- **A `for` step that is an assignment** (`i = i + 1`). -/
theorem exec_nullForAssign {c : Option Ast.Expr} {lhs rhs : Ast.Expr} {ty cat loc} {body : Stmt} {i : ForInit}
    {k a stk m} {b n s al v} (ha : Asg ⟨L, a⟩ m lhs rhs b n s al v)
    (h : Exec L E log Q (.stmt (.for c (some (.mk (.assign lhs rhs) ty cat loc)) body i) k a stk (storeMem m b n v))) :
    Exec L E log Q (.stmt .null (.loopFor c (some (.mk (.assign lhs rhs) ty cat loc)) body i k) a stk m) :=
  exec_nullForStep (exec_assign ha notAsm_forStep) fun _ ⟨fp, he⟩ => ⟨_, fp, _, he, h⟩

/-- **A `for` step that is an increment or decrement** (`i++`). -/
theorem exec_nullForIncDec {c : Option Ast.Expr} {lhs : Ast.Expr} {pre inc fe : Bool} {kd : ArithKind}
    {ct ty cat loc} {body : Stmt} {i : ForInit} {k a stk m} {b n s al x r kl}
    (ha : Inc ⟨L, a⟩ m lhs inc kd ct b n s al x r kl)
    (h : Exec L E log Q (.stmt (.for c (some (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) body i) k a stk
      (storeMem m b n (convInt L.target kl r)))) :
    Exec L E log Q (.stmt .null (.loopFor c (some (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) body i k) a stk m) :=
  exec_nullForStep (exec_incDec ha notAsm_forStep) fun _ ⟨fp, he⟩ => ⟨_, fp, _, he, h⟩

/-- **A `for` step that is a compound assignment** (`i += 4`). -/
theorem exec_nullForCompound {c : Option Ast.Expr} {lhs rhs : Ast.Expr} {o : ArithOp} {kd : ArithKind}
    {ct : QualType} {tc fc : ConvKind} {fe : Bool} {ty cat loc} {body : Stmt} {i : ForInit} {k a stk m}
    {b n s al x y z kl} (ha : Cpd ⟨L, a⟩ m lhs rhs o kd ct tc fc b n s al x y z kl)
    (h : Exec L E log Q (.stmt (.for c (some (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) body i) k a
      stk (storeMem m b n (convInt L.target kl z)))) :
    Exec L E log Q
      (.stmt .null (.loopFor c (some (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) body i k) a stk m) :=
  exec_nullForStep (exec_compound ha notAsm_forStep) fun _ ⟨fp, he⟩ => ⟨_, fp, _, he, h⟩

/-- **The end of a pass through a `for` body with no step.** -/
theorem exec_nullFor {c : Option Ast.Expr} {body : Stmt} {i : ForInit} {k a stk m}
    (h : Exec L E log Q (.stmt (.for c none body i) k a stk m)) :
    Exec L E log Q (.stmt .null (.loopFor c none body i k) a stk m) :=
  Exec.det .nullFor (by intro l s hs; cases hs <;> simp_all) h

/-- **`break`** (C17 6.8.6.3): execution continues after the innermost
enclosing loop or `switch` (`Cont.breakOut`), the blocks of the scopes it
leaves freed. -/
theorem exec_break {k k' : Cont} {bs : List BlockId} {a stk m} (hb : k.breakOut = some (bs, k'))
    (h : Exec L E log Q (.stmt .null k' a stk (m.freeAll bs))) :
    Exec L E log Q (.stmt .break k a stk m) :=
  Exec.det (.breakS hb) (by intro l s hs; cases hs; simp_all) h

/-- **A `for` loop cut at its test**, as `exec_loop` cuts a `while`. -/
theorem exec_loopFor {c : Option Ast.Expr} {st : Option Ast.Expr} {body : Stmt} {i : ForInit} {k a stk}
    (inv : Mem → Prop) (μ : Mem → Nat)
    (h : ∀ m, inv m → Exec L E log (fun s => Q s ∨ LoopBack (.for c st body i) k a stk inv μ m s)
      (.stmt (.for c st body i) k a stk m)) :
    ∀ m, inv m → Exec L E log Q (.stmt (.for c st body i) k a stk m) :=
  exec_loopStmt inv μ h

/-! ### Declarations -/

/-- **A declaration with a pure initialiser** of an integer object,
`int x = e;`. -/
theorem exec_init {x : String} {e : Ast.Expr} {k a stk m} {b : BlockId} {lv : LocalVar} {n : Nat} {s : Bool}
    {al : Nat} {v : Int} (hb : a.locals x = some b) (hlv : a.localVar x = some lv)
    (hcomp : holdsComp lv.type.ty = false) (hbf : bfSubobject L.target (L.comps a.unit) (L.enums a.unit) lv.type [] = none)
    (hacc : accessOf L.target (L.enums a.unit) lv.type = some (.int n s, al)) (hvol : lv.type.quals.volatile = false)
    (hc : CellAt m b n al) (hv : pureVal ⟨L, a⟩ m e = some v)
    (h : Exec L E log Q (.stmt .null k a stk (storeMem m b n v))) :
    Exec L E log Q (.stmt (.init x #[.store #[] e]) k a stk m) := by
  have hbf' : bfSubobject L.target (L.comps a.unit) (L.enums a.unit) lv.type (#[] : Array SubobjectStep).toList = none := hbf
  refine Exec.det (.initS hb hlv (.inl hcomp)) ?_ ?_
  · intro l st hs
    cases hs with
    | initS hb' hlv' => rw [hb] at hb'; cases hb'; rw [hlv] at hlv'; cases hlv'; exact ⟨rfl, rfl⟩
    | initAgg hb' hlv' hc' => rw [hlv] at hlv'; cases hlv'; simp [hcomp] at hc'
  have hsub : subobject L.target (L.comps a.unit) (L.enums a.unit) lv.type (#[] : Array SubobjectStep).toList = some (0, lv.type) := rfl
  have hnc : ∀ c, lv.type.ty = .composite c → volAbove (L.comps a.unit) lv.type (#[] : Array SubobjectStep).toList = false := by
    intro c hc'; simp [hc', holdsComp] at hcomp
  refine Exec.det (.initStore hsub hnc) ?_ ?_
  · intro l st hs
    cases hs with
    | initStore hs' => rw [hsub] at hs'; cases hs'; exact ⟨rfl, rfl⟩
    | initStoreBF hs' => rw [hbf'] at hs'; cases hs'
  refine (exec_pure notAsm_init (by simp [hv])).bind ?_
  rintro _ ⟨v', fp, hv', -, rfl⟩
  rw [hv] at hv'; cases hv'
  have hinit := initialise_cell (s := s) hc v
  refine Exec.det (.initV hacc hvol hinit) ?_ ?_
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
  refine Exec.det .initNil (by intro l st hs; cases hs <;> simp_all) h

/-- **A declaration with no initialiser**, `int x;`: the object's bytes
stay as they are or become indeterminate (`ResetOf`), and every execution
goes on from either. -/
theorem exec_initNone {x : String} {k a stk m} {b : BlockId} {lv : LocalVar} {n : Nat} (hb : a.locals x = some b)
    (hlv : a.localVar x = some lv) (hcomp : holdsComp lv.type.ty = false)
    (hn : objSize L.target (L.comps a.unit) (L.enums a.unit) lv.type.ty = some n)
    (h : ∀ m', ResetOf m b n m' → Exec L E log Q (.stmt .null k a stk m')) :
    Exec L E log Q (.stmt (.init x #[]) k a stk m) := by
  refine .step ⟨_, .initS hb hlv (.inl hcomp)⟩ ?_ ?_
  · intro l st hs; cases hs <;> rfl
  · intro st hs
    cases hs with
    | initS hb' hlv' =>
      rw [hb] at hb'; cases hb'; rw [hlv] at hlv'; cases hlv'
      exact Exec.det .initNil (by intro l st hs; cases hs <;> simp_all) (h m (.inl rfl))
    | initAgg hb' hlv' hc' => rw [hlv] at hlv'; cases hlv'; simp [hcomp] at hc'
    | initIndet hb' hlv' hn' hblk hal hsz =>
      rw [hb] at hb'; cases hb'; rw [hlv] at hlv'; cases hlv'; rw [hn] at hn'; cases hn'
      exact h _ (.inr ⟨_, hblk, hal, hsz, rfl⟩)

/-- **A declaration with no initialiser**, as a postcondition: every
execution goes on from the object's bytes kept or reset (`exec_initNone`). -/
theorem exec_initNone_post {x : String} {k a stk m} {b : BlockId} {lv : LocalVar} {n : Nat} (hb : a.locals x = some b)
    (hlv : a.localVar x = some lv) (hcomp : holdsComp lv.type.ty = false)
    (hn : objSize L.target (L.comps a.unit) (L.enums a.unit) lv.type.ty = some n) :
    Exec L E log (fun st => ∃ m', ResetOf m b n m' ∧ st = .stmt .null k a stk m') (.stmt (.init x #[]) k a stk m) :=
  exec_initNone hb hlv hcomp hn fun m' hr => .done ⟨m', hr, rfl⟩

/-! ### Postconditions that are not vacuous -/

/-- Two `Exec` judgments from one state: every execution reaches the
first's postcondition with the second still to hold, or the reverse. -/
theorem Exec.both {R : State → Prop} {s : State} (h₁ : Exec L E log Q s) (h₂ : Exec L E log R s) :
    Exec L E log (fun t => (Q t ∧ Exec L E log R t) ∨ (R t ∧ Exec L E log Q t)) s := by
  induction h₁ with
  | done hq => exact .done (.inl ⟨hq, h₂⟩)
  | @step s hp hl hn ih =>
    cases h₂ with
    | done hr => exact .done (.inr ⟨hr, .step hp hl hn⟩)
    | step _ _ hn₂ => exact .step hp hl fun s' hs => ih s' hs (hn₂ s' hs)

/-- A return to the environment ends what `Exec` can say: its only
silent steps are undefined, the placement refusal, or (a result object that
is gone, `Step.retOutMemGone`) the environment's violation. -/
theorem exec_ret_top {v : Val} {k a m} (h : Exec L E log Q (.ret v k a [] m)) (hw : ¬ Q .wrong)
    (hwe : ¬ Q .envWrong) (hf : ¬ Q .refused) : Q (.ret v k a [] m) := by
  cases h with
  | done hq => exact hq
  | step hp _ hn =>
    obtain ⟨s', hs⟩ := hp
    have : s' = .wrong ∨ s' = .envWrong ∨ s' = .refused := by
      cases hs <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl) | simp_all
    rcases this with rfl | rfl | rfl
    · exact absurd rfl ((hn _ hs).not_wrong hw)
    · cases hn _ hs with
      | done hq => exact absurd hq hwe
      | step hp' _ _ => obtain ⟨_, h⟩ := hp'; cases h
    · exact absurd rfl ((hn _ hs).not_refused hf)

/-- **Two postconditions of returns to the environment agree**: if every
execution from `s` returns with `Q` and every one returns with `R`,
some return has both. -/
theorem exec_ret_agree {R : State → Prop} {s : State} (h₁ : Exec L E log Q s) (h₂ : Exec L E log R s)
    (hQ : ∀ t, Q t → ∃ v k a m, t = .ret v k a [] m) (hR : ∀ t, R t → ∃ v k a m, t = .ret v k a [] m)
    (hwQ : ¬ Q .wrong) (hwR : ¬ R .wrong) : ∃ t, Q t ∧ R t := by
  obtain ⟨c, -, -, hc⟩ := (Exec.both h₁ h₂).run
  rcases hc with ⟨hq, hr⟩ | ⟨hr, hq⟩
  · obtain ⟨v, k, a, m, he⟩ := hQ _ hq
    rw [he] at hq hr
    exact ⟨_, hq, exec_ret_top hr hwR (fun h => by obtain ⟨_, _, _, _, he⟩ := hR _ h; cases he)
      fun h => by obtain ⟨_, _, _, _, he⟩ := hR _ h; cases he⟩
  · obtain ⟨v, k, a, m, he⟩ := hR _ hr
    rw [he] at hq hr
    exact ⟨_, exec_ret_top hq hwQ (fun h => by obtain ⟨_, _, _, _, he⟩ := hQ _ h; cases he)
      (fun h => by obtain ⟨_, _, _, _, he⟩ := hQ _ h; cases he), hr⟩

/-! ### The rules with computed values

The forms `c_exec` applies: the value of a pure expression is
`(pureVal X m e).getD 0`, with the side condition that it has one, so
that applying a rule leaves no value to guess. -/

/-- `pureVal` as `c_exec` writes it. -/
abbrev valOf (L : Linked) (a : Act) (m : Mem) (e : Ast.Expr) : Int := (pureVal ⟨L, a⟩ m e).getD 0

theorem valOf_eq {L : Linked} {a : Act} {m : Mem} {e : Ast.Expr} {v : Int} (h : pureVal ⟨L, a⟩ m e = some v) :
    valOf L a m e = v := by simp [valOf, h]

theorem pureVal_valOf {L : Linked} {a : Act} {m : Mem} {e : Ast.Expr} (h : (pureVal ⟨L, a⟩ m e).isSome) :
    pureVal ⟨L, a⟩ m e = some (valOf L a m e) := by
  obtain ⟨v, hv⟩ := isSome_iff.mp h; simp [valOf, hv]

theorem exec_assignStmt_auto {lhs rhs : Ast.Expr} {ty cat loc} {k a stk m} {r : VarRef} {t : QualType} {l : SrcPos}
    {b n s al} (hl : lhs = .mk (.var r) t .lvalue l) (hb : refBlock ⟨L, a⟩ r = some b) (ht : intTy t = true)
    (hd : declVol ⟨L, a⟩ r = false) (hacc : accessOf L.target (L.enums a.unit) t = some (.int n s, al)) (hc : CellAt m b n al)
    (hv : (pureVal ⟨L, a⟩ m rhs).isSome)
    (h : Exec L E log Q (.stmt .null k a stk (storeMem m b n (valOf L a m rhs)))) :
    Exec L E log Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k a stk m) :=
  exec_assignStmt ⟨⟨r, t, l, hl, hb, ht, hd, hacc⟩, hc, pureVal_valOf hv⟩ h

theorem exec_while_auto {c : Ast.Expr} {body k a stk m} (hv : (pureVal ⟨L, a⟩ m c).isSome)
    (ht : valOf L a m c ≠ 0 → Exec L E log Q (.stmt body (.loopWhile c body k) a stk m))
    (hf : valOf L a m c = 0 → Exec L E log Q (.stmt .null k a stk m)) :
    Exec L E log Q (.stmt (.while c body) k a stk m) :=
  exec_while (pureVal_valOf hv) ht hf

theorem exec_for_auto {c : Ast.Expr} {st : Option Ast.Expr} {body : Stmt} {i : ForInit} {k a stk m}
    (hv : (pureVal ⟨L, a⟩ m c).isSome)
    (ht : valOf L a m c ≠ 0 → Exec L E log Q (.stmt body (.loopFor (some c) st body i k) a stk m))
    (hf : valOf L a m c = 0 → Exec L E log Q (.stmt .null k a stk m)) :
    Exec L E log Q (.stmt (.for (some c) st body i) k a stk m) :=
  exec_for (pureVal_valOf hv) ht hf

theorem exec_nullForAssign_auto {c : Option Ast.Expr} {lhs rhs : Ast.Expr} {ty cat loc} {body : Stmt}
    {i : ForInit} {k a stk m} {r : VarRef} {t : QualType} {l : SrcPos} {b n s al}
    (hl : lhs = .mk (.var r) t .lvalue l) (hb : refBlock ⟨L, a⟩ r = some b) (ht : intTy t = true)
    (hd : declVol ⟨L, a⟩ r = false) (hacc : accessOf L.target (L.enums a.unit) t = some (.int n s, al)) (hc : CellAt m b n al)
    (hv : (pureVal ⟨L, a⟩ m rhs).isSome)
    (h : Exec L E log Q (.stmt (.for c (some (.mk (.assign lhs rhs) ty cat loc)) body i) k a stk
      (storeMem m b n (valOf L a m rhs)))) :
    Exec L E log Q (.stmt .null (.loopFor c (some (.mk (.assign lhs rhs) ty cat loc)) body i k) a stk m) :=
  exec_nullForAssign ⟨⟨r, t, l, hl, hb, ht, hd, hacc⟩, hc, pureVal_valOf hv⟩ h

/-- The value of a cell as `c_exec` writes it. -/
abbrev cellOf (m : Mem) (b n : Nat) (s : Bool) (al : Nat) : Int := (cellVal m b n s al).getD 0

/-- The result of `++`/`--` as `c_exec` writes it, before the conversion
back to the operand's type. -/
abbrev incOf (T : Target) (inc : Bool) (sg : Bool) (w : Nat) (kc : IntKind) (x : Int) : Int :=
  (intArith (if inc then .add else .sub) sg w (convInt T kc x) 1).getD 0

theorem inc_auto {X : Ctx} {m : Mem} {lhs : Ast.Expr} {inc : Bool} {kd : ArithKind} {ct : QualType} {r : VarRef}
    {t : QualType} {l : SrcPos} {b n s al kl kc sg w} (hl : lhs = .mk (.var r) t .lvalue l)
    (hb : refBlock X r = some b) (ht : intTy t = true) (hd : declVol X r = false)
    (hacc : accessOf X.L.target (X.L.enums X.act.unit) t = some (.int n s, al)) (htk : t.ty = .int kl) (hct : ct.ty = .int kc)
    (hk : arithIntOf kd = some (sg, w)) (hc : (cellVal m b n s al).isSome)
    (hr : (intArith (if inc then .add else .sub) sg w (convInt X.L.target kc (cellOf m b n s al)) 1).isSome) :
    Inc X m lhs inc kd ct b n s al (cellOf m b n s al) (incOf X.L.target inc sg w kc (cellOf m b n s al)) kl := by
  refine ⟨⟨r, t, l, hl, hb, ht, hd, hacc, htk⟩, ?_, kc, sg, w, hct, hk, ?_⟩
  · obtain ⟨v, hv⟩ := isSome_iff.mp hc; simp [cellOf, hv]
  · obtain ⟨v, hv⟩ := isSome_iff.mp hr; simp [incOf, hv]

theorem exec_incDecStmt_auto {lhs : Ast.Expr} {pre inc fe : Bool} {kd : ArithKind} {ct ty cat loc} {k a stk m}
    {r : VarRef} {t : QualType} {l : SrcPos} {b n s al kl kc sg w} (hl : lhs = .mk (.var r) t .lvalue l)
    (hb : refBlock ⟨L, a⟩ r = some b) (ht : intTy t = true) (hd : declVol ⟨L, a⟩ r = false)
    (hacc : accessOf L.target (L.enums a.unit) t = some (.int n s, al)) (htk : t.ty = .int kl) (hct : ct.ty = .int kc)
    (hk : arithIntOf kd = some (sg, w)) (hc : (cellVal m b n s al).isSome)
    (hr : (intArith (if inc then .add else .sub) sg w (convInt L.target kc (cellOf m b n s al)) 1).isSome)
    (h : Exec L E log Q (.stmt .null k a stk
      (storeMem m b n (convInt L.target kl (incOf L.target inc sg w kc (cellOf m b n s al)))))) :
    Exec L E log Q (.stmt (.expr (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) k a stk m) :=
  exec_incDecStmt (inc_auto hl hb ht hd hacc htk hct hk hc hr) h

theorem exec_nullForIncDec_auto {c : Option Ast.Expr} {lhs : Ast.Expr} {pre inc fe : Bool} {kd : ArithKind}
    {ct ty cat loc} {body : Stmt} {i : ForInit} {k a stk m} {r : VarRef} {t : QualType} {l : SrcPos}
    {b n s al kl kc sg w} (hl : lhs = .mk (.var r) t .lvalue l)
    (hb : refBlock ⟨L, a⟩ r = some b) (ht : intTy t = true) (hd : declVol ⟨L, a⟩ r = false)
    (hacc : accessOf L.target (L.enums a.unit) t = some (.int n s, al)) (htk : t.ty = .int kl) (hct : ct.ty = .int kc)
    (hk : arithIntOf kd = some (sg, w)) (hc : (cellVal m b n s al).isSome)
    (hr : (intArith (if inc then .add else .sub) sg w (convInt L.target kc (cellOf m b n s al)) 1).isSome)
    (h : Exec L E log Q (.stmt (.for c (some (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) body i) k a stk
      (storeMem m b n (convInt L.target kl (incOf L.target inc sg w kc (cellOf m b n s al)))))) :
    Exec L E log Q (.stmt .null (.loopFor c (some (.mk (.incDec pre inc lhs kd ct fe) ty cat loc)) body i k) a stk m) :=
  exec_nullForIncDec (inc_auto hl hb ht hd hacc htk hct hk hc hr) h

/-- The result of a compound assignment's arithmetic as `c_exec` writes
it, before the conversion back to the variable's type: `0` where
`intArith` has none, which the rules using it exclude by their premise
that it has one (`hr`). -/
abbrev cpdOf (T : Target) (o : ArithOp) (sg : Bool) (w : Nat) (kc : IntKind) (x y : Int) : Int :=
  (intArith o sg w (convInt T kc x) y).getD 0

theorem cpd_auto {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {o : ArithOp} {kd : ArithKind} {ct : QualType}
    {tc fc : ConvKind} {r : VarRef} {t : QualType} {l : SrcPos} {b n s al kl kc sg w}
    (hl : lhs = .mk (.var r) t .lvalue l) (hb : refBlock ⟨L, a⟩ r = some b) (ht : intTy t = true)
    (hd : declVol ⟨L, a⟩ r = false) (hacc : accessOf L.target (L.enums a.unit) t = some (.int n s, al)) (htk : t.ty = .int kl)
    (hct : ct.ty = .int kc) (htc : intConvKind tc = true) (hfc : intConvKind fc = true)
    (hk : arithIntOf kd = some (sg, w)) (hc : (cellVal m b n s al).isSome) (hv : (pureVal ⟨L, a⟩ m rhs).isSome)
    (hr : (intArith o sg w (convInt L.target kc (cellOf m b n s al)) (valOf L a m rhs)).isSome) :
    Cpd ⟨L, a⟩ m lhs rhs o kd ct tc fc b n s al (cellOf m b n s al) (valOf L a m rhs)
      (cpdOf L.target o sg w kc (cellOf m b n s al) (valOf L a m rhs)) kl := by
  refine ⟨⟨r, t, l, hl, hb, ht, hd, hacc, htk⟩, ?_, pureVal_valOf hv, ⟨htc, hfc⟩, kc, sg, w, hct, hk, ?_⟩
  · obtain ⟨v, hv⟩ := isSome_iff.mp hc; simp [cellOf, hv]
  · obtain ⟨v, hv⟩ := isSome_iff.mp hr; simp [cpdOf, hv]

theorem exec_compoundStmt_auto {lhs rhs : Ast.Expr} {o : ArithOp} {kd : ArithKind} {ct : QualType}
    {tc fc : ConvKind} {fe : Bool} {ty cat loc} {k a stk m} {r : VarRef} {t : QualType} {l : SrcPos}
    {b n s al kl kc sg w} (hl : lhs = .mk (.var r) t .lvalue l) (hb : refBlock ⟨L, a⟩ r = some b)
    (ht : intTy t = true) (hd : declVol ⟨L, a⟩ r = false) (hacc : accessOf L.target (L.enums a.unit) t = some (.int n s, al))
    (htk : t.ty = .int kl) (hct : ct.ty = .int kc) (htc : intConvKind tc = true) (hfc : intConvKind fc = true)
    (hk : arithIntOf kd = some (sg, w)) (hc : (cellVal m b n s al).isSome) (hv : (pureVal ⟨L, a⟩ m rhs).isSome)
    (hr : (intArith o sg w (convInt L.target kc (cellOf m b n s al)) (valOf L a m rhs)).isSome)
    (h : Exec L E log Q (.stmt .null k a stk
      (storeMem m b n (convInt L.target kl (cpdOf L.target o sg w kc (cellOf m b n s al) (valOf L a m rhs)))))) :
    Exec L E log Q (.stmt (.expr (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) k a stk m) :=
  exec_compoundStmt (cpd_auto hl hb ht hd hacc htk hct htc hfc hk hc hv hr) h

theorem exec_nullForCompound_auto {c : Option Ast.Expr} {lhs rhs : Ast.Expr} {o : ArithOp} {kd : ArithKind}
    {ct : QualType} {tc fc : ConvKind} {fe : Bool} {ty cat loc} {body : Stmt} {i : ForInit} {k a stk m}
    {r : VarRef} {t : QualType} {l : SrcPos} {b n s al kl kc sg w} (hl : lhs = .mk (.var r) t .lvalue l)
    (hb : refBlock ⟨L, a⟩ r = some b) (ht : intTy t = true) (hd : declVol ⟨L, a⟩ r = false)
    (hacc : accessOf L.target (L.enums a.unit) t = some (.int n s, al)) (htk : t.ty = .int kl) (hct : ct.ty = .int kc)
    (htc : intConvKind tc = true) (hfc : intConvKind fc = true) (hk : arithIntOf kd = some (sg, w))
    (hc : (cellVal m b n s al).isSome) (hv : (pureVal ⟨L, a⟩ m rhs).isSome)
    (hr : (intArith o sg w (convInt L.target kc (cellOf m b n s al)) (valOf L a m rhs)).isSome)
    (h : Exec L E log Q (.stmt (.for c (some (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) body i) k a
      stk (storeMem m b n (convInt L.target kl (cpdOf L.target o sg w kc (cellOf m b n s al) (valOf L a m rhs)))))) :
    Exec L E log Q
      (.stmt .null (.loopFor c (some (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) body i k) a stk m) :=
  exec_nullForCompound (cpd_auto hl hb ht hd hacc htk hct htc hfc hk hc hv hr) h

theorem exec_ite_auto {c : Ast.Expr} {t e : Stmt} {k a stk m} (hv : (pureVal ⟨L, a⟩ m c).isSome)
    (ht : valOf L a m c ≠ 0 → Exec L E log Q (.stmt t k a stk m))
    (hf : valOf L a m c = 0 → Exec L E log Q (.stmt e k a stk m)) :
    Exec L E log Q (.stmt (.ite c t e) k a stk m) :=
  exec_ite (pureVal_valOf hv) ht hf

theorem exec_ret_auto {e : Ast.Expr} {k a stk m} (hv : (pureVal ⟨L, a⟩ m e).isSome)
    (h : Exec L E log Q (.ret (.int (valOf L a m e)) k a stk m)) : Exec L E log Q (.stmt (.ret (some e)) k a stk m) :=
  exec_ret (pureVal_valOf hv) h

theorem exec_init_auto {x : String} {e : Ast.Expr} {k a stk m} {b : BlockId} {lv : LocalVar} {n : Nat} {s : Bool}
    {al : Nat} (hb : a.locals x = some b) (hlv : a.localVar x = some lv)
    (hcomp : holdsComp lv.type.ty = false) (hbf : bfSubobject L.target (L.comps a.unit) (L.enums a.unit) lv.type [] = none)
    (hacc : accessOf L.target (L.enums a.unit) lv.type = some (.int n s, al)) (hvol : lv.type.quals.volatile = false)
    (hc : CellAt m b n al) (hv : (pureVal ⟨L, a⟩ m e).isSome)
    (h : Exec L E log Q (.stmt .null k a stk (storeMem m b n (valOf L a m e)))) :
    Exec L E log Q (.stmt (.init x #[.store #[] e]) k a stk m) :=
  exec_init hb hlv hcomp hbf hacc hvol hc (pureVal_valOf hv) h

theorem exec_block_nil {body k a stk m}
    (h : Exec L E log Q (.stmt .null (.seq body.toList (.endBlock [] k)) a stk m)) :
    Exec L E log Q (.stmt (.block #[] body) k a stk m) :=
  exec_block .nil h

end VerifiedCC.Logic
