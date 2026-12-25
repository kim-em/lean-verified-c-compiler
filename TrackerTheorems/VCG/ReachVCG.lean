/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Tactic
import TrackerTheorems.VCG.ReachCond
import TrackerTheorems.VCG.ReachRules

/-!
# The Reach rules over the symbolic frame, and their tags

The rules of `TrackerTheorems/VCG/Rules.lean` for `Reach` under an
invariant `I` kept by the changes of memory that keep the protected
blocks `K` (`IKeep`). A frame's slots are blocks pushed after the entry
memory `m₀` (`Fr.slot_ge`), so they are not protected when every
protected block is below `m₀.next` (`hK`, which `c_side` finds by
assumption, as it does `hIK` and the continuation's `hI`): `Fr.notK`.

* `reach_vcg_entry` (a function's entry), `reach_vcg_init` (a declaration
  with an initialiser), `reach_vcg_assign` (an assignment),
  `reach_vcg_initNone` (a declaration without one), `reach_vcg_block`
  (block entry), `reach_vcg_end` and `reach_vcg_endNil` (the two block
  exits); `reach_vcg_loop` and, for passes with events,
  `reach_vcg_loopT`.
* The tags: `Reach` is a continuation (`@[c_cont]`), the rules are
  `@[c_stmt]`, the loop heads `@[c_enter_rule]` (`while`, `for` and `do`,
  whose end of body, `reach_nullDo`, is the test), the cut `@[c_loop_rule]`;
  `c_reach_inv`, a `c_side_ext` rule, closes the rules' `hI` premises.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- A frame's slot is a block pushed after the entry memory. -/
theorem Fr.slot_ge (hF : Fr L m₀ A S M) {s : Slot} (hs : s ∈ flat S) : m₀.next ≤ s.b := by
  obtain ⟨c, k, hck, h1, -⟩ := hF.base.live s hs
  have := (hF.base.chain.bounds c k hck).1
  bomega

/-- **A frame's slot is not protected** when every protected block is
below the entry memory's `next`. -/
theorem Fr.notK {K : BlockId → Prop} (hF : Fr L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) {x : String} {s : Slot}
    (hl : look S x = some s) : ¬ K s.b := fun h => by
  have := hF.slot_ge (lookL_mem hl).1
  have := hK _ h
  bomega
end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`T x = e;`** for an integer slot `x` (`vcg_init`). -/
theorem reach_vcg_init (hIK : IKeep I K) (hF : Fr L m₀ A S M) {x : String} {s : Slot}
    (hl : look S x = some s) {n : Nat} {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) (hd : IntDecl L A x n sg al)
    {e : Ast.Expr} {v : Int} (hv : pureVal ⟨L, A⟩ M e = some v) {v' : Int} (hw : wrapInt sg n v = v')
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.init x #[.store #[] e]) k A stk M, log))
    (h : ∀ M', Fr L m₀ A (upd S x (.int v')) M' → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.init x #[.store #[] e]) k A stk M, log) := by
  have hnk := hF.notK hK hl
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  obtain ⟨lv, hlv, hc, hbf, hacc, hvol, -⟩ := hd.lv
  have hcell : CellAt M s.b n al := by
    have := (hF.base.slots s (by simpa [flat] using hs)).val; rw [hlay] at this; exact this.cellAt
  exact reach_init hIK (hF.base.slots s (by simpa [flat] using hs)).loc hlv hc hbf hacc hvol hcell hv hnk hI
    (h _ (hw ▸ hF.store hl hlay v))

/-- **A loop cut at the statement `s`** (`vcg_loop`): an invariant `Inv`
of ghost values `a`, the activation and the memory, and a measure `μ` of
the ghost values; each pass from the invariant, with `I`, reaches `s`
again with a smaller measure (`ih`, which asks for `I` there), or
leaves, with `Reach`'s exceptions (`reach_cut`): a pass may wait forever
in `W`, or end when the environment breaks its contract. `I` at the start
is found by assumption. -/
theorem reach_vcg_loop {α : Type} {s : Stmt} (Inv : α → Act → Mem → Prop) (μ : α → Nat)
    (h : ∀ a A M, Inv a A M → I (.stmt s k A stk M, log) →
      (∀ a' A' M', Inv a' A' M' → μ a' < μ a → I (.stmt s k A' stk M', log) →
        Reach (openLTS L E) I W Q (.stmt s k A' stk M', log)) →
      Reach (openLTS L E) I W Q (.stmt s k A stk M, log))
    (a : α) (A : Act) (M : Mem) (hInv : Inv a A M) (hI : I (.stmt s k A stk M, log) := by assumption) :
    Reach (openLTS L E) I W Q (.stmt s k A stk M, log) := by
  induction hn : μ a using Nat.strongRecOn generalizing a A M with
  | ind n ih =>
    exact h a A M hInv hI fun a' A' M' hInv' hlt hI' => ih (μ a') (hn ▸ hlt) a' A' M' hInv' hI' rfl

/-- **A loop cut at the statement `s`, passes with events**: as
`reach_vcg_loop`, the invariant `Inv` also of the trace, which each pass
may extend. -/
theorem reach_vcg_loopT {α : Type} {s : Stmt} (Inv : α → Act → Mem → List Event → Prop) (μ : α → Nat)
    (h : ∀ a A M lg, Inv a A M lg → I (.stmt s k A stk M, lg) →
      (∀ a' A' M' lg', Inv a' A' M' lg' → μ a' < μ a → I (.stmt s k A' stk M', lg') →
        Reach (openLTS L E) I W Q (.stmt s k A' stk M', lg')) →
      Reach (openLTS L E) I W Q (.stmt s k A stk M, lg))
    (a : α) (A : Act) (M : Mem) (hInv : Inv a A M log) (hI : I (.stmt s k A stk M, log) := by assumption) :
    Reach (openLTS L E) I W Q (.stmt s k A stk M, log) := by
  induction hn : μ a using Nat.strongRecOn generalizing a A M log with
  | ind n ih =>
    exact h a A M log hInv hI fun a' A' M' lg' hInv' hlt hI' => ih (μ a') (hn ▸ hlt) a' A' M' hInv' hI' rfl

/-- **`x = e;`** for an integer slot `x` (`vcg_assign`). -/
theorem reach_vcg_assign (hIK : IKeep I K) (hF : Fr L m₀ A S M) {x : String}
    {s : Slot} (hl : look S x = some s) {n : Nat} {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) {t : QualType}
    {l : SrcPos} (hlo : LayOK L A t (.int n sg al)) {rhs : Ast.Expr} {v : Int} (hv : pureVal ⟨L, A⟩ M rhs = some v)
    {v' : Int} (hw : wrapInt sg n v = v') {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.var (.local x)) t .lvalue l) rhs) ty cat loc)) k A stk M, log))
    (h : ∀ M', Fr L m₀ A (upd S x (.int v')) M' → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign (.mk (.var (.local x)) t .lvalue l) rhs) ty cat loc)) k A stk M, log) :=
  reach_assignStmt hIK (hF.asg hl hlay hlo hv) (hF.notK hK hl) hI (h _ (hw ▸ hF.store hl hlay v))

/-- **`T x;`** for a slot `x` (`vcg_initNone`). -/
theorem reach_vcg_initNone (hIK : IKeep I K) (hF : Fr L m₀ A S M) {x : String}
    {s : Slot} (hl : look S x = some s) {lv : LocalVar} {n : Nat} (hlv : A.localVar x = some lv)
    (hc : holdsComp lv.type.ty = false) (hn : objSize L.target (L.comps A.unit) (L.enums A.unit) lv.type.ty = some n)
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.init x #[]) k A stk M, log))
    (h : ∀ M', Fr L m₀ A (upd S x .undef) M' → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.init x #[]) k A stk M, log) := by
  have hnk := hF.notK hK hl
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  exact reach_initNone hIK (hF.base.slots s (by simpa [flat] using hs)).loc hlv hc hn hnk hI
    fun M' hr => h _ (hF.reset hl hr)

/-- **A block with objects**, of layouts `ds`: a scope opened (`vcg_block`). -/
theorem reach_vcg_block (hIK : IKeep I K) (hF : Fr L m₀ A S M) {xs : Array String}
    {body : Array Stmt} {ds : List Lay} (hd : DeclsOK L A xs.toList ds) (hnd : xs.toList.Nodup)
    (hnew : ∀ s ∈ flat S, s.x ∉ xs.toList) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.block xs body) k A stk M, log))
    (h : ∀ M', Fr L m₀ (bindFrom A xs.toList M.next) (⟨M.next, xs.toList.length, newSlots xs.toList ds M.next⟩ :: S) M' →
      I (.stmt .null (.seq body.toList (.endBlock (List.range' M.next xs.toList.length) k))
        (bindFrom A xs.toList M.next) stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null (.seq body.toList (.endBlock (List.range' M.next xs.toList.length) k))
        (bindFrom A xs.toList M.next) stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.block xs body) k A stk M, log) := by
  obtain ⟨M', hal, hF'⟩ := hF.alloc hd hnd hnew
  have hle := hF.base.chain.next_le
  exact reach_block hIK hal hF.base.ok.fresh (fun b hb => Nat.lt_of_lt_of_le (hK b hb) hle) hI (h M' hF')

/-- **The end of a block**: its scope closed (`vcg_end`). -/
theorem reach_vcg_end (hIK : IKeep I K) {c n : Nat} {τ : List Slot} (hF : Fr L m₀ A (⟨c, n, τ⟩ :: S) M)
    (hI : I (.stmt .null (.endBlock (List.range' c n) k) A stk M, log))
    (h : ∀ M', Fr L m₀ A S M' → I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt .null (.endBlock (List.range' c n) k) A stk M, log) :=
  reach_nullEnd hIK hI (h _ hF.pop)

/-- **A function's entry** (`vcg_entry`): its body from the memory with
the arguments pushed (`pushArgs`), in the activation `A` binding the
parameters `xs` from `m.next`, runs on the frame of the parameters'
scope, `I` holding there (the state is the same). -/
theorem reach_vcg_entry {u : Nat} {m : Mem} {ps : List Param} {vs : List Val} {xs : List String} {A₀ : Act}
    {s : Stmt} (hok : MemOK m) (hn : ps.map (·.var.name) = xs) (hA : A = bindFrom A₀ xs m.next) (hnd : xs.Nodup)
    {ls : List Lay} (hp : ParamsOK L A ps vs ls) (hI : I (.stmt s k A stk (pushArgs (L.declTy u) m ps vs), log))
    (h : ∀ M', Fr L m A [⟨m.next, vs.length, namedSlots xs vs ls m.next⟩] M' → I (.stmt s k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt s k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt s k A stk (pushArgs (L.declTy u) m ps vs), log) := by
  subst hA hn
  have hF := Fr.entry (u := u) (A₀ := A₀) hok hp hnd
  rw [entrySlots_named] at hF
  exact h _ hF hI

/-- **The end of a block with no objects** (`vcg_endNil`). -/
theorem reach_vcg_endNil (hIK : IKeep I K) (hI : I (.stmt .null (.endBlock [] k) A stk M, log))
    (h : I (.stmt .null k A stk M, log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt .null (.endBlock [] k) A stk M, log) :=
  reach_nullEnd hIK hI (by simpa [Mem.freeAll] using h)

/-- **A `return` to an open specification's continuation**
(`vcg_retSpec`, for `Reach`): the `.ret` state over `M`, given to the
continuation `hk` of a function `d` of unit `u` returning `R`, the shape
of `OpenSpec`'s return continuation, with the facts of
`M.freeAll k.scopes` (`Keeps`, `MemOK`); the value `v` returned `R`. -/
theorem reach_retSpec {d : FunctionDecl} {u : Nat} {v R : Int} (hF : Fr L m₀ A S M) (hsc : k.scopes = scopes S)
    (hk : ∀ (k : Cont) (m₂ : Mem) (a' : Act), I (.ret (.int R) k a' stk m₂, log) → a'.fn = d → a'.unit = u →
      Keeps m₀ (m₂.freeAll k.scopes) → MemOK (m₂.freeAll k.scopes) →
      Reach (openLTS L E) I W Q (.ret (.int R) k a' stk m₂, log))
    (hfn : A.fn = d) (hu : A.unit = u) (hv : v = R) (hI : I (.ret (.int v) k A stk M, log)) :
    Reach (openLTS L E) I W Q (.ret (.int v) k A stk M, log) := by
  subst hv
  exact hk k M A hI hfn hu (hF.ret hsc).1 (hF.ret hsc).2
end

/-- `c_reach_ret hk`: a `Reach` goal at a `.ret` state (or the implication
from its invariant, as `reach_ret`'s continuation is) by `reach_retSpec`
with the specification's continuation `hk`; the goal left is the value's
equation. -/
macro "c_reach_ret " hk:term : tactic => `(tactic| (
  try intro
  refine reach_retSpec ‹Fr _ _ _ _ _› ?sc $hk ?fn ?unit ?_ ‹_›
  case sc => simp [Cont.scopes, scopes]
  case fn =>
    first
    | (simp only [bindFrom_fn, VerifiedCC.C.Act.start]; done)
    | (simp only [bindFrom_fn, ‹SameFn _ _›.fn]; done)
    | (rw [‹SameFn _ _›.fn]; simp only [bindFrom_fn, VerifiedCC.C.Act.start]; done)
  case unit =>
    first
    | (simp only [bindFrom_unit, VerifiedCC.C.Act.start]; done)
    | (simp only [bindFrom_unit, ‹SameFn _ _›.unit]; done)
    | (rw [‹SameFn _ _›.unit]; simp only [bindFrom_unit, VerifiedCC.C.Act.start]; done)))

open Lean Meta Elab Tactic in
/-- `c_reach_inv`: close a goal `I c`, `I` a local (the invariant premise
`hI` of a Reach rule), by a hypothesis `I c'` with `c'` defeq to `c` at
default transparency: `c_side`'s reducible `assumption` does not unfold a
statement's name (`gcdB.L25 p`) to its body. Only hypotheses headed by the
same local are tried, so the check stays small. -/
elab "c_reach_inv" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let f := t.getAppFn
  unless f.isFVar do throwError "c_reach_inv: not an invariant goal"
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.getAppFn == f && ty.getAppNumArgs == t.getAppNumArgs then
      let st ← saveState
      if ← isDefEq ty t then
        g.assign d.toExpr
        replaceMainGoal []
        return
      st.restore
  throwError "c_reach_inv: no hypothesis"

macro_rules | `(tactic| c_side_ext) => `(tactic| c_reach_inv)

attribute [c_cont] TrackerTheorems.Run.Reach

attribute [c_enter_rule] reach_while reach_for reach_forNone reach_doWhile

attribute [c_loop_rule] reach_vcg_loop reach_vcg_loopT

attribute [c_stmt] reach_vcg_entry reach_nullSeq reach_nullSeqEnd reach_vcg_endNil reach_vcg_end reach_nullWhile reach_nullFor
  reach_block_nil reach_vcg_block reach_vcg_initNone reach_vcg_init reach_vcg_assign reach_ite reach_ret reach_label
  reach_nullDo

end VerifiedCC.Logic.VCG
