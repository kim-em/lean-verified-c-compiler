/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.NautyCanonIO.Program
import TrackerTheorems.VCG.ReachRules
import TrackerTheorems.VCG.ReachStmt
import TrackerTheorems.Logic.CallIn

/-!
# `continue`, by `reach_continue`

## naugraph.c:219, `refine`'s `if (cell1 == cell2) continue;`

Indices below are zero-based.

* `st219`: the statement in the frontend's tree of nauty
  (`TrackerTheorems.NautyCanonIO.naugraph`, function 361, `refine`): in
  the body of the `while` at naugraph.c:206 (statement 29 of the
  function's block), the `if (split1 == split2)` at :213 (statement 3),
  its `then` block (opened at :214), that block's statement 1 (the block
  the frontend makes for the `for` at :216 and its first clause), whose
  statement 1 is the `for (cell1 = 0; cell1 < n; cell1 = cell2 + 1)`
  (`for216S`), whose body (`body216`, a block with no objects) has the
  `if` as its statement 1.
* `st219_eq`: it is `if (cnd219) continue;`, with no `else`
  (`.ite cnd219 .continue .null`); `cnd219_eq`: the condition is the
  signed comparison `cell1 == cell2` of the two `int` locals, at
  naugraph.c:219, only the other source positions free. `for216_eq`:
  `for216S` decomposes into a present condition `c216`, the step
  `st216`, `body216` and the first clause `i216`; `c216_eq`, `st216_eq`,
  `i216_eq`, `init216_eq`: the condition is `cell1 < n`, the step
  `cell1 = cell2 + 1`, the first clause an expression, the statement
  `cell1 = 0` the frontend puts before the `for`; `body216_eq`: the body is a block with
  no objects whose statement 1 is `st219`'s statement.
* `cont219_continueAt`: in the taken arm of the body's statement 1, with
  statements 2 to 5 pending (`.seq rest219 (.endBlock [] (.loopFor …))`),
  `continue` exits the
  body's `.endBlock []`, which frees no object, and continues at the
  `for` (`Cont.continueAt`).
* `refine_continue219`: with the condition true, the statement reaches
  `.stmt .null` under the `for`'s continuation, in the same memory,
  before the step `cell1 = cell2 + 1` is evaluated (the next transition
  begins it); the rest of the body (statements 2 to 5) is skipped.

## A toy `for`

`for (; c; ) { if (d) continue; s; }` (`toyFor`, with the first clause
`i = .none`; at another `i` it is the same test node with other
first-clause metadata), in the frontend's node shapes, the values of `c`
and `d` premises:

* `toy_continue`: `c` and `d` both evaluate purely to `1`, so the
  `continue` skips `s`: the run reaches `.stmt .null` under the loop's
  continuation, in the same memory, from which the `for`'s test comes next
  (`reach_nullFor`);
* `toy_noContinue`: `c` evaluates purely to `1` and `d` to `0`, so the run
  reaches `s`, with the empty rest of the body (`.seq []`), the block's
  exit and the loop's continuation after it;
* `toy_continue_nonvacuous`: `toy_continue` instantiated, with `i = .none`,
  `Q` the state after the jump and the invariant `True`. That state is not
  the starting one, so `Q` does not hold at once; the run reaches it
  through the `continue`, by the constant-true guard and the transitions
  of the proof.

## `continue` out of nested blocks with objects

Under
`.seq [] (.endBlock [b₁] (.seq [s'] (.endBlock [b₂] (.loopFor …))))`, the
state after entering two blocks with their objects `b₁` (inner) and `b₂`,
`continue` frees both (`nested_continueAt`, `nested_continue`): it
reaches `.stmt .null` at the loop in `m.freeAll [b₁, b₂]`, where neither
ID is live (`nested_continue_dead`).
-/

namespace VerifiedCC.Logic.VCG.Examples.ContinueEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### naugraph.c:219 -/

/-- `int`. -/
abbrev tI : QualType := .mk (.int .int) {} none

/-- The value of the local `int` `x`, as the frontend writes it. -/
abbrev rdI (x : String) (l : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) tI .lvalue l) false false []) tI .rvalue l

/-- A block's statements. -/
def blkS : Stmt → Array Stmt
  | Stmt.block _ ss => ss
  | _ => #[]

/-- The body of `refine` (defined at naugraph.c:178) in the frontend's tree. -/
def refineBody : Option Stmt :=
  match TrackerTheorems.NautyCanonIO.naugraph.functions[361]? with
  | some d => if d.symbol = "refine" then d.body.map (·.body) else none
  | none => none

/-- The block the frontend makes for the `for` of naugraph.c:216 and its
first clause. -/
def wrap216S : Option Stmt :=
  match refineBody with
  | some b => match (blkS b)[29]? with
    | some (Stmt.while _ wb) => match (blkS wb)[3]? with
      | some (Stmt.ite _ t _) => (blkS t)[1]?
      | _ => none
    | _ => none
  | none => none

/-- The `for (cell1 = 0; cell1 < n; cell1 = cell2 + 1)` of naugraph.c:216,
statement 1 of that block. -/
def for216S : Option Stmt := wrap216S.bind fun b => (blkS b)[1]?

/-- Its condition. -/
def c216 : Ast.Expr :=
  match for216S with
  | some (Stmt.for (some c) _ _ _) => c
  | _ => .mk (.intConst 0) tI .rvalue default

/-- Its step. -/
def st216 : Option Ast.Expr :=
  match for216S with
  | some (Stmt.for _ st _ _) => st
  | _ => none

/-- Its body. -/
def body216 : Stmt :=
  match for216S with
  | some (Stmt.for _ _ b _) => b
  | _ => .null

/-- Its init. -/
def i216 : ForInit :=
  match for216S with
  | some (Stmt.for _ _ _ i) => i
  | _ => .expr

/-- naugraph.c:219, statement 1 of the body. -/
def st219 : Option Stmt := (blkS body216)[1]?

/-- Its condition. -/
def cnd219 : Ast.Expr :=
  match st219 with
  | some (Stmt.ite c _ _) => c
  | _ => .mk (.intConst 0) tI .rvalue default

/-- The body's statements after it (naugraph.c:220 to the end of the body). -/
def rest219 : List Stmt := (blkS body216).toList.drop 2

set_option maxRecDepth 200000

/-- **The `for` at naugraph.c:216** decomposes into a present condition,
its step (an option), its body and its first clause. -/
theorem for216_eq : for216S = some (.for (some c216) st216 body216 i216) := rfl

/-- **Its condition is `cell1 < n`**, the signed comparison of the `int`
local variable `cell1` and the `int` parameter `n` (both `.local` in the
tree), only the source positions free. -/
theorem c216_eq : ∃ l₁ l₂ l : SrcPos,
    c216 = .mk (.cmp .lt (.signed 32) (rdI "cell1" l₁) (rdI "n" l₂) false) tI .rvalue l := ⟨_, _, _, rfl⟩

/-- **Its step is present, and is `cell1 = cell2 + 1`**, only the source
positions free. -/
theorem st216_eq : ∃ l₁ l₂ l₃ l₄ l : SrcPos, st216 = some (.mk (.assign (.mk (.var (.local "cell1")) tI .lvalue l₁)
    (.mk (.arith .add (.signed 32) (rdI "cell2" l₂) (.mk (.intConst 1) tI .rvalue l₃) false) tI .rvalue l₄))
    tI .rvalue l) := ⟨_, _, _, _, _, rfl⟩

/-- **Its first-clause metadata is `.expr`**: the first clause is an
expression, which the frontend puts as a separate statement before the
`for` (`init216_eq`). -/
theorem i216_eq : i216 = .expr := rfl

/-- **That statement, statement 0 of the block, is `cell1 = 0`**, only the
source positions free. -/
theorem init216_eq : ∃ l₁ l₂ l : SrcPos, (wrap216S.bind fun b => (blkS b)[0]?) =
    some (.expr (.mk (.assign (.mk (.var (.local "cell1")) tI .lvalue l₁) (.mk (.intConst 0) tI .rvalue l₂))
      tI .rvalue l)) := ⟨_, _, _, rfl⟩

/-- **The body is a block with no objects, of 6 statements, the second
`st219`'s.** -/
theorem body216_eq : ∃ s₀, body216 = .block #[] (#[s₀, .ite cnd219 .continue .null].append rest219.toArray) ∧
    rest219.length = 4 := ⟨_, rfl, rfl⟩

/-- **naugraph.c:219 is `if (cnd219) continue;`**, with no `else`. -/
theorem st219_eq : st219 = some (.ite cnd219 .continue .null) := rfl

/-- **The condition is `cell1 == cell2`**, the signed comparison of the two
`int` local variables, at naugraph.c:219. -/
theorem cnd219_eq : ∃ l₁ l₂ l : SrcPos,
    cnd219 = .mk (.cmp .eq (.signed 32) (rdI "cell1" l₁) (rdI "cell2" l₂) false) tI .rvalue l ∧
      l.file = "cache/nauty/unpacked/nauty2_9_3/naugraph.c" ∧ l.line = 219 := ⟨_, _, _, rfl, rfl, rfl⟩

/-- **`continue` in the taken arm of the body's statement 1**, with
statements 2 to 5 pending in `.seq rest219`, exits the body's
`.endBlock []`, which frees no object, and continues at the `for`. -/
theorem cont219_continueAt (k : Cont) :
    (Cont.seq rest219 (.endBlock [] (.loopFor (some c216) st216 body216 i216 k))).continueAt =
      some ([], .loopFor (some c216) st216 body216 i216 k) := rfl

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {k : Cont} {a : Act} {stk : List Frame} {m : Mem}

/-- **naugraph.c:219 with `cell1 == cell2`**: the `continue` skips the
rest of the body, to `.stmt .null` under the `for`'s continuation, in
the same memory, before the step is evaluated. -/
theorem refine_continue219 (hIK : IKeep I K) {x : Int} (hv : pureVal ⟨L, a⟩ m cnd219 = some x) (hx : x ≠ 0)
    (hI : I (.stmt (.ite cnd219 .continue .null)
      (.seq rest219 (.endBlock [] (.loopFor (some c216) st216 body216 i216 k))) a stk m, log))
    (h : I (.stmt .null (.loopFor (some c216) st216 body216 i216 k) a stk m, log) →
      Reach (openLTS L E) I W Q (.stmt .null (.loopFor (some c216) st216 body216 i216 k) a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite cnd219 .continue .null)
      (.seq rest219 (.endBlock [] (.loopFor (some c216) st216 body216 i216 k))) a stk m, log) :=
  reach_ite hIK hv hI (fun _ hI' => reach_continue hIK (cont219_continueAt k) hI' h) fun h0 => absurd h0 hx

end

/-! ### A toy `for` -/

/-- The toy loop's body: `{ if (d) continue; s; }`. -/
def toyBody (d : Ast.Expr) (s : Stmt) : Stmt := .block #[] #[.ite d .continue .null, s]

/-- `for (; c; ) { if (d) continue; s; }` for `i = .none`; at another `i`,
the same test node with other first-clause metadata. -/
def toyFor (c d : Ast.Expr) (s : Stmt) (i : ForInit) : Stmt := .for (some c) none (toyBody d s) i

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {c d : Ast.Expr} {s : Stmt} {i : ForInit} {k : Cont} {a : Act} {stk : List Frame} {m : Mem}

/-- **`c` and `d` evaluating purely to `1`**: the `continue` skips `s`:
the run reaches `.stmt .null` under the loop's continuation, in the same
memory, from which the `for`'s test comes next (`reach_nullFor`). -/
theorem toy_continue (hIK : IKeep I K) (hc : pureVal ⟨L, a⟩ m c = some 1) (hd : pureVal ⟨L, a⟩ m d = some 1)
    (hI : I (.stmt (toyFor c d s i) k a stk m, log))
    (h : I (.stmt .null (.loopFor (some c) none (toyBody d s) i k) a stk m, log) →
      Reach (openLTS L E) I W Q (.stmt .null (.loopFor (some c) none (toyBody d s) i k) a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt (toyFor c d s i) k a stk m, log) :=
  reach_for hIK hc hI (fun _ hI₁ => reach_block_nil hIK hI₁ fun hI₂ => reach_nullSeq hIK hI₂ fun hI₃ =>
    reach_ite hIK hd hI₃ (fun _ hI₄ => reach_continue hIK rfl hI₄ h) fun h0 => absurd h0 (by decide))
    fun h0 => absurd h0 (by decide)

/-- **`c` evaluating purely to `1` and `d` to `0`**: the run reaches `s`,
with the empty rest of the body (`.seq []`), the block's exit and the
loop's continuation after it. -/
theorem toy_noContinue (hIK : IKeep I K) (hc : pureVal ⟨L, a⟩ m c = some 1) (hd : pureVal ⟨L, a⟩ m d = some 0)
    (hI : I (.stmt (toyFor c d s i) k a stk m, log))
    (h : I (.stmt s (.seq [] (.endBlock [] (.loopFor (some c) none (toyBody d s) i k))) a stk m, log) →
      Reach (openLTS L E) I W Q (.stmt s (.seq [] (.endBlock [] (.loopFor (some c) none (toyBody d s) i k))) a stk m,
        log)) :
    Reach (openLTS L E) I W Q (.stmt (toyFor c d s i) k a stk m, log) :=
  reach_for hIK hc hI (fun _ hI₁ => reach_block_nil hIK hI₁ fun hI₂ => reach_nullSeq hIK hI₂ fun hI₃ =>
    reach_ite hIK hd hI₃ (fun h0 => absurd rfl h0) fun _ hI₄ => reach_nullSeq hIK hI₄ h)
    fun h0 => absurd h0 (by decide)

end

/-- The constant `1`. -/
abbrev one : Ast.Expr := .mk (.intConst 1) tI .rvalue default

/-- **`toy_continue` is not vacuous**: with `i = .none`, the invariant
`True` and `Q` the state after the jump, which is not the starting
state (so `Q` does not hold at once), a `for` whose condition and guard
are the constant `1` reaches `Q` by the transitions of the proof, through
the `continue`. -/
theorem toy_continue_nonvacuous {L : Linked} {E : EnvSpec} {s : Stmt} {k : Cont} {a : Act}
    {stk : List Frame} {m : Mem} {log : List Event} :
    Reach (openLTS L E) (fun _ => True) (fun _ => False)
      (· = (.stmt .null (.loopFor (some one) none (toyBody one s) .none k) a stk m, log))
      (.stmt (toyFor one one s .none) k a stk m, log) :=
  toy_continue (K := fun _ => False) (fun _ _ _ _ _ _ _ _ _ => trivial) (by simp [pureVal]) (by simp [pureVal])
    trivial fun _ => .done rfl

/-! ### `continue` out of nested blocks with objects -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {c : Option Ast.Expr} {st : Option Ast.Expr} {body s' : Stmt} {i : ForInit} {k : Cont}
  {a : Act} {stk : List Frame} {m : Mem} {b₁ b₂ : BlockId}

/-- **Two blocks with objects between the `continue` and the loop**: it
leaves both, the inner first. -/
theorem nested_continueAt :
    (Cont.seq [] (.endBlock [b₁] (.seq [s'] (.endBlock [b₂] (.loopFor c st body i k))))).continueAt =
      some ([b₁, b₂], .loopFor c st body i k) := rfl

/-- **`continue` frees the blocks it leaves.** -/
theorem nested_continue (hIK : IKeep I K)
    (hI : I (.stmt .continue (.seq [] (.endBlock [b₁] (.seq [s'] (.endBlock [b₂] (.loopFor c st body i k))))) a
      stk m, log))
    (h : I (.stmt .null (.loopFor c st body i k) a stk (m.freeAll [b₁, b₂]), log) →
      Reach (openLTS L E) I W Q (.stmt .null (.loopFor c st body i k) a stk (m.freeAll [b₁, b₂]), log)) :
    Reach (openLTS L E) I W Q
      (.stmt .continue (.seq [] (.endBlock [b₁] (.seq [s'] (.endBlock [b₂] (.loopFor c st body i k))))) a stk m,
        log) :=
  reach_continue hIK nested_continueAt hI h

/-- **Neither ID is live after it.** -/
theorem nested_continue_dead : (m.freeAll [b₁, b₂]).aliveB b₁ = false ∧ (m.freeAll [b₁, b₂]).aliveB b₂ = false :=
  ⟨CallIn.freeAll_aliveB_mem m _ (by simp), CallIn.freeAll_aliveB_mem m _ (by simp)⟩

end

end VerifiedCC.Logic.VCG.Examples.ContinueEx
