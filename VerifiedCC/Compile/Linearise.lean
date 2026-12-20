/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Cfg

/-!
# Linearisation: `Lc` to `Cfg`

docs/design/COMPILER-ARCH.md, *Linearisation*. A total function (no
error branch), structurally recursive over each function body:
structured statements become basic blocks, one per straight-line run.

* An instruction is appended to the current block; `seq a b` compiles
  `b` first and then `a` in front of it, so the blocks are built back to
  front and each straight-line run stays one block.
* `ite c a b` ends the block with a `branch`; both arms continue at the
  block of what follows.
* `block body` and `loop body` give `exit 0` inside them the block of
  what follows the construct; a `loop`'s body ends with a back edge to
  its head.
* `exit n` frees the slots of every scope it leaves, innermost first,
  with one `free`, then jumps to the continuation of the `n + 1`-th enclosing `block` or
  `loop`.
* `scope ss body` allocates `ss` at entry and frees them where the body
  falls through; `exit` frees them as above.
* `ret v` is a return: the `Cfg` return ends the lifetimes of every
  instance still allocated (open scopes innermost first, then the
  parameters, as the C semantics does), so no `free` precedes it.
* Falling off the end of the body is `ret none`.
* A labelled statement (`label`, `case`, `dflt`, at `Lc` label `l`) is
  a jump to block `l`, which runs its statement.
* `goto l path` frees the instances of the enclosing scopes it leaves
  (those not among the scopes of `path` it stays in, `Lc.keptScopes`),
  with one `free`, allocates the scopes of `path` it enters, one
  `alloc` each, outermost first, and jumps to block `l`.
* `switch e body` is a compare chain: for each `case lo ... hi` label of
  `body` in order, a `branch` on `lo ≤ e ∧ e ≤ hi` to the code that
  enters the scopes on the way to the label and jumps to it; then the
  `default` label, or after the `switch`. The `switch` is an exit target
  as a `block` is (`Lc.Stmt.switch`): `exit n` inside `body` counts it
  among the enclosing `block`s, `loop`s and `switch`es, so `exit 0` goes
  after the `switch` only where the `switch` is the innermost of them;
  inside a `block` or `loop` nested in `body` it leaves that instead
  (`lin_switch_exit_depth`).

Every block has no parameters and every edge no arguments (temporaries
are mutable until SSA construction, milestone 7). The labels of the
labelled statements are their `Lc` labels, `0`, ..., `n - 1`
(`Lc.Func.check`); the other labels are allocated from a counter from
`n`; the entry block is always a fresh block, so it is no jump's
target.

An `exit` with fewer enclosing constructs than it names becomes
`ret none`. The output is well formed for a well-formed input
(`Linearise.ok : Lc.Ok q → Cfg.Ok (linearise q)`), not for every input:
`Lc.Ok` rules out such an `exit` and a `goto` to a label the body does
not have (`Stmt.gotosOk`), whose jump would go to a block that does not
exist.

Owner: lane B.
-/

namespace VerifiedCC.Compile

open VerifiedCC.IR

namespace Linearise

/-- An enclosing construct, as an `exit` crossing it sees it: a `block`
or `loop`, whose `exit 0` goes to `l`; or a scope whose slots `exit`
frees. -/
inductive Ctl where
  | target (l : Label)
  | scope (slots : List SlotId)
  deriving Repr

/-- The blocks built so far, in creation order, and the next label. -/
structure St where
  next : Label
  blocks : List (Label × Cfg.Block)
  deriving Repr

/-- The code that follows: the rest of the current block. -/
abbrev Tail := List Cfg.Inst × Cfg.Term

/-- A new label. -/
def fresh (s : St) : Label × St := (s.next, { s with next := s.next + 1 })

/-- Add the block `l` running `t`. -/
def emit (l : Label) (t : Tail) (s : St) : St :=
  { s with blocks := s.blocks ++ [(l, { params := [], body := t.1, term := t.2 })] }

/-- The jump to `l`. -/
def goto (l : Label) : Cfg.Term := .jump ⟨l, []⟩

/-- A label at which `t` runs: the target of `t` if `t` is only a jump,
otherwise a new block. -/
def mat : Tail → St → Label × St
  | ([], .jump ⟨l, []⟩), s => (l, s)
  | t, s => (s.next, emit s.next t (fresh s).2)

/-- Free the slots `ss`, if there are any. -/
def freeOf : List SlotId → List Cfg.Inst
  | [] => []
  | ss => [.free ss]

/-- `exit n` with the enclosing constructs `env`: one `free` of the slots
of every scope left (innermost first, `acc` those already left), then
the jump. Freeing them together makes the `exit` one step of memory
change, as `Lc`'s `exit` is. -/
def exitTail : List Ctl → Nat → List SlotId → Tail
  | [], _, _ => ([], .ret none)
  | .scope ss :: env, n, acc => exitTail env n (acc ++ ss)
  | .target l :: _, 0, acc => (freeOf acc, goto l)
  | .target _ :: env, n + 1, acc => exitTail env n acc

/-- The slots of the scopes in `env`, innermost first. -/
def scopeSlots : List Ctl → List SlotId
  | [] => []
  | .scope ss :: env => ss ++ scopeSlots env
  | .target _ :: env => scopeSlots env

/-- Allocate the slots of the scopes `sss`, outermost first, one `alloc`
each, as `Lc`'s jumps enter them (`Lc.Enter`). -/
def allocs (sss : List (List SlotId)) : List Cfg.Inst := sss.map .alloc

/-- Enter the scopes `sss`, then jump to `l`. -/
def enterTail (sss : List (List SlotId)) (l : Label) : Tail := (allocs sss, goto l)

/-- Whether the integer `e` is in `lo ... hi`. -/
def caseTest {w : Bits} {s : Bool} (e : Expr (.int w s)) (lo hi : Int) : Expr .cint :=
  .bin .and (.cmp .ge e (.const (BitVec.ofInt w.n lo))) (.cmp .le e (.const (BitVec.ofInt w.n hi)))

/-- A compare chain: each test in turn, jumping to its code if it holds,
and to `fb` if none does. -/
def chain : List (Expr .cint × Tail) → Tail → St → Tail × St
  | [], fb, st => (fb, st)
  | (c, tt) :: cs, fb, st =>
    let r := chain cs fb st
    let lr := mat r.1 r.2
    let lt := mat tt lr.2
    (([], .branch c ⟨lt.1, []⟩ ⟨lr.1, []⟩), lt.2)

/-- The test of a `case` label, and its code: enter the scopes on its
path, then jump to it. -/
def caseEntry {w : Bits} {s : Bool} (e : Expr (.int w s)) (p : List Lc.PathFrame × Lc.Stmt) :
    Expr .cint × Tail :=
  (caseTest e p.2.caseRange.1 p.2.caseRange.2, enterTail (Lc.PathFrame.scopes p.1) (p.2.labelId.getD 0))

/-- The tests of a `switch` on `e` with body `body`: one per `case`
label, in order (`Lc.Stmt.caseCands`); with no `case` label, one test
of `e` alone, so that `e` is evaluated (and a `switch` on what is not
an integer is undefined, as in `Lc`). -/
def switchTests {w : Bits} {s : Bool} (e : Expr (.int w s)) (body : Lc.Stmt) (fb : Tail) :
    List (Expr .cint × Tail) :=
  match body.caseCands with
  | [] => [(.cmp .eq e e, fb)]
  | cs => cs.map (caseEntry e)

/-- Where a `switch` goes when no `case` label matches: its `default`
label (`Lc.seek .dflt`), or after the `switch`. -/
def switchFallback (body : Lc.Stmt) (after : Label) : Tail :=
  match Lc.seek .dflt body with
  | some (fs, t) => enterTail (Lc.PathFrame.scopes fs) (t.labelId.getD 0)
  | none => ([], goto after)

/-- Compile `s`, in the enclosing constructs `env`, in front of the code
`k` that follows it, from the blocks built so far. -/
def go : Lc.Stmt → List Ctl → Tail → St → Tail × St
  | .skip, _, k, s => (k, s)
  | .instr i, _, k, s => ((.op i :: k.1, k.2), s)
  | .seq a b, env, k, s =>
    let r := go b env k s
    go a env r.1 r.2
  | .ite c a b, env, k, s =>
    let l := mat k s
    let ta := go a env ([], goto l.1) l.2
    let la := mat ta.1 ta.2
    let tb := go b env ([], goto l.1) la.2
    let lb := mat tb.1 tb.2
    (([], .branch c ⟨la.1, []⟩ ⟨lb.1, []⟩), lb.2)
  | .block body, env, k, s =>
    let l := mat k s
    go body (.target l.1 :: env) ([], goto l.1) l.2
  | .loop body, env, k, s =>
    let l := mat k s
    let h := fresh l.2
    let tb := go body (.target l.1 :: env) ([], goto h.1) h.2
    (([], goto h.1), emit h.1 tb.1 tb.2)
  | .exit n, env, _, s => (exitTail env n [], s)
  | .scope ss body, env, k, s =>
    let tb := go body (.scope ss :: env) (.free ss :: k.1, k.2) s
    ((.alloc ss :: tb.1.1, tb.1.2), tb.2)
  | .ret v, _, _, s => (([], .ret v), s)
  | .trap, _, _, s => (([], .trap), s)
  | .label l b, env, k, s =>
    let r := go b env k s
    (([], goto l), emit l r.1 r.2)
  | .case l _ _ b, env, k, s =>
    let r := go b env k s
    (([], goto l), emit l r.1 r.2)
  | .dflt l b, env, k, s =>
    let r := go b env k s
    (([], goto l), emit l r.1 r.2)
  | .goto l path, env, _, s =>
    let S := scopeSlots env
    ((freeOf (S.filter (· ∉ Lc.keptSlots S path)) ++ allocs (path.drop (Lc.keptScopes S path).length), goto l), s)
  | .switch e body, env, k, s =>
    let l := mat k s
    let tb := go body (.target l.1 :: env) ([], goto l.1) l.2
    chain (switchTests e body (switchFallback body l.1)) (switchFallback body l.1) tb.2

/-- The first label after those of the statement's labels (which are
`Cfg` labels of the blocks of their statements; `Lc.Ok` asks them to be
`0`, ..., `n - 1`). -/
def firstLabel (b : Lc.Stmt) : Label := b.labels.length

/-- The function body's blocks and entry label. -/
def body (b : Lc.Stmt) : Label × St :=
  let t := go b [] ([], .ret none) ⟨firstLabel b, []⟩
  (t.2.next, emit t.2.next t.1 (fresh t.2).2)

end Linearise

open Linearise in
/-- Linearise one function. -/
def lineariseFunc (f : Lc.Func) : Cfg.Func :=
  let r := body f.body
  { name := f.name, sig := f.sig, slots := f.slots, params := f.params, entry := r.1, blocks := r.2.blocks }

/-- Linearise one unit. -/
def linearise (u : Lc.Unit) : Cfg.Unit :=
  { target := u.target, syms := u.syms, strs := u.strs, globals := u.globals, decls := u.decls, funcs := u.funcs.map lineariseFunc,
    visAttrs := u.visAttrs }

end VerifiedCC.Compile
