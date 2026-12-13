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

Every block has no parameters and every edge no arguments (temporaries
are mutable until SSA construction, milestone 7). Labels are allocated
from a counter; the entry block is always a fresh block, so it is no
jump's target.

An `exit` with fewer enclosing constructs than it names, which `Lc.Ok`
rules out, becomes `ret none`, so the output is well formed for every
input (`Linearise.ok`).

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

/-- The function body's blocks and entry label. -/
def body (b : Lc.Stmt) : Label × St :=
  let t := go b [] ([], .ret none) ⟨0, []⟩
  (t.2.next, emit t.2.next t.1 (fresh t.2).2)

end Linearise

open Linearise in
/-- Linearise one function. -/
def lineariseFunc (f : Lc.Func) : Cfg.Func :=
  let r := body f.body
  { name := f.name, sig := f.sig, slots := f.slots, params := f.params, entry := r.1, blocks := r.2.blocks }

/-- Linearise one unit. -/
def linearise (u : Lc.Unit) : Cfg.Unit :=
  { target := u.target, syms := u.syms, globals := u.globals, decls := u.decls, funcs := u.funcs.map lineariseFunc }

end VerifiedCC.Compile
