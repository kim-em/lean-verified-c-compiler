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
  then jumps to the continuation of the `n + 1`-th enclosing `block` or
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

abbrev M := StateM St

/-- The code that follows: the rest of the current block. -/
abbrev Tail := List Cfg.Inst × Cfg.Term

/-- A new label. -/
def fresh : M Label := modifyGet fun s => (s.next, { s with next := s.next + 1 })

/-- Add the block `l` running `t`. -/
def emit (l : Label) (t : Tail) : M PUnit :=
  modify fun s => { s with blocks := s.blocks ++ [(l, { params := [], body := t.1, term := t.2 })] }

/-- The jump to `l`. -/
def goto (l : Label) : Cfg.Term := .jump ⟨l, []⟩

/-- A label at which `t` runs: the target of `t` if `t` is only a jump,
otherwise a new block. -/
def mat : Tail → M Label
  | ([], .jump ⟨l, []⟩) => pure l
  | t => do
    let l ← fresh
    emit l t
    pure l

/-- `exit n` with the enclosing constructs `env`: free every scope left
(innermost first), then jump. -/
def exitTail : List Ctl → Nat → List Cfg.Inst → Tail
  | [], _, acc => (acc, .ret none)
  | .scope ss :: env, n, acc => exitTail env n (acc ++ [.free ss])
  | .target l :: _, 0, acc => (acc, goto l)
  | .target _ :: env, n + 1, acc => exitTail env n acc

/-- Compile `s`, in the enclosing constructs `env`, in front of the code
`k` that follows it. -/
def go : Lc.Stmt → List Ctl → Tail → M Tail
  | .skip, _, k => pure k
  | .instr i, _, k => pure (.op i :: k.1, k.2)
  | .seq a b, env, k => do
    let k' ← go b env k
    go a env k'
  | .ite c a b, env, k => do
    let l ← mat k
    let ta ← go a env ([], goto l)
    let la ← mat ta
    let tb ← go b env ([], goto l)
    let lb ← mat tb
    pure ([], .branch c ⟨la, []⟩ ⟨lb, []⟩)
  | .block body, env, k => do
    let l ← mat k
    go body (.target l :: env) ([], goto l)
  | .loop body, env, k => do
    let l ← mat k
    let h ← fresh
    let tb ← go body (.target l :: env) ([], goto h)
    emit h tb
    pure ([], goto h)
  | .exit n, env, _ => pure (exitTail env n [])
  | .scope ss body, env, k => do
    let tb ← go body (.scope ss :: env) (.free ss :: k.1, k.2)
    pure (.alloc ss :: tb.1, tb.2)
  | .ret v, _, _ => pure ([], .ret v)

/-- The function body's blocks and entry label. -/
def body (s : Lc.Stmt) : M Label := do
  let t ← go s [] ([], .ret none)
  let e ← fresh
  emit e t
  pure e

end Linearise

open Linearise in
/-- Linearise one function. -/
def lineariseFunc (f : Lc.Func) : Cfg.Func :=
  let (entry, st) := (body f.body).run ⟨0, []⟩
  { name := f.name, sig := f.sig, slots := f.slots, params := f.params, entry, blocks := st.blocks }

/-- Linearise one unit. -/
def linearise (u : Lc.Unit) : Cfg.Unit :=
  { target := u.target, globals := u.globals, decls := u.decls, funcs := u.funcs.map lineariseFunc }

end VerifiedCC.Compile
