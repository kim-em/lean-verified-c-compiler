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
`ret none`. The output is well formed (`Cfg.Ok`) for every input that
is `Lc.Ok` (`Linearise.ok`, whose premise the pipeline checks after
lowering, `checkLowered`): the function is total, but a function `Lc.Ok`
refuses can give ill-formed output: a function whose entire body is
`.goto 1 []` has only its entry block, `0`, and its jump's edge is to a
block that does not exist.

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
  | [], _, _ => ([], .ret none [])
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

/-- The code of a jump `t` out of the scope of the dynamic slots `ss`
(`Lc.Stmt.dynExit`, milestone 9, docs/design/VLA.md section 4.2): for a
return, `ss` in front of its `first`; otherwise one `free` of `ss`
followed by the jump's own frees, in one list, then the rest of the
jump's code. -/
def dynExitTail (ss : List SlotId) : Tail → Tail
  | ([], .ret v first) => ([], .ret v (ss ++ first))
  | (.free xs :: rest, t) => (.free (ss ++ xs) :: rest, t)
  | (is, t) => (.free ss :: is, t)

/-- Compile `s`, in the enclosing constructs `env`, in front of the code
`k` that follows it, from the blocks built so far. The dynamic
statements (milestone 9) are compiled as docs/design/VLA.md section 4.2
says: `dynAlloc` and `alloca` to their instructions, `dynFree` to a
`free`, `dynExit` by `dynExitTail`. -/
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
  | .ret v, _, _, s => (([], .ret v []), s)
  | .trap, _, _, s => (([], .trap), s)
  -- Quake Q5 PR C2-low-2a: `Lc.Ok` still refuses them (PR C2-low-2b).
  | .callMem dst f sig n al args, _, k, s => ((.callMem dst f sig n al args :: k.1, k.2), s)
  | .endFull, _, k, s => ((.endFull :: k.1, k.2), s)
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
  | .dynAlloc sl n dims, _, k, s => ((.dynAlloc sl n dims :: k.1, k.2), s)
  | .dynFree ss, _, k, s => ((.free ss :: k.1, k.2), s)
  | .alloca x n, _, k, s => ((.alloca x n :: k.1, k.2), s)
  | .dynExit ss j, env, k, s =>
    let r := go j env k s
    (dynExitTail ss r.1, r.2)

/-- The first label after those of the statement's labels (which are
`Cfg` labels of the blocks of their statements; `Lc.Ok` asks them to be
`0`, ..., `n - 1`). -/
def firstLabel (b : Lc.Stmt) : Label := b.labels.length

/-- The function body's blocks and entry label. -/
def body (b : Lc.Stmt) : Label × St :=
  let t := go b [] ([], .ret none []) ⟨firstLabel b, []⟩
  (t.2.next, emit t.2.next t.1 (fresh t.2).2)

/-! ### Positions (M11 D1b1)

`goP` is `go` carrying the presumed positions of `Lc.Func.pos` (one per
node of the statement, in pre-order) to the code it builds, as the
table `Cfg.Func.pos` (`IR/Pos.lean`). It builds the same blocks, labels
and tails as `go` (`goP_erase`), and its table has those blocks' labels
and lengths, in order (`bodyPos_shape`, through `StP.Shaped`). The code of a node has the node's position: an instruction
its own, a `branch` its `ite`'s or `switch`'s (the compare chain and
the jumps into the cases too), an `exit`'s or `goto`'s frees, allocs
and jump the statement's, a scope's `alloc` and `free` the scope's, a
`ret` or `trap` its own; a jump `go` adds to join control flow (an arm's
end, a loop's back edge, a label's entry) and the `ret none` of falling
off the end of the body (`body`) have none. (A hosted `main`'s falling
off the end is the frontend's own `return 0`, whose `0` has the position
the frontend gives it, the start of the definition, which can be another
line than `declPos`, the declarator's.) A jump `matP` folds into the
edge before it (a bodyless, argument-free jump, as of an unbraced
`if (x) goto out;` or a bare `break`) leaves no code, and so no
position: the positions are those of the instructions and terminators
that remain. -/

/-- A tail with the position of each instruction and of the terminator. -/
abbrev TailP := List (Cfg.Inst × Option LinePos) × (Cfg.Term × Option LinePos)

/-- The tail without its positions. -/
def TailP.erase (t : TailP) : Tail := (t.1.map (·.1), t.2.1)

/-- A tail of `go`'s, every part at `p`. -/
def TailP.at (p : Option LinePos) (t : Tail) : TailP := (t.1.map (·, p), (t.2, p))

/-- `i`, at `p`, in front of `t`. -/
def TailP.cons (i : Cfg.Inst) (p : Option LinePos) (t : TailP) : TailP := ((i, p) :: t.1, t.2)

@[simp] theorem TailP.erase_at (p : Option LinePos) (t : Tail) : (TailP.at p t).erase = t := by
  simp [TailP.erase, TailP.at, Function.comp_def]

@[simp] theorem TailP.erase_cons (i : Cfg.Inst) (p : Option LinePos) (t : TailP) :
    (t.cons i p).erase = (i :: t.erase.1, t.erase.2) := by
  simp [TailP.erase, TailP.cons]

@[simp] theorem TailP.erase_mk (is : List (Cfg.Inst × Option LinePos)) (c : Cfg.Term) (p : Option LinePos) :
    TailP.erase (is, (c, p)) = (is.map (·.1), c) := rfl

/-- `go`'s state, with the positions of the blocks built so far. -/
structure StP where
  st : St
  pos : PosTable
  deriving Repr

def freshP (s : StP) : Label × StP := ((fresh s.st).1, { s with st := (fresh s.st).2 })

def emitP (l : Label) (t : TailP) (s : StP) : StP :=
  { st := emit l t.erase s.st, pos := s.pos ++ [(l, { body := t.1.map (·.2), term := t.2.2 })] }

def matP (t : TailP) (s : StP) : Label × StP :=
  match t with
  | ([], (.jump ⟨l, []⟩, _)) => (l, s)
  | t => (s.st.next, emitP s.st.next t (freshP s).2)

def chainP (p : Option LinePos) : List (Expr .cint × TailP) → TailP → StP → TailP × StP
  | [], fb, st => (fb, st)
  | (c, tt) :: cs, fb, st =>
    let r := chainP p cs fb st
    let lr := matP r.1 r.2
    let lt := matP tt lr.2
    (([], (.branch c ⟨lt.1, []⟩ ⟨lr.1, []⟩, p)), lt.2)

/-- `dynExitTail` with positions: a merged `free` keeps the jump's
position, a new `free` has `p`, the `dynExit`'s. -/
def dynExitTailP (ss : List SlotId) (p : Option LinePos) : TailP → TailP
  | ([], (.ret v first, q)) => ([], (.ret v (ss ++ first), q))
  | ((.free xs, q) :: rest, t) => ((.free (ss ++ xs), q) :: rest, t)
  | (is, t) => ((.free ss, p) :: is, t)

theorem dynExitTailP_erase (ss : List SlotId) (p : Option LinePos) (t : TailP) :
    (dynExitTailP ss p t).erase = dynExitTail ss t.erase := by
  match t with
  | ([], (.ret v first, q)) => rfl
  | ([], (.jump _, q)) | ([], (.branch .., q)) | ([], (.trap, q)) => rfl
  | ((.free xs, q) :: rest, t) => rfl
  | ((.op _, q) :: rest, t) | ((.alloc _, q) :: rest, t) | ((.dynAlloc .., q) :: rest, t)
  | ((.alloca .., q) :: rest, t) | ((.callMem .., q) :: rest, t) | ((.endFull, q) :: rest, t) => rfl

/-- The positions of a statement's first child `a` and of the rest, from
the positions `ps` of the node's children. -/
def splitPos (a : Lc.Stmt) (ps : List LinePos) : List LinePos × List LinePos :=
  (ps.take a.size, ps.drop a.size)

/-- `go`, with the positions `ps` of the statement's nodes. -/
def goP : Lc.Stmt → List LinePos → List Ctl → TailP → StP → TailP × StP
  | .skip, _, _, k, s => (k, s)
  | .instr i, ps, _, k, s => (k.cons (.op i) ps.head?, s)
  | .seq a b, ps, env, k, s =>
    let q := splitPos a ps.tail
    let r := goP b q.2 env k s
    goP a q.1 env r.1 r.2
  | .ite c a b, ps, env, k, s =>
    let q := splitPos a ps.tail
    let l := matP k s
    let ta := goP a q.1 env ([], (goto l.1, none)) l.2
    let la := matP ta.1 ta.2
    let tb := goP b q.2 env ([], (goto l.1, none)) la.2
    let lb := matP tb.1 tb.2
    (([], (.branch c ⟨la.1, []⟩ ⟨lb.1, []⟩, ps.head?)), lb.2)
  | .block body, ps, env, k, s =>
    let l := matP k s
    goP body ps.tail (.target l.1 :: env) ([], (goto l.1, none)) l.2
  | .loop body, ps, env, k, s =>
    let l := matP k s
    let h := freshP l.2
    let tb := goP body ps.tail (.target l.1 :: env) ([], (goto h.1, none)) h.2
    (([], (goto h.1, none)), emitP h.1 tb.1 tb.2)
  | .exit n, ps, env, _, s => (TailP.at ps.head? (exitTail env n []), s)
  | .scope ss body, ps, env, k, s =>
    let tb := goP body ps.tail (.scope ss :: env) (k.cons (.free ss) ps.head?) s
    (tb.1.cons (.alloc ss) ps.head?, tb.2)
  | .ret v, ps, _, _, s => (([], (.ret v [], ps.head?)), s)
  | .trap, ps, _, _, s => (([], (.trap, ps.head?)), s)
  | .callMem dst f sig n al args, ps, _, k, s => (k.cons (.callMem dst f sig n al args) ps.head?, s)
  | .endFull, ps, _, k, s => (k.cons .endFull ps.head?, s)
  | .label l b, ps, env, k, s =>
    let r := goP b ps.tail env k s
    (([], (goto l, none)), emitP l r.1 r.2)
  | .case l _ _ b, ps, env, k, s =>
    let r := goP b ps.tail env k s
    (([], (goto l, none)), emitP l r.1 r.2)
  | .dflt l b, ps, env, k, s =>
    let r := goP b ps.tail env k s
    (([], (goto l, none)), emitP l r.1 r.2)
  | .goto l path, ps, env, _, s =>
    let S := scopeSlots env
    (TailP.at ps.head? (freeOf (S.filter (· ∉ Lc.keptSlots S path)) ++ allocs (path.drop (Lc.keptScopes S path).length), goto l), s)
  | .switch e body, ps, env, k, s =>
    let p := ps.head?
    let l := matP k s
    let tb := goP body ps.tail (.target l.1 :: env) ([], (goto l.1, none)) l.2
    chainP p ((switchTests e body (switchFallback body l.1)).map fun ct => (ct.1, TailP.at p ct.2))
      (TailP.at p (switchFallback body l.1)) tb.2
  | .dynAlloc sl n dims, ps, _, k, s => (k.cons (.dynAlloc sl n dims) ps.head?, s)
  | .dynFree ss, ps, _, k, s => (k.cons (.free ss) ps.head?, s)
  | .alloca x n, ps, _, k, s => (k.cons (.alloca x n) ps.head?, s)
  | .dynExit ss j, ps, env, k, s =>
    let r := goP j ps.tail env k s
    (dynExitTailP ss ps.head? r.1, r.2)

@[simp] theorem freshP_fst (s : StP) : (freshP s).1 = (fresh s.st).1 := rfl
@[simp] theorem freshP_st (s : StP) : (freshP s).2.st = (fresh s.st).2 := rfl
@[simp] theorem emitP_st (l : Label) (t : TailP) (s : StP) : (emitP l t s).st = emit l t.erase s.st := rfl

theorem matP_erase (t : TailP) (s : StP) :
    (matP t s).1 = (mat t.erase s.st).1 ∧ (matP t s).2.st = (mat t.erase s.st).2 := by
  match t with
  | ([], (.jump ⟨l, []⟩, _)) => exact ⟨rfl, rfl⟩
  | ([], (.jump ⟨l, a :: as⟩, _)) => exact ⟨rfl, rfl⟩
  | ([], (.branch .., _)) | ([], (.ret _ _, _)) | ([], (.trap, _)) => exact ⟨rfl, rfl⟩
  | (_ :: _, _) => exact ⟨rfl, rfl⟩

@[simp] theorem matP_fst (t : TailP) (s : StP) : (matP t s).1 = (mat t.erase s.st).1 := (matP_erase t s).1
@[simp] theorem matP_st (t : TailP) (s : StP) : (matP t s).2.st = (mat t.erase s.st).2 := (matP_erase t s).2

theorem chainP_erase (p : Option LinePos) : ∀ (cs : List (Expr .cint × TailP)) (fb : TailP) (s : StP),
    (chainP p cs fb s).1.erase = (chain (cs.map fun ct => (ct.1, ct.2.erase)) fb.erase s.st).1 ∧
    (chainP p cs fb s).2.st = (chain (cs.map fun ct => (ct.1, ct.2.erase)) fb.erase s.st).2
  | [], fb, s => ⟨rfl, rfl⟩
  | (c, tt) :: cs, fb, s => by
    obtain ⟨h1, h2⟩ := chainP_erase p cs fb s
    simp only [chainP, chain, List.map_cons, TailP.erase_mk, List.map_nil, matP_fst, matP_st, h1, h2]
    all_goals constructor <;> first | rfl | trivial

/-- **`goP` builds `go`'s code**: its tail without positions is `go`'s,
and so are its blocks and next label. -/
theorem goP_erase : ∀ (b : Lc.Stmt) (ps : List LinePos) (env : List Ctl) (k : TailP) (s : StP),
    (goP b ps env k s).1.erase = (go b env k.erase s.st).1 ∧ (goP b ps env k s).2.st = (go b env k.erase s.st).2
  | .skip, _, _, _, _ => ⟨rfl, rfl⟩
  | .instr _, _, _, _, _ => by simp [goP, go]
  | .seq a b, ps, env, k, s => by
    obtain ⟨hb1, hb2⟩ := goP_erase b (splitPos a ps.tail).2 env k s
    obtain ⟨ha1, ha2⟩ := goP_erase a (splitPos a ps.tail).1 env (goP b (splitPos a ps.tail).2 env k s).1
      (goP b (splitPos a ps.tail).2 env k s).2
    simp only [goP, go]; rw [ha1, ha2, hb1, hb2]; exact ⟨rfl, rfl⟩
  | .ite c a b, ps, env, k, s => by
    simp only [goP, go]
    refine ⟨?_, ?_⟩ <;>
    · simp only [TailP.erase_mk, List.map_nil, matP_fst, matP_st, (goP_erase _ _ _ _ _).1, (goP_erase _ _ _ _ _).2]
      all_goals first | rfl | trivial
  | .block body, ps, env, k, s => by
    simp only [goP, go, (goP_erase _ _ _ _ _).1, (goP_erase _ _ _ _ _).2, matP_fst, matP_st]
    all_goals constructor <;> first | rfl | trivial
  | .loop body, ps, env, k, s => by
    simp only [goP, go, emitP_st, TailP.erase_mk, List.map_nil, freshP_fst, freshP_st, matP_fst, matP_st,
      (goP_erase _ _ _ _ _).1, (goP_erase _ _ _ _ _).2]
    all_goals constructor <;> first | rfl | trivial
  | .exit _, _, _, _, _ => by simp [goP, go]
  | .scope ss body, ps, env, k, s => by
    simp only [goP, go, TailP.erase_cons, (goP_erase _ _ _ _ _).1, (goP_erase _ _ _ _ _).2]
    all_goals constructor <;> first | rfl | trivial
  | .ret _, _, _, _, _ => ⟨rfl, rfl⟩
  | .trap, _, _, _, _ => ⟨rfl, rfl⟩
  | .callMem .., _, _, _, _ | .endFull, _, _, _, _ => by simp [goP, go]
  | .label _ b, ps, env, k, s => by
    simp only [goP, go, emitP_st, TailP.erase_mk, List.map_nil, (goP_erase _ _ _ _ _).1, (goP_erase _ _ _ _ _).2]
    all_goals constructor <;> first | rfl | trivial
  | .case _ _ _ b, ps, env, k, s => by
    simp only [goP, go, emitP_st, TailP.erase_mk, List.map_nil, (goP_erase _ _ _ _ _).1, (goP_erase _ _ _ _ _).2]
    all_goals constructor <;> first | rfl | trivial
  | .dflt _ b, ps, env, k, s => by
    simp only [goP, go, emitP_st, TailP.erase_mk, List.map_nil, (goP_erase _ _ _ _ _).1, (goP_erase _ _ _ _ _).2]
    all_goals constructor <;> first | rfl | trivial
  | .goto _ _, _, _, _, _ => by simp [goP, go]
  | .switch e body, ps, env, k, s => by
    obtain ⟨h1, h2⟩ := chainP_erase ps.head?
      ((switchTests e body (switchFallback body (matP k s).1)).map fun ct => (ct.1, TailP.at ps.head? ct.2))
      (TailP.at ps.head? (switchFallback body (matP k s).1))
      (goP body ps.tail (.target (matP k s).1 :: env) ([], (goto (matP k s).1, none)) (matP k s).2).2
    simp only [goP, go]
    rw [h1, h2]
    simp only [List.map_map, Function.comp_def, TailP.erase_at, List.map_id', (goP_erase _ _ _ _ _).2,
      TailP.erase_mk, List.map_nil, matP_fst, matP_st]
    all_goals constructor <;> first | rfl | trivial
  | .dynAlloc .., _, _, _, _ | .dynFree _, _, _, _, _ | .alloca .., _, _, _, _ => by simp [goP, go]
  | .dynExit ss j, ps, env, k, s => by
    simp only [goP, go, dynExitTailP_erase, (goP_erase _ _ _ _ _).1, (goP_erase _ _ _ _ _).2]
    all_goals constructor <;> first | rfl | trivial

/-- The function body's blocks with their positions (`body`, with
`goP`): the positions of the blocks `body` builds, by label. -/
def bodyPos (b : Lc.Stmt) (ps : List LinePos) : PosTable :=
  let t := goP b ps [] ([], (.ret none [], none)) ⟨⟨firstLabel b, []⟩, []⟩
  (emitP t.2.st.next t.1 (freshP t.2).2).pos

/-- The table has the blocks' shape: an entry per block, in order, with
as many body positions as the block has instructions. -/
def StP.Shaped (s : StP) : Prop :=
  s.pos.map (fun lb => (lb.1, lb.2.body.length)) = s.st.blocks.map (fun lb => (lb.1, lb.2.body.length))

theorem emitP_shaped {s : StP} (h : s.Shaped) (l : Label) (t : TailP) : (emitP l t s).Shaped := by
  simp only [StP.Shaped, emitP, emit, TailP.erase, List.map_append, List.map_cons, List.map_nil, List.length_map] at *
  rw [h]

theorem freshP_shaped {s : StP} (h : s.Shaped) : (freshP s).2.Shaped := h

theorem matP_shaped {s : StP} (h : s.Shaped) (t : TailP) : (matP t s).2.Shaped := by
  unfold matP; split
  · exact h
  · exact emitP_shaped (freshP_shaped h) _ _

theorem chainP_shaped (p : Option LinePos) : ∀ (cs : List (Expr .cint × TailP)) (fb : TailP) {s : StP},
    s.Shaped → (chainP p cs fb s).2.Shaped
  | [], _, _, h => h
  | (_, _) :: cs, fb, _, h => matP_shaped (matP_shaped (chainP_shaped p cs fb h) _) _

theorem goP_shaped : ∀ (b : Lc.Stmt) (ps : List LinePos) (env : List Ctl) (k : TailP) {s : StP},
    s.Shaped → (goP b ps env k s).2.Shaped
  | .skip, _, _, _, _, h => h
  | .instr _, _, _, _, _, h => h
  | .seq a b, _, _, _, _, h => goP_shaped a _ _ _ (goP_shaped b _ _ _ h)
  | .ite _ a b, _, _, _, _, h =>
    matP_shaped (goP_shaped b _ _ _ (matP_shaped (goP_shaped a _ _ _ (matP_shaped h _)) _)) _
  | .block body, _, _, _, _, h => goP_shaped body _ _ _ (matP_shaped h _)
  | .loop body, _, _, _, _, h => emitP_shaped (goP_shaped body _ _ _ (freshP_shaped (matP_shaped h _))) _ _
  | .exit _, _, _, _, _, h => h
  | .scope _ body, _, _, _, _, h => goP_shaped body _ _ _ h
  | .ret _, _, _, _, _, h => h
  | .trap, _, _, _, _, h | .callMem .., _, _, _, _, h | .endFull, _, _, _, _, h => h
  | .label _ b, _, _, _, _, h => emitP_shaped (goP_shaped b _ _ _ h) _ _
  | .case _ _ _ b, _, _, _, _, h => emitP_shaped (goP_shaped b _ _ _ h) _ _
  | .dflt _ b, _, _, _, _, h => emitP_shaped (goP_shaped b _ _ _ h) _ _
  | .goto _ _, _, _, _, _, h => h
  | .switch _ body, _, _, _, _, h => chainP_shaped _ _ _ (goP_shaped body _ _ _ (matP_shaped h _))
  | .dynAlloc .., _, _, _, _, h | .dynFree _, _, _, _, _, h | .alloca .., _, _, _, _, h => h
  | .dynExit _ j, _, _, _, _, h => goP_shaped j _ _ _ h

/-- **`bodyPos` has the shape of `body`'s blocks.** -/
theorem bodyPos_shape (b : Lc.Stmt) (ps : List LinePos) :
    (bodyPos b ps).map (fun lb => (lb.1, lb.2.body.length)) =
      (body b).2.blocks.map (fun lb => (lb.1, lb.2.body.length)) := by
  have hs : StP.Shaped ⟨⟨firstLabel b, []⟩, []⟩ := rfl
  have h := emitP_shaped (freshP_shaped (goP_shaped b ps [] ([], (.ret none [], none)) hs))
    (goP b ps [] ([], (.ret none [], none)) ⟨⟨firstLabel b, []⟩, []⟩).2.st.next
    (goP b ps [] ([], (.ret none [], none)) ⟨⟨firstLabel b, []⟩, []⟩).1
  obtain ⟨h1, h2⟩ := goP_erase b ps [] ([], (.ret none [], none)) ⟨⟨firstLabel b, []⟩, []⟩
  simp only [StP.Shaped, emitP_st, freshP_st, h1, h2] at h
  simp only [bodyPos, body, h2]
  exact h

end Linearise

open Linearise in
/-- Linearise one function. -/
def lineariseFunc (f : Lc.Func) : Cfg.Func :=
  let r := body f.body
  { name := f.name, sig := f.sig, slots := f.slots, tables := f.tables, dyns := f.dyns, params := f.params,
    resParam := f.resParam, resBytes := f.resBytes, va := f.va, entry := r.1, blocks := r.2.blocks,
    pos := bodyPos f.body f.pos, declPos := f.declPos }

/-- Linearising keeps the temp entry parameter (`Cfg.Func.resParam`). -/
@[simp] theorem lineariseFunc_resParam (f : Lc.Func) : (lineariseFunc f).resParam = f.resParam := rfl

/-- Linearising keeps the size of a result returned in memory (`Cfg.Func.resBytes`). -/
@[simp] theorem lineariseFunc_resBytes (f : Lc.Func) : (lineariseFunc f).resBytes = f.resBytes := rfl

/-- Linearise one unit. -/
def linearise (u : Lc.Unit) : Cfg.Unit :=
  { target := u.target, syms := u.syms, strs := u.strs, globals := u.globals, decls := u.decls, funcs := u.funcs.map lineariseFunc,
    visAttrs := u.visAttrs }

end VerifiedCC.Compile
