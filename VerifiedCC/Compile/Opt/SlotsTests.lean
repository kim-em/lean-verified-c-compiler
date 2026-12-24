/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Opt.Slots
import VerifiedCC.Compile.Pipeline
import VerifiedCC.IR.Lc.LowerTests
import VerifiedCC.IR.Cfg.SemTests

/-!
# Tests of the slot discipline's checker

docs/design/OPT.md, section 2.2. `SlotDisc.check` accepts the middle
end's output for the lowered programs below (scopes, loops, `goto` into
and out of scopes, `switch` into a scope), and rejects hand-built
functions that allocate a live slot. `linearise_slotDisc` and
`ssa_slotDisc` prove that every `Lc.Ok` unit's middle-end output has a
discipline (`SlotDisc`); that the inference finds one is not proved, and
these tests exercise it on the programs listed. A `dynAlloc` or an
`alloca` between two allocations of a live slot is rejected, and
accepted with a `free` of the slot before the second. Every test of a lowered
program also checks the number of functions, so a program that fails to
parse or lower (giving the empty unit) fails its test.
-/

namespace VerifiedCC.Compile.Opt.SlotsTests

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile

/-- The middle end's output for a source unit (the empty unit if it does
not lower). -/
def mid (src : String) : Cfg.Unit :=
  match VerifiedCC.IR.Lc.LowerTests.parse src with
  | .ok p => match lower p with
    | .ok lc => middle lc
    | .error _ => { target := "", globals := [], decls := [], funcs := [] }
  | .error _ => { target := "", globals := [], decls := [], funcs := [] }

def progScopes : String :=
  "int f(int x) { int a = x; { int b = a; int *p = &b; a = *p; } { int c = 2; a += c; } return a; }\n"

def progLoop : String :=
  "int g(int n) { int s = 0; for (int i = 0; i < n; i++) { int t = i; int *q = &t; s += *q; } " ++
  "while (n > 0) { int u = n; n = n - u; } return s; }\n"

def progGoto : String :=
  "int h(int n) { int r = 0; again: { int k = n; r += k; if (n > 0) { n--; goto again; } } " ++
  "{ int m = r; if (m > 3) goto out; r = m + 1; } out: return r; }\n"

def progSwitch : String :=
  "int s(int x) { int r = 0; switch (x) { case 0: { int a = 1; r = a; break; } case 1: { int b = 2; r = b; } " ++
  "default: r += 3; } return r; }\n"

#guard (mid progScopes).funcs.length == 1 && SlotDisc.check (mid progScopes)
#guard (mid progLoop).funcs.length == 1 && SlotDisc.check (mid progLoop)
#guard (mid progGoto).funcs.length == 1 && SlotDisc.check (mid progGoto)
#guard (mid progSwitch).funcs.length == 1 && SlotDisc.check (mid progSwitch)
-- Several functions in one unit, with calls.
#guard let g := mid (progScopes ++ progLoop ++ progGoto ++ progSwitch ++
    "int main(void) { return f(1) + g(2) + h(3) + s(4); }\n")
  g.funcs.length == 5 && SlotDisc.check g

/-! ### Hand-built functions -/

/-- The declared type of a fixture's slot of `n` bytes: `char`, `int`,
`long`, or else `char[n]` (`SlotDecl.type`, which only the slots'
blocks of the IR semantics read). -/
private def slotTy : Nat → LeanCFrontend.Ast.QualType
  | 1 => .mk (.int .char) {} none
  | 4 => .mk (.int .int) {} none
  | 8 => .mk (.int .long) {} none
  | n => .mk (.array (.mk (.int .char) {} none) (.fixed n)) {} none

def slot (i : Nat) : SlotDecl := { id := i, size := 4, align := 4, type := slotTy 4 }

def fn (params : List (SlotId × Sty)) (blocks : List (IR.Label × Block)) : Cfg.Func :=
  { name := { name := "t" }, sig := { params := params.map (·.2), ret := none }, slots := [slot 0, slot 1],
    params := params, entry := 0, blocks := blocks }

def unitOf (f : Cfg.Func) : Cfg.Unit := { target := "", globals := [], decls := [], funcs := [f] }

def jmp (l : IR.Label) : Term := .jump ⟨l, []⟩

-- A scope allocated and freed on each trip round a loop: accepted.
#guard SlotDisc.check (unitOf (fn [] [(0, ⟨[], [], jmp 1⟩), (1, ⟨[], [.alloc [1], .free [1]], jmp 1⟩)]))
-- Allocated on each trip and never freed: the second `alloc` finds the
-- slot live, so no annotation exists and the check rejects it.
#guard !SlotDisc.check (unitOf (fn [] [(0, ⟨[], [], jmp 1⟩), (1, ⟨[], [.alloc [1]], jmp 1⟩)]))
-- The same with the loop header annotated with slot 1, so the back edge
-- passes inclusion and the `alloc` check alone rejects it.
#guard !funcOk (fn [] [(0, ⟨[], [], jmp 1⟩), (1, ⟨[], [.alloc [1]], jmp 1⟩)]) (fun l => if l = 1 then [1] else [])
-- The entry's set must include the parameter slots: a return-only
-- function with a parameter and the empty annotation is rejected.
#guard !funcOk (fn [(0, .cint)] [(0, ⟨[], [], .ret none⟩)]) (fun _ => [])
#guard funcOk (fn [(0, .cint)] [(0, ⟨[], [], .ret none⟩)]) (fun _ => [0])
-- Every function is checked: a unit whose first function is accepted and
-- whose second allocates a live slot is rejected.
def okFn : Cfg.Func := fn [] [(0, ⟨[], [.alloc [1], .free [1]], .ret none⟩)]
def badFn : Cfg.Func := fn [] [(0, ⟨[], [.alloc [1], .alloc [1]], .ret none⟩)]
#guard SlotDisc.check (unitOf okFn) && !SlotDisc.check { unitOf okFn with funcs := [okFn, badFn] }
-- A parameter's slot allocated again.
#guard !SlotDisc.check (unitOf (fn [(0, .cint)] [(0, ⟨[], [.alloc [0]], .ret none⟩)]))
-- One `alloc` naming a slot twice.
#guard !SlotDisc.check (unitOf (fn [] [(0, ⟨[], [.alloc [1, 1]], .ret none⟩)]))
-- Freed on one path only, then allocated again where the paths join.
#guard !SlotDisc.check (unitOf (fn [] [(0, ⟨[], [.alloc [1]], .branch (Expr.const (w := .b32) (s := true) 1) ⟨1, []⟩ ⟨2, []⟩⟩),
  (1, ⟨[], [.free [1]], jmp 2⟩), (2, ⟨[], [.alloc [1]], .ret none⟩)]))
-- Freed on both paths: accepted.
#guard SlotDisc.check (unitOf (fn [] [(0, ⟨[], [.alloc [1]], .branch (Expr.const (w := .b32) (s := true) 1) ⟨1, []⟩ ⟨3, []⟩⟩),
  (1, ⟨[], [.free [1]], jmp 2⟩), (3, ⟨[], [.free [1]], jmp 2⟩), (2, ⟨[], [.alloc [1]], .ret none⟩)]))
-- An unreachable block is checked too (from the empty set).
#guard !SlotDisc.check (unitOf (fn [] [(0, ⟨[], [], .ret none⟩), (5, ⟨[], [.alloc [1], .alloc [1]], .ret none⟩)]))

-- The two dynamic instructions leave the set unchanged (milestone 9):
-- a `dynAlloc` (of the declared dynamic slot 2) or an `alloca` between
-- two `alloc [1]`s does not hide that slot 1 is still live, so the
-- second `alloc` is rejected; with a `free [1]` before it, accepted.
def withDyn (f : Cfg.Func) : Cfg.Func := { f with dyns := [{ id := 2 }] }
def n8 : Expr .size := .const 8
#guard !SlotDisc.check (unitOf (withDyn (fn [] [(0, ⟨[], [.alloc [1], .dynAlloc 2 n8 [n8], .alloc [1]], .ret none⟩)])))
#guard SlotDisc.check (unitOf (withDyn (fn [] [(0, ⟨[], [.alloc [1], .dynAlloc 2 n8 [n8], .free [1], .alloc [1]], .ret none⟩)])))
#guard !SlotDisc.check (unitOf (fn [] [(0, ⟨[], [.alloc [1], .alloca ⟨7⟩ n8, .alloc [1]], .ret none⟩)]))
#guard SlotDisc.check (unitOf (fn [] [(0, ⟨[], [.alloc [1], .alloca ⟨7⟩ n8, .free [1], .alloc [1]], .ret none⟩)]))

-- The same across a jump: the dynamic instruction ends block 0 and the
-- second `alloc [1]` is in the successor, whose inferred set must still
-- hold slot 1 (rejected). With `free [1]` first it is accepted, and the
-- inferred set of block 1 contains slot 1.
def dynJump (i : Inst) (succ : List Inst) : Cfg.Func :=
  withDyn (fn [] [(0, ⟨[], [.alloc [1], i], jmp 1⟩), (1, ⟨[], succ, .ret none⟩)])
#guard !SlotDisc.check (unitOf (dynJump (.dynAlloc 2 n8 [n8]) [.alloc [1]]))
#guard SlotDisc.check (unitOf (dynJump (.dynAlloc 2 n8 [n8]) [.free [1], .alloc [1]])) &&
  (infer (dynJump (.dynAlloc 2 n8 [n8]) [.free [1], .alloc [1]]) 1).contains 1
#guard !SlotDisc.check (unitOf (dynJump (.alloca ⟨7⟩ n8) [.alloc [1]]))
#guard SlotDisc.check (unitOf (dynJump (.alloca ⟨7⟩ n8) [.free [1], .alloc [1]])) &&
  (infer (dynJump (.alloca ⟨7⟩ n8) [.free [1], .alloc [1]]) 1).contains 1

/-- A checked dynamic `Lc` function: `{ slot 0: dynAlloc 9; dynExit [9]
(goto L); dynFree [9] } L: return`, the label outside both the static
scope and the VLA's region. -/
def lcDynGoto : Lc.Func :=
  { name := { name := "t" }, sig := { params := [], ret := none }, slots := [slot 0], params := [],
    dyns := [{ id := 9 }],
    body := .seq (.scope [0] (.seq (.dynAlloc 9 n8 [n8]) (.seq (.dynExit [9] (.goto 0 [])) (.dynFree [9]))))
      (.label 0 (.ret none)) }

/-- Some block of `f` has the body `alloc [0], dynAlloc 9, free [9, 0]`:
the jump's one merged cleanup, the VLA first. -/
def hasDynCleanup (f : Cfg.Func) : Bool :=
  f.blocks.any fun lb => match lb.2.body with
    | [.alloc [0], .dynAlloc 9 _ _, .free [9, 0]] => true | _ => false

-- Through `middle` (linearisation, the prune, SSA), the jump's cleanup is
-- the one merged `free [9, 0]` after the allocations, and the output has
-- a slot discipline and is well formed.
#guard let g := middle { target := "", globals := [], decls := [], funcs := [lcDynGoto] }
  lcDynGoto.check && decide lcDynGoto.DynScoped && g.funcs.length == 1 &&
    g.funcs.all (fun f => hasDynCleanup f && checkFunc f && DynOk.check f) && SlotDisc.check g

-- The units of `Cfg.SemTests`' executions from startup
-- (`alloca_fresh_from_startup`, `dynAlloc_fresh_across_callback`) pass
-- the checks `FreshAllocas` and `FreshDynAllocs` are proved under.
#guard [SemTests.unitStale, SemTests.unitLoopK].all fun u =>
  SlotDisc.check u && u.funcs.all fun f => checkFunc f && DynOk.check f

/-! ### More lowered programs -/

/-- The number of `alloc`s of a nonempty scope in a block body. -/
def allocsIn (is : List Inst) : Nat := (is.filter fun | .alloc (_ :: _) => true | _ => false).length

/-! Paths from the entry, for the tests below (test helpers: their
iteration counts are the function's number of blocks, enough for the
small acyclic fixtures here). -/

/-- The successors of label `l` in `f`. -/
def succs (f : Func) (l : IR.Label) : List IR.Label :=
  ((f.blocks.lookup l).map fun b => b.term.edges.map (·.target)).getD []

/-- The labels reachable from the entry, by `n` rounds of adding
successors. -/
def reachN (f : Func) : Nat → List IR.Label → List IR.Label
  | 0, acc => acc
  | n + 1, acc => reachN f n (acc ++ ((acc.flatMap (succs f)).filter (· ∉ acc)).eraseDups)

def reach (f : Func) : List IR.Label := reachN f f.blocks.length [f.entry]

/-- The number of `alloc`s of a nonempty scope in the blocks of `g`
reachable from the entry. -/
def allocCount (g : Cfg.Unit) : Nat :=
  g.funcs.foldl (fun n f => (reach f).foldl (fun n l =>
    n + ((f.blocks.lookup l).map fun b => allocsIn b.body).getD 0) n) 0

/-- No label reachable from the entry of `g`'s functions is reachable
from its own successors: the paths of `retPaths` are all the walks to a
return. -/
def acyclic (g : Cfg.Unit) : Bool :=
  g.funcs.all fun f => (reach f).all fun l => !(reachN f f.blocks.length (succs f l)).contains l

#guard !acyclic (unitOf (fn [] [(0, ⟨[], [], jmp 1⟩), (1, ⟨[], [], jmp 0⟩)]))
#guard acyclic (unitOf (fn [] [(0, ⟨[], [], jmp 1⟩), (1, ⟨[], [], .ret none⟩), (2, ⟨[], [], jmp 2⟩)]))

/-- The paths from `l` to a return without repeating a label (at most
`n` blocks), each as the list of its blocks. -/
def retPathsN (f : Func) : Nat → List IR.Label → IR.Label → List (List Cfg.Block)
  | 0, _, _ => []
  | n + 1, seen, l =>
    match f.blocks.lookup l with
    | none => []
    | some b =>
      match b.term with
      | .ret _ => [[b]]
      | _ => ((succs f l).filter (· ∉ l :: seen)).flatMap fun l' =>
          (retPathsN f n (l :: seen) l').map (b :: ·)

/-- The paths from the entry to a return in `g`'s functions. -/
def retPaths (g : Cfg.Unit) : List (List Cfg.Block) :=
  g.funcs.flatMap fun f => retPathsN f f.blocks.length [] f.entry

/-- For each path from the entry to a return in `g`'s functions, the
number of `alloc`s of a nonempty scope on it. -/
def retAllocs (g : Cfg.Unit) : List Nat :=
  (retPaths g).map fun bs => (bs.map fun b => allocsIn b.body).sum

/-- The slots definitely allocated at the start of each reachable block
(a must-analysis from the entry: the intersection, over the reachable
predecessors, of the set each ends with, and at the entry also the
parameter slots), by `n` rounds from the set of all the function's
slots. -/
def mustN (f : Func) (R : List IR.Label) : Nat → List (IR.Label × List SlotId) → List (IR.Label × List SlotId)
  | 0, M => M
  | n + 1, M =>
    let top := f.slots.map (·.id) ++ f.params.map (·.1)
    let get := fun l => (M.lookup l).getD top
    mustN f R n <| R.map fun l =>
      let ps := f.blocks.filter fun p => p.1 ∈ R && p.2.term.edges.any (·.target == l)
      (l, ps.foldl (fun acc p => acc.filter (· ∈ bodyAfter (get p.1) p.2.body))
        (if l = f.entry then f.params.map (·.1) else top))

def must (f : Func) : IR.Label → List SlotId :=
  let R := reach f
  let M := mustN f R (f.blocks.length + 1) []
  fun l => (M.lookup l).getD []

/-- Some block of `g` not reachable from the entry ends with a slot
allocated and has successors, none of them reachable from the entry
either, and the inferred set of each includes every slot it ends
with. -/
def allocReachesTarget (g : Cfg.Unit) : Bool :=
  g.funcs.any fun f => f.blocks.any fun p =>
    let D := bodyAfter [] p.2.body
    let R := reach f
    !R.contains p.1 && !D.isEmpty && !p.2.term.edges.isEmpty &&
      p.2.term.edges.all fun e => !R.contains e.target && D.all (· ∈ infer f e.target)

/-- The value of a constant expression. -/
def constVal : {t : Sty} → Expr t → Option Nat
  | _, .const v => some v.toNat
  | _, _ => none

/-- Block `l` of `f` returns the constant `v` (`L2`'s block, below). -/
def returnsConst (f : Func) (l : IR.Label) (v : Nat) : Bool :=
  match f.blocks.lookup l with
  | some ⟨_, _, .ret (some ⟨_, e⟩)⟩ => constVal e == some v
  | _ => false

-- An unreachable `goto` into a scope: its target block is not reachable
-- from the entry, and is reached from an unreachable predecessor, which
-- allocates the slot; the inference visits the predecessor first, so the
-- target's set has it. The edge checked is from some unreachable block
-- that allocates to `L2`'s block (the one returning 1, itself
-- unreachable); the guard does not identify that block as `L1`'s.
#guard let g := mid "int f(void) { return 0; L1: goto L2; { int x; L2: return 1; } }\n"
  g.funcs.length == 1 && allocReachesTarget g && SlotDisc.check g &&
    g.funcs.all fun f => f.blocks.any fun p =>
      !(bodyAfter [] p.2.body).isEmpty && !(reach f).contains p.1 &&
        p.2.term.edges.any fun e => returnsConst f e.target 1 && !(reach f).contains e.target &&
          (bodyAfter [] p.2.body).all (· ∈ infer f e.target)
-- The seeding rule directly: the target (block 2) comes before its
-- unreachable predecessor (block 5) in the block list. Seeded in that
-- order, block 2 would take the empty set and the edge would fail.
#guard SlotDisc.check (unitOf (fn [] [(0, ⟨[], [], .ret none⟩), (2, ⟨[], [], .ret none⟩),
  (5, ⟨[], [.alloc [1]], jmp 2⟩)]))
-- An unreachable cycle with no block lacking predecessors, so the second
-- seeding sweep annotates nothing: the final sweep (all blocks) seeds
-- block 5 with the empty set, and block 6 takes `[1]`.
#guard SlotDisc.check (unitOf (fn [] [(0, ⟨[], [], .ret none⟩), (5, ⟨[], [.alloc [1]], jmp 6⟩),
  (6, ⟨[], [.free [1]], jmp 5⟩)]))

/-- The slot a direct access (`store` to or `load` from a slot's
address) of `i` names. -/
def accessSlot : Inst → Option SlotId
  | .op (.store (.slot s) _ _) => some s
  | .op (.load _ (.slot s) _ _) => some s
  | _ => none

/-- The direct accesses of `is` to a slot each find it in the set, which
the instructions before them update in order (`alloc` adds, `free`
removes), from `D`. -/
def liveAtUses (D : List SlotId) : List Inst → Bool
  | [] => true
  | i :: is => (match accessSlot i with | some s => D.contains s | none => true) && liveAtUses (slotsAfter D i) is

/-- **Each reachable direct access to a slot finds it definitely
allocated**: every reachable block's instructions, in order, from the
slots definitely allocated at its start on every path from the entry
(`must`), find the slot allocated at each `store` to and `load` from its
address. -/
def storesAllocated (g : Cfg.Unit) : Bool :=
  g.funcs.all fun f => (reach f).all fun l =>
    ((f.blocks.lookup l).map fun b => liveAtUses (must f l) b.body).getD true

/-- For each path from the entry to a return, every direct store to slot
`s` on it, in order: its constant, or `none` if the value is not a
constant. -/
def retStores (g : Cfg.Unit) (s : SlotId) : List (List (Option Nat)) :=
  (retPaths g).map fun bs => bs.flatMap fun b => b.body.filterMap fun
    | .op (.store (.slot s') e _) => if s' == s then some (constVal e) else none | _ => none

/-- For each path from the entry to a return, its number of `alloc`s of
a nonempty scope and its direct stores to slot `s` (as `retStores`). -/
def retTrace (g : Cfg.Unit) (s : SlotId) : List (Nat × List (Option Nat)) :=
  (retAllocs g).zip (retStores g s)

/-- For each path from the entry to a return, whether it loads from slot
`s` directly. -/
def retLoads (g : Cfg.Unit) (s : SlotId) : List Bool :=
  (retPaths g).map fun bs => bs.any fun b => b.body.any fun
    | .op (.load _ (.slot s') _ _) => s' == s | _ => false

/-- Every path from the entry to a return that stores to slot `s` also
loads from it (the `return` of the scope's variable). -/
def storedThenLoaded (g : Cfg.Unit) (s : SlotId) : Bool :=
  ((retStores g s).zip (retLoads g s)).all fun (vs, l) => vs.isEmpty || l

/-- The slot of the scope (the one slot of `g`'s only function that is
not a parameter's). -/
def localSlot (g : Cfg.Unit) : SlotId :=
  ((g.funcs.head?.map fun f => (f.slots.map (·.id)).filter (· ∉ f.params.map (·.1))).getD []).head?.getD 999

-- The next three check, of the middle end's output: on each path from
-- the entry to a return, its `alloc`s and its stores to the scope's slot
-- (`retTrace`), that each path storing to it then loads from it (the
-- `return` of the variable, `storedThenLoaded`), every direct store to and load from a slot that
-- is reachable finds the slot definitely allocated on every path from the
-- entry (`storesAllocated`), the number of nonempty `alloc`s reachable
-- from the entry and on each path to a return (`retAllocs`, with no
-- cycle reachable from the entry, `acyclic`, so those paths are all the
-- walks), and the checker's verdict. So a store or load whose allocation is lost,
-- placed after it, freed before it, or bypassed fails the test (the
-- check itself is about freshness, and would accept it). Which dispatch
-- value reaches which store is linearisation's correctness
-- (`Linearise.correct`), proved, and not checked here.
-- A `goto` into a scope with a slot: exactly one path to a return, with
-- one `alloc` and the store of 7 (before it: `storesAllocated`); the
-- fixture does not fix the block the `alloc` is in.
#guard let g := mid "int f(void) { goto L; { int x; L: x = 7; return x; } }\n"
  g.funcs.length == 1 && acyclic g && allocCount g == 1 && retTrace g (localSlot g) == [(1, [some 7])] &&
    storesAllocated g && storedThenLoaded g (localSlot g) && SlotDisc.check g
-- A `switch` dispatching into the scope of a slot at the switch body's
-- top level (two `alloc`s, one on each dispatch path), both arms storing
-- to it: each path to a return stores exactly one of 7 and 8 to it, and
-- each value is stored on some path.
#guard let g := mid "int s(int x) { switch (x) { int y; case 1: y = 7; return y; default: y = 8; return y; } return 1; }\n"
  g.funcs.length == 1 && acyclic g && allocCount g == 2 &&
    (retTrace g (localSlot g)).all (fun p => p == (1, [some 7]) || p == (1, [some 8])) &&
    (retTrace g (localSlot g)).contains (1, [some 7]) && (retTrace g (localSlot g)).contains (1, [some 8]) &&
    storesAllocated g && storedThenLoaded g (localSlot g) && SlotDisc.check g
-- In a nested compound statement (one `alloc`, on `case 1`'s dispatch;
-- `case 0` returns before the compound): exactly three paths to a
-- return, one through the scope (one `alloc`, storing 7) and two outside
-- it (`case 0` and `default`: no `alloc`, no store to the slot).
#guard let g := mid ("int s(int x) { switch (x) { case 0: return 2; { int y; case 1: y = 7; return y; } " ++
    "default: return 0; } return 1; }\n")
  g.funcs.length == 1 && acyclic g && allocCount g == 1 &&
    (retTrace g (localSlot g)).length == 3 && (retTrace g (localSlot g)).count (1, [some 7]) == 1 &&
    (retTrace g (localSlot g)).count (0, []) == 2 &&
    storesAllocated g && storedThenLoaded g (localSlot g) && SlotDisc.check g
-- `storesAllocated` rejects a store whose block is reached from a block
-- that does not allocate the slot (the allocation misplaced), a store
-- before the allocation in its block, and a predecessor that allocates
-- and frees the slot before the edge; it accepts the allocation on the
-- edge's source and in the block before the store.
def st1 : Inst := .op (.store (.slot 1) (Expr.const (w := .b32) (s := true) 7) 4)
#guard !storesAllocated (unitOf (fn [] [(0, ⟨[], [], jmp 1⟩), (2, ⟨[], [.alloc [1]], .ret none⟩),
  (1, ⟨[], [st1], .ret none⟩)]))
#guard !storesAllocated (unitOf (fn [] [(0, ⟨[], [st1, .alloc [1]], .ret none⟩)]))
#guard !storesAllocated (unitOf (fn [] [(0, ⟨[], [.alloc [1], .free [1]], jmp 1⟩), (1, ⟨[], [st1], .ret none⟩)]))
#guard storesAllocated (unitOf (fn [] [(0, ⟨[], [.alloc [1]], jmp 1⟩), (1, ⟨[], [st1], .ret none⟩)]))
#guard storesAllocated (unitOf (fn [] [(0, ⟨[], [.alloc [1], st1], .ret none⟩)]))
-- Over several blocks: an allocation, an empty jump block, then the store
-- (accepted); an entry that stores at once, whose only allocating
-- predecessor is unreachable (rejected).
#guard storesAllocated (unitOf (fn [] [(0, ⟨[], [.alloc [1]], jmp 1⟩), (1, ⟨[], [], jmp 2⟩), (2, ⟨[], [st1], .ret none⟩)]))
#guard !storesAllocated (unitOf (fn [] [(0, ⟨[], [st1], .ret none⟩), (5, ⟨[], [.alloc [1]], jmp 0⟩)]))
-- An unreachable predecessor that frees the slot does not count: an
-- allocation in the entry, then the store (accepted).
#guard storesAllocated (unitOf (fn [] [(0, ⟨[], [.alloc [1]], jmp 1⟩), (1, ⟨[], [st1], .ret none⟩),
  (5, ⟨[], [.free [1]], jmp 1⟩)]))
-- A join: allocated on one arm only, so not definitely allocated after
-- the join (rejected); on both arms (accepted).
#guard !storesAllocated (unitOf (fn [] [(0, ⟨[], [], .branch (Expr.const (w := .b32) (s := true) 1) ⟨1, []⟩ ⟨2, []⟩⟩),
  (1, ⟨[], [.alloc [1]], jmp 3⟩), (2, ⟨[], [], jmp 3⟩), (3, ⟨[], [st1], .ret none⟩)]))
#guard storesAllocated (unitOf (fn [] [(0, ⟨[], [], .branch (Expr.const (w := .b32) (s := true) 1) ⟨1, []⟩ ⟨2, []⟩⟩),
  (1, ⟨[], [.alloc [1]], jmp 3⟩), (2, ⟨[], [.alloc [1]], jmp 3⟩), (3, ⟨[], [st1], .ret none⟩)]))
-- A loop back to the entry that frees a parameter's slot: the entry's
-- set is the intersection with the back edge's, so the store is rejected.
#guard !storesAllocated (unitOf (fn [(1, .cint)] [(0, ⟨[], [st1], jmp 1⟩), (1, ⟨[], [.free [1]], jmp 0⟩)]))
-- A load after the slot is freed (rejected).
#guard !storesAllocated (unitOf (fn [] [(0, ⟨[], [.alloc [1], st1, .free [1],
  .op (.load (t := .cint) ⟨0⟩ (.slot 1) 4 .plain)], .ret none⟩)]))

/-! ### SSA's synthetic entry -/

/-- A loop back to the entry, with a bound parameter: SSA construction
adds a fresh entry block (`Ssa.pre`). -/
def loopFn : Cfg.Func :=
  fn [(0, .cint)] [(0, ⟨[], [], .branch (Expr.const (w := .b32) (s := true) 1) ⟨0, []⟩ ⟨1, []⟩⟩), (1, ⟨[], [], .ret none⟩)]

#guard let g := Ssa.func loopFn
  Ssa.ok loopFn && !(loopFn.blocks.map (·.1)).contains g.entry && g.blocks.length == 3 &&
    ((g.blocks.lookup g.entry).map fun b => b.term.edges.map (·.target)) == some [loopFn.entry] &&
    g.params.map (·.1) == loopFn.params.map (·.1) &&
    (infer g g.entry).contains 0 && (infer g loopFn.entry).contains 0 &&
    SlotDisc.check (unitOf loopFn) && SlotDisc.check (ssa (unitOf loopFn))

/-! ### Annotations checked directly -/

-- The discipline is an inclusion: the entry's set may hold more than the
-- parameters, and a successor's set more than the set reaching it.
#guard funcOk (fn [] [(0, ⟨[], [], .ret none⟩)]) (fun _ => [1])
#guard funcOk (fn [] [(0, ⟨[], [], jmp 1⟩), (1, ⟨[], [], .ret none⟩)]) (fun l => if l = 1 then [1] else [])
-- Not an equality the other way: a successor's set may not miss a slot
-- reaching it.
#guard !funcOk (fn [] [(0, ⟨[], [.alloc [1]], jmp 1⟩), (1, ⟨[], [], .ret none⟩)]) (fun _ => [])
-- `free` needs no membership: freeing a slot not yet allocated is accepted.
#guard SlotDisc.check (unitOf (fn [] [(0, ⟨[], [.free [1]], .ret none⟩)]))
-- An annotation may name an identifier no slot declares (`fn` declares
-- 0 and 1).
#guard funcOk (fn [] [(0, ⟨[], [], .ret none⟩)]) (fun _ => [99])
-- Annotations are sets: an entry annotated `[1, 1]` frees slot 1 and
-- allocates it again.
#guard funcOk (fn [] [(0, ⟨[], [.free [1], .alloc [1]], .ret none⟩)]) (fun _ => [1, 1])
-- `free` removes only the named slots: slot 1 stays live after
-- `free [0]`, so allocating it again is rejected.
#guard !SlotDisc.check (unitOf (fn [] [(0, ⟨[], [.alloc [0, 1], .free [0], .alloc [1]], .ret none⟩)]))
#guard SlotDisc.check (unitOf (fn [] [(0, ⟨[], [.alloc [0, 1], .free [0], .alloc [0]], .ret none⟩)]))
-- Edge consistency from an unreachable predecessor: block 5 reaches
-- block 2 with slot 1 live, and block 2 allocates it.
#guard !SlotDisc.check (unitOf (fn [] [(0, ⟨[], [], jmp 2⟩), (2, ⟨[], [.alloc [1], .free [1]], .ret none⟩),
  (5, ⟨[], [.alloc [1]], jmp 2⟩)]))
-- A join the inference fails on, though a discipline exists: block 1
-- reaches block 3 first with the empty set, and block 2 later with slot
-- 1, so the inferred set of block 3 misses it; annotating block 3 with
-- slot 1 is a discipline (it only returns).
def joinFn : Cfg.Func :=
  fn [] [(0, ⟨[], [], .branch (Expr.const (w := .b32) (s := true) 1) ⟨1, []⟩ ⟨2, []⟩⟩),
    (1, ⟨[], [], jmp 3⟩), (2, ⟨[], [.alloc [1]], jmp 3⟩), (3, ⟨[], [], .ret none⟩)]
#guard !SlotDisc.check (unitOf joinFn) && funcOk joinFn (fun l => if l = 3 then [1] else [])
-- Without block 5, accepted.
#guard SlotDisc.check (unitOf (fn [] [(0, ⟨[], [], jmp 2⟩), (2, ⟨[], [.alloc [1], .free [1]], .ret none⟩)]))

end VerifiedCC.Compile.Opt.SlotsTests
