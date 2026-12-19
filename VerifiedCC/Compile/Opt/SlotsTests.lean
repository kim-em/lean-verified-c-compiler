/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Opt.Slots
import VerifiedCC.Compile.Pipeline
import VerifiedCC.IR.Lc.LowerTests

/-!
# Tests of the slot discipline's checker

docs/design/OPT.md, section 2.2. `SlotDisc.check` accepts the middle
end's output for the lowered programs below (scopes, loops, `goto` into
and out of scopes, `switch` into a scope), and rejects hand-built
functions that allocate a live slot. `linearise_slotDisc` and
`ssa_slotDisc` prove that every `Lc.Ok` unit's middle-end output has a
discipline (`SlotDisc`); that the inference finds one is not proved, and
these tests exercise it on the programs listed. Every test of a lowered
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

def slot (i : Nat) : SlotDecl := { id := i, size := 4, align := 4, volatile := [] }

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

/-! ### More lowered programs -/

/-- The number of `alloc`s of a nonempty scope in `g`. -/
def allocCount (g : Cfg.Unit) : Nat :=
  g.funcs.foldl (fun n f => f.blocks.foldl (fun n lb =>
    n + (lb.2.body.filter fun | .alloc (_ :: _) => true | _ => false).length) n) 0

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

/-- The slots definitely allocated at the start of each reachable block
(a must-analysis from the entry, which starts with the parameter slots:
the intersection, over the reachable predecessors, of the set each ends
with), by `n` rounds from the set of all the function's slots. -/
def mustN (f : Func) (R : List IR.Label) : Nat → List (IR.Label × List SlotId) → List (IR.Label × List SlotId)
  | 0, M => M
  | n + 1, M =>
    let top := f.slots.map (·.id) ++ f.params.map (·.1)
    let get := fun l => (M.lookup l).getD top
    mustN f R n <| R.map fun l =>
      if l = f.entry then (l, f.params.map (·.1))
      else
        let ps := f.blocks.filter fun p => p.1 ∈ R && p.2.term.edges.any (·.target == l)
        (l, ps.foldl (fun acc p => acc.filter (· ∈ bodyAfter (get p.1) p.2.body)) top)

def must (f : Func) : IR.Label → List SlotId :=
  let R := reach f
  let M := mustN f R (f.blocks.length + 1) []
  fun l => (M.lookup l).getD []

/-- Some block of `g` not reachable from the entry ends with a slot
allocated, and the inferred set of each of its successors includes
every slot it ends with. -/
def allocReachesTarget (g : Cfg.Unit) : Bool :=
  g.funcs.any fun f => f.blocks.any fun p =>
    let D := bodyAfter [] p.2.body
    !(reach f).contains p.1 && !D.isEmpty && !p.2.term.edges.isEmpty &&
      p.2.term.edges.all fun e => D.all (· ∈ infer f e.target)

-- An unreachable `goto` into a scope: its target block is reached only
-- from an unreachable predecessor, which allocates the slot; the
-- inference visits the predecessor first, so the target's set has it.
#guard let g := mid "int f(void) { return 0; L1: goto L2; { int x; L2: return 1; } }\n"
  g.funcs.length == 1 && allocReachesTarget g && SlotDisc.check g
-- The seeding rule directly: the target (block 2) comes before its
-- unreachable predecessor (block 5) in the block list. Seeded in that
-- order, block 2 would take the empty set and the edge would fail.
#guard SlotDisc.check (unitOf (fn [] [(0, ⟨[], [], .ret none⟩), (2, ⟨[], [], .ret none⟩),
  (5, ⟨[], [.alloc [1]], jmp 2⟩)]))

/-- The slots `is` stores to directly (`store` to a slot's address). -/
def storeSlots (is : List Inst) : List SlotId := is.filterMap fun | .op (.store (.slot s) _ _) => some s | _ => none

/-- The stores of `is` to a slot (`store` to its address) each find it
in the set, which the instructions before them update in order (`alloc`
adds, `free` removes), from `D`. -/
def liveAtStores (D : List SlotId) : List Inst → Bool
  | [] => true
  | .op (.store (.slot s) _ _) :: is => D.contains s && liveAtStores D is
  | i :: is => liveAtStores (slotsAfter D i) is

/-- **Each reachable store to a slot follows an allocation of it on every
path from the entry**: every reachable block's instructions, in order,
from the slots definitely allocated at its start (`must`), find the slot
allocated at each store. -/
def storesAllocated (g : Cfg.Unit) : Bool :=
  g.funcs.all fun f => (reach f).all fun l =>
    ((f.blocks.lookup l).map fun b => liveAtStores (must f l) b.body).getD true

/-- The values stored to slots in blocks reachable from the entry (as
text), so a test can ask that each of its stores is on a path from the
entry. -/
def reachedStores (g : Cfg.Unit) : List String :=
  g.funcs.flatMap fun f => (reach f).flatMap fun l =>
    ((f.blocks.lookup l).map fun b => b.body.filterMap fun
      | .op (.store (.slot _) v _) => some (reprStr v) | _ => none).getD []

def stored (g : Cfg.Unit) (v : Nat) : Bool :=
  (reachedStores g).any fun r => (toString r).contains s!"0x{(String.mk (List.replicate 7 '0'))}{v}#32"

-- In the next three, the scope is entered only by the jump or the
-- dispatch, and linearisation allocates its slot on each path that enters
-- it: each store to the slot is reachable from the entry (`stored`, by
-- its value) and finds the slot definitely allocated on every path from
-- the entry (`storesAllocated`), and the number of `alloc`s is the number
-- of such paths. So a path that lost, misplaced or bypassed its
-- allocation fails the test (the check itself is about freshness, and
-- would accept it). Which dispatch value reaches which store (`case 1`
-- the store of 7, `default` the store of 8) is not checked here: that is
-- linearisation's correctness (`Linearise.correct`), proved.
-- A `goto` into a scope with a slot: one path (the jump) enters it.
#guard let g := mid "int f(void) { goto L; { int x; L: x = 7; return x; } }\n"
  g.funcs.length == 1 && allocCount g == 1 && stored g 7 && storesAllocated g && SlotDisc.check g
-- A `switch` dispatching into the scope of a slot at the switch body's
-- top level: two paths (`case 1` and `default`) enter it, and each stores
-- to the slot.
#guard let g := mid "int s(int x) { switch (x) { int y; case 1: y = 7; return y; default: y = 8; return y; } return 1; }\n"
  g.funcs.length == 1 && allocCount g == 2 && stored g 7 && stored g 8 && storesAllocated g && SlotDisc.check g
-- In a nested compound statement: one path (`case 1`'s dispatch; `case 0`
-- returns before the compound).
#guard let g := mid ("int s(int x) { switch (x) { case 0: return 2; { int y; case 1: y = 7; return y; } " ++
    "default: return 0; } return 1; }\n")
  g.funcs.length == 1 && allocCount g == 1 && stored g 7 && storesAllocated g && SlotDisc.check g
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

/-! ### SSA's synthetic entry -/

/-- A loop back to the entry, with a bound parameter: SSA construction
adds a fresh entry block (`Ssa.pre`). -/
def loopFn : Cfg.Func :=
  fn [(0, .cint)] [(0, ⟨[], [], .branch (Expr.const (w := .b32) (s := true) 1) ⟨0, []⟩ ⟨1, []⟩⟩), (1, ⟨[], [], .ret none⟩)]

#guard let g := Ssa.func loopFn
  Ssa.ok loopFn && !(loopFn.blocks.map (·.1)).contains g.entry && g.blocks.length == 3 &&
    ((g.blocks.lookup g.entry).map fun b => b.term.edges.map (·.target)) == some [loopFn.entry] &&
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
