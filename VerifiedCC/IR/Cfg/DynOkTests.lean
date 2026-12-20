/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Prune
import VerifiedCC.Compile.Pipeline
import VerifiedCC.IR.Lc.LowerTests
import VerifiedCC.Proof.Opt.Pass

/-!
# Tests of `Cfg.DynOk`'s checker and of the prune

Milestone 9, docs/design/VLA.md sections 4.3 and 10 (PR 1's row), on
hand-built functions:

* `Cfg.Ok`'s declaration facts (`checkFunc`), the declaration boundary:
  a `dynAlloc` or a `free` of an undeclared slot, a dynamic slot
  declared twice, and `dynAlloc unknown; ret []` with no dynamic slots
  (which `DynOk.check` alone accepts: with `dyns = []` the site count
  is vacuous; with `dyns = [2]` instead, the missing site of 2 fails it
  independently), are rejected;
* the decision's `FuncOk` premise: a jump to a label with no block,
  after a `dynAlloc`, satisfies `Cfg.DynOk` (`dangling_dynOk`) and is
  rejected by the checker, and by `checkFunc`;
* the checker (`DynOk.check`) on well-formed functions: the order of
  `free` and of a return's `first` (a top segment of the stack, top
  first), `alloca` only at an empty stack, one site per slot, uses only
  while live (the size of a `dynAlloc` checked without its own slot),
  and one stack per block at every edge into it;
* a dynamic function with an unreachable block is rejected before the
  prune and accepted after it, and a static one is accepted unpruned;
* the prune keeps a declaration a kept block names (by an allocation,
  a return's `first` or a slot expression alone), drops one no kept
  block names, keeps the kept blocks' position entries and the table
  aligned, and records an import witness, once, for each (symbol, kind)
  pair, a direct call or an address, that only removed blocks refer to,
  no kept block of the unit refers to, and the unit does not define.

The pipeline's static example (`return; dead: side();`) is in
`Compile/PipelineTests.lean`.
-/

namespace VerifiedCC.IR.Cfg.DynOkTests

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile

def slot (i : Nat) : SlotDecl := { id := i, size := 8, align := 8, volatile := [] }

/-- A size of 8. -/
def n8 : Expr .size := .const 8

/-- A temporary of the size type. -/
def tsz (i : Nat) : Temp .size := ⟨i⟩

/-- A function with static slot 0, the dynamic slots `dyns`, and the
blocks `blocks` (entry 0). -/
def fn (dyns : List SlotId) (blocks : List (Label × Block)) : Func :=
  { name := { name := "t" }, sig := { params := [], ret := none }, slots := [slot 0],
    dyns := dyns.map fun s => { id := s }, params := [], entry := 0, blocks := blocks }

def ret (first : List SlotId := []) : Term := .ret none first
def jmp (l : Label) : Term := .jump ⟨l, []⟩

/-- A single-block function returning with `first`. -/
def one (dyns : List SlotId) (body : List Inst) (first : List SlotId := []) : Func :=
  fn dyns [(0, ⟨[], body, ret first⟩)]

/-- Well formed (`Cfg.Ok`'s facts) and accepted by the checker. -/
def accepts (f : Func) : Bool := checkFunc f && DynOk.check f

/-- Well formed and rejected by the checker. -/
def rejects (f : Func) : Bool := checkFunc f && !DynOk.check f

/-! ### `Cfg.Ok`'s declaration facts -/

-- A `dynAlloc` of a slot that is not declared dynamic, where another
-- slot is (the case with no dynamic slots is below).
#guard !checkFunc (one [2] [.dynAlloc 1 n8]) && checkFunc (one [2] [.dynAlloc 2 n8])
-- A `free` of a slot declared neither way.
#guard !checkFunc (one [] [.free [5]])
-- `dynAlloc unknown; ret []` with no dynamic slots: the checker alone
-- accepts it (one site per declared slot holds vacuously), and so does
-- `Cfg.DynOk`; `Cfg.Ok` rejects the undeclared operand (the declaration
-- boundary).
#guard !checkFunc (one [] [.dynAlloc 1 n8]) && DynOk.check (one [] [.dynAlloc 1 n8])

-- The decision's `FuncOk` premise: `dynAlloc 1; jump 5` with no block 5.
-- `Cfg.DynOk` holds (the stack map gives the missing label `[1]`, and
-- no block there is constrained), while the checker, reading a label it
-- never recorded as `[]`, rejects; `checkFunc` rejects the edge.
def dangling : Func := fn [1] [(0, ⟨[], [.dynAlloc 1 n8], jmp 5⟩)]

theorem dangling_dynOk : DynOk dangling := by
  refine .inr ⟨?_, fun l => if l = 0 then [] else [1], rfl, ?_⟩
  · intro s hs
    simp only [dangling, fn, Func.dynIds, List.map, List.mem_singleton] at hs
    subst hs
    rfl
  · intro l b hb _
    simp only [Func.block, dangling, fn, List.lookup] at hb
    split at hb
    · cases hb
      rename_i h
      simp only [beq_iff_eq] at h
      subst h
      rfl
    · cases hb

#guard !checkFunc dangling && !DynOk.check dangling
-- A return freeing first a slot that is not dynamic, and an `alloc` of a
-- dynamic slot, and a dynamic slot with a static slot's identifier.
#guard !checkFunc (one [] [] [0])
#guard !checkFunc (one [1] [.alloc [1], .free [1]])
#guard !checkFunc (one [0] [])
-- Two declarations of one dynamic slot, which no static slot shares.
#guard !checkFunc (one [1, 1] [.dynAlloc 1 n8]) && checkFunc (one [1] [.dynAlloc 1 n8])
-- Declared, allocated and freed: well formed.
#guard checkFunc (one [1] [.dynAlloc 1 n8, .free [1]])

/-! ### The checker -/

-- A function with no dynamic form is accepted by the fast path.
#guard accepts (one [] [.alloc [0], .free [0]])

-- A non-LIFO free: the first-allocated slot freed first, alone (no later
-- `free` to reject instead), and the top slot freed alone; then both, in
-- order.
#guard rejects (one [1, 2] [.dynAlloc 1 n8, .dynAlloc 2 n8, .free [1]])
#guard accepts (one [1, 2] [.dynAlloc 1 n8, .dynAlloc 2 n8, .free [2]])
#guard accepts (one [1, 2] [.dynAlloc 1 n8, .dynAlloc 2 n8, .free [2], .free [1]])
-- Two slots freed together in the wrong order (`freeAll` stamps each
-- death), and in the right one.
#guard rejects (one [1, 2] [.dynAlloc 1 n8, .dynAlloc 2 n8, .free [1, 2]])
-- A dynamic slot named twice, in a `free` and in a return's `first`,
-- with the stack `[1]`: not a top segment; once, accepted.
#guard !DynOk.check (one [1] [.dynAlloc 1 n8, .free [1, 1]]) && accepts (one [1] [.dynAlloc 1 n8, .free [1]])
#guard !DynOk.check (one [1] [.dynAlloc 1 n8] [1, 1]) && accepts (one [1] [.dynAlloc 1 n8] [1])
#guard accepts (one [1, 2] [.dynAlloc 1 n8, .dynAlloc 2 n8, .free [2, 1]])
-- A `free` of static slots names no dynamic one: mixed with a dynamic
-- one, and alone above a live dynamic slot.
#guard accepts (one [1] [.alloc [0], .dynAlloc 1 n8, .free [1, 0]])
#guard accepts (one [1] [.alloc [0], .dynAlloc 1 n8, .free [0], .free [1]])
-- A static slot between dynamic ones: `free [2, 0, 1]` at the stack
-- `[2, 1]` pops both, so the `alloca` after it finds the empty stack.
#guard accepts (one [1, 2] [.alloc [0], .dynAlloc 1 n8, .dynAlloc 2 n8, .free [2, 0, 1], .alloca ⟨7⟩ n8])

-- An `alloca` under a live slot, and at the empty stack.
#guard rejects (one [1] [.dynAlloc 1 n8, .alloca ⟨7⟩ n8, .free [1]])
#guard accepts (one [1] [.alloca ⟨7⟩ n8, .dynAlloc 1 n8, .free [1]])
-- The empty stack reached by freeing the slot: the rule is per point.
#guard accepts (one [1] [.dynAlloc 1 n8, .free [1], .alloca ⟨7⟩ n8])

-- Two sites of one slot.
#guard rejects (one [1] [.dynAlloc 1 n8, .free [1], .dynAlloc 1 n8, .free [1]])
-- A declared slot with no site.
#guard rejects (one [1] [])

-- A use before the allocation, and after the free.
#guard rejects (one [1] [.op (.ptrToInt (tsz 3) (.slot 1)), .dynAlloc 1 n8, .free [1]])
#guard rejects (one [1] [.dynAlloc 1 n8, .free [1], .op (.ptrToInt (tsz 3) (.slot 1))])
#guard accepts (one [1] [.dynAlloc 1 n8, .op (.ptrToInt (tsz 3) (.slot 1)), .free [1]])
-- A static slot is used freely.
#guard accepts (one [1] [.alloc [0], .op (.ptrToInt (tsz 3) (.slot 0)), .dynAlloc 1 n8, .free [1, 0]])

-- The size computed from its own slot, through `ptrToInt` or a load from
-- `Expr.slot s`: an `Expr .size` names no slot, so the instruction that
-- computes it uses the slot before its allocation.
#guard rejects (one [1] [.op (.ptrToInt (tsz 3) (.slot 1)), .dynAlloc 1 (.temp (tsz 3)), .free [1]])
#guard rejects (one [1] [.op (.load (tsz 3) (.slot 1) 8 .plain), .dynAlloc 1 (.temp (tsz 3)), .free [1]])
-- An integer saved from the live slot's address, after its free,
-- carried into the next trip's size: accepted (only the direct use of
-- `Expr.slot s` is checked, and here it runs while `s` is live).
-- (The entry sets the first size; each trip's size is the saved address
-- reduced to `(a & 15) + 1`, so every allocation is small.)
#guard accepts (fn [1] [(0, ⟨[], [.op (.set (tsz 3) n8)], jmp 1⟩),
  (1, ⟨[], [.dynAlloc 1 (.temp (tsz 3)), .op (.ptrToInt (tsz 3) (.slot 1)), .free [1],
    .op (.set (tsz 3) (.bin .add (.bin .and (.temp (tsz 3)) (.const 15)) (.const 1)))], jmp 1⟩)])
-- From another live slot's address: accepted.
-- (The size is stored into slot 2 first, so the load reads an integer.)
#guard accepts (one [1, 2] [.dynAlloc 2 n8, .op (.store (.slot 2) n8 8), .op (.load (tsz 3) (.slot 2) 8 .plain),
  .dynAlloc 1 (.temp (tsz 3)), .free [1], .free [2]])

-- The entry block `free [s]; dynAlloc s; jump entry`: the `free` finds
-- the empty stack (and the back edge another stack than the entry's).
#guard rejects (fn [1] [(0, ⟨[], [.free [1], .dynAlloc 1 n8], jmp 0⟩)])
-- With a matching `free` before the jump, the back edge brings the
-- entry's `[]`, so the first `free` alone rejects; without it, accepted.
#guard rejects (fn [1] [(0, ⟨[], [.free [1], .dynAlloc 1 n8, .free [1]], jmp 0⟩)])
#guard accepts (fn [1] [(0, ⟨[], [.dynAlloc 1 n8, .free [1]], jmp 0⟩)])
-- A back edge with another stack than the loop header's, and the loop
-- that frees on each trip.
#guard rejects (fn [1] [(0, ⟨[], [], jmp 1⟩), (1, ⟨[], [.dynAlloc 1 n8], jmp 1⟩)])
#guard accepts (fn [1] [(0, ⟨[], [], jmp 1⟩), (1, ⟨[], [.dynAlloc 1 n8, .free [1]], jmp 1⟩)])
-- A join whose edges bring stacks of one depth but different slots
-- (`[1]` and `[2]`, each slot at its one site): stack equality, not depth.
#guard rejects (fn [1, 2] [(0, ⟨[], [], .branch (.const 1 : Expr .cint) ⟨1, []⟩ ⟨2, []⟩⟩),
  (1, ⟨[], [.dynAlloc 1 n8], jmp 3⟩), (2, ⟨[], [.dynAlloc 2 n8], jmp 3⟩), (3, ⟨[], [], ret⟩)])
-- A join whose edges bring different stacks.
#guard rejects (fn [1] [(0, ⟨[], [.dynAlloc 1 n8], .branch (.const 1 : Expr .cint) ⟨1, []⟩ ⟨2, []⟩⟩),
  (1, ⟨[], [.free [1]], jmp 2⟩), (2, ⟨[], [], ret⟩)])
#guard accepts (fn [1] [(0, ⟨[], [.dynAlloc 1 n8], .branch (.const 1 : Expr .cint) ⟨1, []⟩ ⟨2, []⟩⟩),
  (1, ⟨[], [], jmp 2⟩), (2, ⟨[], [], ret [1]⟩)])
-- A terminator's operands are checked at its stack: a jump's argument,
-- a returned value, and an argument of a branch's second edge only.
#guard rejects (fn [1] [(0, ⟨[], [.dynAlloc 1 n8, .free [1]], .jump ⟨1, [⟨.ptr, .slot 1⟩]⟩⟩),
  (1, ⟨[⟨.ptr, ⟨4⟩⟩], [], ret⟩)])
-- (The two return fixtures return a pointer from a function of pointer
-- result, so that the accepted one passes the pipeline's `progExtra` too.)
def retsPtr (f : Func) : Func := { f with sig := { params := [], ret := some .ptr } }

#guard rejects (retsPtr (fn [1] [(0, ⟨[], [.dynAlloc 1 n8, .free [1]], .ret (some ⟨.ptr, .slot 1⟩) []⟩)]))
-- A returned value naming the slot its `first` frees: used before the
-- free.
def retFirst : Func := retsPtr (fn [1] [(0, ⟨[], [.dynAlloc 1 n8], .ret (some ⟨.ptr, .slot 1⟩) [1]⟩)])

#guard accepts retFirst &&
  progExtra { target := "", globals := [], decls := [], funcs := [retFirst] }
def branchSecond (stale : Bool) : Func :=
  fn [1] [(0, ⟨[], [.dynAlloc 1 n8, .free [1]],
      .branch (.const 1 : Expr .cint) ⟨1, []⟩ ⟨2, [⟨.ptr, if stale then .slot 1 else .slot 0⟩]⟩⟩),
    (1, ⟨[], [], ret⟩), (2, ⟨[⟨.ptr, ⟨4⟩⟩], [], ret⟩)]
#guard rejects (branchSecond true) && accepts (branchSecond false)

-- A return's `first` with the live stack [inner, outer] (outer
-- allocated first): [outer] and [outer, inner] are not top segments, a
-- freed slot is not on the stack; [inner], [inner, outer] and [] are.
def outerInner (first : List SlotId) : Func :=
  one [1, 2, 3] [.dynAlloc 3 n8, .free [3], .dynAlloc 1 n8, .dynAlloc 2 n8] first

#guard rejects (outerInner [1])
#guard rejects (outerInner [1, 2])
#guard rejects (outerInner [3])
#guard accepts (outerInner [2])
#guard accepts (outerInner [2, 1])
#guard accepts (outerInner [])

/-! ### Pruning before the check -/

-- A valid `alloca` then a return, and an unreachable return block: it
-- satisfies `Cfg.DynOk` (every stack empty; the unreachable block is
-- unconstrained, `unreached_dynOk`), but the checker, outside its
-- decision's premise `AllReach`, rejects it unpruned
-- (`DynOk.check_unreached`) and accepts it pruned; a static function
-- with the same unreachable block is accepted unpruned.
def unreached : Func := fn [] [(0, ⟨[], [.alloca ⟨7⟩ n8], ret⟩), (1, ⟨[], [], ret⟩)]
def unreachedStatic : Func := fn [] [(0, ⟨[], [], ret⟩), (1, ⟨[], [], ret⟩)]

#guard rejects unreached
#guard accepts (pruneFunc unreached) && (pruneFunc unreached).blocks.length == 1
#guard accepts unreachedStatic && (pruneFunc unreachedStatic).blocks.length == 2

/-- The unpruned `unreached` satisfies `Cfg.DynOk`, which the checker
rejects: the rejection is of an input outside the decision's premise. -/
theorem unreached_dynOk : DynOk unreached := by
  refine .inr ⟨fun s hs => by simp [unreached, fn, Func.dynIds] at hs, fun _ => [], rfl, ?_⟩
  intro l b hb _
  simp only [Func.block, unreached, fn, List.lookup] at hb
  split at hb
  · cases hb; rfl
  · split at hb
    · cases hb; rfl
    · cases hb

-- The two rules' scopes. The stack rules are over the reachable blocks
-- only: an unreachable block `alloca; free [1]` (which no stack makes
-- well formed: `alloca` needs the empty stack, then `free [1]` finds it
-- empty) leaves `Cfg.DynOk` true (`deadStack_dynOk`). The site count is
-- over every block: an unreachable second `dynAlloc 1` breaks it, and
-- the prune, which removes it, makes the function accepted.
def deadStack : Func :=
  fn [1] [(0, ⟨[], [.dynAlloc 1 n8, .free [1]], ret⟩), (1, ⟨[], [.alloca ⟨7⟩ n8, .free [1]], ret⟩)]

theorem deadStack_entry {ls : List Label} {l : Label} (h : Path deadStack deadStack.entry ls l) : l = 0 := by
  induction h with
  | refl => rfl
  | step _ hs ih =>
    subst ih
    obtain ⟨b, hb, e, he, -⟩ := hs
    simp only [Func.block, deadStack, fn, List.lookup] at hb
    cases hb
    simp [Term.edges, ret] at he

theorem deadStack_dynOk : DynOk deadStack := by
  refine .inr ⟨?_, fun _ => [], rfl, ?_⟩
  · intro s hs
    simp only [deadStack, fn, Func.dynIds, List.map, List.mem_singleton] at hs
    subst hs
    rfl
  · rintro l b hb ⟨ls, hp⟩
    obtain rfl := deadStack_entry hp
    simp [Func.block, deadStack, fn] at hb
    subst hb
    rfl

#guard checkFunc deadStack && !DynOk.check deadStack && accepts (pruneFunc deadStack)
#guard [[], [1]].all fun S => !DynOk.blockOk deadStack.isDynSlot deadStack.name (fun _ => S) S
  ⟨[], [.alloca ⟨7⟩ n8, .free [1]], ret⟩

def deadSecondSite : Func :=
  fn [1] [(0, ⟨[], [.dynAlloc 1 n8, .free [1]], ret⟩), (1, ⟨[], [.dynAlloc 1 n8], ret⟩)]

theorem deadSecondSite_not : ¬ DynOk deadSecondSite := by
  rintro (h | ⟨h, -⟩)
  · cases h
  · have := h 1 (by simp [deadSecondSite, fn, Func.dynIds])
    cases this

#guard checkFunc deadSecondSite && !DynOk.oneSiteB deadSecondSite && !DynOk.check deadSecondSite
#guard DynOk.oneSiteB (pruneFunc deadSecondSite) && accepts (pruneFunc deadSecondSite)

-- A declaration is kept when a kept `free [s]` names it although its only
-- site was pruned, so the checker rejects the missing site.
def deadSite : Func := fn [1] [(0, ⟨[], [.free [1]], ret⟩), (1, ⟨[], [.dynAlloc 1 n8], ret⟩)]

#guard checkFunc deadSite && checkFunc (pruneFunc deadSite)
#guard (pruneFunc deadSite).dynIds == [1] && (pruneFunc deadSite).blocks.length == 1
#guard !DynOk.check (pruneFunc deadSite) && !DynOk.oneSiteB (pruneFunc deadSite)

-- A declaration no kept block names is dropped.
def deadDecl : Func :=
  fn [1, 2] [(0, ⟨[], [.dynAlloc 1 n8, .free [1]], ret⟩), (1, ⟨[], [.dynAlloc 2 n8, .free [2]], ret⟩)]

#guard (pruneFunc deadDecl).dynIds == [1] && accepts (pruneFunc deadDecl)
-- A kept allocation with no `free` names its slot alone.
def keptSite : Func :=
  fn [1, 2] [(0, ⟨[], [.dynAlloc 1 n8], ret⟩), (1, ⟨[], [.dynAlloc 2 n8], ret⟩)]

#guard (pruneFunc keptSite).dynIds == [1] && accepts (pruneFunc keptSite)
-- A kept return's `first`, and a kept slot expression, as the only
-- names of a slot whose site was pruned: the declaration is kept, the
-- unit stays well formed, and the checker rejects the missing site.
def firstOnly : Func := fn [1] [(0, ⟨[], [], ret [1]⟩), (1, ⟨[], [.dynAlloc 1 n8], ret⟩)]
def exprOnly : Func :=
  fn [1] [(0, ⟨[], [.op (.ptrToInt (tsz 3) (.slot 1))], ret⟩), (1, ⟨[], [.dynAlloc 1 n8], ret⟩)]

#guard [firstOnly, exprOnly].all fun f =>
  checkFunc f && (pruneFunc f).dynIds == [1] && (pruneFunc f).blocks.length == 1 &&
    checkFunc (pruneFunc f) && !DynOk.check (pruneFunc f) && !DynOk.oneSiteB (pruneFunc f)

-- A kept terminator's expression as the only name: a returned value, and
-- a jump argument.
def retOnly : Func :=
  retsPtr (fn [1] [(0, ⟨[], [], .ret (some ⟨.ptr, .slot 1⟩) []⟩), (1, ⟨[], [.dynAlloc 1 n8], ret⟩)])
def argOnly : Func :=
  fn [1] [(0, ⟨[], [], .jump ⟨2, [⟨.ptr, .slot 1⟩]⟩⟩), (2, ⟨[⟨.ptr, ⟨4⟩⟩], [], ret⟩), (1, ⟨[], [.dynAlloc 1 n8], ret⟩)]

#guard [retOnly, argOnly].all fun f =>
  checkFunc f && (pruneFunc f).dynIds == [1] && (pruneFunc f).blocks.length + 1 == f.blocks.length &&
    checkFunc (pruneFunc f) && !DynOk.check (pruneFunc f) && !DynOk.oneSiteB (pruneFunc f)

-- Reachable blocks other than the entry are kept: both successors of a
-- branch, and not a block no edge reaches.
def branchy : Func :=
  fn [] [(0, ⟨[], [.alloca ⟨7⟩ n8], .branch (.const 1 : Expr .cint) ⟨1, []⟩ ⟨2, []⟩⟩),
    (1, ⟨[], [], ret⟩), (2, ⟨[], [], ret⟩), (3, ⟨[], [], ret⟩)]

#guard (pruneFunc branchy).blocks.map (·.1) == [0, 1, 2] && accepts (pruneFunc branchy) && rejects branchy

/-! ### Positions -/

/-- The lowering's first function after linearisation (a function with
no blocks if it does not lower). -/
def linFirst (src : String) : Func :=
  match VerifiedCC.IR.Lc.LowerTests.parse src with
  | .ok p => match lower p with
    | .ok lc => ((linearise lc).funcs.head?).getD (fn [] [])
    | .error _ => fn [] []
  | .error _ => fn [] []

/-- A function whose labelled block after a `return` linearisation keeps
(its label could be a `goto`'s target), with a dynamic slot declared so
that the prune applies. -/
def deadLabel : Func :=
  let f := linFirst "int f(int x) { return x; dead: x = x + 1; return x; }\n"
  { f with dyns := [{ id := 99 }] }

#guard deadLabel.blocks.length ≥ 2 && deadLabel.posAligned && !deadLabel.pos.isEmpty
#guard (pruneFunc deadLabel).blocks.length < deadLabel.blocks.length
#guard (pruneFunc deadLabel).pos.length < deadLabel.pos.length
#guard (pruneFunc deadLabel).posAligned
-- The kept blocks keep their entries, unchanged, and at least one is
-- positioned; the removed blocks' entries are gone.
#guard !(pruneFunc deadLabel).pos.isEmpty &&
  (pruneFunc deadLabel).pos == deadLabel.pos.filter fun lp => (pruneFunc deadLabel).blocks.any (·.1 == lp.1)
#guard deadLabel.pos.any fun lp => !(pruneFunc deadLabel).blocks.any (·.1 == lp.1)
-- The dynamic slot no block names is dropped.
#guard (pruneFunc deadLabel).dyns.isEmpty

/-! ### Import witnesses -/

def side : SymRef := { name := "side" }
def callSide : Inst := .op (.call none (.direct side) { params := [], ret := none } [])

def unitOf (fs : List Func) : Cfg.Unit := { target := "", globals := [], decls := [], funcs := fs }

/-- A dynamic function whose unreachable block calls `side`, and whose
entry block calls `side` too when `kept`. -/
def callsDead (kept : Bool) : Func :=
  fn [] [(0, ⟨[], (if kept then [callSide] else []) ++ [.alloca ⟨7⟩ n8], ret⟩), (1, ⟨[], [callSide], ret⟩)]

-- A call only a pruned block made, to a symbol the unit does not define:
-- recorded.
#guard (prune (unitOf [callsDead false])).imports == [(side, .call)]
-- The call is also made by a kept block: no witness.
#guard (prune (unitOf [callsDead true])).imports == []
-- The unit defines the symbol: no witness.
#guard (prune (unitOf [callsDead false, { fn [] [(0, ⟨[], [], ret⟩)] with name := side }])).imports == []
-- Witnesses already recorded are not repeated, nor a pair that several
-- removed references name.
#guard (prune { unitOf [callsDead false] with imports := [(side, .call)] }).imports == [(side, .call)]
-- The plan does not skip a pair because it is in the field: with both a
-- recorded witness and a block calling `side`, it names that call's
-- site, the first (block 0, position 0).
#guard (Opt.planOf { unitOf [callsDead true] with imports := [(side, .call)] }).any fun w =>
  w.sym == side && w.call && w.label == 0 && w.index == 0
#guard (prune (unitOf [fn [] [(0, ⟨[], [.alloca ⟨7⟩ n8], ret⟩), (1, ⟨[], [callSide, callSide], ret⟩)]])).imports ==
  [(side, .call)]

-- A removed call and a removed address of one symbol, each twice: two
-- pairs, each recorded once (the kind is part of the key).
#guard (prune (unitOf [fn [] [(0, ⟨[], [.alloca ⟨7⟩ n8], ret⟩),
    (1, ⟨[], [callSide, .op (.ptrToInt (tsz 3) (.sym side)), callSide, .op (.ptrToInt (tsz 3) (.sym side))], ret⟩)]])).imports ==
  [(side, .call), (side, .addr)]

-- Address witnesses: the symbol's address taken only in a removed block.
def addrOf (g : SymRef) : Inst := .op (.ptrToInt (tsz 3) (.sym g))
def addrDead (g : SymRef) : Func := fn [] [(0, ⟨[], [.alloca ⟨7⟩ n8], ret⟩), (1, ⟨[], [addrOf g], ret⟩)]

#guard (prune (unitOf [addrDead side])).imports == [(side, .addr)]
-- A kept address reference in another function does not stand for a
-- removed direct call (the kind is part of the pair), and is seen
-- across the unit: only the call is a witness.
def addrKept : Func := { fn [] [(0, ⟨[], [addrOf side], ret⟩)] with name := { name := "k" } }

#guard (prune (unitOf [callsDead false, addrKept])).imports == [(side, .call)]
#guard (prune (unitOf [addrKept, addrDead side])).imports == []
-- The converse: a kept call in another function does not stand for a
-- removed address.
def callKept : Func := { fn [] [(0, ⟨[], [callSide], ret⟩)] with name := { name := "k" } }

#guard (prune (unitOf [callKept, addrDead side])).imports == [(side, .addr)]
-- An object the unit defines, its address taken only in a removed block:
-- no witness; declared but not defined: a witness.
def obj : SymRef := { name := "obj" }
def objGlobal (defined : Bool) : Lc.Global :=
  { name := obj, size := 8, align := 8, readOnly := false, init := if defined then some #[] else none }

#guard (prune { unitOf [addrDead obj] with globals := [objGlobal true] }).imports == []
#guard (prune { unitOf [addrDead obj] with globals := [objGlobal false] }).imports == [(obj, .addr)]
-- A witness-only call through SSA and the schedule's passes (each run by
-- `Pass.apply`, as the pipeline does): the witness is carried, the import
-- rule still finds the call (`foreignCallB`), and the plan has no site
-- of it, since no block makes it.
def throughMiddle : Cfg.Unit := (Opt.runPasses Opt.schedule (ssa (prune (unitOf [callsDead false])))).1

#guard throughMiddle.imports == [(side, .call)] &&
  VerifiedCC.Proof.Opt.foreignCallB throughMiddle side && (Opt.planOf throughMiddle).all (·.sym != side) &&
  !throughMiddle.funcs.any (·.blocks.any (·.2.body.any fun | .op (.call ..) => true | _ => false))
-- A function whose only dynamic form and only call are in a removed
-- block: the first prune makes it static and records the call; SSA, the
-- schedule and the second prune (now the static path) keep the witness.
def deadDyn : Func := fn [] [(0, ⟨[], [], ret⟩), (1, ⟨[], [.alloca ⟨7⟩ n8, callSide], ret⟩)]
def deadDynOut : Cfg.Unit := prune (Opt.runPasses Opt.schedule (ssa (prune (unitOf [deadDyn])))).1

#guard (prune (unitOf [deadDyn])).imports == [(side, .call)] &&
  (prune (unitOf [deadDyn])).funcs.all (fun f => !f.hasDyn && f.blocks.length == 1)
#guard deadDynOut.imports == [(side, .call)] && deadDynOut.funcs.all (fun f => !f.hasDyn && f.blocks.length == 1)
-- An address witness through SSA and a pass that changes the function
-- (constant folding of a kept `2 + 3`): the field is kept, and the
-- import rule still counts the address pair.
def addrFold : Func :=
  fn [] [(0, ⟨[], [.op (.set (⟨5⟩ : Temp .cint) (.bin .add (.const 2) (.const 3))), .alloca ⟨7⟩ n8], ret⟩),
    (1, ⟨[], [addrOf side], ret⟩)]
def addrFoldOut : Cfg.Unit × List (String × Nat × Nat × Nat) :=
  Opt.runPasses Opt.schedule (ssa (prune (unitOf [addrFold])))

#guard (prune (unitOf [addrFold])).imports == [(side, .addr)] && addrFoldOut.1.imports == [(side, .addr)] &&
  addrFoldOut.2 == [("fold", 1, 0, 0)] && decide (VerifiedCC.Proof.Opt.Foreign addrFoldOut.1 (side, .addr))
-- A unit with no dynamic function is returned as it is.
#guard (prune (unitOf [unreachedStatic])).funcs.length == 1 && ((prune (unitOf [unreachedStatic])).funcs.head?.map
  (·.blocks.length)) == some 2 && (prune (unitOf [unreachedStatic])).imports == []

end VerifiedCC.IR.Cfg.DynOkTests
