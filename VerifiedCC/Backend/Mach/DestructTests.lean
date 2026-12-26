/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.Mach.Destruct
import VerifiedCC.Backend.Mach.LiveTests

/-!
# Tests of the machine-language destruction (`Backend/Mach/Destruct.lean`)

Over the test language `Toy` of `LiveTests`, whose moves are the
one-source operations `d := op(s)` and which has a multiway branch: these
check what destruction outputs for a language other than `Mx` (x86-64's
are `X64/DestructTests.lean`, and `X64/DestructLang.lean` proves x86-64's
destruction is this one at `Mx.lang`).

* a swap on a jump's edge goes through the scratch register, one above
  every register (`swap`), including an unused function parameter
  (`swapParam`) and a terminator's operand (`swapCond`);
* a self-copy is dropped, a copy of one register to another kept, and
  an edge whose copies are all coalesced passes nothing (`self`);
* a branch's edges that need moves get their own blocks, consecutive
  labels above every label (`cond2`);
* a multiway branch's edges likewise, each block's range of labels as
  wide as the widest terminator has edges (`sw3`), and a one-edge
  multiway branch is no jump: its edge is split (`sw1`);
* kept instructions and terminators keep their positions, and the moves
  and split blocks have none (`posd`).
-/

namespace VerifiedCC.Backend.Mach.DestructTests

open VerifiedCC.IR VerifiedCC.Backend.Mach VerifiedCC.Backend.Mach.LiveTests

/-- The blocks of `f`, as comparable tuples. -/
def code (f : F) : List (Label × List R × List I × T) :=
  f.blocks.map fun lb => (lb.1, lb.2.params, lb.2.body, lb.2.term)

def out (f : F) : List (Label × List R × List I × T) := code (Destruct.func (L := Toy) f)

/-- `b0: r1 := ; r2 := ; goto b1(r2, r1)`, `b1(r1, r2): st r1 r2; ret`. -/
def swap : F where
  blocks := [
    (0, ⟨[], [.op (r 1) [], .op (r 2) []], .goto ⟨1, [r 2, r 1]⟩⟩),
    (1, ⟨[r 1, r 2], [.st [r 1, r 2]], .ret none⟩)]
  params := []
  entry := 0

#guard Destruct.scratch (L := Toy) swap == r 3

/-- `swap` with an unused parameter `r9`. -/
def swapParam : F := { swap with params := [r 9] }

#guard Destruct.scratch (L := Toy) swapParam == r 10
#guard (out swapParam).head? == some
  (0, [], [.op (r 1) [], .op (r 2) [], .op (r 10) [r 1], .op (r 1) [r 2], .op (r 2) [r 10]], .goto ⟨1, []⟩)

/-- `b0: r1 := ; r2 := ; cond r7 → b1(r2, r1) | b2`, `b1(r1, r2): ret`,
`b2: ret`: the highest register is the branch's condition. -/
def swapCond : F where
  blocks := [
    (0, ⟨[], [.op (r 1) [], .op (r 2) []], .cond (r 7) ⟨1, [r 2, r 1]⟩ ⟨2, []⟩⟩),
    (1, ⟨[r 1, r 2], [], .ret none⟩),
    (2, ⟨[], [], .ret none⟩)]
  params := []
  entry := 0

#guard Destruct.scratch (L := Toy) swapCond == r 8
#guard out swapCond == [
  (0, [], [.op (r 1) [], .op (r 2) []], .cond (r 7) ⟨3, []⟩ ⟨2, []⟩),
  (1, [], [], .ret none),
  (2, [], [], .ret none),
  (3, [], [.op (r 8) [r 1], .op (r 1) [r 2], .op (r 2) [r 8]], .goto ⟨1, []⟩)]
#guard out swap == [
  (0, [], [.op (r 1) [], .op (r 2) [], .op (r 3) [r 1], .op (r 1) [r 2], .op (r 2) [r 3]], .goto ⟨1, []⟩),
  (1, [], [.st [r 1, r 2]], .ret none)]

/-- `b0: r1 := ; r1 := op(r1); r2 := op(r1); goto b1(r1)`,
`b1(r1): ret r1`. -/
def self : F where
  blocks := [
    (0, ⟨[], [.op (r 1) [], .op (r 1) [r 1], .op (r 2) [r 1]], .goto ⟨1, [r 1]⟩⟩),
    (1, ⟨[r 1], [], .ret (some (r 1))⟩)]
  params := []
  entry := 0

#guard out self == [
  (0, [], [.op (r 1) [], .op (r 2) [r 1]], .goto ⟨1, []⟩),
  (1, [], [], .ret (some (r 1)))]

/-- `b0: r1 := ; r2 := ; cond r1 → b1(r2) | b1(r1)`, `b1(r3): ret r3`. -/
def cond2 : F where
  blocks := [
    (0, ⟨[], [.op (r 1) [], .op (r 2) []], .cond (r 1) ⟨1, [r 2]⟩ ⟨1, [r 1]⟩⟩),
    (1, ⟨[r 3], [], .ret (some (r 3))⟩)]
  params := []
  entry := 0

#guard Destruct.splitWidth (L := Toy) cond2 == 2
#guard out cond2 == [
  (0, [], [.op (r 1) [], .op (r 2) []], .cond (r 1) ⟨2, []⟩ ⟨3, []⟩),
  (1, [], [], .ret (some (r 3))),
  (2, [], [.op (r 3) [r 2]], .goto ⟨1, []⟩),
  (3, [], [.op (r 3) [r 1]], .goto ⟨1, []⟩)]

/-- `b0: r1 := ; r2 := ; sw r1 → b1(r1) | b2 | b1(r2)`,
`b1(r1): st r1; sw r1 → b2 | b2 | b1(r2)`, `b2: ret`: edge 0 of
`b0` is coalesced, edge 1 passes nothing, and edge 2 of each `sw`
needs a move; the labels are three apart. -/
def sw3 : F where
  blocks := [
    (0, ⟨[], [.op (r 1) [], .op (r 2) []], .sw (r 1) [⟨1, [r 1]⟩, ⟨2, []⟩, ⟨1, [r 2]⟩]⟩),
    (1, ⟨[r 1], [.st [r 1]], .sw (r 1) [⟨2, []⟩, ⟨2, []⟩, ⟨1, [r 2]⟩]⟩),
    (2, ⟨[], [], .ret none⟩)]
  params := []
  entry := 0

#guard Destruct.splitWidth (L := Toy) sw3 == 3
#guard out sw3 == [
  (0, [], [.op (r 1) [], .op (r 2) []], .sw (r 1) [⟨1, []⟩, ⟨2, []⟩, ⟨5, []⟩]),
  (1, [], [.st [r 1]], .sw (r 1) [⟨2, []⟩, ⟨2, []⟩, ⟨8, []⟩]),
  (2, [], [], .ret none),
  (5, [], [.op (r 1) [r 2]], .goto ⟨1, []⟩),
  (8, [], [.op (r 1) [r 2]], .goto ⟨1, []⟩)]

/-- `b0: r1 := ; r2 := ; sw r1 → b2 | b2 | b1(r2)`,
`b1(r1): sw r1 → b1(r2)`, `b2: ret`: with a stride of two, block 1's
split label would be block 0's. -/
def sw1 : F where
  blocks := [
    (0, ⟨[], [.op (r 1) [], .op (r 2) []], .sw (r 1) [⟨2, []⟩, ⟨2, []⟩, ⟨1, [r 2]⟩]⟩),
    (1, ⟨[r 1], [], .sw (r 1) [⟨1, [r 2]⟩]⟩),
    (2, ⟨[], [], .ret none⟩)]
  params := []
  entry := 0

#guard out sw1 == [
  (0, [], [.op (r 1) [], .op (r 2) []], .sw (r 1) [⟨2, []⟩, ⟨2, []⟩, ⟨5, []⟩]),
  (1, [], [], .sw (r 1) [⟨6, []⟩]),
  (2, [], [], .ret none),
  (5, [], [.op (r 1) [r 2]], .goto ⟨1, []⟩),
  (6, [], [.op (r 1) [r 2]], .goto ⟨1, []⟩)]

def p (n : Nat) : Option LinePos := some ⟨"t.c", n⟩

/-- `self` with positions: lines 1 to 3 for the body, 4 for the jump,
5 for block 1's return. -/
def posd : F := { self with pos := [(0, ⟨[p 1, p 2, p 3], p 4⟩), (1, ⟨[], p 5⟩)] }

-- The self-copy's position goes with it; the jump's move has none.
#guard (Destruct.func (L := Toy) posd).pos == [(0, ⟨[p 1, p 3], p 4⟩), (1, ⟨[], p 5⟩)]
#guard (Destruct.func (L := Toy) swap).pos == [(0, ⟨[none, none, none, none, none], none⟩), (1, ⟨[none], none⟩)]
-- A split block's positions are none.
#guard (Destruct.func (L := Toy) { swapCond with pos := [(0, ⟨[p 1, p 2], p 3⟩)] }).pos ==
  [(0, ⟨[p 1, p 2], p 3⟩), (1, ⟨[], none⟩), (2, ⟨[], none⟩), (3, ⟨[none, none, none], none⟩)]

end VerifiedCC.Backend.Mach.DestructTests
