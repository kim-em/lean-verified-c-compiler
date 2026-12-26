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
  every register (`swap`);
* a self-copy is dropped, and an edge whose copies are all coalesced
  passes nothing (`self`);
* a branch's edges that need moves get their own blocks, two labels per
  block above every label (`cond2`);
* a multiway branch's edges likewise, the labels as far apart as the
  widest terminator has edges (`sw3`);
* the position table keeps the blocks' shape.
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
#guard out swap == [
  (0, [], [.op (r 1) [], .op (r 2) [], .op (r 3) [r 1], .op (r 1) [r 2], .op (r 2) [r 3]], .goto ⟨1, []⟩),
  (1, [], [.st [r 1, r 2]], .ret none)]

/-- `b0: r1 := ; r1 := op(r1); goto b1(r1)`, `b1(r1): ret r1`. -/
def self : F where
  blocks := [
    (0, ⟨[], [.op (r 1) [], .op (r 1) [r 1]], .goto ⟨1, [r 1]⟩⟩),
    (1, ⟨[r 1], [], .ret (some (r 1))⟩)]
  params := []
  entry := 0

#guard out self == [
  (0, [], [.op (r 1) []], .goto ⟨1, []⟩),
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

-- One position entry per block, as many body positions as instructions.
#guard (Destruct.func (L := Toy) swap).pos.map (fun lb => (lb.1, lb.2.body.length)) == [(0, 5), (1, 1)]
#guard (Destruct.func (L := Toy) sw3).pos.map (fun lb => (lb.1, lb.2.body.length)) ==
  [(0, 2), (1, 1), (2, 0), (5, 1), (8, 1)]

end VerifiedCC.Backend.Mach.DestructTests
