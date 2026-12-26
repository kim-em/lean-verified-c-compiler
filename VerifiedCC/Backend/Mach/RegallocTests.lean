/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.Mach.Regalloc
import VerifiedCC.Backend.Mach.LiveTests

/-!
# Tests of the machine-language allocator (`Backend/Mach/Regalloc.lean`)

Over the test language `Toy` of `LiveTests`, whose copies are the
one-source operations `d := op(s)`: these check what the colouring is
for a language other than `Mx` (x86-64's are `X64/RegallocTests.lean`).

* a copy's two sides share a colour, the source live after the copy
  and the free colour a different one (`copy1`), unless the copy's
  target is written again while the source is live (`copyRedef`); a
  two-source operation is no copy (`twoSrc`);
* two independently defined registers live together differ (`both`), and
  registers whose lives do not overlap share one (`chain`);
* a function's parameters, used or not, differ (`twoParams`), as do a
  block's parameters and what is live into the block (`blockParams`);
  an edge's argument shares its parameter's colour, the free colour a
  different one (`edgePref`), and of two legal preferences the one met
  last wins (`twoPrefs`);
* a register live out of a multiway branch only through its third
  successor differs from a register the branch's block defines after it
  (`third`);
* the allocator is the renaming by the colouring (`func_eq`), which
  separates every pair `respects` needs.
-/

namespace VerifiedCC.Backend.Mach.RegallocTests

open VerifiedCC.IR VerifiedCC.Backend.Mach VerifiedCC.Backend.Mach.LiveTests

/-- The colour of register `n` of `f`, as a number. -/
def col (f : F) (n : Nat) : Nat := (Regalloc.colour (L := Toy) f (r n)).id

def one (body : List I) (t : T) (ps : List R := []) : F where
  blocks := [(0, ⟨[], body, t⟩)]
  params := ps
  entry := 0

/-- `r10 := ; r1 := ; st r10; r2 := op(r1); st r1 r2`: `r10` takes
colour 0, so `r1` takes 1; `r2`, whose only neighbour would be `r1`,
could take 0, but prefers `r1`'s colour, and `r1`, live after the copy,
is its source, which does not interfere. -/
def copy1 : F := one [.op (r 10) [], .op (r 1) [], .st [r 10], .op (r 2) [r 1], .st [r 1, r 2]] (.ret none)
#guard col copy1 10 == 0
#guard col copy1 1 == 1
#guard col copy1 2 == 1

/-- `r1 := ; r2 := op(r1); r2 := ; st r1 r2`: `r2` is written again while
`r1` is live. -/
def copyRedef : F := one [.op (r 1) [], .op (r 2) [r 1], .op (r 2) [], .st [r 1, r 2]] (.ret none)
#guard col copyRedef 1 != col copyRedef 2

/-- `r1 := ; r2 := op(r1, r1); st r1 r2`: no copy, and `r1` is live
after `r2`'s definition. -/
def twoSrc : F := one [.op (r 1) [], .op (r 2) [r 1, r 1], .st [r 1, r 2]] (.ret none)
#guard col twoSrc 1 != col twoSrc 2

/-- `r1 := ; r2 := ; st r1 r2`. -/
def both : F := one [.op (r 1) [], .op (r 2) [], .st [r 1, r 2]] (.ret none)
#guard col both 1 != col both 2

/-- `r1 := ; st r1; r2 := ; st r2`. -/
def chain : F := one [.op (r 1) [], .st [r 1], .op (r 2) [], .st [r 2]] (.ret none)
#guard col chain 1 == col chain 2

/-- Parameters `r1`, `r2`, neither used. -/
def twoParams : F := one [] (.ret none) [r 1, r 2]
#guard col twoParams 1 != col twoParams 2

/-- `b0: r1 := ; r4 := ; goto b1(r1, r1)`, `b1(r2, r3): st r4; ret r2`:
the parameters differ from each other (`r3` unused) and from `r4`, live
into `b1`; the edge's argument `r1` shares `r2`'s colour. -/
def blockParams : F where
  blocks := [
    (0, ⟨[], [.op (r 1) [], .op (r 4) []], .goto ⟨1, [r 1, r 1]⟩⟩),
    (1, ⟨[r 2, r 3], [.st [r 4]], .ret (some (r 2))⟩)]
  params := []
  entry := 0
#guard col blockParams 2 != col blockParams 3
#guard col blockParams 2 != col blockParams 4
#guard col blockParams 3 != col blockParams 4

/-- `b0: r10 := ; r1 := ; st r10; goto b1(r1)`, `b1(r2): ret r2`: `r1`
takes colour 1 (`r10` is live at its definition), and `r2`, for which
colour 0 is free, prefers its argument's. -/
def edgePref : F where
  blocks := [
    (0, ⟨[], [.op (r 10) [], .op (r 1) [], .st [r 10]], .goto ⟨1, [r 1]⟩⟩),
    (1, ⟨[r 2], [], .ret (some (r 2))⟩)]
  params := []
  entry := 0
#guard col edgePref 1 == 1
#guard col edgePref 2 == 1

/-- Parameters `r1`, `r2` (colours 0 and 1); `b0: cond r1 → b1(r1) |
b1(r2)`, `b1(r3): ret r3`: `r3` may take either colour; its preference
list puts the pair met last, `r2`'s, first (`prefOf` prepends). -/
def twoPrefs : F where
  blocks := [
    (0, ⟨[], [], .cond (r 1) ⟨1, [r 1]⟩ ⟨1, [r 2]⟩⟩),
    (1, ⟨[r 3], [], .ret (some (r 3))⟩)]
  params := [r 1, r 2]
  entry := 0
#guard col twoPrefs 1 == 0
#guard col twoPrefs 2 == 1
#guard col twoPrefs 3 == 1

/-- `b0: r1 := ; r2 := ; sw r2 → b1 | b1 | b2`, `b1: ret none`,
`b2: r3 := ; st r1 r3; ret none`: `r1` is live only through the third
edge, and differs from `r3`. -/
def third : F where
  blocks := [
    (0, ⟨[], [.op (r 1) [], .op (r 2) []], .sw (r 2) [⟨1, []⟩, ⟨1, []⟩, ⟨2, []⟩]⟩),
    (1, ⟨[], [], .ret none⟩),
    (2, ⟨[], [.op (r 3) [], .st [r 1, r 3]], .ret none⟩)]
  params := []
  entry := 0
-- Predecessor liveness: `r1`, live out of block 0 only through the
-- third successor, is live at `r2`'s definition.
#guard col third 1 != col third 2
-- Local: block 2 reads `r1` after defining `r3`.
#guard col third 1 != col third 3

-- The allocator renames by the colouring: `copy1`'s copy becomes a
-- self-copy.
#guard (Regalloc.func (L := Toy) copy1).blocks.map (·.2.body) ==
  [[.op (r 0) [], .op (r 1) [], .st [r 0], .op (r 1) [r 1], .st [r 1, r 1]]]

example (f : F) : Regalloc.func (L := Toy) f = Toy.fRename (Regalloc.colour (L := Toy) f) f :=
  Regalloc.func_eq (L := Toy) f
example (f : F) : Regalloc.Respects (L := Toy) f (liveIn Toy f) (Regalloc.colour (L := Toy) f) :=
  Regalloc.respects (L := Toy) f

end VerifiedCC.Backend.Mach.RegallocTests
