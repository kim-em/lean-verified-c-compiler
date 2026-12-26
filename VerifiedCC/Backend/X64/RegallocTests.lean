/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Regalloc
import VerifiedCC.Backend.X64.Mx.SelectTests
import VerifiedCC.Compile.X64
import VerifiedCC.IR.Lc.LowerTests
import VerifiedCC.IR.Cfg.Ssa

/-!
# Tests of the register allocator (`Backend/X64/Regalloc.lean`)

Independent of the proofs (`Proof/Alloc`), which say that renaming by any
colouring that respects liveness refines; these check what the colouring
is.

* `inc_alloc`: the allocated `inc` of `SelectTests` uses one register,
  in the exact code given (its entry block zeroes nothing, as no
  temporary is live at the entry, so the argument's register dies at its
  store);
* `all_alloc_check`: the allocated unit of `SelectTests.allU` (every
  instruction and expression former) passes `Mx.Unit.check`, with fewer
  registers;
* small functions: a dead write before a `ret` does not take the
  returned register's colour (`retDead`, and across a jump, `retDeadJmp`); registers whose lives do not
  overlap share a colour
  (`chain`), interfering ones do not (`both`); a
  64-bit copy's two sides share one (`copy64`), unless the copy's target
  is written again while the source is live (`copyRedef`), and a 32-bit
  or 8-bit move's do not (`move32`, `narrowMove`: it is not a copy,
  since it changes the upper bits); a call's result may share an
  argument's colour when the argument dies at the call (`callDies`), not
  when it is live after (`callLive`); a function's parameters, used or
  not, are distinct (`twoParams`), as are a block's parameters, used or
  not, and what is live into the block (`edges`, `edgesUnused`); an edge
  argument and its parameter share a colour (`edges`); a division's two
  destinations differ even when one is dead (`divBoth`); a dead write in
  a loop body does not take the colour of a register live around the
  back edge (`loop`); the live-in sets of a chain of twenty diamonds are
  exactly the two registers live through them, without repetitions
  (`diamonds`); a chain of a thousand blocks is solved in one pass, and
  one of sixteen thousand in time linear in its length (`jumps`), as is
  a chain whose every block can also jump back, along which a register
  travels against the pass's order (`ladder`), and an acyclic one whose
  shared prefix collects the registers of many exits (`sharedPrefix`);
* the corpus (`checkCorpus`, run by tests/regalloc-corpus.sh): every
  program of `tests/intake/accept` and `tests/regalloc`, through the
  driver's preprocessing and intake, is in SSA form after the middle
  end (`Cfg.Ssa.checkUnit`), and selects to units whose allocation passes `Mx.Unit.check` and emits, uses no more
  registers than the selected code in every function, and fewer in at
  least one (tests/regalloc/pp-gnu.c and tests/regalloc/iso/pp-iso.c
  need the preprocessor: a predefined macro, and a `//` comment spliced
  to the next line, by the GNU backslash-space-newline extension and by
  an ISO backslash-newline; the ISO one is also checked with
  `-std=c17`). It collects each function's spill slots before
  allocation (the largest register id plus one), distinct registers,
  colours and spill slots under `place` (`FuncCounts`, SSA.md section
  5.6), and the script prints the corpus totals;
* runs (by tests/regalloc-corpus.sh), against the host compiler's
  builds: tests/regalloc/call.c, with external calls whose results are
  used, compiled by `compileUnit` (`allocAsm`);
  tests/regalloc/c17/trigraph.c, compiled with `-std=c17`, whose `??/`
  trigraph splices a comment (in GNU mode it would not, and the source
  would define `g` twice); and `mxUnit`: `swapper`, whose allocated
  back edge exchanges two registers, `indy`, an indirect call (no C
  program of the slice makes one), and `brArgs`, with values passed on
  one edge of a branch only; and, through the lean-cc executable,
  tests/regalloc/cond-div.c, `d ? 100 / d : 210 / (5 - d)` at `d = 0`
  and `d = 5` (42 and 20), where evaluating the arm not selected would
  divide by zero (SSA.md section 10);
* a jump chain in either storage order (`jumps`, `jumpsRev`) and
  unreachable (`deadJumps`), a block of 200 000 instructions
  (`longBlock`), a clique of 300 live registers (`clique`), one of 400
  across 800 blocks (`cliqueBlocks`) and through joins with 300
  parameters (`paramJoins`), in time linear in the chains' and the
  block's length and quadratic in the cliques' size;
-/

namespace VerifiedCC.Backend.X64.RegallocTests

open VerifiedCC.IR VerifiedCC.Backend.X64 VerifiedCC.Backend.X64.Mx

/-- The distinct register ids a function mentions. -/
def regCount (f : Mx.Func) : Nat := (f.vregs.map (·.id)).eraseDups.length

def r (i : Nat) : VReg := ⟨i⟩

/-- A one-block function returning `ret`, with no parameters. -/
def fn1 (body : List Mx.Instr) (ret : VReg) : Mx.Func :=
  { name := { name := "t" }, sig := { params := [], ret := some .cint }, slots := [], params := [], entry := 0,
    blocks := [(0, { params := [], body, term := .ret (some (.b32, ret)) })] }

def σ (f : Mx.Func) : VReg → VReg := Regalloc.colour f

/-! ## `inc` and `allU` -/

def incAlloc : List (IR.Label × Mx.Block) :=
  [(1, { params := [],
         body := [.store .b32 { base := .slot 0 } (.reg (r 0))],
         term := .jmp ⟨0, []⟩ }),
   (0, { params := [],
         body := [.mov .b32 (r 0) (.mem { base := .slot 0 }), .alu .add .b32 (r 0) (r 0) (.imm 1),
           .mov .b32 (r 0) (.reg (r 0))],
         term := .ret (some (.b32, r 0)) })]

#guard (Regalloc.func SelectTests.incMx).blocks == incAlloc
#guard regCount SelectTests.incMx = 4 && regCount (Regalloc.func SelectTests.incMx) = 1

#guard (Regalloc.unit (select SelectTests.allU)).check
-- 36 registers: the optional `ptrAddImm` rule (`Rules.opt`) tiles `allB`'s
-- `ptrAdd` by a constant as one `add`, with no scratch register (the baseline: two).
#guard ((select SelectTests.allU).funcs.map fun f => (regCount f, regCount (Regalloc.func f))) == [(36, 6), (4, 1)]

/-! ## Dominance order -/

/-- A diamond stored out of order, `3, 1, 2, 0`, with entry `0`: `0`
branches to `1` and `2`, which both jump to `3`; each block defines one
register (`r 10` to `r 13`), and `r 9` is a function parameter. -/
def shuffled : Mx.Func :=
  { name := { name := "sh" }, sig := { params := [.cint], ret := some .cint }, slots := [],
    params := [(.b32, r 9)], entry := 0,
    blocks := [
      (3, { params := [r 20], body := [.alu .add .b64 (r 13) (r 20) (.imm 1)], term := .ret (some (.b32, r 13)) }),
      (1, { params := [], body := [.mov .b64 (r 11) (.imm 1)], term := .jmp ⟨3, [r 11]⟩ }),
      (2, { params := [], body := [.mov .b64 (r 12) (.imm 2)], term := .jmp ⟨3, [r 12]⟩ }),
      (0, { params := [], body := [.mov .b64 (r 10) (.reg (r 9))],
            term := .br .b64 .ne (r 10) (.imm 0) ⟨1, []⟩ ⟨2, []⟩ })] }

/-- Where `v` is in the colouring's dominance order. -/
def domPos (f : Mx.Func) (v : VReg) : Nat := (Regalloc.domOrder f f.index f.index_mem).idxOf v

-- The parameter first, then the entry's definition, then each arm's,
-- then the join's parameter and definition: every definition after the
-- definitions of the blocks that dominate it, whatever the storage
-- order (in `f.vregs` order the join's registers come first).
#guard domPos shuffled (r 9) = 0 && domPos shuffled (r 10) = 1
#guard [r 11, r 12].all fun v => domPos shuffled (r 10) < domPos shuffled v && domPos shuffled v < domPos shuffled (r 20)
#guard domPos shuffled (r 20) < domPos shuffled (r 13)
#guard (Regalloc.domOrder shuffled shuffled.index shuffled.index_mem).length = 6

/-- A chain `0 → 1 → 2 → 3` stored as `0, 3, 1, 2`, whose interference
is a path `r1 - r2 - r3 - r4` (and `r5` alone): two colours suffice.
Coloured in storage order (`f.vregs`), `r4` is coloured before `r2` and
`r3`, gets the colour of `r1`, and `r3` then needs a third. -/
def chainShuffled : Mx.Func :=
  { name := { name := "cs" }, sig := { params := [], ret := some .cint }, slots := [], params := [], entry := 0,
    blocks := [
      (0, { params := [], body := [.mov .b64 (r 1) (.imm 1)], term := .jmp ⟨1, []⟩ }),
      (3, { params := [], body := [.alu .add .b64 (r 4) (r 2) (.reg (r 3)), .alu .add .b64 (r 5) (r 4) (.reg (r 3))],
            term := .ret (some (.b32, r 5)) }),
      (1, { params := [], body := [.mov .b64 (r 2) (.imm 2)], term := .jmp ⟨2, []⟩ }),
      (2, { params := [], body := [.alu .add .b64 (r 3) (r 1) (.reg (r 2))], term := .jmp ⟨3, []⟩ })] }

/-- The colour count of `f` coloured in the order `f.vregs`, then the
adjacency's keys (the allocator's order before PR 7b). -/
def storageOrderColours (f : Mx.Func) : Nat :=
  let sol := liveSol f
  let ix := f.index
  let bk : Mx.Blocks := fun l => ix[l]?
  let g : Regalloc.IG := Regalloc.funcIG f bk fun l => sol.get l
  let c := Regalloc.colourAll g.adj (Regalloc.prefOf f bk) (f.vregs ++ Regalloc.adjKeys g.adj)
  (f.vregs.map fun v => c.getD v.id 0).eraseDups.length

#guard storageOrderColours chainShuffled = 3
#guard regCount (Regalloc.func chainShuffled) = 2

/-- `r7` is used but never defined, and `r8` is defined only in the
unreachable block 1; neither interferes with anything, so neither is an
adjacency key. -/
def offWalk : Mx.Func :=
  { name := { name := "ow" }, sig := { params := [], ret := some .cint }, slots := [], params := [], entry := 0,
    blocks := [
      (0, { params := [], body := [.mov .b64 (r 1) (.reg (r 7))], term := .ret (some (.b32, r 1)) }),
      (1, { params := [], body := [.mov .b64 (r 8) (.imm 3)], term := .ret (some (.b32, r 8)) })] }

-- The dominance walk misses both; the `f.vregs` fallback colours them.
#guard ![r 7, r 8].any (Regalloc.domOrder offWalk offWalk.index offWalk.index_mem).contains
#guard [7, 8].all (Regalloc.colouring offWalk).contains

/-! ## Small functions -/

/-- `r1 := 1; r3 := r1 + 1; r2 := 2; r4 := r2 + r3; ret r4`: `r1` dies
where `r3` is defined, and `r2` is defined while `r3` is live. -/
def chain : Mx.Func :=
  fn1 [.mov .b64 (r 1) (.imm 1), .alu .add .b64 (r 3) (r 1) (.imm 1), .mov .b64 (r 2) (.imm 2),
    .alu .add .b64 (r 4) (r 2) (.reg (r 3))] (r 4)

#guard σ chain (r 1) == σ chain (r 3)
#guard σ chain (r 2) != σ chain (r 3)
#guard regCount (Regalloc.func chain) = 2

/-- `r1 := 7; r2 := 8; ret r1`: `r2` is dead, but `r1` is live at the
`ret` (a terminator's operands are live before it), so the dead write
must not take `r1`'s colour (it would return 8). -/
def retDead : Mx.Func := fn1 [.mov .b64 (r 1) (.imm 7), .mov .b64 (r 2) (.imm 8)] (r 1)

#guard σ retDead (r 1) != σ retDead (r 2)

/-- The same across a block boundary: `r1 := 7; dead := 8; jmp next`,
`next: ret r1`. `r1` is live into `next` because `ret` reads it (the
terminator's operands are part of `liveOut`), so it is live after
`dead`'s definition in the first block. -/
def retDeadJmp : Mx.Func where
  name := { name := "c" }
  sig := { params := [], ret := some .cint }
  slots := []
  params := []
  entry := 0
  blocks := [(0, { params := [], body := [.mov .b64 (r 1) (.imm 7), .mov .b64 (r 2) (.imm 8)], term := .jmp ⟨1, []⟩ }),
    (1, { params := [], body := [], term := .ret (some (.b32, r 1)) })]

#guard σ retDeadJmp (r 1) != σ retDeadJmp (r 2)

/-- `r1 := 1; r2 := 2; r3 := r1 + r2`: both live at once. -/
def both : Mx.Func :=
  fn1 [.mov .b64 (r 1) (.imm 1), .mov .b64 (r 2) (.imm 2), .alu .add .b64 (r 3) (r 1) (.reg (r 2))] (r 3)

#guard σ both (r 1) != σ both (r 2)

/-- `r1 := 1; r2 := r1 (64-bit copy); r3 := r1 + r2`. -/
def copy64 : Mx.Func :=
  fn1 [.mov .b64 (r 1) (.imm 1), .mov .b64 (r 2) (.reg (r 1)), .alu .add .b64 (r 3) (r 1) (.reg (r 2))] (r 3)

#guard σ copy64 (r 1) == σ copy64 (r 2)

/-- `r1 := 7; r2 := r1 (64-bit copy); r2 := 8; ret r1`: the copy's
exception is local to it, so the second write to `r2`, with `r1` live,
still makes them interfere (merged, the function would return 8). -/
def copyRedef : Mx.Func :=
  fn1 [.mov .b64 (r 1) (.imm 7), .mov .b64 (r 2) (.reg (r 1)), .mov .b64 (r 2) (.imm 8)] (r 1)

#guard σ copyRedef (r 1) != σ copyRedef (r 2)

/-- As `copy64` with a 32-bit move, which zero-extends: not a copy. -/
def move32 : Mx.Func :=
  fn1 [.mov .b64 (r 1) (.imm 1), .mov .b32 (r 2) (.reg (r 1)), .alu .add .b64 (r 3) (r 1) (.reg (r 2))] (r 3)

#guard σ move32 (r 1) != σ move32 (r 2)

/-- `r1 := 256; r2 := r1` at 8 bits; `ret r1`: an 8-bit move is not a
copy (it zero-extends the low byte), so merged, `r1` would read 0. -/
def narrowMove : Mx.Func :=
  fn1 [.mov .b64 (r 1) (.imm 256), .mov .b8 (r 2) (.reg (r 1))] (r 1)

#guard σ narrowMove (r 1) != σ narrowMove (r 2)

/-- `r1 := 1; r2 := f(r1); ret r2`: the argument dies at the call. -/
def callDies : Mx.Func :=
  fn1 [.mov .b64 (r 1) (.imm 1), .call { name := "f" } [⟨.b32, true, r 1, false⟩] (some (.b32, false, r 2))] (r 2)

#guard σ callDies (r 1) == σ callDies (r 2)

/-- `r1 := 1; r2 := f(r1); r3 := r1 + r2; ret r3`: the argument is live
after the call. -/
def callLive : Mx.Func :=
  fn1 [.mov .b64 (r 1) (.imm 1), .call { name := "f" } [⟨.b32, true, r 1, false⟩] (some (.b32, false, r 2)),
    .alu .add .b64 (r 3) (r 1) (.reg (r 2))] (r 3)

#guard σ callLive (r 1) != σ callLive (r 2)

/-- Two parameters, the second unused. -/
def twoParams : Mx.Func :=
  { fn1 [] (r 0) with sig := { params := [.cint, .cint], ret := some .cint }, params := [(.b32, r 0), (.b32, r 1)] }

#guard σ twoParams (r 0) != σ twoParams (r 1)

/-- `b0: r1 := 1; r2 := 2; jmp b1(r2)`, `b1(r5): r6 := r5 + r1; ret r6`:
`r1` is live into `b1`, so it differs from the parameter `r5`; the edge
argument `r2` and the parameter `r5` share a colour. -/
def edges : Mx.Func :=
  { name := { name := "e" }, sig := { params := [], ret := some .cint }, slots := [], params := [], entry := 0,
    blocks := [
      (0, { params := [], body := [.mov .b64 (r 1) (.imm 1), .mov .b64 (r 2) (.imm 2)], term := .jmp ⟨1, [r 2]⟩ }),
      (1, { params := [r 5], body := [.alu .add .b64 (r 6) (r 5) (.reg (r 1))], term := .ret (some (.b32, r 6)) })] }

#guard σ edges (r 5) != σ edges (r 1)
#guard σ edges (r 2) == σ edges (r 5)


/-- The colouring without preferences (`prefOf` replaced by none), for
the tests below in which the preference changes the choice. -/
def unbiased (f : Mx.Func) : VReg → VReg :=
  let sol := liveSol f
  let ix := f.index
  let bk : Mx.Blocks := fun l => ix[l]?
  let g := Regalloc.funcIG f bk fun l => sol.get l
  let c := Regalloc.colourAll g.adj {} ((Regalloc.domOrder f ix f.index_mem ++ f.vregs) ++ Regalloc.adjKeys g.adj)
  fun v => ⟨c.getD v.id 0⟩

/-- As `edges`, but `b1(r5): ret r1` does not read its parameter: the
edge still writes `r5` (`SCtx.edgeMoves` moves every parameter), so the
dead parameter must not take the colour of `r1`, live through it. -/
def edgesUnused : Mx.Func :=
  { name := { name := "eu" }, sig := { params := [], ret := some .cint }, slots := [], params := [], entry := 0,
    blocks := [
      (0, { params := [], body := [.mov .b64 (r 1) (.imm 1), .mov .b64 (r 2) (.imm 2)], term := .jmp ⟨1, [r 2]⟩ }),
      (1, { params := [r 5], body := [], term := .ret (some (.b32, r 1)) })] }

#guard σ edgesUnused (r 5) != σ edgesUnused (r 1)
-- Without preferences: with them, the edge copy alone gives `r5` the
-- colour of `r2`, which differs from `r1`'s, interference or not.
#guard unbiased edgesUnused (r 5) != unbiased edgesUnused (r 1)

/-- `r1 := 1; r2 := 2; r3 := r1 + r2; r4 := r2 (64-bit copy); r5 := r4 + r4`:
`r1` takes colour 0 and `r2`, live with it, colour 1; `r4` meets no
register of colour 0, so the first free colour is 0, but the copy
prefers `r2`'s 1, which is free. -/
def prefersCopy : Mx.Func :=
  fn1 [.mov .b64 (r 1) (.imm 1), .mov .b64 (r 2) (.imm 2), .alu .add .b64 (r 3) (r 1) (.reg (r 2)),
    .mov .b64 (r 4) (.reg (r 2)), .alu .add .b64 (r 5) (r 4) (.reg (r 4))] (r 5)

#guard σ prefersCopy (r 4) == σ prefersCopy (r 2)
#guard unbiased prefersCopy (r 4) != unbiased prefersCopy (r 2)

/-- As `prefersCopy`, with an edge argument and its parameter in place of
the copy. -/
def prefersEdge : Mx.Func :=
  { name := { name := "pe" }, sig := { params := [], ret := some .cint }, slots := [], params := [], entry := 0,
    blocks := [
      (0, { params := [], body := [.mov .b64 (r 1) (.imm 1), .mov .b64 (r 2) (.imm 2),
        .alu .add .b64 (r 3) (r 1) (.reg (r 2))], term := .jmp ⟨1, [r 2]⟩ }),
      (1, { params := [r 4], body := [.alu .add .b64 (r 5) (r 4) (.reg (r 4))], term := .ret (some (.b32, r 5)) })] }

#guard σ prefersEdge (r 4) == σ prefersEdge (r 2)
#guard unbiased prefersEdge (r 4) != unbiased prefersEdge (r 2)

/-- `r3, r4 := r1 / r2, r1 % r2; ret r3`: the remainder is dead, but
both destinations are written at once, so they must differ. -/
def divBoth : Mx.Func :=
  fn1 [.mov .b64 (r 1) (.imm 7), .mov .b64 (r 2) (.imm 3), .div true .b64 (some (r 3)) (some (r 4)) (r 1) (r 2)] (r 3)

#guard σ divBoth (r 3) != σ divBoth (r 4)

/-- A loop: `b0: r1 := 1; jmp b1`, `b1: if r1 = 0 then b2 else b3`,
`b2: r5 := 9; jmp b1` (`r5` dead), `b3: ret r1`. The body `b2` does not
read `r1`: it needs it only through the back edge into the header, so
the dead write in the body must not take its colour. -/
def loop : Mx.Func :=
  { name := { name := "l" }, sig := { params := [], ret := some .cint }, slots := [], params := [], entry := 0,
    blocks := [
      (0, { params := [], body := [.mov .b64 (r 1) (.imm 1)], term := .jmp ⟨1, []⟩ }),
      (1, { params := [], body := [], term := .br .b64 .e (r 1) (.imm 0) ⟨2, []⟩ ⟨3, []⟩ }),
      (2, { params := [], body := [.mov .b64 (r 5) (.imm 9)], term := .jmp ⟨1, []⟩ }),
      (3, { params := [], body := [], term := .ret (some (.b32, r 1)) })] }

#guard σ loop (r 5) != σ loop (r 1)

/- `r1` is live into the loop's body (block 2) only through the back
edge to block 1, which a single round in postorder (block 2 before
block 1) does not see: the solver must iterate to the fixpoint. -/
#guard (liveIn loop 2).contains (r 1)

/-- A chain of `n` diamonds, `r1` and `r2` live through both arms of
each: block `3k` branches on `r1` to `3k+1` and `3k+2`, both of which
jump to `3k+3`, and the last block returns `r1 + r2`. -/
def diamond (k : Nat) : List (IR.Label × Mx.Block) :=
  [(3 * k, { params := [], body := [], term := .br .b64 .e (r 1) (.imm 0) ⟨3 * k + 1, []⟩ ⟨3 * k + 2, []⟩ }),
   (3 * k + 1, { params := [], body := [], term := .jmp ⟨3 * k + 3, []⟩ }),
   (3 * k + 2, { params := [], body := [], term := .jmp ⟨3 * k + 3, []⟩ })]

def diamondsExit (n : Nat) : IR.Label × Mx.Block :=
  (3 * n, { params := [], body := [.alu .add .b64 (r 3) (r 1) (.reg (r 2))], term := .ret (some (.b32, r 3)) })

def diamonds (n : Nat) : Mx.Func :=
  { name := { name := "d" }, sig := { params := [.cint, .cint], ret := some .cint }, slots := [],
    params := [(.b64, r 1), (.b64, r 2)], entry := 0,
    blocks := (List.range n).flatMap diamond ++ [diamondsExit n] }

/- The live-in sets are sets: no repetitions however many diamonds (a
concatenating merge would give `2^20` entries at the entry). -/
#guard
  let f := diamonds 20
  let sol := liveSol f
  (List.range 61).all fun l => (sol.get l).length == 2 && (sol.get l).contains (r 1) && (sol.get l).contains (r 2)

/-- A chain of `n` blocks, each jumping to the next, `r1` defined at the
start and returned at the end. The initial worklist is in postorder,
so one pass propagates `r1` to the start, each block adding it once;
re-scanning every block until nothing changes, seeing only the previous
scan's sets, would need `n` scans, which made 300 blocks take seconds. -/
def jumps (n : Nat) : Mx.Func :=
  { name := { name := "c" }, sig := { params := [], ret := some .cint }, slots := [], params := [], entry := 0,
    blocks := (0, { params := [], body := [.mov .b64 (r 1) (.imm 1)], term := .jmp ⟨1, []⟩ }) ::
      ((List.range n).map fun k => (k + 1, { params := [], body := [], term := .jmp ⟨k + 2, []⟩ })) ++
      [(n + 1, { params := [], body := [], term := .ret (some (.b32, r 1)) })] }

#guard
  let f := jumps 1000
  let sol := liveSol f
  (sol.get 0).isEmpty && (List.range 1001).all fun k => sol.get (k + 1) == [r 1]

/- Blocks are looked up in an index, not by scanning the block list, so a
longer chain costs proportionally more (16 000 blocks: about 0.2 s
interpreted; scanning took 8 s for 8 000). -/
#guard (liveSol (jumps 16000)).get 1 == [r 1]

/-- The same chain stored in reverse. The worklist follows the control
flow (`blockOrder`, postorder from the entry), not the storage order, so
this too takes one pass (storage order, reversed, took 11 s for 2 000). -/
def jumpsRev (n : Nat) : Mx.Func := let f := jumps n; { f with blocks := f.blocks.reverse }

#guard (liveSol (jumpsRev 16000)).get 1 == [r 1]

/-- A ladder of `n` blocks: block `k` (1 to `n`) branches on `r1` to
`k + 1` or back to `k - 1`, block 1 also reads `r2`, and block `n + 1`
returns `r1`. `r2` is live in every block (each can reach block 1 by
the back edges), but it travels from block 1 upward, against the
postorder, one block per pass: re-scanning every block until nothing
changes takes `n` scans of `n` blocks (600 blocks: 3 s), the worklist
only the blocks whose successors grew. -/
def ladder (n : Nat) : Mx.Func :=
  { name := { name := "c" }, sig := { params := [], ret := some .cint }, slots := [], params := [], entry := 0,
    blocks := (0, { params := [], body := [.mov .b64 (r 1) (.imm 1), .mov .b64 (r 2) (.imm 2)], term := .jmp ⟨1, []⟩ }) ::
      ((List.range n).map fun k => (k + 1,
        { params := [], body := if k = 0 then [.alu .add .b64 (r 3) (r 2) (.imm 1)] else [],
          term := .br .b64 .e (r 1) (.imm 0) ⟨k + 2, []⟩ ⟨k, []⟩ })) ++
      [(n + 1, { params := [], body := [], term := .ret (some (.b32, r 1)) })] }

/- 8 000 blocks: `r2` reaches the last rung. -/
#guard
  let sol := liveSol (ladder 8000)
  (sol.get 8000).contains (r 2) && (sol.get 2).contains (r 2) && !(sol.get 8001).contains (r 2)

/-- An acyclic function with a shared prefix: block 0 defines `r1` and
`r10` to `r(10 + b - 1)`, blocks 1 to `p` jump along a chain, then `b`
branches, the `j`-th exiting to a block that returns `r(10 + j)`, the
last falling through to one that returns `r1`. One pass in postorder
solves it; a worklist that pushed every grown block's predecessors to
the front, pending or not, sent each exit's register up the prefix on
its own (128 by 128: 10 s). -/
def sharedPrefix (p b : Nat) : Mx.Func :=
  { name := { name := "c" }, sig := { params := [], ret := some .cint }, slots := [], params := [], entry := 0,
    blocks := (0, { params := [], body := .mov .b64 (r 1) (.imm 1) ::
        (List.range b).map (fun j => .mov .b64 (r (10 + j)) (.imm 2)), term := .jmp ⟨1, []⟩ }) ::
      ((List.range p).map fun k => (k + 1, { params := [], body := [], term := .jmp ⟨k + 2, []⟩ })) ++
      ((List.range b).map fun j => (p + 1 + j,
        { params := [], body := [], term := .br .b64 .e (r 1) (.imm 0) ⟨p + b + 2 + j, []⟩ ⟨p + 2 + j, []⟩ })) ++
      [(p + b + 1, { params := [], body := [], term := .ret (some (.b32, r 1)) })] ++
      (List.range b).map fun j => (p + b + 2 + j, { params := [], body := [], term := .ret (some (.b32, r (10 + j))) }) }

#guard
  let sol := liveSol (sharedPrefix 300 300)
  (sol.get 1).length == 301 && (sol.get 300).length == 301 && (sol.get 0).isEmpty

/-- A branch whose two edges go to the same block (so `Func.preds`
lists it twice there), on a loop's back edge: block 1 branches to block
2 either way, and block 2, which reads `r2`, loops back to 1 or
returns. `r2` must be live around the loop; the branch block is queued
once however often it is listed. -/
def dupEdges : Mx.Func :=
  { name := { name := "c" }, sig := { params := [], ret := some .cint }, slots := [], params := [], entry := 0,
    blocks := [
      (0, { params := [], body := [.mov .b64 (r 1) (.imm 1), .mov .b64 (r 2) (.imm 2)], term := .jmp ⟨1, []⟩ }),
      (1, { params := [], body := [], term := .br .b64 .e (r 1) (.imm 0) ⟨2, []⟩ ⟨2, []⟩ }),
      (2, { params := [], body := [.alu .add .b64 (r 3) (r 2) (.imm 1)], term := .br .b64 .e (r 3) (.imm 0) ⟨1, []⟩ ⟨3, []⟩ }),
      (3, { params := [], body := [], term := .ret (some (.b32, r 1)) })] }

/- A label listed twice, not pending, is queued once. -/
#guard (Live.enqueue (Std.HashSet.ofList [1, 2]) [1, 1] ([], {})).1 == [1]

#guard (Mx.Func.preds dupEdges).getD 2 [] == [1, 1] &&
  (liveIn dupEdges 1).contains (r 2) && (liveIn dupEdges 2).contains (r 1) && (liveIn dupEdges 3) == [r 1]

/-- `k` registers defined, then `n` stores of an immediate to a global
and `n` of the last-defined register, which define nothing, then the
registers summed: all `k` are live through every store. An instruction
that defines nothing leaves the live set unscanned (`LS.drop`), and a
use already live is found in the membership index (`LS.ins`), in
liveness and in the interference scan (512 by 32 000: 3 s when each
store filtered the set, 1 s more when each register store searched the
list). -/
def storesBody (k n : Nat) : List Mx.Instr :=
  (List.range k).map (fun j => .mov .b64 (r (j + 1)) (.imm 1)) ++
    List.replicate n (.store .b64 { base := .sym { name := "g" } } (.imm 1)) ++
    List.replicate n (.store .b64 { base := .sym { name := "g" } } (.reg (r k))) ++
    .mov .b64 (r 100000) (.imm 0) ::
    (List.range k).map (fun j => .alu .add .b64 (r (100001 + j)) (r (100000 + j)) (.reg (r (j + 1))))

def storesBlock (k n : Nat) : Mx.Block :=
  { params := [], body := storesBody k n, term := .ret (some (.b64, r (100000 + k))) }

def stores (k n : Nat) : Mx.Func :=
  { name := { name := "c" }, sig := { params := [], ret := some (.int .b64 true) }, slots := [], params := [],
    entry := 0, blocks := [(0, storesBlock k n)] }

#guard regCount (Regalloc.func (stores 512 32000)) ≤ 514

/- The whole allocator, not only liveness, on the long chains: the
interference and the copy preferences look blocks up in the index too. -/
#guard regCount (Regalloc.func (jumps 16000)) == 1
#guard regCount (Regalloc.func (jumpsRev 16000)) == 1

/-- An unreachable chain: the entry returns at once, and the chain
`1 → 2 → ... → n + 1` after it is reached from no block. The walk
continues from the first block not entered, so the chain too is in
postorder (in storage order it took 10 s for 2 000). -/
def deadJumps (n : Nat) : Mx.Func :=
  let f := jumps n
  { f with blocks := (0, { params := [], body := [], term := .ret (some (.b32, r 1)) }) :: f.blocks.drop 1 }

#guard let sol := liveSol (deadJumps 16000)
  (List.range 16001).all fun k => sol.get (k + 1) == [r 1]
#guard let f := jumpsRev 1000; let sol := liveSol f
  (sol.get 0).isEmpty && (List.range 1001).all fun k => sol.get (k + 1) == [r 1]

/-- One block of `n` copies of one register: the backward scans fold
over the body, with no stack per instruction (500 000 copies once
exhausted an 8 MiB stack). -/
def longBody (n : Nat) : List Mx.Instr :=
  .mov .b64 (r 1) (.imm 1) :: List.replicate n (.mov .b64 (r 1) (.reg (r 1)))

def longBlock (n : Nat) : Mx.Func where
  name := { name := "c" }
  sig := { params := [], ret := some .cint }
  slots := []
  params := []
  entry := 0
  blocks := [(0, { params := [], body := longBody n, term := .ret (some (.b32, r 1)) })]

#guard regCount (Regalloc.func (longBlock 200000)) == 1

/-- `n` registers live at once, then summed: a clique of `n`, coloured
with `n` colours. The neighbours' colours are a set per vertex, so the
colouring costs the clique's `n²` edges, not `n³`. -/
def cliqueBody (n : Nat) : List Mx.Instr :=
  (List.range n).map (fun k => .mov .b64 (r (k + 1)) (.imm 1)) ++
    (List.range n).map (fun k => .alu .add .b64 (r (n + k + 1)) (r (n + k)) (.reg (r (k + 1))))

def clique (n : Nat) : Mx.Func where
  name := { name := "c" }
  sig := { params := [], ret := some .cint }
  slots := []
  params := []
  entry := 0
  blocks := [(0, { params := [], body := cliqueBody n, term := .ret (some (.b32, r (2 * n))) })]

#guard regCount (Regalloc.func (clique 300)) == 300

/-- `clique n` with each instruction in a block of its own, chained by
jumps: `n` registers live across `2n` block boundaries, which the
solver's merges and comparisons must handle in time linear in the
sets' sizes (list membership made 400 registers take 5 s). -/
def cliqueBlocks (n : Nat) : Mx.Func where
  name := { name := "c" }
  sig := { params := [], ret := some .cint }
  slots := []
  params := []
  entry := 0
  blocks := ((cliqueBody n).zipIdx.map fun (i, k) => (k, { params := [], body := [i], term := .jmp ⟨k + 1, []⟩ })) ++
    [(2 * n, { params := [], body := [], term := .ret (some (.b32, r (2 * n))) })]

#guard regCount (Regalloc.func (cliqueBlocks 400)) == 400

def joinRegs (n b : Nat) : List VReg := (List.range n).map fun j => r (b * n + j)

def joinBlock (n b : Nat) : IR.Label × Block :=
  (b, { params := joinRegs n b, body := [], term := .jmp ⟨b + 1, joinRegs n b⟩ })

/-- `n` registers passed through a chain of `k` joins, each block taking
all of them as parameters and passing them on: the successor's
parameters are subtracted from its live-in set through a hash set, not
by scanning the parameter list for each register. -/
def paramJoins (n k : Nat) : Mx.Func where
  name := { name := "c" }
  sig := { params := [], ret := some .cint }
  slots := []
  params := []
  entry := 0
  blocks := (0, { params := [], body := (List.range n).map (fun j => .mov .b64 (r j) (.imm 1)), term := .jmp ⟨1, joinRegs n 0⟩ }) ::
    ((List.range k).map fun b => joinBlock n (b + 1)) ++
    [(k + 1, { params := joinRegs n (k + 1), body := [], term := .ret (some (.b32, r ((k + 1) * n))) })]

#guard (Regalloc.func (paramJoins 300 40)).check

/-- `k` registers live while one scratch register is redefined `n`
times: `n × k` pairs, `k` edges. -/
def redefsBody (n k : Nat) : List Mx.Instr :=
  (List.range k).map (fun j => .mov .b64 (r (j + 1)) (.imm 1)) ++
    List.replicate n (.mov .b64 (r 0) (.imm 2)) ++
    (List.range k).map (fun j => .alu .add .b64 (r (k + j + 1)) (r (k + j)) (.reg (r (j + 1))))

def redefs (n k : Nat) : Mx.Func where
  name := { name := "c" }
  sig := { params := [], ret := some .cint }
  slots := []
  params := []
  entry := 0
  blocks := [(0, { params := [], body := redefsBody n k, term := .ret (some (.b32, r (2 * k))) })]

/- The graph keeps each edge once: its seen pairs, and its adjacency
lists (each edge in two), stay within the pairs' distinct edges, not the
`n × k` pairs. -/
#guard let f := redefs 5000 40
  let g := Regalloc.funcIG f f.block (liveIn f)
  g.seen.size ≤ 40 * 40 + 2 * 40 + 1 &&
    g.adj.fold (fun n _ l => n + l.length) 0 ≤ 2 * (40 * 40 + 2 * 40 + 1) &&
    regCount (Regalloc.func f) == 41

/-- A loop whose back edge swaps two block parameters: `swapper(n, a, b)`
swaps `a` and `b` `n` times, then returns `a - 3 * b`. -/
def swapper : Mx.Func where
  name := { name := "swapper" }
  sig := { params := [.int .b64 true, .int .b64 true, .int .b64 true], ret := some (.int .b64 true) }
  slots := []
  params := [(.b64, r 0), (.b64, r 1), (.b64, r 2)]
  entry := 0
  blocks := [
    (0, { params := [], body := [], term := .jmp ⟨1, [r 0, r 1, r 2]⟩ }),
    (1, { params := [r 3, r 4, r 5], body := [], term := .br .b64 .l (r 3) (.imm 1) ⟨2, []⟩ ⟨3, []⟩ }),
    (2, { params := [], body := [.alu .imul .b64 (r 6) (r 5) (.imm 3), .alu .sub .b64 (r 7) (r 4) (.reg (r 6))],
          term := .ret (some (.b64, r 7)) }),
    (3, { params := [], body := [.alu .sub .b64 (r 8) (r 3) (.imm 1)], term := .jmp ⟨1, [r 8, r 5, r 4]⟩ })]

/- The allocated back edge is a cycle: it passes the second swapped
parameter's colour to the first and the first's to the second, and the
two differ, so emission must exchange them rather than copy one over
the other. -/
#guard
  let g := Regalloc.func swapper
  match g.block 1, g.block 3 with
  | some b1, some b3 =>
    match b1.params, b3.term with
    | [_, q, s], .jmp e => e.args.drop 1 == [s, q] && q != s
    | _, _ => false
  | _, _ => false

/-- An indirect call (`Mx.callInd`, which C programs of the slice make
since fn-ptr F3a, a call through a function pointer) of the external
`ext`, its address in a register, `a` live across the call:
`indy(x) = ext(x + 7x) - 7x`, the target defined before the argument
is computed. -/
def indyBody : List Mx.Instr :=
  [.lea (r 3) { base := .sym { name := "ext" } },
   .alu .imul .b32 (r 1) (r 0) (.imm 7), .alu .add .b32 (r 2) (r 0) (.reg (r 1)),
   .callInd (r 3) [⟨.b32, true, r 2, false⟩] (some (.b32, false, r 4)),
   .alu .sub .b32 (r 5) (r 4) (.reg (r 1))]

def indy : Mx.Func where
  name := { name := "indy" }
  sig := { params := [.cint], ret := some .cint }
  slots := []
  params := [(.b32, r 0)]
  entry := 0
  blocks := [(0, { params := [], body := indyBody, term := .ret (some (.b32, r 5)) })]

/- The target (`r 3`) is defined first and live across the writes of
`a` (`r 1`) and the argument (`r 2`), so its colour differs from
theirs; `a` is live across the call, so its colour differs from the
result's. -/
#guard let g := Regalloc.func indy
  match g.block 0 with
  | some b => match b.body with
    | [.lea t _, .alu _ _ a _ _, .alu _ _ x _ _, .callInd t' _ (some (_, _, res)), _] =>
      t == t' && t != a && t != x && a != res
    | _ => false
  | none => false

/-- A branch whose true edge alone passes `x` (`r 3`) and whose false
edge alone passes `w` (`r 11`), both computed before two other values
are: if either edge's arguments did not count as uses, `x` or `w` would
be dead after its definition and its colour free for `y` or `z`.
`brArgs(c, a, b)` is `(a + 7) - 4b` if `c < 1`, else `5a + 4b + 100`. -/
def brArgsBody : List Mx.Instr :=
  [.alu .add .b64 (r 3) (r 1) (.imm 7), .alu .imul .b64 (r 11) (r 1) (.imm 5),
   .alu .imul .b64 (r 4) (r 2) (.imm 3), .alu .add .b64 (r 5) (r 4) (.reg (r 2))]

def brArgs : Mx.Func where
  name := { name := "brArgs" }
  sig := { params := [.int .b64 true, .int .b64 true, .int .b64 true], ret := some (.int .b64 true) }
  slots := []
  params := [(.b64, r 0), (.b64, r 1), (.b64, r 2)]
  entry := 0
  blocks := [
    (0, { params := [], body := brArgsBody, term := .br .b64 .l (r 0) (.imm 1) ⟨1, [r 3, r 5]⟩ ⟨2, [r 11, r 5]⟩ }),
    (1, { params := [r 6, r 7], body := [.alu .sub .b64 (r 8) (r 6) (.reg (r 7))], term := .ret (some (.b64, r 8)) }),
    (2, { params := [r 9, r 12], body := [.alu .add .b64 (r 13) (r 9) (.reg (r 12)), .alu .add .b64 (r 10) (r 13) (.imm 100)],
          term := .ret (some (.b64, r 10)) })]

/- `x` and `w` keep colours of their own until the branch. -/
#guard let g := Regalloc.func brArgs
  match g.block 0 with
  | some b => match b.body with
    | [.alu _ _ x _ _, .alu _ _ w _ _, .alu _ _ y _ _, .alu _ _ z _ _] =>
      x != w && x != y && x != z && w != y && w != z
    | _ => false
  | none => false

/- Allocated, both edges' copies are coalesced: destruction removes the
arguments and the parameters and adds no block. -/
#guard let g := Regalloc.func brArgs
  let d := prepareFunc brArgs
  (g.blocks.all fun lb => lb.2.term.edges.all fun e => (Destruct.copies ((g.block e.target).map (·.params) |>.getD []) e).isEmpty) &&
    d.blocks.map (·.1) == g.blocks.map (·.1) &&
    d.blocks.all fun lb => lb.2.params.isEmpty && lb.2.term.edges.all (·.args.isEmpty)

/-- Memory operands whose base and index are computed, under ids
(`r 20` up) the colouring is sure to change: `ldIdx(p, i)` with
`q = p + 8` and `j = i + 1` loads `v = [q + 8j]`, stores `v + 3` to
`[q + 8j - 8]`, and returns `v` (C: `v = p[i + 2]; p[i + 1] = v + 3`). -/
def ldIdxBody : List Mx.Instr :=
  [.alu .add .b64 (r 20) (r 0) (.imm 8), .alu .add .b64 (r 21) (r 1) (.imm 1),
   .mov .b64 (r 22) (.mem { base := .reg (r 20), index := some (r 21, .s8) }),
   .alu .add .b64 (r 23) (r 22) (.imm 3),
   .store .b64 { base := .reg (r 20), index := some (r 21, .s8), disp := -8 } (.reg (r 23))]

def ldIdx : Mx.Func where
  name := { name := "ldIdx" }
  sig := { params := [.ptr, .int .b64 true], ret := some (.int .b64 true) }
  slots := []
  params := [(.b64, r 0), (.b64, r 1)]
  entry := 0
  blocks := [(0, { params := [], body := ldIdxBody, term := .ret (some (.b64, r 22)) })]

/- The load's and the store's base and index are renamed, consistently,
away from the source ids. -/
#guard let g := Regalloc.func ldIdx
  match g.block 0 with
  | some b => match b.body with
    | [.alu _ _ q _ _, .alu _ _ j _ _,
       .mov _ _ (.mem { base := .reg q', index := some (j', _), .. }), _,
       .store _ { base := .reg q'', index := some (j'', _), .. } _] =>
      q == q' && q == q'' && j == j' && j == j'' && q != j &&
        q.id < 20 && j.id < 20
    | _ => false
  | none => false

/-- The hand-built functions, for tests/regalloc-corpus.sh, which runs
them allocated. -/
def mxUnit : Mx.Unit where
  target := "x86_64-linux"
  globals := []
  decls := [{ name := { name := "ext" }, sig := { params := [.cint], ret := some .cint }, variadic := false }]
  funcs := [swapper, indy, brArgs, ldIdx]

/-! ## The corpus -/

/-- One function's register counts (SSA.md section 5.6): the spill
slots its frame had before allocation (the largest register id plus one,
`spillCount` under `spillAll`), its distinct registers, and the
colours after allocation (its slots under `spillAll`; `place` puts some
colours in callee-saved registers, so its frame has fewer), and the spill
slots of the emitted function under `place` (`placed`). -/
structure FuncCounts where
  file : String
  name : String
  maxId : Nat
  distinct : Nat
  colours : Nat
  /-- The spill slots of the emitted (allocated, destructed) function
  under the actual placement (`place`, with callee-saved registers). -/
  placed : Nat
  deriving Repr

/-- The corpus totals of the four counts, and the number of functions. -/
def countTotals (cs : List FuncCounts) : String :=
  let t := cs.foldl (fun (a, b, c, d) x => (a + x.maxId, b + x.distinct, c + x.colours, d + x.placed)) (0, 0, 0, 0)
  s!"{cs.length} functions: {t.1} spill slots before allocation (largest register id + 1), " ++
    s!"{t.2.1} distinct registers, {t.2.2.1} colours after allocation, {t.2.2.2} spill slots under place"

/-- The corpus check: every source of `dirs` (tests/intake/accept and
tests/regalloc, whose host-compiled drivers are in tests/regalloc/host),
loaded by `load` (tests/regalloc-corpus.sh passes the
driver's own preprocessing and intake, `Driver.frontendSlice`), is
lowered and put through the middle end, whose output must pass
`Cfg.Ssa.check` (SSA form, docs/design/SSA.md section 2), selected (with
`-O1`'s options, as every nonzero level, and with `-O0`'s, each also
emitting with them) and allocated; at both levels the
allocated unit must pass
`Mx.Unit.check`, and so must the allocated, destructed one (`prepare`,
which `compileUnit` emits), which must emit, and no function may use more
registers than before. With `saves`, the allocator must save some
registers over the recorded `-O1` counts (the aggregate is not checked
at `-O0`). Returns the sources checked
and each function's counts (`FuncCounts`, of the `-O1` selection).
Run by tests/regalloc-corpus.sh, not by the build (it reads the
fixtures, which the build does not track, and runs the preprocessor). -/
def checkCorpus (load : System.FilePath → IO (Except String LeanCFrontend.Ast.Program))
    (dirs : List System.FilePath := ["tests/intake/accept", "tests/regalloc", "tests/regalloc/iso"])
    (saves : Bool := true) : IO (List String × List FuncCounts) := do
  let mut before := 0
  let mut after := 0
  let mut checked := []
  let mut counts : List FuncCounts := []
  for dir in dirs do
    let cs := ((← dir.readDir).filter (·.path.extension == some "c")).qsort (·.fileName < ·.fileName)
    if cs.isEmpty then throw (IO.userError s!"no C files in {dir}")
    for f in cs do
      match ← load f.path with
      | .error e => throw (IO.userError s!"{f.path}: {e}")
      | .ok p =>
        match Compile.lower p with
        | .error e => throw (IO.userError s!"{f.path}: not lowered: {reprStr e}")
        | .ok lc =>
          -- Both levels' middle ends and selectors, each with the options
          -- `compileUnit` passes at that level, to the middle end's passes,
          -- selection and emission alike: `-O1`'s (`middleAt` and
          -- `selectFor` at `.O1`, with `Rules.opt` and compare-and-branch,
          -- as every nonzero level), whose counts are recorded, and the
          -- default `-O0`'s (no pass, no optional rule, no
          -- compare-and-branch), checked alike but not counted. Both levels
          -- are given explicitly (the default is checked in
          -- `Compile/CodeModelTests.lean`).
          let o0 : Compile.Opts := { debugLines := false, debugPrefixMap := [], unitTag := "u1", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic, optLevel := .O0 }
          for (o, opt) in [({ o0 with optLevel := .O1 }, true), (o0, false)] do
            let lvl := if opt then "-O1" else "-O0"
            let g := Compile.middleAt o lc
            -- The middle end's output is in SSA form (SSA.md section 2).
            unless IR.Cfg.Ssa.checkUnit g do throw (IO.userError s!"{f.path} ({lvl}): the middle end's unit fails Ssa.check")
            let m := selectFor o g
            let m' := Regalloc.unit m
            unless m'.check do throw (IO.userError s!"{f.path} ({lvl}): the allocated unit fails Mx.Unit.check")
            -- What `compileUnit` emits at that level: the allocated unit,
            -- destructed (`prepare m`, by `prepare_eq`, without allocating
            -- again).
            let m'' := Destruct.unit m'
            unless m''.check do throw (IO.userError s!"{f.path} ({lvl}): the destructed unit fails Mx.Unit.check")
            let some e := (emit o m'' place).toOption
              | throw (IO.userError s!"{f.path} ({lvl}): the allocated, destructed unit does not emit")
            -- The checked unit is the one the level compiles: its assembly
            -- is `compileUnit`'s at the same options (so the middle end's
            -- passes and the level's selection are those of the level).
            unless ((Compile.compileUnit o p).toOption.map (·.asm.print)) == some e.asm.print do
              throw (IO.userError s!"{f.path} ({lvl}): the corpus's unit does not emit compileUnit's assembly")
            -- No function is lost, reordered or given another linkage by
            -- selection, allocation or destruction (the checks below `zip`
            -- the units' functions; a `SymRef` is the name and its
            -- linkage, C17 6.2.2p2-3).
            let names : List SymRef := g.funcs.map (·.name)
            unless m.funcs.map (·.name) == names && m'.funcs.map (·.name) == names
                && m''.funcs.map (·.name) == names do
              throw (IO.userError s!"{f.path} ({lvl}): the selected, allocated or destructed unit has other functions (names or linkage) than the middle end's {names.map (·.name)}")
            for ((fn, fn'), fd) in (m.funcs.zip m'.funcs).zip m''.funcs do
              let n := regCount fn
              let n' := regCount fn'
              if n' > n then throw (IO.userError s!"{f.path} ({lvl}): {fn.name.name} uses {n'} registers, {n} before")
              let k := spillCount fn (spillAll fn)
              let k' := spillCount fn' (spillAll fn')
              -- Colours are dense from 0, so they are the allocated unit's slots
              -- under `spillAll` (`place` may keep some in registers).
              unless k' == n' do
                throw (IO.userError s!"{f.path} ({lvl}): {fn.name.name} has {n'} colours in {k'} slots")
              unless n ≤ k do
                throw (IO.userError s!"{f.path} ({lvl}): {fn.name.name} has {n} registers in {k} slots")
              if opt then
                before := before + n
                after := after + n'
                let pl := spillCount fd (place fd)
                counts := counts ++ [{ file := f.path.toString, name := fn.name.name, maxId := k, distinct := n, colours := n', placed := pl }]
          checked := checked ++ [f.path.toString]
  unless !saves || after < before do throw (IO.userError s!"the allocator saved no register ({before} before, {after} after)")
  return (checked, counts)

/-- The options the corpus fixtures compile with (the default level, `-O0`). -/
def allocOpts : Compile.Opts := { debugLines := false, debugPrefixMap := [], unitTag := "ra", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }

/-- A source compiled by `Compile.compileUnit`, the compiler the main
theorems are about (which runs the allocator between selection and
emission), as assembly: tests/regalloc-corpus.sh assembles it, links it
with a C driver and compares the run with the host compiler's build of
the same program. -/
def allocAsm (p : LeanCFrontend.Ast.Program) : Except String String := do
  match Compile.compileUnit allocOpts p with
  | .error e => throw s!"compileUnit rejects the program: {reprStr e}"
  | .ok o => return o.asm.print

/-- Whether some block of `f` defines a register that it then reads
after two calls, with no definition of it in between: a value live
across both calls. -/
def liveAcrossTwoCalls (f : Mx.Func) : Bool :=
  f.blocks.any fun lb =>
    let xs := lb.2.body.zipIdx
    let isCall : Mx.Instr → Bool := fun | .call .. | .callInd .. => true | _ => false
    xs.any fun (i, n) => i.defs.any fun v =>
      let later := xs.filter (·.2 > n)
      match (later.filter (isCall ·.1)).map (·.2) with
      | _ :: j2 :: _ =>
        (later.any fun (u, m) => m > j2 && u.uses.contains v &&
          (later.filter (·.2 < m)).all fun (w, _) => !w.defs.contains v) ||
        -- or the terminator reads it, with no definition after `n`
        (lb.2.term.uses.contains v && later.all fun (w, _) => !w.defs.contains v)
      | _ => false

/-- `a` computed, two calls, then `a` returned: live across both, read
by the terminator. -/
def twoCallsBody : List Mx.Instr :=
  [.alu .imul .b32 (r 1) (r 0) (.imm 3), .call { name := "ext" } [⟨.b32, true, r 0, false⟩] none,
   .call { name := "ext" } [⟨.b32, true, r 0, false⟩] none]

def twoCalls : Mx.Func where
  name := { name := "twoCalls" }
  sig := { params := [.cint], ret := some .cint }
  slots := []
  params := [(.b32, r 0)]
  entry := 0
  blocks := [(0, { params := [], body := twoCallsBody, term := .ret (some (.b32, r 1)) })]

/- One call is not two; a read by the terminator counts. -/
#guard !liveAcrossTwoCalls indy && !liveAcrossTwoCalls (Regalloc.func indy) &&
  liveAcrossTwoCalls twoCalls && liveAcrossTwoCalls (Regalloc.func twoCalls)

/-- For tests/regalloc-corpus.sh: the allocated `use` of a preprocessing
fixture keeps a register live across its two calls, so the run tests
that the allocation preserves it. -/
def allocUseAsm (p : LeanCFrontend.Ast.Program) : Except String String := do
  let lc ← (Compile.lower p).mapError reprStr
  -- At the options `allocAsm` compiles with (selection with that level's rules).
  let m0 := selectFor allocOpts (Compile.middleAt allocOpts lc)
  let m := prepare m0
  -- Checked on the unit that is emitted below, not on a second allocation.
  let some f := m.funcs.find? (·.name.name == "use") | throw "no function use"
  let some f0 := m0.funcs.find? (·.name.name == "use") | throw "no function use before allocation"
  unless liveAcrossTwoCalls f do throw "no register of use is live across both calls"
  -- Fewer registers: fewer homes for `place` to fill.
  unless regCount f < regCount f0 do
    throw s!"use: the allocation reuses no register ({regCount f0} before, {regCount f} after)"
  unless m.check do throw "the allocated, destructed unit fails Mx.Unit.check"
  match emit allocOpts m place with
  | .error e => throw s!"the allocated, destructed unit does not emit: {reprStr e}"
  | .ok o =>
    -- The production path compiles to the same assembly.
    unless (allocAsm p).toOption == some o.asm.print do
      throw "compileUnit's assembly is not the allocated unit's"
    return o.asm.print

/-! ### The allocator in `compileUnit`

`compileUnit`'s frames are those of the allocated unit placed by `place`:
smaller than emission's frames for the selected unit itself under
`spillAll` (every register its own slot), which is what `compileUnit`
would give if the back end neither allocated nor placed. -/

/-- A frame table as the proofs read it: each entry's symbol, size and
the offsets of its function's declared slots (`slotOff`, which the
bridge uses to place C objects; `Emit.frameOfSym` finds frames by
symbol). -/
def frameView (fs : List (String × Bridge.FrameLayout)) (m : Mx.Unit) :
    List (String × Nat × List (Option Nat)) :=
  (fs.zip m.funcs).map fun ((l, fl), f) => (l, fl.size, f.slots.map fun d => fl.slotOff d.id)

/-- The frame tables of a source's functions: `compileUnit`'s, the one
emission gives the allocated selected unit, and the one it gives the
selected unit without the allocator; and whether `compileUnit`'s
assembly is the allocated unit's. -/
def frameTables (src : String) : Except String
    (List (String × Nat × List (Option Nat)) × List (String × Nat × List (Option Nat)) ×
      List (String × Nat × List (Option Nat)) × Bool) := do
  let p ← VerifiedCC.IR.Lc.LowerTests.parse src
  let o : Compile.Opts := { debugLines := false, debugPrefixMap := [], unitTag := "fs", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }
  let lc ← (Compile.lower p).mapError reprStr
  let a ← (Compile.compileUnit o p).mapError reprStr
  let m := selectFor o (Compile.middleAt o lc)
  let r ← (emit o (prepare m) place).mapError reprStr
  let b ← (emit o m spillAll).mapError reprStr
  return (frameView a.frames m, frameView r.frames m, frameView b.frames m, a.asm.print == r.asm.print)

/-- Two functions, the second calling the first (internal, so its frame
is under the unit-tagged label), with more temporaries than are live at
once, and C locals (slots) in both. -/
def manyTemps : String :=
  "static int g(int a) { int t = a * 2; return t + 1; } " ++
  "int f(int a, int b) { int x = a + b; int y = x * a; int z = y - b; int w = z + x; return g(w) * y + z; }"

-- `compileUnit`'s frame table (symbols, sizes and slot offsets) and
-- assembly are the allocated unit's emission; each frame is labelled
-- with its function's symbol (`fs.g` for the internal one), every
-- declared slot has an offset, and
-- `f`'s frame is smaller than the unallocated unit's.
#guard match frameTables manyTemps with
  | .ok (a, r, b, same) =>
    a == r && same &&
    match a, b with
    | [(lg, _, sg), (lf, sf, so)], [_, (_, bf, _)] =>
      lg == "fs.g" && lf == "f" && !sg.isEmpty && !so.isEmpty && (sg ++ so).all Option.isSome && sf < bf
    | _, _ => false
  | _ => false

/-- `mxUnit` allocated and destructed (`prepare`, as `compileUnit` emits
it), as assembly, for tests/regalloc-corpus.sh. -/
def mxAsm : Except String String := do
  let m := prepare mxUnit
  unless m.check do throw "the allocated, destructed unit fails Mx.Unit.check"
  match emit { debugLines := false, debugPrefixMap := [], unitTag := "mx", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic } m place with
  | .error e => throw s!"the allocated, destructed unit does not emit: {reprStr e}"
  | .ok o => return o.asm.print

end VerifiedCC.Backend.X64.RegallocTests
