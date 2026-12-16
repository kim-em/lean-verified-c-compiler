/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Regalloc
import VerifiedCC.Backend.X64.Mx.SelectTests
import VerifiedCC.Compile.Pipeline
import VerifiedCC.IR.Lc.LowerTests

/-!
# Tests of the register allocator (`Backend/X64/Regalloc.lean`)

Independent of the proofs (`Proof/Alloc`), which say that renaming by any
colouring that respects liveness refines; these check what the colouring
is.

* `inc_alloc`: the allocated `inc` of `SelectTests` uses two registers,
  in the exact code given;
* `all_alloc_check`: the allocated unit of `SelectTests.allU` (every
  instruction and expression former) passes `Mx.Unit.check`, with fewer
  registers;
* small functions: a dead write before a `ret` does not take the
  returned register's colour (`retDead`); registers whose lives do not
  overlap share a colour
  (`disjoint_share`), interfering ones do not (`interfere_differ`); a
  64-bit copy's two sides share one (`copy_coalesced`), a 32-bit move's
  do not (`narrow_move_differs`: it is not a copy, since it changes the
  upper bits); a call's result may share an argument's colour when the
  argument dies at the call (`call_result_shares`), not when it is live
  after (`call_arg_live_differs`); a function's parameters, used or not,
  are distinct (`fparams_distinct`), as are a block's parameters and
  what is live into the block (`bparams_distinct`); an edge argument and
  its parameter share a colour (`edge_coalesced`); a division's two
  destinations differ even when one is dead (`divBoth`); a dead write in
  a loop body does not take the colour of a register live around the
  back edge (`loop`); the live-in sets of a chain of twenty diamonds are
  exactly the two registers live through them, without repetitions
  (`diamonds`); a chain of a thousand blocks is solved in two rounds,
  and one of sixteen thousand in time linear in its length (`jumps`);
* the corpus (`checkCorpus`, run by tests/regalloc-corpus.sh): every
  program of `tests/intake/accept` without an `#include` selects to
  units whose allocation passes `Mx.Unit.check` and emits, uses no more
  registers than the selected code in every function, and fewer in at
  least one; the script lists the programs skipped;
* a run (`allocAsm`, by tests/regalloc-corpus.sh): tests/regalloc/call.c,
  whose values are live across external calls, compiled with the
  allocator, behaves as the host compiler's build.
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
         body := [.mov .b32 (r 1) (.imm 0), .mov .b32 (r 1) (.imm 0), .store .b32 { base := .slot 0 } (.reg (r 0))],
         term := .jmp ⟨0, []⟩ }),
   (0, { params := [],
         body := [.mov .b32 (r 1) (.mem { base := .slot 0 }), .alu .add .b32 (r 0) (r 1) (.imm 1),
           .mov .b32 (r 1) (.reg (r 0))],
         term := .ret (some (.b32, r 1)) })]

#guard (Regalloc.func SelectTests.incMx).blocks == incAlloc
#guard regCount SelectTests.incMx = 4 && regCount (Regalloc.func SelectTests.incMx) = 2

#guard (Regalloc.unit (select SelectTests.allU)).check
#guard ((select SelectTests.allU).funcs.map fun f => (regCount f, regCount (Regalloc.func f))) == [(20, 7), (4, 2)]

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

/-- `r1 := 1; r2 := 2; r3 := r1 + r2`: both live at once. -/
def both : Mx.Func :=
  fn1 [.mov .b64 (r 1) (.imm 1), .mov .b64 (r 2) (.imm 2), .alu .add .b64 (r 3) (r 1) (.reg (r 2))] (r 3)

#guard σ both (r 1) != σ both (r 2)

/-- `r1 := 1; r2 := r1 (64-bit copy); r3 := r1 + r2`. -/
def copy64 : Mx.Func :=
  fn1 [.mov .b64 (r 1) (.imm 1), .mov .b64 (r 2) (.reg (r 1)), .alu .add .b64 (r 3) (r 1) (.reg (r 2))] (r 3)

#guard σ copy64 (r 1) == σ copy64 (r 2)

/-- As `copy64` with a 32-bit move, which zero-extends: not a copy. -/
def move32 : Mx.Func :=
  fn1 [.mov .b64 (r 1) (.imm 1), .mov .b32 (r 2) (.reg (r 1)), .alu .add .b64 (r 3) (r 1) (.reg (r 2))] (r 3)

#guard σ move32 (r 1) != σ move32 (r 2)

/-- `r1 := 1; r2 := f(r1); ret r2`: the argument dies at the call. -/
def callDies : Mx.Func :=
  fn1 [.mov .b64 (r 1) (.imm 1), .call { name := "f" } [⟨.b32, true, r 1⟩] (some (.b32, r 2))] (r 2)

#guard σ callDies (r 1) == σ callDies (r 2)

/-- `r1 := 1; r2 := f(r1); r3 := r1 + r2; ret r3`: the argument is live
after the call. -/
def callLive : Mx.Func :=
  fn1 [.mov .b64 (r 1) (.imm 1), .call { name := "f" } [⟨.b32, true, r 1⟩] (some (.b32, r 2)),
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

/-- `r3, r4 := r1 / r2, r1 % r2; ret r3`: the remainder is dead, but
both destinations are written at once, so they must differ. -/
def divBoth : Mx.Func :=
  fn1 [.mov .b64 (r 1) (.imm 7), .mov .b64 (r 2) (.imm 3), .div true .b64 (some (r 3)) (some (r 4)) (r 1) (r 2)] (r 3)

#guard σ divBoth (r 3) != σ divBoth (r 4)

/-- A loop: `b0: r1 := 1; jmp b1`, `b1: if r1 = 0 then b2 else b3`,
`b2: r5 := 9; jmp b1` (`r5` dead), `b3: ret r1`. `r1` is read only in the
header, so it is live in the body only around the back edge, and the
dead write in the body must not take its colour. -/
def loop : Mx.Func :=
  { name := { name := "l" }, sig := { params := [], ret := some .cint }, slots := [], params := [], entry := 0,
    blocks := [
      (0, { params := [], body := [.mov .b64 (r 1) (.imm 1)], term := .jmp ⟨1, []⟩ }),
      (1, { params := [], body := [], term := .br .b64 .e (r 1) (.imm 0) ⟨2, []⟩ ⟨3, []⟩ }),
      (2, { params := [], body := [.mov .b64 (r 5) (.imm 9)], term := .jmp ⟨1, []⟩ }),
      (3, { params := [], body := [], term := .ret (some (.b32, r 1)) })] }

#guard σ loop (r 5) != σ loop (r 1)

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
start and returned at the end. Liveness takes two Gauss–Seidel rounds
(one that propagates `r1` to the start, one that finds nothing new);
round-robin rounds that see only the previous round's sets would need
`n`, each scanning every block, which made 300 blocks take seconds. -/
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

/-! ## The corpus -/

/-- Whether a source has an `#include` directive, in any spelling
(C17 6.10p2: white space may precede and follow the `#`). The corpus
check parses without preprocessing, so it skips these sources. -/
def hasInclude (src : String) : Bool :=
  (src.splitOn "\n").any fun line =>
    match line.toList.dropWhile Char.isWhitespace with
    | '#' :: rest => (rest.dropWhile Char.isWhitespace).take 7 == "include".toList
    | _ => false

#guard hasInclude "int x;\n#include <stdio.h>\n"
#guard hasInclude "  #  include \"a.h\"\n"
#guard hasInclude "# include <a.h>"
#guard !hasInclude "int include;\n#define X 1\n"

/-- The corpus check: every source of `tests/intake/accept` without an
`#include` is parsed, lowered, selected and allocated; the allocated
unit must pass `Mx.Unit.check` and emit, no function may use more
registers than before, and the allocator must save some. Returns the
sources checked and those skipped. Run by tests/regalloc-corpus.sh,
not by the build (it reads the fixtures, which the build does not
track). -/
def checkCorpus : IO (List String × List String) := do
  let dir : System.FilePath := "tests/intake/accept"
  let cs := ((← dir.readDir).filter (·.path.extension == some "c")).qsort (·.fileName < ·.fileName)
  if cs.isEmpty then throw (IO.userError s!"no C files in {dir}")
  let mut before := 0
  let mut after := 0
  let mut checked := []
  let mut skipped := []
  for f in cs do
    let src ← IO.FS.readFile f.path
    if hasInclude src then
      skipped := skipped ++ [f.fileName]
      continue
    match Lc.LowerTests.parse src with
    | .error e => throw (IO.userError s!"{f.path}: {e}")
    | .ok p =>
      match Compile.lower p with
      | .error e => throw (IO.userError s!"{f.path}: not lowered: {reprStr e}")
      | .ok lc =>
        let m := select (Compile.linearise lc)
        let m' := Regalloc.unit m
        unless m'.check do throw (IO.userError s!"{f.path}: the allocated unit fails Mx.Unit.check")
        unless (emit { unitTag := "u1" } m' spillAll).isOk do
          throw (IO.userError s!"{f.path}: the allocated unit does not emit")
        for (fn, fn') in m.funcs.zip m'.funcs do
          let n := regCount fn
          let n' := regCount fn'
          if n' > n then throw (IO.userError s!"{f.path}: {fn.name.name} uses {n'} registers, {n} before")
          before := before + n
          after := after + n'
        checked := checked ++ [f.fileName]
  if checked.isEmpty then throw (IO.userError s!"no C file in {dir} without an #include")
  unless after < before do throw (IO.userError s!"the allocator saved no register ({before} before, {after} after)")
  return (checked, skipped)

/-- A source compiled by the baseline pipeline with the allocator
between selection and emission, as assembly: tests/regalloc-corpus.sh
assembles it, links it with a C driver and compares the run with the
host compiler's build of the same program. -/
def allocAsm (src : String) : Except String String := do
  let p ← Lc.LowerTests.parse src
  let lc ← (Compile.lower p).mapError reprStr
  let m := Regalloc.unit (select (Compile.linearise lc))
  unless m.check do throw "the allocated unit fails Mx.Unit.check"
  match emit { unitTag := "ra" } m spillAll with
  | .error e => throw s!"the allocated unit does not emit: {reprStr e}"
  | .ok _ => return (emitUnit { unitTag := "ra" } m spillAll).asm.print

end VerifiedCC.Backend.X64.RegallocTests
