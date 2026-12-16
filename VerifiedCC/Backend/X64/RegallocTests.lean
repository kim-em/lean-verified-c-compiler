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
* small functions: registers whose lives do not overlap share a colour
  (`disjoint_share`), interfering ones do not (`interfere_differ`); a
  64-bit copy's two sides share one (`copy_coalesced`), a 32-bit move's
  do not (`narrow_move_differs`: it is not a copy, since it changes the
  upper bits); a call's result may share an argument's colour when the
  argument dies at the call (`call_result_shares`), not when it is live
  after (`call_arg_live_differs`); a function's parameters, used or not,
  are distinct (`fparams_distinct`), as are a block's parameters and
  what is live into the block (`bparams_distinct`); an edge argument and
  its parameter share a colour (`edge_coalesced`);
* the corpus (`checkCorpus`): every program of `tests/intake/accept`
  without a header selects to units whose allocation passes
  `Mx.Unit.check` and emits, uses no more registers than the selected
  code in every function, and fewer in at least one.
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

/-! ## The corpus -/

def checkCorpus : IO PUnit := do
  let dir : System.FilePath := "tests/intake/accept"
  let cs := (← dir.readDir).filter (·.path.extension == some "c")
  if cs.isEmpty then throw (IO.userError s!"no C files in {dir}")
  let mut before := 0
  let mut after := 0
  for f in cs do
    let src ← IO.FS.readFile f.path
    if (src.splitOn "#include").length > 1 then continue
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
        for fn in m.funcs do
          let n := regCount fn
          let n' := regCount (Regalloc.func fn)
          if n' > n then throw (IO.userError s!"{f.path}: {fn.name.name} uses {n'} registers, {n} before")
          before := before + n
          after := after + n'
  unless after < before do throw (IO.userError s!"the allocator saved no register ({before} before, {after} after)")

#eval checkCorpus

end VerifiedCC.Backend.X64.RegallocTests
