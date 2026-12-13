/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Linearise
import VerifiedCC.IR.Cfg.Check

/-!
# Tests of linearisation, independent of any proof

The blocks `linearise` produces for small `Lc` functions, and the
checker's verdict on them. `scripts/mutation-check.sh` checks that each
rejects its mutation (docs/design/MUTATIONS.md, *Milestone 3, lane B*):

* `lin_straight_line` (`go`: a straight-line run is one block; `seq`
  keeps its order; `ret` has no `free` before it);
* `lin_loop` (`go`: `loop`'s back edge, `ite`'s arms, `exit` to the
  continuation of the right construct, a scope's fall-through `free`);
* `lin_continue_break` (`exitTail`: `exit n` goes to the `n + 1`-th
  enclosing construct's continuation);
* `lin_exit_frees` (`exitTail`: an `exit` frees every scope it leaves,
  innermost first);
* `lin_syms_order` (`linearise` keeps the unit's symbols, and `Cfg.syms`
  their order: globals, then functions in source order, a declared
  function after a defined one where the source has it there);
* `lin_checked` (`Cfg.check` accepts both, and rejects a jump to a
  missing block).
-/

namespace VerifiedCC.Compile.LineariseTests

open VerifiedCC.IR VerifiedCC.Compile

def x0 : Temp .cint := ⟨0⟩
def x1 : Temp .cint := ⟨1⟩
def set1 : Instr := .set x0 (.const (s := true) (w := .b32) 1)
def set2 : Instr := .set x1 (.const (s := true) (w := .b32) 2)

def slots4 : List SlotDecl := [⟨0, 4, 4, true⟩, ⟨1, 4, 4, true⟩, ⟨2, 4, 4, true⟩, ⟨3, 4, 4, true⟩]

def fnOf (body : Lc.Stmt) : Lc.Func :=
  { name := ⟨"f", false⟩, sig := ⟨[], none⟩, slots := slots4, params := [], body }

def blk (body : List Cfg.Inst) (term : Cfg.Term) : Cfg.Block := { params := [], body, term }

/-- `x0 := 1; { slots 2, 3: x1 := 2; return; }`: one block, the
instructions in order, the scope allocated, no `free` before the
return. -/
theorem lin_straight_line :
    (lineariseFunc (fnOf (.seq (.instr set1) (.scope [2, 3] (.seq (.instr set2) (.ret none)))))).blocks =
      [(0, blk [.op set1, .alloc [2, 3], .op set2] (.ret none))] := rfl

/-- `{ slot 0: block { loop { if (x0) ; else exit 1; x0 := 1;
{ slot 1: if (x0) exit 1; } } } }`, a `while (x0)` loop whose body may
`break` from inside a scope. Block 5 is the entry, 1 the loop head (the
back edge from block 2), 0 the continuation of the `block` (free slot 0,
return), 3 the `break` (free slot 1, then to 0). -/
theorem lin_loop :
    lineariseFunc (fnOf (.scope [0] (.block (.loop (.seq (.ite (.temp x0) .skip (.exit 1))
      (.seq (.instr set1) (.scope [1] (.ite (.temp x0) (.exit 1) .skip)))))))) =
    { name := ⟨"f", false⟩, sig := ⟨[], none⟩, slots := slots4, params := [], entry := 5,
      blocks := [(0, blk [.free [0]] (.ret none)),
                 (2, blk [.free [1]] (.jump ⟨1, []⟩)),
                 (3, blk [.free [1]] (.jump ⟨0, []⟩)),
                 (4, blk [.op set1, .alloc [1]] (.branch (.temp x0) ⟨3, []⟩ ⟨2, []⟩)),
                 (1, blk [] (.branch (.temp x0) ⟨4, []⟩ ⟨0, []⟩)),
                 (5, blk [.alloc [0]] (.jump ⟨1, []⟩))] } := rfl

/-- `{ slot 0: block { { slots 1, 2: { slot 3: exit 0; } } } }`: the
`exit` frees slot 3, then slots 1 and 2 (in one `free`), then jumps to
the continuation of the `block`, which frees slot 0. -/
theorem lin_exit_frees :
    (lineariseFunc (fnOf (.scope [0] (.block (.scope [1, 2] (.scope [3] (.exit 0))))))).blocks =
      [(0, blk [.free [0]] (.ret none)),
       (1, blk [.alloc [0], .alloc [1, 2], .alloc [3], .free [3, 1, 2]] (.jump ⟨0, []⟩))] := rfl

/-- `loop { block { if (x0) exit 0; else exit 1; } x1 := 2; }`:
`exit 0` leaves the `block` (a `continue`: to block 2, then the back
edge), `exit 1` the `loop` (a `break`: to block 0, the return). -/
theorem lin_continue_break :
    (lineariseFunc (fnOf (.loop (.seq (.block (.ite (.temp x0) (.exit 0) (.exit 1))) (.instr set2))))).blocks =
      [(0, blk [] (.ret none)), (2, blk [.op set2] (.jump ⟨1, []⟩)),
       (1, blk [] (.branch (.temp x0) ⟨2, []⟩ ⟨0, []⟩)), (3, blk [] (.jump ⟨1, []⟩))] := rfl

/-- A unit with the two functions above. -/
def unitL : Lc.Unit :=
  { target := "x86_64-linux", globals := [], decls := [],
    funcs := [fnOf (.seq (.instr set1) (.scope [2, 3] (.seq (.instr set2) (.ret none)))),
              fnOf (.scope [0] (.block (.loop (.seq (.ite (.temp x0) .skip (.exit 1))
                (.seq (.instr set1) (.scope [1] (.ite (.temp x0) (.exit 1) .skip)))))))] }

/-- A function whose jump has no target block. -/
def badUnit : Cfg.Unit :=
  { target := "x86_64-linux", globals := [], decls := [],
    funcs := [{ name := ⟨"f", false⟩, sig := ⟨[], none⟩, slots := [], params := [], entry := 0,
                blocks := [(0, blk [] (.jump ⟨1, []⟩))] }] }

/-- The checker accepts the linearised unit, and rejects `badUnit`. -/
theorem lin_checked : Cfg.check (linearise unitL) = true ∧ Cfg.check badUnit = false := by
  decide

/-- A unit with a global `g`, then a defined `f`, then a declared `h`,
in that source order (`Lc.Unit.syms`, the C semantics' `C.unitSyms`):
the linearised unit's symbols are in that order, not globals, declared
functions, defined functions. -/
def unitSym : Lc.Unit :=
  { target := "x86_64-linux", syms := [⟨"g", false⟩, ⟨"f", false⟩, ⟨"h", false⟩],
    globals := [{ name := ⟨"g", false⟩, size := 4, align := 4, readOnly := false, init := none }],
    decls := [⟨⟨"h", false⟩, ⟨[], none⟩⟩], funcs := [fnOf .skip] }

theorem lin_syms_order : Cfg.syms [linearise unitSym] = [⟨none, "g"⟩, ⟨none, "f"⟩, ⟨none, "h"⟩] := by decide

end VerifiedCC.Compile.LineariseTests
