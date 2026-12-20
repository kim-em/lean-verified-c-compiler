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
* a `#guard` (`Cfg.check` accepts both, and rejects a jump to a
  missing block).
-/

namespace VerifiedCC.Compile.LineariseTests

open VerifiedCC.IR VerifiedCC.Compile

def x0 : Temp .cint := ⟨0⟩
def x1 : Temp .cint := ⟨1⟩
def set1 : Instr := .set x0 (.const (s := true) (w := .b32) 1)
def set2 : Instr := .set x1 (.const (s := true) (w := .b32) 2)

/-- `int`, the slots' declared type. -/
def intQ : LeanCFrontend.Ast.QualType := .mk (.int .int) {} none

def slots4 : List SlotDecl := [⟨0, 4, 4, true, [], false, intQ⟩, ⟨1, 4, 4, true, [], false, intQ⟩, ⟨2, 4, 4, true, [], false, intQ⟩, ⟨3, 4, 4, true, [], false, intQ⟩]

def fnOf (body : Lc.Stmt) : Lc.Func :=
  { name := ⟨"f", false⟩, sig := { params := [], ret := none }, slots := slots4, params := [], body }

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
    (lineariseFunc (fnOf (.scope [0] (.block (.loop (.seq (.ite (.temp x0) .skip (.exit 1))
      (.seq (.instr set1) (.scope [1] (.ite (.temp x0) (.exit 1) .skip))))))))).erasePos =
    { name := ⟨"f", false⟩, sig := { params := [], ret := none }, slots := slots4, params := [], entry := 5,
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
    funcs := [{ name := ⟨"f", false⟩, sig := { params := [], ret := none }, slots := [], params := [], entry := 0,
                blocks := [(0, blk [] (.jump ⟨1, []⟩))] }] }

/- The checker accepts the linearised unit, and rejects `badUnit`
(evaluated: the checker's hash sets do not reduce in the kernel). -/
#guard Cfg.check (linearise unitL) && !Cfg.check badUnit

/-- A unit with a global `g`, then a defined `f`, then a declared `h`,
in that source order (`Lc.Unit.syms`, the C semantics' `C.unitSyms`):
the linearised unit's symbols are in that order, not globals, declared
functions, defined functions. -/
def unitSym : Lc.Unit :=
  { target := "x86_64-linux", syms := [⟨"g", false⟩, ⟨"f", false⟩, ⟨"h", false⟩],
    globals := [{ name := ⟨"g", false⟩, size := 4, align := 4, readOnly := false, init := none }],
    decls := [⟨⟨"h", false⟩, { params := [], ret := none }, false⟩], funcs := [fnOf .skip] }

theorem lin_syms_order : Cfg.syms [linearise unitSym] = [⟨none, "g"⟩, ⟨none, "f"⟩, ⟨none, "h"⟩] := by decide

/-! ### `switch` and `goto` -/

/-- `x0` in `lo ... hi`, the test of a `case` label. -/
def inRange (lo hi : BitVec 32) : Expr .cint :=
  .bin .and (.cmp .ge (.temp x0) (.const (s := true) (w := .b32) lo))
    (.cmp .le (.temp x0) (.const (s := true) (w := .b32) hi))

/-- `switch (x0) { case 1: x0 = 1; case 2 ... 3: x1 = 2; break; default: ; }`
(labels 0, 1, 2): block 5, the entry, tests `case 1`, then block 4
`case 2 ... 3`, then the `default` label's block 2; `case 1`'s block 0
falls through to `case 2`'s block 1, whose `break` goes to block 3,
after the `switch`. -/
def sw1 : Lc.Stmt :=
  .switch (.temp x0) (.seq (.case 0 1 1 (.instr set1)) (.seq (.case 1 2 3 (.seq (.instr set2) (.exit 0))) (.dflt 2 .skip)))

theorem lin_switch :
    (lineariseFunc (fnOf sw1)).erasePos =
    { name := ⟨"f", false⟩, sig := { params := [], ret := none }, slots := slots4, params := [], entry := 5,
      blocks := [(3, blk [] (.ret none)), (2, blk [] (.jump ⟨3, []⟩)), (1, blk [.op set2] (.jump ⟨3, []⟩)),
                 (0, blk [.op set1] (.jump ⟨1, []⟩)), (4, blk [] (.branch (inRange 2 3) ⟨1, []⟩ ⟨2, []⟩)),
                 (5, blk [] (.branch (inRange 1 1) ⟨0, []⟩ ⟨4, []⟩))] } := rfl

/-- `{ slot 0: goto L; { slot 1: L: return; } }`: the `goto` keeps slot
0's scope, which encloses it, and enters slot 1's (an `alloc`) before
the jump to label 0. -/
def gt1 : Lc.Stmt := .scope [0] (.seq (.goto 0 [[0], [1]]) (.scope [1] (.label 0 (.ret none))))

theorem lin_goto_enter :
    (lineariseFunc (fnOf gt1)).blocks =
      [(0, blk [] (.ret none)), (1, blk [.alloc [0], .alloc [1]] (.jump ⟨0, []⟩))] := rfl

/-- `{ slot 0: { slot 1: goto L; } } L: return;`: the `goto` frees slots
1 and 0, innermost first, with one `free`. -/
def gt2 : Lc.Stmt := .seq (.scope [0] (.scope [1] (.goto 0 []))) (.label 0 (.ret none))

theorem lin_goto_leave :
    (lineariseFunc (fnOf gt2)).blocks =
      [(0, blk [] (.ret none)), (1, blk [.alloc [0], .alloc [1], .free [1, 0]] (.jump ⟨0, []⟩))] := rfl

/-- A 64-bit unsigned temp, the promoted type of an `unsigned long`
controlling expression. -/
def u2 : Temp (.int .b64 false) := ⟨2⟩

/-- `switch (u2) { case 4294967296: x0 = 1; }`: the chain compares at the
controlling expression's type (unsigned, 64 bits), with the case value
as a 64-bit constant, so it is not limited to `int` (C17 6.8.4.2p5: the
case values are converted to the promoted type). Block 2 is the entry,
block 0 the `case`, block 1 after the `switch`. -/
theorem lin_switch_u64 :
    (lineariseFunc (fnOf (.switch (.temp u2) (.case 0 4294967296 4294967296 (.instr set1))))).blocks =
      [(1, blk [] (.ret none)), (0, blk [.op set1] (.jump ⟨1, []⟩)),
       (2, blk [] (.branch (.bin .and (.cmp .ge (.temp u2) (.const (s := false) (w := .b64) 4294967296))
          (.cmp .le (.temp u2) (.const (s := false) (w := .b64) 4294967296))) ⟨0, []⟩ ⟨1, []⟩))] := rfl

/-- `Lc.caseFits`: a case value must be one of the controlling type's
values: `2^32` is an `unsigned long` value but not an `int` one, and
`-1` is an `int` value but not an `unsigned long` one (the frontend has
already converted it, 6.8.4.2p5). -/
theorem case_fits_types :
    Lc.caseFits .b64 false 4294967296 = true ∧ Lc.caseFits .b32 true 4294967296 = false ∧
      Lc.caseFits .b32 true (-1) = true ∧ Lc.caseFits .b64 false (-1) = false := by
  decide

/-- `switch (x0) { case 0: { break-from-block; } x1 = 2; }` as
`switch (x0) (case 0 (block (exit 0); x1 = 2))`: the `exit 0` inside the
`block` nested in the `switch` body leaves that `block` (block 0 jumps
to block 2, `x1 = 2`), not the `switch` (block 1, after it); the
`switch` counts for `exit` only where it is the innermost enclosing
construct (`Lc.Stmt.switch`). -/
theorem lin_switch_exit_depth :
    (lineariseFunc (fnOf (.switch (.temp x0) (.case 0 0 0 (.seq (.block (.exit 0)) (.instr set2)))))).blocks =
      [(1, blk [] (.ret none)), (2, blk [.op set2] (.jump ⟨1, []⟩)), (0, blk [] (.jump ⟨2, []⟩)),
       (3, blk [] (.branch (inRange 0 0) ⟨0, []⟩ ⟨1, []⟩))] := rfl

/-- A `switch` jumps only to `case` and `dflt`, a `goto` only to
`label` (`Lc.Stmt.label`, `case`, `dflt`): `default` finds no `label`,
a `goto 0` to the `case` numbered 0 fails `Func.check` (`gotosOk`), and
one to a `label` inside the `switch` body passes it. -/
theorem lc_jump_kinds :
    (Lc.selectCase 0 (.label 0 .skip)).isSome = false ∧
      (fnOf (.seq (.goto 0 []) (.switch (.temp x0) (.case 0 1 1 .skip)))).check = false ∧
      (fnOf (.seq (.goto 0 []) (.switch (.temp x0) (.label 0 (.case 1 1 1 .skip))))).check = true := by
  decide

/-- `Lc.Func.check` asks a `goto`'s path to be the scopes on the way to
its label, and the labels to be `0`, ..., `n - 1`. -/
theorem lc_goto_checked :
    (fnOf gt1).check = true ∧ (fnOf (.scope [0] (.seq (.goto 0 [[1]]) (.scope [1] (.label 0 (.ret none)))))).check = false ∧
      (fnOf (.label 1 .skip)).check = false ∧ (fnOf sw1).check = true := by
  decide

/-- `trap` is linearised to a block ending in the terminator `trap`. -/
theorem lin_trap (env : List Linearise.Ctl) (k : Linearise.Tail) (st : Linearise.St) :
    (Linearise.go .trap env k st).1 = ([], .trap) := rfl

end VerifiedCC.Compile.LineariseTests
