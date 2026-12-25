/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Linearise
import VerifiedCC.IR.Cfg.Check
import VerifiedCC.IR.Cfg.SemTests
import VerifiedCC.IR.Instr.Sem
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.VolChecks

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

The dynamic statements (milestone 9): `Lc.Func.DynScoped`'s cases, and
linearised dynamic code run with the `Cfg` semantics from the generated
entry block (`entryState`): the death order of
`int a[n]; { int x = 1; return x; }` (`lin_death_order`), a loop's
`break` with one merged `free` (`lin_loop_merged_free`), two zero-byte
arrays live at once (`lin_zero_twice`), a `const` array's typed block
and the store into it refused (`lin_const_vla`), a plain store into a
`volatile` array refused (`lin_volatile_vla`), a return under two
arrays, a fixed-size automatic local (C17 6.2.4p6) and `alloca` blocks (`lin_ret_death_order`), an array's scope ending by
fallthrough before an `alloca` (`lin_fallthrough_free`), a `goto` out of
an array's and a fixed-size automatic local's scope into another scope
(`lin_goto_dyn`), a `switch` inside an array's scope dispatching to a
`case`, to the `default`, and past the `switch`
(`lin_switch_dyn_case`, `lin_switch_dyn_default`,
`lin_switch_dyn_miss`), and the `alloca` blocks freed by the return
added at the end of a body (`lin_implicit_ret`). The runs that return a
value return it into a caller's destination (`stkR`).
-/

namespace VerifiedCC.Compile.LineariseTests

open VerifiedCC.IR VerifiedCC.Compile

def x0 : Temp .cint := ⟨0⟩
def x1 : Temp .cint := ⟨1⟩
def set1 : Instr := .set x0 (.const (s := true) (w := .b32) 1)
def set2 : Instr := .set x1 (.const (s := true) (w := .b32) 2)

/-- `int`, the slots' declared type. -/
def intQ : LeanCFrontend.Ast.QualType := .mk (.int .int) {} none

def slots4 : List SlotDecl := [⟨0, 4, 4, false, intQ⟩, ⟨1, 4, 4, false, intQ⟩, ⟨2, 4, 4, false, intQ⟩, ⟨3, 4, 4, false, intQ⟩]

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

/-! ### The dynamic stack discipline (`Lc.Func.DynScoped`) -/

def n4 : Expr .size := .const (BitVec.ofNat 64 4)

/-- A function with the dynamic slot 9 (and 8). -/
def dynFn (body : Lc.Stmt) : Lc.Func := { fnOf body with dyns := [{ id := 8 }, { id := 9 }] }

/-- `Lc.Func.DynScoped`'s counterexamples (docs/design/VLA.md section
4.1), each beside an accepted control: two instances of one slot live at
once (refused by `Stmt.dyn` itself, not only by `Func.OneDynSite`); a `goto` into the region of an allocation (its label's stack has
the instance, the `goto`'s has not); a `switch` dispatch into such a
region; a second `dynFree` of an ended instance; a `dynExit` of one; a
`ret` in the region without a `dynExit` (`dynAlloc 9; ret; dynFree [9]`,
which ends with the empty stack, so only the `ret` refuses it); and the controls `dynAlloc 9;
dynFree [9]; ret`, the `goto` and `switch` targets before the
allocation, and `dynExit [9] ret` in the region. A jump's fall-through
(unreachable) keeps the stack it starts with, so the region's closing
`dynFree` follows it, as in structured code. -/
theorem dynScoped_cases :
    ¬ (dynFn (.seq (.dynAlloc 9 n4 [n4]) (.seq (.dynAlloc 9 n4 [n4]) (.seq (.dynFree [9, 9]) (.ret none))))).DynScoped ∧
      (let f := dynFn (.seq (.dynAlloc 9 n4 [n4]) (.seq (.dynAlloc 9 n4 [n4]) (.seq (.dynFree [9, 9]) (.ret none))))
       f.body.dyn f.dynLabels [] [] = none) ∧
      (dynFn (.seq (.dynAlloc 9 n4 [n4]) (.seq (.dynFree [9]) (.ret none)))).DynScoped ∧
      ¬ (dynFn (.seq (.goto 0 []) (.seq (.dynAlloc 9 n4 [n4]) (.label 0 (.seq (.dynFree [9]) (.ret none)))))).DynScoped ∧
      (dynFn (.seq (.goto 0 []) (.label 0 (.seq (.dynAlloc 9 n4 [n4]) (.seq (.dynFree [9]) (.ret none)))))).DynScoped ∧
      ¬ (dynFn (.switch (.temp x0) (.seq (.dynAlloc 9 n4 [n4]) (.case 0 0 0 (.dynFree [9]))))).DynScoped ∧
      (dynFn (.switch (.temp x0) (.case 0 0 0 (.seq (.dynAlloc 9 n4 [n4]) (.dynFree [9]))))).DynScoped ∧
      ¬ (dynFn (.seq (.dynAlloc 9 n4 [n4]) (.seq (.dynFree [9]) (.seq (.dynFree [9]) (.ret none))))).DynScoped ∧
      ¬ (dynFn (.seq (.dynAlloc 9 n4 [n4]) (.seq (.dynFree [9]) (.dynExit [9] (.ret none))))).DynScoped ∧
      ¬ (dynFn (.seq (.dynAlloc 9 n4 [n4]) (.seq (.ret none) (.dynFree [9])))).DynScoped ∧
      (dynFn (.seq (.dynAlloc 9 n4 [n4]) (.seq (.dynExit [9] (.ret none)) (.dynFree [9])))).DynScoped := by
  decide

/-- Innermost first: `dynAlloc 8; dynAlloc 9` is ended by `dynFree [9, 8]`
and by `dynExit [9, 8] ret`, not in the other order; an `exit` out of a
`loop` from the region of an allocation inside it needs a `dynExit`. -/
theorem dynScoped_order :
    (dynFn (.seq (.dynAlloc 8 n4 [n4]) (.seq (.dynAlloc 9 n4 [n4]) (.seq (.dynFree [9, 8]) (.ret none))))).DynScoped ∧
      ¬ (dynFn (.seq (.dynAlloc 8 n4 [n4]) (.seq (.dynAlloc 9 n4 [n4]) (.seq (.dynFree [8, 9]) (.ret none))))).DynScoped ∧
      (dynFn (.seq (.dynAlloc 8 n4 [n4]) (.seq (.dynAlloc 9 n4 [n4])
        (.seq (.dynExit [9, 8] (.ret none)) (.dynFree [9, 8]))))).DynScoped ∧
      ¬ (dynFn (.seq (.dynAlloc 8 n4 [n4]) (.seq (.dynAlloc 9 n4 [n4])
        (.seq (.dynExit [8, 9] (.ret none)) (.dynFree [9, 8]))))).DynScoped ∧
      ¬ (dynFn (.block (.loop (.seq (.dynAlloc 9 n4 [n4]) (.seq (.exit 1) (.dynFree [9])))))).DynScoped ∧
      (dynFn (.block (.loop (.seq (.dynAlloc 9 n4 [n4]) (.seq (.dynExit [9] (.exit 1)) (.dynFree [9])))))).DynScoped := by
  decide

/-! #### One allocation site per dynamic slot

`Stmt.dyn` names instances by their slots, so `Func.OneDynSite` refuses a
second `dynAlloc` site of a slot. Below, `A` is `dynAlloc 9 n4` and `F`
is `dynFree [9]`. Each refused function has two sites of slot 9. The
stacks agree at every boundary, but at some boundary they hold
different instances. -/

def A : Lc.Stmt := .dynAlloc 9 n4 [n4]
def F : Lc.Stmt := .dynFree [9]

/-- A `goto` arriving with the other arm's instance:
`if c { A; goto L; F } else { A; L: F }`, bare and through `dynExit`
(`dynAlloc 8; dynExit [8] (goto L); dynFree [8, 9]` in the first arm). -/
theorem oneSite_goto :
    ¬ (dynFn (.seq (.ite (.temp x0) (.seq A (.seq (.goto 0 []) F)) (.seq A (.label 0 F))) (.ret none))).DynScoped ∧
      ¬ (dynFn (.seq (.ite (.temp x0)
          (.seq A (.seq (.dynAlloc 8 n4 [n4]) (.seq (.dynExit [8] (.goto 0 [])) (.dynFree [8, 9]))))
          (.seq A (.label 0 F))) (.ret none))).DynScoped := by
  decide

/-- A `switch` whose dispatch and fallthrough reach a `case` or the
`default` with different instances: `A; switch c { case 0: F; A; case 1:
skip }; F`, and the same with `default`. -/
theorem oneSite_switch :
    ¬ (dynFn (.seq A (.seq (.switch (.temp x0) (.seq (.case 0 0 0 (.seq F A)) (.case 1 1 1 .skip)))
        (.seq F (.ret none))))).DynScoped ∧
      ¬ (dynFn (.seq A (.seq (.switch (.temp x0) (.seq (.case 0 0 0 (.seq F A)) (.dflt 1 .skip)))
        (.seq F (.ret none))))).DynScoped := by
  decide

/-- A compound statement falling through, or a loop's back edge, with a
replacement instance: `A; X { F; A }; F` for `X` a `block`, a `scope`, an
`if` arm, a `loop`, and a `switch` whose only label is `default`. -/
theorem oneSite_fallthrough :
    ¬ (dynFn (.seq A (.seq (.block (.seq F A)) (.seq F (.ret none))))).DynScoped ∧
      ¬ (dynFn (.seq A (.seq (.scope [] (.seq F A)) (.seq F (.ret none))))).DynScoped ∧
      ¬ (dynFn (.seq A (.seq (.ite (.temp x0) (.seq F A) .skip) (.seq F (.ret none))))).DynScoped ∧
      ¬ (dynFn (.seq A (.seq (.loop (.seq F A)) (.seq F (.ret none))))).DynScoped ∧
      ¬ (dynFn (.seq A (.seq (.switch (.temp x0) (.dflt 0 (.seq F A))) (.seq F (.ret none))))).DynScoped := by
  decide

/-- An `exit` carrying a replacement out of a `block`:
`A; block { F; A; exit 0 }; F`, bare and through `dynExit [8]`. -/
theorem oneSite_exit :
    ¬ (dynFn (.seq A (.seq (.block (.seq F (.seq A (.exit 0)))) (.seq F (.ret none))))).DynScoped ∧
      ¬ (dynFn (.seq A (.seq (.block (.seq F (.seq A (.seq (.dynAlloc 8 n4 [n4])
          (.seq (.dynExit [8] (.exit 0)) (.dynFree [8]))))))
        (.seq F (.ret none))))).DynScoped := by
  decide

/-- `A; F; A; F` is refused by design (two sites of slot 9), though no
two instances are live at once. Reuse goes through one site:
`block { loop { A; F; if c exit 1 } }` is accepted. -/
theorem oneSite_reuse :
    ¬ (dynFn (.seq A (.seq F (.seq A (.seq F (.ret none)))))).DynScoped ∧
      ¬ (dynFn (.seq A (.seq F (.seq A (.seq F (.ret none)))))).OneDynSite ∧
      (dynFn (.seq (.block (.loop (.seq A (.seq F (.ite (.temp x0) (.exit 1) .skip))))) (.ret none))).DynScoped := by
  decide

def xp : Temp .ptr := ⟨5⟩

/-- An `alloca` while a dynamic slot is live is refused; before its
allocation or after its free, accepted; and an `alloca` in a function
with no dynamic slot is checked and accepted. -/
theorem dynScoped_alloca :
    ¬ (dynFn (.seq A (.seq (.alloca xp n4) (.seq F (.ret none))))).DynScoped ∧
      (dynFn (.seq A (.seq F (.seq (.alloca xp n4) (.ret none))))).DynScoped ∧
      (dynFn (.seq (.alloca xp n4) (.seq A (.seq F (.ret none))))).DynScoped ∧
      (fnOf (.seq (.alloca xp n4) (.ret none))).check = true ∧
      (fnOf (.seq (.alloca xp n4) (.ret none))).DynScoped := by
  decide

/-- `switch c { default: skip; A; default: F }`: only the first
`default` is a dispatch target, so the second is reached by fallthrough
alone, with 9 live, and is accepted. -/
theorem dynScoped_second_default :
    (dynFn (.switch (.temp x0) (.seq (.dflt 0 (.seq .skip A)) (.dflt 1 F)))).DynScoped := by
  decide

/-- `Lc.Func.check` (`Lc.Ok`) admits the dynamic statements with their
declaration facts, each refusal beside its control:
* a `dynAlloc`, a `dynExit`, and a `dynFree` of the undeclared slot 7,
  each the only undeclared operand, also second in a list (`[9, 7]`
  beside `[9, 8]`);
* a dynamic slot whose identifier is a static slot's;
* the same dynamic slot declared twice;
* a scope binding a dynamic slot, and a parameter bound to one;
* a `dynExit` whose second part is not a jump. -/
theorem lc_dyn_checked :
    (dynFn (.seq (.dynAlloc 9 n4 [n4]) (.dynExit [9] (.ret none)))).check = true ∧
      (dynFn (.seq (.dynAlloc 7 n4 [n4]) (.dynExit [9] (.ret none)))).check = false ∧
      (dynFn (.dynExit [9] (.ret none))).check = true ∧
      (dynFn (.dynExit [7] (.ret none))).check = false ∧
      (dynFn (.seq (.dynFree [9]) (.ret none))).check = true ∧
      (dynFn (.seq (.dynFree [7]) (.ret none))).check = false ∧
      (dynFn (.seq (.dynFree [9, 8]) (.ret none))).check = true ∧
      (dynFn (.seq (.dynFree [9, 7]) (.ret none))).check = false ∧
      (dynFn (.dynExit [9, 8] (.ret none))).check = true ∧
      (dynFn (.dynExit [9, 7] (.ret none))).check = false ∧
      ({ fnOf (.seq (.dynAlloc 3 n4 [n4]) (.dynExit [3] (.ret none))) with dyns := [{ id := 3 }] } : Lc.Func).check = false ∧
      ({ fnOf (.seq A (.dynExit [9] (.ret none))) with dyns := [{ id := 9 }, { id := 9 }] } : Lc.Func).check = false ∧
      (dynFn (.scope [0] (.ret none))).check = true ∧
      (dynFn (.scope [9] (.ret none))).check = false ∧
      ({ dynFn (.ret none) with sig := { params := [.cint], ret := none }, params := [(0, .cint)] } : Lc.Func).check = true ∧
      ({ dynFn (.ret none) with sig := { params := [.cint], ret := none }, params := [(9, .cint)] } : Lc.Func).check = false ∧
      (dynFn (.seq (.dynAlloc 9 n4 [n4]) (.dynExit [9] .skip))).check = false := by
  decide

/-! ### Running linearised dynamic code (milestone 9)

The linearised code of small dynamic functions, run with the `Cfg`
semantics and the instruction rules `instrSem`, from the state a call
starts in (`entryState`: the generated entry block), from the empty
memory (or one with an object of neither activation, `mem1`), returning
into a caller (`stkL`, or `stkR` for a value it keeps). Each function is
well formed and `DynScoped`, so `Linearise.correct` covers it. -/

section run
open VerifiedCC.C (Mem EnvSpec)
open VerifiedCC.IR.Cfg.SemTests (Spread spread_empty consistent_spread spread_mem1 mem1 caller)

def intSigL : Sig := { params := [], ret := some .cint }
def sz (v : Nat) : Expr .size := .const (BitVec.ofNat 64 v)
def rx0 : Option AExpr := some ⟨_, .temp x0⟩

/-- The activation a call of the linearisation of `f` starts with. -/
def startAct (f : Lc.Func) : Cfg.Act :=
  { unit := 0, fn := lineariseFunc f, slots := fun _ => none, live := [], temps := Cfg.Temps.init }

/-- The caller the tests return into, discarding the result. -/
def stkL : List Cfg.Frame := [.internal none [] (.ret none) caller]

/-- The caller the tests return a value into: its destination is `x1`. -/
def stkR : List Cfg.Frame := [.internal (some ⟨_, x1⟩) [] (.ret none) caller]

/-- The state a call of the linearisation of `f` starts in, on stack
`stk` with memory `m`: its entry block, in a fresh activation with no
parameters (`CallStep.internal`'s `fn.block fn.entry = some eb`). Each
run below starts from it, so it checks the generated entry, not only the
blocks. -/
def entryState (f : Lc.Func) (stk : List Cfg.Frame) (m : Mem) : Option Cfg.State :=
  ((lineariseFunc f).block (lineariseFunc f).entry).map fun eb => .run eb.body eb.term (startAct f) stk m

/-- `int a[n]; { int x = 1; return x; }` with `n = 1`: slot 9 is `a`,
slot 0 is `x`, whose value is `x0`. `a` is modelled as a byte array of
its size (the byte template, `unsigned char[4]`): the fixture exercises
allocation and cleanup, as do the other lifetime fixtures below
(`loopFn`, `zeroFn`, `retFn`, `fallFn`, `gotoFn`), not the element
type (`lin_const_vla` and `lin_volatile_vla` have typed templates). -/
def deathFn : Lc.Func :=
  { dynFn (.seq (.dynAlloc 9 n4 [n4]) (.seq (.scope [0] (.seq (.instr set1) (.dynExit [9] (.ret rx0)))) (.dynFree [9])))
    with sig := intSigL }

/-- The death order of `deathFn`: its entry block allocates `a` (block
0), then `x` (block 1), and returns with `first = [9]`, so `a` dies (at
clock 2) before `x` (at clock 3), although `x` is the newer; the caller
receives 1 in its destination. -/
theorem lin_death_order (E : EnvSpec) :
    deathFn.check = true ∧ deathFn.DynScoped ∧
    (lineariseFunc deathFn).blocks = [(0, blk [.dynAlloc 9 n4 [n4], .alloc [0], .op set1] (.ret rx0 [9]))] ∧
    entryState deathFn stkR Mem.empty =
      some (.run [.dynAlloc 9 n4 [n4], .alloc [0], .op set1] (.ret rx0 [9]) (startAct deathFn) stkR Mem.empty) ∧
    ∃ a₁ a₂ a₃ c m₁ m₂ m₃, Cfg.Step instrSem [] E []
        (.run [.dynAlloc 9 n4 [n4], .alloc [0], .op set1] (.ret rx0 [9]) (startAct deathFn) stkR Mem.empty) none
        (.run [.alloc [0], .op set1] (.ret rx0 [9]) a₁ stkR m₁) ∧
      Cfg.Step instrSem [] E [] (.run [.alloc [0], .op set1] (.ret rx0 [9]) a₁ stkR m₁) none
        (.run [.op set1] (.ret rx0 [9]) a₂ stkR m₂) ∧
      Cfg.Step instrSem [] E [] (.run [.op set1] (.ret rx0 [9]) a₂ stkR m₂) none (.run [] (.ret rx0 [9]) a₃ stkR m₂) ∧
      Cfg.Step instrSem [] E [] (.run [] (.ret rx0 [9]) a₃ stkR m₂) none (.run [] (.ret none) c [] m₃) ∧
      a₃.live = [1, 0] ∧ a₃.slots 9 = some 0 ∧ a₃.slots 0 = some 1 ∧
      (m₃.blocks 0).bind (·.died) = some 2 ∧ (m₃.blocks 1).bind (·.died) = some 3 ∧ c.temps ⟨_, x1⟩ = .int 1 :=
  ⟨by decide, by decide, rfl, rfl, _, _, _, _, _, _, _,
    .dynAlloc (sz := 4) (d := { id := 9 }) (by decide) rfl rfl rfl ⟨_, consistent_spread (spread_empty.allocDyn (by decide) _)⟩,
    .alloc (.cons rfl ⟨_, consistent_spread ((spread_empty.allocDyn (by decide) _).alloc (by decide) (by decide)
      (by decide) _ _ _ _)⟩ .nil),
    .op rfl rfl (.set (v := .int 1) (by decide)),
    .retInternal (v := .int 1) (by decide) (by simp [C.Val.Indet]), rfl, rfl, rfl, by decide, by decide, by decide⟩

/-- `while (1) { int x = 1; int a[n]; use(a, x); break; }` with `n = 1`
(`use(a, x)` stands in as `x1 := 2`): the `break` is a `dynExit [9]`
of the `exit` out of the loop. `a` is a 4-byte byte array (`deathFn`). -/
def loopFn : Lc.Func :=
  dynFn (.seq (.block (.loop (.scope [0] (.seq (.instr set1) (.seq (.dynAlloc 9 n4 [n4])
    (.seq (.instr set2) (.seq (.dynExit [9] (.exit 1)) (.dynFree [9])))))))) (.ret none))

/-- The code of `loopFn`'s loop body. -/
def loopCode : List Cfg.Inst := [.alloc [0], .op set1, .dynAlloc 9 n4 [n4], .op set2, .free [9, 0]]

/-- The entry (block 2) jumps to the loop body (block 1); the `break`
frees `a` and `x` with one merged `free [9, 0]`, and that one step ends
both, `a` (block 1) first; then it jumps out of the loop to block 0,
which returns. -/
theorem lin_loop_merged_free (E : EnvSpec) :
    loopFn.check = true ∧ loopFn.DynScoped ∧
    (lineariseFunc loopFn).blocks =
      [(0, blk [] (.ret none [])), (1, blk loopCode (.jump ⟨0, []⟩)), (2, blk [] (.jump ⟨1, []⟩))] ∧
    entryState loopFn stkL Mem.empty = some (.run [] (.jump ⟨1, []⟩) (startAct loopFn) stkL Mem.empty) ∧
    ∃ a₁ a₂ a₃ a₄ a₅ a₆ m₁ m₃ m₅ m₆, Cfg.Step instrSem [] E []
        (.run [] (.jump ⟨1, []⟩) (startAct loopFn) stkL Mem.empty) none (.run loopCode (.jump ⟨0, []⟩) (startAct loopFn) stkL Mem.empty) ∧
      Cfg.Step instrSem [] E [] (.run loopCode (.jump ⟨0, []⟩) (startAct loopFn) stkL Mem.empty) none
        (.run (loopCode.drop 1) (.jump ⟨0, []⟩) a₁ stkL m₁) ∧
      Cfg.Step instrSem [] E [] (.run (loopCode.drop 1) (.jump ⟨0, []⟩) a₁ stkL m₁)
        none (.run (loopCode.drop 2) (.jump ⟨0, []⟩) a₂ stkL m₁) ∧
      Cfg.Step instrSem [] E [] (.run (loopCode.drop 2) (.jump ⟨0, []⟩) a₂ stkL m₁) none
        (.run (loopCode.drop 3) (.jump ⟨0, []⟩) a₃ stkL m₃) ∧
      Cfg.Step instrSem [] E [] (.run (loopCode.drop 3) (.jump ⟨0, []⟩) a₃ stkL m₃) none
        (.run (loopCode.drop 4) (.jump ⟨0, []⟩) a₄ stkL m₃) ∧
      Cfg.Step instrSem [] E [] (.run (loopCode.drop 4) (.jump ⟨0, []⟩) a₄ stkL m₃) none
        (.run [] (.jump ⟨0, []⟩) a₅ stkL m₅) ∧
      Cfg.Step instrSem [] E [] (.run [] (.jump ⟨0, []⟩) a₅ stkL m₅) none (.run [] (.ret none []) a₆ stkL m₅) ∧
      Cfg.Step instrSem [] E [] (.run [] (.ret none []) a₆ stkL m₅) none (.run [] (.ret none) caller [] m₆) ∧
      a₄.live = [1, 0] ∧ a₄.instances [9, 0] = [1, 0] ∧ a₅.live = [] ∧
      (m₅.blocks 1).bind (·.died) = some 2 ∧ (m₅.blocks 0).bind (·.died) = some 3 :=
  ⟨by decide, by decide, rfl, rfl, _, _, _, _, _, _, _, _, _, _,
    .jump (blk := blk loopCode (.jump ⟨0, []⟩)) ⟨rfl, [], rfl, rfl, rfl⟩,
    .alloc (.cons rfl ⟨_, consistent_spread (spread_empty.alloc (by decide) (by decide) (by decide) _ _ _ _)⟩ .nil),
    .op rfl rfl (.set (v := .int 1) (by decide)),
    .dynAlloc (sz := 4) (d := { id := 9 }) (by decide) rfl rfl rfl
      ⟨_, consistent_spread ((spread_empty.alloc (by decide) (by decide) (by decide) _ _ _ _).allocDyn (by decide) _)⟩,
    .op rfl rfl (.set (v := .int 2) (by decide)), .free, .jump (blk := blk [] (.ret none [])) ⟨rfl, [], rfl, rfl, rfl⟩,
    .retInternal (v := .void) rfl (by simp [C.Val.Indet]), rfl, by decide, by decide, by decide, by decide⟩

/-- Two zero-byte arrays (slots 8 and 9), byte arrays of no bytes
(`unsigned char[0]`, the byte template with `[0]`), each of a one-byte
block: lifetime fixtures (an `int` zero-byte VLA would be `int a[n][0]`,
a positive bound over a GNU zero-length row, `Cfg.DynTyTests.dyn_zero_row`). -/
def zeroFn : Lc.Func :=
  dynFn (.seq (.dynAlloc 8 (sz 0) [sz 0]) (.seq (.dynAlloc 9 (sz 0) [sz 0]) (.seq (.dynExit [9, 8] (.ret none)) (.dynFree [9, 8]))))

/-- Two zero-byte allocations live at once: each is a live block of one
byte (`C.vlaBytes`), and no placement puts them at the same base. -/
theorem lin_zero_twice (E : EnvSpec) :
    zeroFn.check = true ∧ zeroFn.DynScoped ∧
    (lineariseFunc zeroFn).blocks = [(0, blk [.dynAlloc 8 (sz 0) [sz 0], .dynAlloc 9 (sz 0) [sz 0]] (.ret none [9, 8]))] ∧
    entryState zeroFn stkL Mem.empty =
      some (.run [.dynAlloc 8 (sz 0) [sz 0], .dynAlloc 9 (sz 0) [sz 0]] (.ret none [9, 8]) (startAct zeroFn) stkL Mem.empty) ∧
    ∃ a₁ a₂ m₁ m₂, Cfg.Step instrSem [] E []
        (.run [.dynAlloc 8 (sz 0) [sz 0], .dynAlloc 9 (sz 0) [sz 0]] (.ret none [9, 8]) (startAct zeroFn) stkL Mem.empty) none
        (.run [.dynAlloc 9 (sz 0) [sz 0]] (.ret none [9, 8]) a₁ stkL m₁) ∧
      Cfg.Step instrSem [] E [] (.run [.dynAlloc 9 (sz 0) [sz 0]] (.ret none [9, 8]) a₁ stkL m₁) none
        (.run [] (.ret none [9, 8]) a₂ stkL m₂) ∧
      a₂.slots 8 = some 0 ∧ a₂.slots 9 = some 1 ∧ a₂.live = [1, 0] ∧
      (m₂.blocks 0).map (fun b => (b.size, b.alive)) = some (1, true) ∧
      (m₂.blocks 1).map (fun b => (b.size, b.alive)) = some (1, true) ∧
      ∀ pl, Mem.Consistent m₂ pl → pl 0 ≠ pl 1 :=
  ⟨by decide, by decide, rfl, rfl, _, _, _, _,
    .dynAlloc (sz := 0) (d := { id := 8 }) (by decide) rfl rfl rfl ⟨_, consistent_spread (spread_empty.allocDyn (by decide) _)⟩,
    .dynAlloc (sz := 0) (d := { id := 9 }) (by decide) rfl rfl rfl
      ⟨_, consistent_spread ((spread_empty.allocDyn (by decide) _).allocDyn (by decide) _)⟩,
    rfl, rfl, rfl, by decide, by decide, fun pl hc => by
      rcases hc.2.1 0 1 _ _ (by decide) rfl rfl trivial trivial with h | h <;>
        simp [C.vlaBytes] at h <;> omega⟩

/-- `const int[•]`, the template of `const int a[n]`, and its instance
`const int[2]`. -/
def cintN : LeanCFrontend.Ast.QualType :=
  .mk (.array (.mk (.int .int) { const := true } none) (.variable "n")) {} none
def cint2 : LeanCFrontend.Ast.QualType :=
  .mk (.array (.mk (.int .int) { const := true } none) (.fixed 2)) {} none

/-- `a[0] = 5` (through a cast pointer in C), a 4-byte store into slot 6. -/
def st6 : Instr := .store (.slot 6) (.const (s := true) (w := .b32) 5) 4

/-- `const int a[n]` with `n = 2`: slot 6, and a store into its first
element. -/
def constFn : Lc.Func :=
  { fnOf (.seq (.dynAlloc 6 (sz 8) [sz 2]) (.seq (.instr st6) (.seq (.dynExit [6] (.ret none)) (.dynFree [6]))))
    with dyns := [{ id := 6, type := cintN }] }

/-- The `const` array's block: exactly its 8 bytes, at the dynamic
alignment 16, `object true`, of the declared type its template
instantiated with the dimension `[2]` gives, `const int[2]` (C's
`vlaTy`, ruling Q-D). So the store into it is undefined in the IR, as
in C (C17 6.7.3p6): the block's bits are `const` (`Block.ConstAt`), so
`Mem.Store`'s writability fails, so the ordinary store rule cannot fire
and `opUB` takes the step to `.wrong`. -/
-- C's pin: a store through a cast pointer into it is undefined (`C.SemTestsVla.vla_const_cast_store_ub`).
theorem lin_const_vla (E : EnvSpec) :
    constFn.check = true ∧ constFn.DynScoped ∧
    (lineariseFunc constFn).blocks = [(0, blk [.dynAlloc 6 (sz 8) [sz 2], .op st6] (.ret none [6]))] ∧
    entryState constFn stkL Mem.empty =
      some (.run [.dynAlloc 6 (sz 8) [sz 2], .op st6] (.ret none [6]) (startAct constFn) stkL Mem.empty) ∧
    ∃ a₁ m₁, Cfg.Step instrSem [] E [] (.run [.dynAlloc 6 (sz 8) [sz 2], .op st6] (.ret none [6]) (startAct constFn) stkL Mem.empty)
        none (.run [.op st6] (.ret none [6]) a₁ stkL m₁) ∧
      a₁.slots 6 = some 0 ∧
      (m₁.blocks 0).map (fun b => (b.size, b.align, b.kind, b.ty)) =
        some (8, 16, .object true, ({} : ObjTables).declTy 0 cint2) ∧
      Cfg.Step instrSem [] E [] (.run [.op st6] (.ret none [6]) a₁ stkL m₁) none .wrong := by
  refine ⟨by decide, by decide, rfl, rfl, _, _,
    .dynAlloc (sz := 8) (d := { id := 6, type := cintN }) (by decide) rfl rfl rfl
      ⟨_, consistent_spread (spread_empty.allocDyn (by decide) _)⟩,
    rfl, rfl, .opUB rfl rfl ?_ (noAtomVol rfl) nofun⟩
  rintro ⟨ρ', m', hx⟩
  cases hx with
  | store hp _ hs _ =>
    change some (C.Val.ptr (.blk 0 0 .whole)) = _ at hp
    cases hp
    cases hs with
    | mk hr hb hw =>
      cases hr with
      | blk hb' =>
        rw [hb] at hb'; cases hb'
        simp only [allocDyn, Mem.alloc, Mem.update, Mem.empty, ↓reduceIte, Option.some.injEq] at hb
        subst hb
        refine C.Block.not_writableBytes_of_constAt (j := 0) (k := 0) (Nat.zero_le _) (by decide) (by decide) ?_ hw
        exact (show _ ∧ _ from ⟨by decide, VerifiedCC.C.constAt_array1 (m := 2) (e := .mk (.int .int) { const := true } none)
          (qa := {}) (w := none) rfl (by intro c h; cases h) (by intro e l h; cases h) (sz := 4)
          (by decide +kernel) rfl (by decide) (by decide)⟩)

/-- `volatile int[•]`, the template of `volatile int a[n]`, and its
instance `volatile int[2]`. -/
def vintN : LeanCFrontend.Ast.QualType :=
  .mk (.array (.mk (.int .int) { volatile := true } none) (.variable "n")) {} none
def vint2 : LeanCFrontend.Ast.QualType :=
  .mk (.array (.mk (.int .int) { volatile := true } none) (.fixed 2)) {} none

/-- `volatile int a[n]` with `n = 2`: slot 6, and a plain (non-volatile)
store into its first element. -/
def volFn : Lc.Func :=
  { fnOf (.seq (.dynAlloc 6 (sz 8) [sz 2]) (.seq (.instr st6) (.seq (.dynExit [6] (.ret none)) (.dynFree [6]))))
    with dyns := [{ id := 6, type := vintN }] }

/-- The `volatile` array's block: its 8 bytes, of the declared type
`volatile int[2]` (C's `vlaTy`, ruling Q-D). So a plain store into it is
undefined in the IR, as in C an access to a volatile object through a
non-volatile-qualified lvalue is (C17 6.7.3p6, N1570 numbering; p7 in
N2176): the store's bytes hit volatile bits (`NoVolHit` fails), so the
ordinary store rule cannot fire and `opUB` takes the step to `.wrong`. -/
-- C's pin: the block's bits are volatile (`C.SemTestsVla.vla_alloc_volatile_bits`). The volatile
-- accesses to such a block step (`Lc.SemTests.lc_vol_arr_vstore`, `lc_vol_arr_vload`), a plain load
-- does not (`lc_vol_arr_plain_load_none`).
theorem lin_volatile_vla (E : EnvSpec) :
    volFn.check = true ∧ volFn.DynScoped ∧
    (lineariseFunc volFn).blocks = [(0, blk [.dynAlloc 6 (sz 8) [sz 2], .op st6] (.ret none [6]))] ∧
    entryState volFn stkL Mem.empty =
      some (.run [.dynAlloc 6 (sz 8) [sz 2], .op st6] (.ret none [6]) (startAct volFn) stkL Mem.empty) ∧
    ∃ a₁ m₁, Cfg.Step instrSem [] E [] (.run [.dynAlloc 6 (sz 8) [sz 2], .op st6] (.ret none [6]) (startAct volFn) stkL Mem.empty)
        none (.run [.op st6] (.ret none [6]) a₁ stkL m₁) ∧
      a₁.slots 6 = some 0 ∧
      (m₁.blocks 0).map (fun b => (b.size, b.align, b.kind, b.ty)) =
        some (8, 16, .object true, ({} : ObjTables).declTy 0 vint2) ∧
      Cfg.Step instrSem [] E [] (.run [.op st6] (.ret none [6]) a₁ stkL m₁) none .wrong := by
  refine ⟨by decide, by decide, rfl, rfl, _, _,
    .dynAlloc (sz := 8) (d := { id := 6, type := vintN }) (by decide) rfl rfl rfl
      ⟨_, consistent_spread (spread_empty.allocDyn (by decide) _)⟩,
    rfl, rfl, .opUB rfl rfl ?_ (noAtomVol rfl) nofun⟩
  rintro ⟨ρ', m', hx⟩
  cases hx with
  | store hp _ hs hv =>
    change some (C.Val.ptr (.blk 0 0 .whole)) = _ at hp
    cases hp
    cases hs with
    | mk hr hb hw =>
      cases hr with
      | blk hb' =>
        rw [hb] at hb'; cases hb'
        exact hv _ hb (C.Block.volBits_of_volAtB 0 0 (by decide) (by decide) (C.VolFacts.getLsbD_255 (by decide))
          (by simp only [allocDyn, Mem.alloc, Mem.update, Mem.empty, ↓reduceIte, Option.some.injEq] at hb
              subst hb; decide +kernel))

def xq : Temp .ptr := ⟨6⟩

/-- The code of `retFn`. -/
def retCode : List Cfg.Inst :=
  [.alloca xp (sz 4), .alloca xq (sz 4), .dynAlloc 8 (sz 8) [sz 8], .dynAlloc 9 (sz 8) [sz 8], .alloc [0],
   .op (.store (.slot 9) (.const (s := true) (w := .b32) 5) 4), .op (.load x0 (.slot 9) 4 .plain)]

/-- `p = alloca(4); q = alloca(4); int a[2]; int b[2]; { int x;
b[0] = 5; return b[0]; }`: slots 8 and 9 are `a` and `b`, modelled as
8-byte byte arrays (`unsigned char[8]`, `deathFn`), slot 0 the
fixed-size automatic local `x`. It runs from `mem1`, whose block 0 is an object of
neither activation, which the return must leave alone. -/
def retFn : Lc.Func :=
  { dynFn (.seq (.alloca xp (sz 4)) (.seq (.alloca xq (sz 4)) (.seq (.dynAlloc 8 (sz 8) [sz 8]) (.seq (.dynAlloc 9 (sz 8) [sz 8])
      (.seq (.scope [0] (.seq (.instr (.store (.slot 9) (.const (s := true) (w := .b32) 5) 4))
        (.seq (.instr (.load x0 (.slot 9) 4 .plain)) (.dynExit [9, 8] (.ret rx0))))) (.dynFree [9, 8]))))))
    with sig := intSigL }

/-- `retFn` reads the live element `b[0]` (5) and returns it into the
caller's destination; the return frees `b` (block 4, at clock 6), then
`a` (block 3, at 7), then the fixed-size automatic local `x` (block 5, at 8), although
it is the newest, then the `alloca` blocks in allocation order (1 and
2, at 9 and 10), and leaves block 0 alive. -/
theorem lin_ret_death_order (E : EnvSpec) :
    retFn.check = true ∧ retFn.DynScoped ∧
    (lineariseFunc retFn).blocks = [(0, blk retCode (.ret rx0 [9, 8]))] ∧
    entryState retFn stkR mem1 = some (.run retCode (.ret rx0 [9, 8]) (startAct retFn) stkR mem1) ∧
    ∃ a₁ a₂ a₃ a₄ a₅ a₇ c m₁ m₂ m₃ m₄ m₅ m₆ m₈, Cfg.Step instrSem [] E []
        (.run retCode (.ret rx0 [9, 8]) (startAct retFn) stkR mem1) none (.run (retCode.drop 1) (.ret rx0 [9, 8]) a₁ stkR m₁) ∧
      Cfg.Step instrSem [] E [] (.run (retCode.drop 1) (.ret rx0 [9, 8]) a₁ stkR m₁) none
        (.run (retCode.drop 2) (.ret rx0 [9, 8]) a₂ stkR m₂) ∧
      Cfg.Step instrSem [] E [] (.run (retCode.drop 2) (.ret rx0 [9, 8]) a₂ stkR m₂) none
        (.run (retCode.drop 3) (.ret rx0 [9, 8]) a₃ stkR m₃) ∧
      Cfg.Step instrSem [] E [] (.run (retCode.drop 3) (.ret rx0 [9, 8]) a₃ stkR m₃) none
        (.run (retCode.drop 4) (.ret rx0 [9, 8]) a₄ stkR m₄) ∧
      Cfg.Step instrSem [] E [] (.run (retCode.drop 4) (.ret rx0 [9, 8]) a₄ stkR m₄) none
        (.run (retCode.drop 5) (.ret rx0 [9, 8]) a₅ stkR m₅) ∧
      Cfg.Step instrSem [] E [] (.run (retCode.drop 5) (.ret rx0 [9, 8]) a₅ stkR m₅) none
        (.run (retCode.drop 6) (.ret rx0 [9, 8]) a₅ stkR m₆) ∧
      Cfg.Step instrSem [] E [] (.run (retCode.drop 6) (.ret rx0 [9, 8]) a₅ stkR m₆) none
        (.run [] (.ret rx0 [9, 8]) a₇ stkR m₆) ∧
      Cfg.Step instrSem [] E [] (.run [] (.ret rx0 [9, 8]) a₇ stkR m₆) none (.run [] (.ret none) c [] m₈) ∧
      a₇.temps ⟨_, x0⟩ = .int 5 ∧ a₇.live = [5, 4, 3, 1, 2] ∧ a₇.retFrees [9, 8] = [4, 3, 5, 1, 2] ∧
      (m₈.blocks 4).bind (·.died) = some 6 ∧ (m₈.blocks 3).bind (·.died) = some 7 ∧
      (m₈.blocks 5).bind (·.died) = some 8 ∧ (m₈.blocks 1).bind (·.died) = some 9 ∧
      (m₈.blocks 2).bind (·.died) = some 10 ∧ m₈.aliveB 0 = true ∧ c.temps ⟨_, x1⟩ = .int 5 := by
  have s₁ := spread_mem1.allocDyn (n := 4) (by decide) (.object true) (ty := .untyped)
  have s₂ := s₁.allocDyn (n := 4) (by decide) (.object true) (ty := .untyped)
  have s₃ := s₂.allocDyn (n := 8) (by decide) (.object true) (ty := Cfg.SemTests.dT 8)
  have s₄ := s₃.allocDyn (n := 8) (by decide) (.object true) (ty := Cfg.SemTests.dT 8)
  refine ⟨by decide, by decide, rfl, rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    .alloca (sz := 4) (by decide) ⟨_, consistent_spread s₁⟩,
    .alloca (sz := 4) (by decide) ⟨_, consistent_spread s₂⟩,
    .dynAlloc (sz := 8) (d := { id := 8 }) (by decide) rfl rfl rfl ⟨_, consistent_spread s₃⟩,
    .dynAlloc (sz := 8) (d := { id := 9 }) (by decide) rfl rfl rfl ⟨_, consistent_spread s₄⟩,
    .alloc (.cons rfl ⟨_, consistent_spread (s₄.alloc (by decide) (by decide) (by decide) _ _ _ _)⟩ .nil),
    .op rfl rfl (.store (q := .blk 4 0 .whole) (v := .int 5) (by decide) (by decide)
      (.mk (.blk rfl rfl rfl (by decide) ?_) rfl (by writable_bytes) rfl) (.of_none fun blk h => by cases h; exact C.Block.not_volatileAt_of_volFree (by decide +kernel))),
    .op rfl rfl (.load (q := .blk 4 0 .whole) (by decide) (Mem.Load.mk (.blk rfl rfl rfl (by decide) ?_) rfl
      (.int (ints := [5, 0, 0, 0]) ?_ ?_)) (.of_none fun blk h => by cases h; exact C.Block.not_volatileAt_of_volFree (by decide +kernel))),
    .retInternal (v := .int 5) (by decide) (by simp [C.Val.Indet]), ?_, rfl, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩
  · intro pl ⟨hc, _⟩
    have := (hc.1 4 _ rfl).1
    simp only [DynDecl.align] at this
    simp only [C.Ptr.loc, Mem.locOf]
    omega
  · intro pl ⟨hc, _⟩
    have := (hc.1 4 _ rfl).1
    simp only [Mem.setBytes, DynDecl.align] at this
    simp only [C.Ptr.loc, Mem.locOf]
    omega
  · exact .other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h)
      (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h) .nil)))
  · rfl
  · rfl

/-- `int a[n]; ... }` then `p = alloca(4); return;`, with `n = 1` (`a` a
4-byte byte array, `deathFn`): the array's scope ends by falling through
(a `dynFree [9]`) before the `alloca`, which `DynScoped` asks. -/
def fallFn : Lc.Func := dynFn (.seq A (.seq F (.seq (.alloca xp n4) (.ret none))))

/-- The code of `fallFn`. -/
def fallCode : List Cfg.Inst := [.dynAlloc 9 n4 [n4], .free [9], .alloca xp n4]

/-- The fallthrough `dynFree [9]` is emitted as `free [9]`, and ends `a`
(block 0, at clock 1) before the next statement: the `alloca` then
runs with nothing live, its block 1 is the only live one, and the
return frees it (at clock 3). -/
theorem lin_fallthrough_free (E : EnvSpec) :
    fallFn.check = true ∧ fallFn.DynScoped ∧
    (lineariseFunc fallFn).blocks = [(0, blk fallCode (.ret none []))] ∧
    entryState fallFn stkL Mem.empty = some (.run fallCode (.ret none []) (startAct fallFn) stkL Mem.empty) ∧
    ∃ a₁ a₂ a₃ m₁ m₂ m₃ m₄, Cfg.Step instrSem [] E []
        (.run fallCode (.ret none []) (startAct fallFn) stkL Mem.empty) none
        (.run (fallCode.drop 1) (.ret none []) a₁ stkL m₁) ∧
      Cfg.Step instrSem [] E [] (.run (fallCode.drop 1) (.ret none []) a₁ stkL m₁) none
        (.run (fallCode.drop 2) (.ret none []) a₂ stkL m₂) ∧
      Cfg.Step instrSem [] E [] (.run (fallCode.drop 2) (.ret none []) a₂ stkL m₂) none
        (.run [] (.ret none []) a₃ stkL m₃) ∧
      Cfg.Step instrSem [] E [] (.run [] (.ret none []) a₃ stkL m₃) none (.run [] (.ret none) caller [] m₄) ∧
      a₁.live = [0] ∧ a₂.live = [] ∧ (m₂.blocks 0).bind (·.died) = some 1 ∧
      a₃.live = [1] ∧ m₃.aliveB 1 = true ∧ (m₄.blocks 1).bind (·.died) = some 3 :=
  ⟨by decide, by decide, rfl, rfl, _, _, _, _, _, _, _,
    .dynAlloc (sz := 4) (d := { id := 9 }) (by decide) rfl rfl rfl ⟨_, consistent_spread (spread_empty.allocDyn (by decide) _)⟩,
    .free,
    .alloca (sz := 4) (by decide)
      ⟨_, consistent_spread (((spread_empty.allocDyn (by decide) _).freeAll _).allocDyn (n := 4) (by decide) _)⟩,
    .retInternal (v := .void) rfl (by simp [C.Val.Indet]), rfl, rfl, by decide, rfl, by decide, by decide⟩

/-- `{ int x = 1; int a[n]; goto L; } { int y; L: return; }` with
`n = 1`: slot 0 is `x`, 9 `a` (a 4-byte byte array, `deathFn`), 1 `y`;
the `goto` is a `dynExit [9]` whose path enters `y`'s scope. -/
def gotoFn : Lc.Func :=
  dynFn (.seq (.scope [0] (.seq (.instr set1) (.seq A (.seq (.dynExit [9] (.goto 0 [[1]])) F))))
    (.scope [1] (.label 0 (.ret none))))

/-- The code of `gotoFn`'s entry block. -/
def gotoCode : List Cfg.Inst := [.alloc [0], .op set1, .dynAlloc 9 n4 [n4], .free [9, 0], .alloc [1]]

/-- The `goto` frees `a` and `x` with one merged `free [9, 0]`, `a`
(block 1, at clock 2) before `x` (block 0, at 3); then it allocates `y`
(block 2), with nothing else live, and jumps to the label's block 0,
whose return frees `y` (at 5). -/
theorem lin_goto_dyn (E : EnvSpec) :
    gotoFn.check = true ∧ gotoFn.DynScoped ∧
    (lineariseFunc gotoFn).blocks = [(0, blk [] (.ret none [])), (1, blk gotoCode (.jump ⟨0, []⟩))] ∧
    entryState gotoFn stkL Mem.empty = some (.run gotoCode (.jump ⟨0, []⟩) (startAct gotoFn) stkL Mem.empty) ∧
    ∃ a₁ a₂ a₃ a₄ a₅ a₆ m₁ m₃ m₄ m₅ m₆, Cfg.Step instrSem [] E []
        (.run gotoCode (.jump ⟨0, []⟩) (startAct gotoFn) stkL Mem.empty) none
        (.run (gotoCode.drop 1) (.jump ⟨0, []⟩) a₁ stkL m₁) ∧
      Cfg.Step instrSem [] E [] (.run (gotoCode.drop 1) (.jump ⟨0, []⟩) a₁ stkL m₁) none
        (.run (gotoCode.drop 2) (.jump ⟨0, []⟩) a₂ stkL m₁) ∧
      Cfg.Step instrSem [] E [] (.run (gotoCode.drop 2) (.jump ⟨0, []⟩) a₂ stkL m₁) none
        (.run (gotoCode.drop 3) (.jump ⟨0, []⟩) a₃ stkL m₃) ∧
      Cfg.Step instrSem [] E [] (.run (gotoCode.drop 3) (.jump ⟨0, []⟩) a₃ stkL m₃) none
        (.run (gotoCode.drop 4) (.jump ⟨0, []⟩) a₄ stkL m₄) ∧
      Cfg.Step instrSem [] E [] (.run (gotoCode.drop 4) (.jump ⟨0, []⟩) a₄ stkL m₄) none
        (.run [] (.jump ⟨0, []⟩) a₅ stkL m₅) ∧
      Cfg.Step instrSem [] E [] (.run [] (.jump ⟨0, []⟩) a₅ stkL m₅) none (.run [] (.ret none []) a₆ stkL m₅) ∧
      Cfg.Step instrSem [] E [] (.run [] (.ret none []) a₆ stkL m₅) none (.run [] (.ret none) caller [] m₆) ∧
      a₃.live = [1, 0] ∧ a₃.instances [9, 0] = [1, 0] ∧ a₄.live = [] ∧
      (m₄.blocks 1).bind (·.died) = some 2 ∧ (m₄.blocks 0).bind (·.died) = some 3 ∧
      a₆.live = [2] ∧ a₆.slots 1 = some 2 ∧ (m₆.blocks 2).bind (·.died) = some 5 :=
  ⟨by decide, by decide, rfl, rfl, _, _, _, _, _, _, _, _, _, _, _,
    .alloc (.cons rfl ⟨_, consistent_spread (spread_empty.alloc (by decide) (by decide) (by decide) _ _ _ _)⟩ .nil),
    .op rfl rfl (.set (v := .int 1) (by decide)),
    .dynAlloc (sz := 4) (d := { id := 9 }) (by decide) rfl rfl rfl
      ⟨_, consistent_spread ((spread_empty.alloc (by decide) (by decide) (by decide) _ _ _ _).allocDyn (by decide) _)⟩,
    .free,
    .alloc (.cons rfl ⟨_, consistent_spread ((((spread_empty.alloc (by decide) (by decide) (by decide) _ _ _ _).allocDyn
      (by decide) _).freeAll _).alloc (by decide) (by decide) (by decide) _ _ _ _)⟩ .nil),
    .jump (blk := blk [] (.ret none [])) ⟨rfl, [], rfl, rfl, rfl⟩,
    .retInternal (v := .void) rfl (by simp [C.Val.Indet]), rfl, by decide, rfl, by decide, by decide, rfl, rfl,
    by decide⟩

/-- `x0 = 1; int a[n]; switch (x0) { b } a's scope ends; return;` with
`n = 1`: the `switch` lies wholly inside `a`'s scope (C17 6.8.4.2p2). -/
def swFn (b : Lc.Stmt) : Lc.Func := dynFn (.seq (.instr set1) (.seq A (.seq (.switch (.temp x0) b) (.seq F (.ret none)))))

/-- The code of `swFn`'s entry block, before its compare chain. -/
def swCode : List Cfg.Inst := [.op set1, .dynAlloc 9 n4 [n4]]

/-- Dispatch to a matching `case`: `switch (1) { case 1: x1 = 2; }`.
The chain selects block 0, which runs with the same instance of `a`
(block 0) live, then falls out of the `switch` to block 1, whose `free
[9]` ends it. -/
theorem lin_switch_dyn_case (E : EnvSpec) :
    let f := swFn (.case 0 1 1 (.instr set2))
    f.check = true ∧ f.DynScoped ∧
    (lineariseFunc f).blocks = [(1, blk [.free [9]] (.ret none [])), (0, blk [.op set2] (.jump ⟨1, []⟩)),
      (2, blk swCode (.branch (inRange 1 1) ⟨0, []⟩ ⟨1, []⟩))] ∧
    entryState f stkL Mem.empty = some (.run swCode (.branch (inRange 1 1) ⟨0, []⟩ ⟨1, []⟩) (startAct f) stkL Mem.empty) ∧
    ∃ a₁ a₂ a₃ a₄ a₅ a₆ m₂ m₆ m₇, Cfg.Step instrSem [] E []
        (.run swCode (.branch (inRange 1 1) ⟨0, []⟩ ⟨1, []⟩) (startAct f) stkL Mem.empty) none
        (.run (swCode.drop 1) (.branch (inRange 1 1) ⟨0, []⟩ ⟨1, []⟩) a₁ stkL Mem.empty) ∧
      Cfg.Step instrSem [] E [] (.run (swCode.drop 1) (.branch (inRange 1 1) ⟨0, []⟩ ⟨1, []⟩) a₁ stkL Mem.empty) none
        (.run [] (.branch (inRange 1 1) ⟨0, []⟩ ⟨1, []⟩) a₂ stkL m₂) ∧
      Cfg.Step instrSem [] E [] (.run [] (.branch (inRange 1 1) ⟨0, []⟩ ⟨1, []⟩) a₂ stkL m₂) none
        (.run [.op set2] (.jump ⟨1, []⟩) a₃ stkL m₂) ∧
      Cfg.Step instrSem [] E [] (.run [.op set2] (.jump ⟨1, []⟩) a₃ stkL m₂) none (.run [] (.jump ⟨1, []⟩) a₄ stkL m₂) ∧
      Cfg.Step instrSem [] E [] (.run [] (.jump ⟨1, []⟩) a₄ stkL m₂) none (.run [.free [9]] (.ret none []) a₅ stkL m₂) ∧
      Cfg.Step instrSem [] E [] (.run [.free [9]] (.ret none []) a₅ stkL m₂) none (.run [] (.ret none []) a₆ stkL m₆) ∧
      Cfg.Step instrSem [] E [] (.run [] (.ret none []) a₆ stkL m₆) none (.run [] (.ret none) caller [] m₇) ∧
      a₂.slots 9 = some 0 ∧ a₂.live = [0] ∧ a₃.slots 9 = some 0 ∧ a₃.live = [0] ∧ m₂.aliveB 0 = true ∧
      a₅.instances [9] = [0] ∧ a₆.live = [] ∧ (m₆.blocks 0).bind (·.died) = some 1 :=
  ⟨by decide, by decide, rfl, rfl, _, _, _, _, _, _, _, _, _,
    .op rfl rfl (.set (v := .int 1) (by decide)),
    .dynAlloc (sz := 4) (d := { id := 9 }) (by decide) rfl rfl rfl ⟨_, consistent_spread (spread_empty.allocDyn (by decide) _)⟩,
    .branch (b := true) (blk := blk [.op set2] (.jump ⟨1, []⟩)) rfl rfl ⟨rfl, [], rfl, rfl, rfl⟩,
    .op rfl rfl (.set (v := .int 2) (by decide)),
    .jump (blk := blk [.free [9]] (.ret none [])) ⟨rfl, [], rfl, rfl, rfl⟩,
    .free,
    .retInternal (v := .void) rfl (by simp [C.Val.Indet]), rfl, rfl, rfl, rfl, by decide, by decide, rfl, by decide⟩

/-- Dispatch to the selected `default`: `switch (1) { case 0: x1 = 2;
default: ; }`. The chain misses `case 0` and selects the `default`'s
block 1, which runs with the same instance of `a` live, then block 2
ends it. -/
theorem lin_switch_dyn_default (E : EnvSpec) :
    let f := swFn (.seq (.case 0 0 0 (.instr set2)) (.dflt 1 .skip))
    f.check = true ∧ f.DynScoped ∧
    (lineariseFunc f).blocks = [(2, blk [.free [9]] (.ret none [])), (1, blk [] (.jump ⟨2, []⟩)),
      (0, blk [.op set2] (.jump ⟨1, []⟩)), (3, blk swCode (.branch (inRange 0 0) ⟨0, []⟩ ⟨1, []⟩))] ∧
    entryState f stkL Mem.empty = some (.run swCode (.branch (inRange 0 0) ⟨0, []⟩ ⟨1, []⟩) (startAct f) stkL Mem.empty) ∧
    ∃ a₁ a₂ a₃ a₄ a₅ m₂ m₅ m₆, Cfg.Step instrSem [] E []
        (.run swCode (.branch (inRange 0 0) ⟨0, []⟩ ⟨1, []⟩) (startAct f) stkL Mem.empty) none
        (.run (swCode.drop 1) (.branch (inRange 0 0) ⟨0, []⟩ ⟨1, []⟩) a₁ stkL Mem.empty) ∧
      Cfg.Step instrSem [] E [] (.run (swCode.drop 1) (.branch (inRange 0 0) ⟨0, []⟩ ⟨1, []⟩) a₁ stkL Mem.empty) none
        (.run [] (.branch (inRange 0 0) ⟨0, []⟩ ⟨1, []⟩) a₂ stkL m₂) ∧
      Cfg.Step instrSem [] E [] (.run [] (.branch (inRange 0 0) ⟨0, []⟩ ⟨1, []⟩) a₂ stkL m₂) none
        (.run [] (.jump ⟨2, []⟩) a₃ stkL m₂) ∧
      Cfg.Step instrSem [] E [] (.run [] (.jump ⟨2, []⟩) a₃ stkL m₂) none (.run [.free [9]] (.ret none []) a₄ stkL m₂) ∧
      Cfg.Step instrSem [] E [] (.run [.free [9]] (.ret none []) a₄ stkL m₂) none (.run [] (.ret none []) a₅ stkL m₅) ∧
      Cfg.Step instrSem [] E [] (.run [] (.ret none []) a₅ stkL m₅) none (.run [] (.ret none) caller [] m₆) ∧
      a₃.slots 9 = some 0 ∧ a₃.live = [0] ∧ m₂.aliveB 0 = true ∧
      a₄.instances [9] = [0] ∧ a₅.live = [] ∧ (m₅.blocks 0).bind (·.died) = some 1 :=
  ⟨by decide, by decide, rfl, rfl, _, _, _, _, _, _, _, _,
    .op rfl rfl (.set (v := .int 1) (by decide)),
    .dynAlloc (sz := 4) (d := { id := 9 }) (by decide) rfl rfl rfl ⟨_, consistent_spread (spread_empty.allocDyn (by decide) _)⟩,
    .branch (b := false) (blk := blk [] (.jump ⟨2, []⟩)) rfl rfl ⟨rfl, [], rfl, rfl, rfl⟩,
    .jump (blk := blk [.free [9]] (.ret none [])) ⟨rfl, [], rfl, rfl, rfl⟩,
    .free,
    .retInternal (v := .void) rfl (by simp [C.Val.Indet]), rfl, rfl, by decide, by decide, rfl, by decide⟩

/-- A miss with no `default`: `switch (1) { case 0: x1 = 2; }`. The
chain goes past the `switch` to block 1, with the same instance of `a`
live, whose `free [9]` ends it. -/
theorem lin_switch_dyn_miss (E : EnvSpec) :
    let f := swFn (.case 0 0 0 (.instr set2))
    f.check = true ∧ f.DynScoped ∧
    (lineariseFunc f).blocks = [(1, blk [.free [9]] (.ret none [])), (0, blk [.op set2] (.jump ⟨1, []⟩)),
      (2, blk swCode (.branch (inRange 0 0) ⟨0, []⟩ ⟨1, []⟩))] ∧
    entryState f stkL Mem.empty = some (.run swCode (.branch (inRange 0 0) ⟨0, []⟩ ⟨1, []⟩) (startAct f) stkL Mem.empty) ∧
    ∃ a₁ a₂ a₃ a₄ m₂ m₄ m₅, Cfg.Step instrSem [] E []
        (.run swCode (.branch (inRange 0 0) ⟨0, []⟩ ⟨1, []⟩) (startAct f) stkL Mem.empty) none
        (.run (swCode.drop 1) (.branch (inRange 0 0) ⟨0, []⟩ ⟨1, []⟩) a₁ stkL Mem.empty) ∧
      Cfg.Step instrSem [] E [] (.run (swCode.drop 1) (.branch (inRange 0 0) ⟨0, []⟩ ⟨1, []⟩) a₁ stkL Mem.empty) none
        (.run [] (.branch (inRange 0 0) ⟨0, []⟩ ⟨1, []⟩) a₂ stkL m₂) ∧
      Cfg.Step instrSem [] E [] (.run [] (.branch (inRange 0 0) ⟨0, []⟩ ⟨1, []⟩) a₂ stkL m₂) none
        (.run [.free [9]] (.ret none []) a₃ stkL m₂) ∧
      Cfg.Step instrSem [] E [] (.run [.free [9]] (.ret none []) a₃ stkL m₂) none (.run [] (.ret none []) a₄ stkL m₄) ∧
      Cfg.Step instrSem [] E [] (.run [] (.ret none []) a₄ stkL m₄) none (.run [] (.ret none) caller [] m₅) ∧
      a₃.slots 9 = some 0 ∧ a₃.live = [0] ∧ m₂.aliveB 0 = true ∧
      a₃.instances [9] = [0] ∧ a₄.live = [] ∧ (m₄.blocks 0).bind (·.died) = some 1 :=
  ⟨by decide, by decide, rfl, rfl, _, _, _, _, _, _, _,
    .op rfl rfl (.set (v := .int 1) (by decide)),
    .dynAlloc (sz := 4) (d := { id := 9 }) (by decide) rfl rfl rfl ⟨_, consistent_spread (spread_empty.allocDyn (by decide) _)⟩,
    .branch (b := false) (blk := blk [.free [9]] (.ret none [])) rfl rfl ⟨rfl, [], rfl, rfl, rfl⟩,
    .free,
    .retInternal (v := .void) rfl (by simp [C.Val.Indet]), rfl, rfl, by decide, by decide, rfl, by decide⟩

/-- `p = alloca(4); q = alloca(4);` falling off the end of the body, of
result type `r`: `void`, or `int` (`intSigL`), whose caller (`stkL`)
discards the result, as C17 6.9.1p12 permits. -/
def implFn (r : Option Sty) : Lc.Func :=
  { dynFn (.seq (.alloca xp (sz 4)) (.alloca xq (sz 4))) with sig := { params := [], ret := r } }

/-- The code of `implFn`. -/
def implCode : List Cfg.Inst := [.alloca xp (sz 4), .alloca xq (sz 4)]

/-- The return the lineariser adds at the end of the body frees the
`alloca` blocks, in allocation order (0 at clock 2, then 1 at 3), for
either result type. -/
theorem lin_implicit_ret (E : EnvSpec) (r : Option Sty) :
    (implFn none).check = true ∧ (implFn none).DynScoped ∧
    (implFn (some .cint)).check = true ∧ (implFn (some .cint)).DynScoped ∧
    (lineariseFunc (implFn r)).blocks = [(0, blk implCode (.ret none []))] ∧
    entryState (implFn r) stkL Mem.empty = some (.run implCode (.ret none []) (startAct (implFn r)) stkL Mem.empty) ∧
    ∃ a₁ a₂ m₁ m₂ m₃, Cfg.Step instrSem [] E []
        (.run implCode (.ret none []) (startAct (implFn r)) stkL Mem.empty) none
        (.run (implCode.drop 1) (.ret none []) a₁ stkL m₁) ∧
      Cfg.Step instrSem [] E [] (.run (implCode.drop 1) (.ret none []) a₁ stkL m₁) none
        (.run [] (.ret none []) a₂ stkL m₂) ∧
      Cfg.Step instrSem [] E [] (.run [] (.ret none []) a₂ stkL m₂) none (.run [] (.ret none) caller [] m₃) ∧
      a₂.live = [0, 1] ∧ (m₃.blocks 0).bind (·.died) = some 2 ∧ (m₃.blocks 1).bind (·.died) = some 3 :=
  ⟨by decide, by decide, by decide, by decide, rfl, rfl, _, _, _, _, _,
    .alloca (sz := 4) rfl ⟨_, consistent_spread (spread_empty.allocDyn (by decide) _)⟩,
    .alloca (sz := 4) rfl ⟨_, consistent_spread ((spread_empty.allocDyn (by decide) _).allocDyn (n := 4) (by decide) _)⟩,
    .retInternal (v := .void) rfl (by simp [C.Val.Indet]), rfl, rfl, rfl⟩

/-- A signed 32-bit constant. -/
def ci32 (v : BitVec 32) : Expr .cint := .const (s := true) (w := .b32) v
/-- `x0 = 1; A; if (x0) { dynAlloc 8; dynExit [8] (goto 0); dynFree [8] } 0: F; return`,
or with `bare` the plain `goto 0` in the `if`. -/
def gotoLive (bare : Bool) : Lc.Func :=
  dynFn (.seq (.instr set1) (.seq A (.seq (.ite (.temp x0)
    (if bare then .goto 0 [] else .seq (.dynAlloc 8 n4 [n4]) (.seq (.dynExit [8] (.goto 0 [])) (.dynFree [8]))) .skip)
    (.label 0 (.seq F (.ret none))))))
/-- `A; block { dynAlloc 8; dynExit [8] (exit 0); dynFree [8] } *slot9 = 5; F; return`:
the exit leaves 8 and keeps 9. -/
def exitLiveFn : Lc.Func :=
  dynFn (.seq A (.seq (.block (.seq (.dynAlloc 8 n4 [n4]) (.seq (.dynExit [8] (.exit 0)) (.dynFree [8]))))
    (.seq (.instr (.store (.slot 9) (ci32 5) 4)) (.seq F (.ret none)))))
/-- A live-VLA `switch` that misses `case 0` and takes `case 1` inside
the scope of the fixed slot 0. -/
def swScopeFn : Lc.Func := swFn (.seq (.case 0 0 0 (.instr set2)) (.scope [0] (.case 1 1 1 (.instr set2))))
/-- `x0 = 0`. -/
def set0 : Instr := .set x0 (ci32 0)
/-- `x0 = x0 + 1`. -/
def inc0 : Instr := .set x0 (.bin .add (.temp x0) (ci32 1))
/-- `x0 = 0; block loop { A; x0++; if (x0 == 2) dynExit [9] (exit 1); F } return`:
two iterations, each with its own instance of 9. -/
def loop2Fn : Lc.Func :=
  dynFn (.seq (.instr set0) (.seq (.block (.loop (.seq A (.seq (.instr inc0)
    (.seq (.ite (.cmp .eq (.temp x0) (ci32 2)) (.dynExit [9] (.exit 1)) .skip) F))))) (.ret none)))
/-- The runtime stride. -/
def st : Temp .size := ⟨7⟩
/-- The element count. -/
def xd : Temp .offset := ⟨8⟩
/-- `st = 4; dynAlloc 9 (8); xp = slot9 + 1 * st; xd = (xp - slot9) / st; F; return`. -/
def ptrFn : Lc.Func :=
  dynFn (.seq (.instr (.set st (sz 4))) (.seq (.dynAlloc 9 (sz 8) [sz 8])
    (.seq (.instr (.ptrAddDyn xp (.slot 9) (ci32 1) false (.temp st)))
    (.seq (.instr (.ptrDiffDyn xd (.temp xp) (.slot 9) (.temp st))) (.seq F (.ret none))))))
/-- `{ slot 0: x0 = 1; xp = alloca(4) } *xp = 7; return`: the alloca
outlives the fixed scope it was made in. -/
def allocaScopeFn : Lc.Func :=
  dynFn (.seq (.scope [0] (.seq (.instr set1) (.alloca xp n4))) (.seq (.instr (.store (.temp xp) (ci32 7) 4)) (.ret none)))

/-- The entry code of `gotoLive`. -/
def gotoLiveCode : List Cfg.Inst := [.op set1, .dynAlloc 9 n4 [n4]]

/-- The wrapped `goto` taken from inside the region of 8: 8 dies at the
jump, and 9's block reaches the label, where `F` frees it. -/
theorem lin_goto_live (E : EnvSpec) :
    (lineariseFunc (gotoLive false)).blocks = [(0, blk [.free [9]] (.ret none [])),
      (1, blk [.dynAlloc 8 n4 [n4], .free [8]] (.jump ⟨0, []⟩)), (2, blk gotoLiveCode (.branch (.temp x0) ⟨1, []⟩ ⟨0, []⟩))] ∧
    entryState (gotoLive false) stkL Mem.empty =
      some (.run gotoLiveCode (.branch (.temp x0) ⟨1, []⟩ ⟨0, []⟩) (startAct (gotoLive false)) stkL Mem.empty) ∧
    ∃ a₁ a₂ a₃ a₄ a₅ a₆ a₇ m₂ m₄ m₅ m₇ m₈, Cfg.Step instrSem [] E []
        (.run gotoLiveCode (.branch (.temp x0) ⟨1, []⟩ ⟨0, []⟩) (startAct (gotoLive false)) stkL Mem.empty) none
        (.run (gotoLiveCode.drop 1) (.branch (.temp x0) ⟨1, []⟩ ⟨0, []⟩) a₁ stkL Mem.empty) ∧
      Cfg.Step instrSem [] E [] (.run (gotoLiveCode.drop 1) (.branch (.temp x0) ⟨1, []⟩ ⟨0, []⟩) a₁ stkL Mem.empty) none
        (.run [] (.branch (.temp x0) ⟨1, []⟩ ⟨0, []⟩) a₂ stkL m₂) ∧
      Cfg.Step instrSem [] E [] (.run [] (.branch (.temp x0) ⟨1, []⟩ ⟨0, []⟩) a₂ stkL m₂) none
        (.run [.dynAlloc 8 n4 [n4], .free [8]] (.jump ⟨0, []⟩) a₃ stkL m₂) ∧
      Cfg.Step instrSem [] E [] (.run [.dynAlloc 8 n4 [n4], .free [8]] (.jump ⟨0, []⟩) a₃ stkL m₂) none
        (.run [.free [8]] (.jump ⟨0, []⟩) a₄ stkL m₄) ∧
      Cfg.Step instrSem [] E [] (.run [.free [8]] (.jump ⟨0, []⟩) a₄ stkL m₄) none (.run [] (.jump ⟨0, []⟩) a₅ stkL m₅) ∧
      Cfg.Step instrSem [] E [] (.run [] (.jump ⟨0, []⟩) a₅ stkL m₅) none (.run [.free [9]] (.ret none []) a₆ stkL m₅) ∧
      Cfg.Step instrSem [] E [] (.run [.free [9]] (.ret none []) a₆ stkL m₅) none (.run [] (.ret none []) a₇ stkL m₇) ∧
      Cfg.Step instrSem [] E [] (.run [] (.ret none []) a₇ stkL m₇) none (.run [] (.ret none) caller [] m₈) ∧
      a₄.slots 9 = some 0 ∧ a₄.slots 8 = some 1 ∧ a₄.live = [1, 0] ∧
      a₅.live = [0] ∧ (m₅.blocks 1).bind (·.died) = some 2 ∧ m₅.aliveB 0 = true ∧
      a₆.slots 9 = some 0 ∧ a₆.instances [9] = [0] ∧ a₇.live = [] ∧ (m₇.blocks 0).bind (·.died) = some 3 :=
  ⟨rfl, rfl, _, _, _, _, _, _, _, _, _, _, _, _,
    .op rfl rfl (.set (v := .int 1) (by decide)),
    .dynAlloc (sz := 4) (d := { id := 9 }) (by decide) rfl rfl rfl ⟨_, consistent_spread (spread_empty.allocDyn (by decide) _)⟩,
    .branch (b := true) (blk := blk [.dynAlloc 8 n4 [n4], .free [8]] (.jump ⟨0, []⟩)) rfl rfl ⟨rfl, [], rfl, rfl, rfl⟩,
    .dynAlloc (sz := 4) (d := { id := 8 }) (by decide) rfl rfl rfl
      ⟨_, consistent_spread ((spread_empty.allocDyn (by decide) _).allocDyn (n := 4) (by decide) _)⟩,
    .free,
    .jump (blk := blk [.free [9]] (.ret none [])) ⟨rfl, [], rfl, rfl, rfl⟩,
    .free,
    .retInternal (v := .void) rfl (by simp [C.Val.Indet]), rfl, rfl, rfl, rfl, by decide, by decide, rfl, rfl, rfl,
    by decide⟩

/-- The control: the bare `goto` keeps 9 and frees nothing. -/
theorem lin_goto_live_bare (E : EnvSpec) :
    (lineariseFunc (gotoLive true)).blocks = [(0, blk [.free [9]] (.ret none [])),
      (1, blk gotoLiveCode (.branch (.temp x0) ⟨0, []⟩ ⟨0, []⟩))] ∧
    entryState (gotoLive true) stkL Mem.empty =
      some (.run gotoLiveCode (.branch (.temp x0) ⟨0, []⟩ ⟨0, []⟩) (startAct (gotoLive true)) stkL Mem.empty) ∧
    ∃ a₁ a₂ a₃ a₄ m₂ m₄ m₅, Cfg.Step instrSem [] E []
        (.run gotoLiveCode (.branch (.temp x0) ⟨0, []⟩ ⟨0, []⟩) (startAct (gotoLive true)) stkL Mem.empty) none
        (.run (gotoLiveCode.drop 1) (.branch (.temp x0) ⟨0, []⟩ ⟨0, []⟩) a₁ stkL Mem.empty) ∧
      Cfg.Step instrSem [] E [] (.run (gotoLiveCode.drop 1) (.branch (.temp x0) ⟨0, []⟩ ⟨0, []⟩) a₁ stkL Mem.empty) none
        (.run [] (.branch (.temp x0) ⟨0, []⟩ ⟨0, []⟩) a₂ stkL m₂) ∧
      Cfg.Step instrSem [] E [] (.run [] (.branch (.temp x0) ⟨0, []⟩ ⟨0, []⟩) a₂ stkL m₂) none
        (.run [.free [9]] (.ret none []) a₃ stkL m₂) ∧
      Cfg.Step instrSem [] E [] (.run [.free [9]] (.ret none []) a₃ stkL m₂) none (.run [] (.ret none []) a₄ stkL m₄) ∧
      Cfg.Step instrSem [] E [] (.run [] (.ret none []) a₄ stkL m₄) none (.run [] (.ret none) caller [] m₅) ∧
      a₃.slots 9 = some 0 ∧ a₃.live = [0] ∧ a₃.instances [9] = [0] ∧ m₂.aliveB 0 = true ∧
      a₄.live = [] ∧ (m₄.blocks 0).bind (·.died) = some 1 :=
  ⟨rfl, rfl, _, _, _, _, _, _, _,
    .op rfl rfl (.set (v := .int 1) (by decide)),
    .dynAlloc (sz := 4) (d := { id := 9 }) (by decide) rfl rfl rfl ⟨_, consistent_spread (spread_empty.allocDyn (by decide) _)⟩,
    .branch (b := true) (blk := blk [.free [9]] (.ret none [])) rfl rfl ⟨rfl, [], rfl, rfl, rfl⟩,
    .free,
    .retInternal (v := .void) rfl (by simp [C.Val.Indet]), rfl, rfl, rfl, by decide, rfl, by decide⟩

/-- The entry code of `exitLiveFn`. -/
def exitLiveCode : List Cfg.Inst := [.dynAlloc 9 n4 [n4], .dynAlloc 8 n4 [n4], .free [8]]
/-- The code after the block of `exitLiveFn`. -/
def exitLiveAfter : List Cfg.Inst := [.op (.store (.slot 9) (ci32 5) 4), .free [9]]

/-- The wrapped `exit` frees 8 (inside the target) and keeps 9 (outside),
which is stored to after the block and dies at `F`. -/
theorem lin_exit_live (E : EnvSpec) :
    (lineariseFunc exitLiveFn).blocks = [(0, blk exitLiveAfter (.ret none [])), (1, blk exitLiveCode (.jump ⟨0, []⟩))] ∧
    entryState exitLiveFn stkL Mem.empty = some (.run exitLiveCode (.jump ⟨0, []⟩) (startAct exitLiveFn) stkL Mem.empty) ∧
    ∃ a₁ a₂ a₃ a₄ a₆ m₁ m₂ m₃ m₅ m₆ m₇, Cfg.Step instrSem [] E []
        (.run exitLiveCode (.jump ⟨0, []⟩) (startAct exitLiveFn) stkL Mem.empty) none
        (.run (exitLiveCode.drop 1) (.jump ⟨0, []⟩) a₁ stkL m₁) ∧
      Cfg.Step instrSem [] E [] (.run (exitLiveCode.drop 1) (.jump ⟨0, []⟩) a₁ stkL m₁) none
        (.run (exitLiveCode.drop 2) (.jump ⟨0, []⟩) a₂ stkL m₂) ∧
      Cfg.Step instrSem [] E [] (.run (exitLiveCode.drop 2) (.jump ⟨0, []⟩) a₂ stkL m₂) none
        (.run [] (.jump ⟨0, []⟩) a₃ stkL m₃) ∧
      Cfg.Step instrSem [] E [] (.run [] (.jump ⟨0, []⟩) a₃ stkL m₃) none (.run exitLiveAfter (.ret none []) a₄ stkL m₃) ∧
      Cfg.Step instrSem [] E [] (.run exitLiveAfter (.ret none []) a₄ stkL m₃) none
        (.run (exitLiveAfter.drop 1) (.ret none []) a₄ stkL m₅) ∧
      Cfg.Step instrSem [] E [] (.run (exitLiveAfter.drop 1) (.ret none []) a₄ stkL m₅) none (.run [] (.ret none []) a₆ stkL m₆) ∧
      Cfg.Step instrSem [] E [] (.run [] (.ret none []) a₆ stkL m₆) none (.run [] (.ret none) caller [] m₇) ∧
      a₂.live = [1, 0] ∧ a₂.slots 8 = some 1 ∧ a₃.live = [0] ∧ a₃.slots 9 = some 0 ∧
      (m₃.blocks 1).bind (·.died) = some 2 ∧ m₃.aliveB 0 = true ∧ a₄.instances [9] = [0] ∧
      a₆.live = [] ∧ (m₆.blocks 0).bind (·.died) = some 3 := by
  have s₁ := spread_empty.allocDyn (n := 4) (by decide) (.object true) (ty := Cfg.SemTests.dT 4)
  have s₂ := s₁.allocDyn (n := 4) (by decide) (.object true) (ty := Cfg.SemTests.dT 4)
  refine ⟨rfl, rfl, _, _, _, _, _, _, _, _, _, _, _,
    .dynAlloc (sz := 4) (d := { id := 9 }) (by decide) rfl rfl rfl ⟨_, consistent_spread s₁⟩,
    .dynAlloc (sz := 4) (d := { id := 8 }) (by decide) rfl rfl rfl ⟨_, consistent_spread s₂⟩,
    .free,
    .jump (blk := blk exitLiveAfter (.ret none [])) ⟨rfl, [], rfl, rfl, rfl⟩,
    .op rfl rfl (.store (q := .blk 0 0 .whole) (v := .int 5) (by decide) (by decide)
      (.mk (.blk rfl rfl rfl (by decide) ?_) rfl (by writable_bytes) rfl) (.of_none fun blk h => by cases h; exact C.Block.not_volatileAt_of_volFree (by decide +kernel))),
    .free,
    .retInternal (v := .void) rfl (by simp [C.Val.Indet]), rfl, rfl, rfl, rfl, by decide, by decide, rfl,
    rfl, by decide⟩
  intro pl ⟨hc, _⟩
  have := (hc.1 0 _ rfl).1
  simp only [DynDecl.align] at this
  simp only [C.Ptr.loc, Mem.locOf]
  omega

/-- The `case 0` test of `swScopeFn`. -/
def t5 : Cfg.Term := .branch (inRange 0 0) ⟨0, []⟩ ⟨4, []⟩
/-- The `case 1` test of `swScopeFn`. -/
def t4 : Cfg.Term := .branch (inRange 1 1) ⟨3, []⟩ ⟨2, []⟩

/-- The `switch` misses `case 0`, enters the scope of slot 0 to take
`case 1`, and slot 0 dies at the scope's end, before 9. -/
theorem lin_switch_scope (E : EnvSpec) :
    (lineariseFunc swScopeFn).blocks = [(2, blk [.free [9]] (.ret none [])), (1, blk [.op set2, .free [0]] (.jump ⟨2, []⟩)),
      (0, blk [.op set2, .alloc [0]] (.jump ⟨1, []⟩)), (3, blk [.alloc [0]] (.jump ⟨1, []⟩)), (4, blk [] t4),
      (5, blk swCode t5)] ∧
    entryState swScopeFn stkL Mem.empty = some (.run swCode t5 (startAct swScopeFn) stkL Mem.empty) ∧
    ∃ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ m₂ m₅ m₈ m₁₀ m₁₁, Cfg.Step instrSem [] E []
        (.run swCode t5 (startAct swScopeFn) stkL Mem.empty) none (.run (swCode.drop 1) t5 a₁ stkL Mem.empty) ∧
      Cfg.Step instrSem [] E [] (.run (swCode.drop 1) t5 a₁ stkL Mem.empty) none (.run [] t5 a₂ stkL m₂) ∧
      Cfg.Step instrSem [] E [] (.run [] t5 a₂ stkL m₂) none (.run [] t4 a₃ stkL m₂) ∧
      Cfg.Step instrSem [] E [] (.run [] t4 a₃ stkL m₂) none (.run [.alloc [0]] (.jump ⟨1, []⟩) a₄ stkL m₂) ∧
      Cfg.Step instrSem [] E [] (.run [.alloc [0]] (.jump ⟨1, []⟩) a₄ stkL m₂) none (.run [] (.jump ⟨1, []⟩) a₅ stkL m₅) ∧
      Cfg.Step instrSem [] E [] (.run [] (.jump ⟨1, []⟩) a₅ stkL m₅) none
        (.run [.op set2, .free [0]] (.jump ⟨2, []⟩) a₆ stkL m₅) ∧
      Cfg.Step instrSem [] E [] (.run [.op set2, .free [0]] (.jump ⟨2, []⟩) a₆ stkL m₅) none
        (.run [.free [0]] (.jump ⟨2, []⟩) a₇ stkL m₅) ∧
      Cfg.Step instrSem [] E [] (.run [.free [0]] (.jump ⟨2, []⟩) a₇ stkL m₅) none (.run [] (.jump ⟨2, []⟩) a₈ stkL m₈) ∧
      Cfg.Step instrSem [] E [] (.run [] (.jump ⟨2, []⟩) a₈ stkL m₈) none (.run [.free [9]] (.ret none []) a₉ stkL m₈) ∧
      Cfg.Step instrSem [] E [] (.run [.free [9]] (.ret none []) a₉ stkL m₈) none (.run [] (.ret none []) a₁₀ stkL m₁₀) ∧
      Cfg.Step instrSem [] E [] (.run [] (.ret none []) a₁₀ stkL m₁₀) none (.run [] (.ret none) caller [] m₁₁) ∧
      a₅.slots 0 = some 1 ∧ a₅.slots 9 = some 0 ∧ a₅.live = [1, 0] ∧ a₈.live = [0] ∧
      (m₈.blocks 1).bind (·.died) = some 2 ∧ m₈.aliveB 0 = true ∧ a₉.instances [9] = [0] ∧
      a₁₀.live = [] ∧ (m₁₀.blocks 0).bind (·.died) = some 3 :=
  ⟨rfl, rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    .op rfl rfl (.set (v := .int 1) (by decide)),
    .dynAlloc (sz := 4) (d := { id := 9 }) (by decide) rfl rfl rfl ⟨_, consistent_spread (spread_empty.allocDyn (by decide) _)⟩,
    .branch (b := false) (blk := blk [] t4) rfl rfl ⟨rfl, [], rfl, rfl, rfl⟩,
    .branch (b := true) (blk := blk [.alloc [0]] (.jump ⟨1, []⟩)) rfl rfl ⟨rfl, [], rfl, rfl, rfl⟩,
    .alloc (.cons rfl ⟨_, consistent_spread ((spread_empty.allocDyn (by decide) _).alloc (by decide) (by decide)
      (by decide) _ _ _ _)⟩ .nil),
    .jump (blk := blk [.op set2, .free [0]] (.jump ⟨2, []⟩)) ⟨rfl, [], rfl, rfl, rfl⟩,
    .op rfl rfl (.set (v := .int 2) (by decide)),
    .free,
    .jump (blk := blk [.free [9]] (.ret none [])) ⟨rfl, [], rfl, rfl, rfl⟩,
    .free,
    .retInternal (v := .void) rfl (by simp [C.Val.Indet]), rfl, rfl, rfl, rfl, by decide, by decide, rfl,
    rfl, by decide⟩

/-- The loop body's code in `loop2Fn`. -/
def loopBody2 : List Cfg.Inst := [.dynAlloc 9 n4 [n4], .op inc0]
/-- The loop's exit test. -/
def tl : Cfg.Term := .branch (.cmp .eq (.temp x0) (ci32 2)) ⟨3, []⟩ ⟨2, []⟩

/-- The second iteration allocates a fresh instance of 9 (block 1), after
the first instance died at `F`; the exit frees the second. -/
theorem lin_loop_twice (E : EnvSpec) :
    (lineariseFunc loop2Fn).blocks = [(0, blk [] (.ret none [])), (2, blk [.free [9]] (.jump ⟨1, []⟩)),
      (3, blk [.free [9]] (.jump ⟨0, []⟩)), (1, blk loopBody2 tl), (4, blk [.op set0] (.jump ⟨1, []⟩))] ∧
    entryState loop2Fn stkL Mem.empty = some (.run [.op set0] (.jump ⟨1, []⟩) (startAct loop2Fn) stkL Mem.empty) ∧
    ∃ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ m₃ m₆ m₈ m₁₁ m₁₃, Cfg.Step instrSem [] E []
        (.run [.op set0] (.jump ⟨1, []⟩) (startAct loop2Fn) stkL Mem.empty) none (.run [] (.jump ⟨1, []⟩) a₁ stkL Mem.empty) ∧
      Cfg.Step instrSem [] E [] (.run [] (.jump ⟨1, []⟩) a₁ stkL Mem.empty) none (.run loopBody2 tl a₂ stkL Mem.empty) ∧
      Cfg.Step instrSem [] E [] (.run loopBody2 tl a₂ stkL Mem.empty) none (.run (loopBody2.drop 1) tl a₃ stkL m₃) ∧
      Cfg.Step instrSem [] E [] (.run (loopBody2.drop 1) tl a₃ stkL m₃) none (.run [] tl a₄ stkL m₃) ∧
      Cfg.Step instrSem [] E [] (.run [] tl a₄ stkL m₃) none (.run [.free [9]] (.jump ⟨1, []⟩) a₅ stkL m₃) ∧
      Cfg.Step instrSem [] E [] (.run [.free [9]] (.jump ⟨1, []⟩) a₅ stkL m₃) none (.run [] (.jump ⟨1, []⟩) a₆ stkL m₆) ∧
      Cfg.Step instrSem [] E [] (.run [] (.jump ⟨1, []⟩) a₆ stkL m₆) none (.run loopBody2 tl a₇ stkL m₆) ∧
      Cfg.Step instrSem [] E [] (.run loopBody2 tl a₇ stkL m₆) none (.run (loopBody2.drop 1) tl a₈ stkL m₈) ∧
      Cfg.Step instrSem [] E [] (.run (loopBody2.drop 1) tl a₈ stkL m₈) none (.run [] tl a₉ stkL m₈) ∧
      Cfg.Step instrSem [] E [] (.run [] tl a₉ stkL m₈) none (.run [.free [9]] (.jump ⟨0, []⟩) a₁₀ stkL m₈) ∧
      Cfg.Step instrSem [] E [] (.run [.free [9]] (.jump ⟨0, []⟩) a₁₀ stkL m₈) none (.run [] (.jump ⟨0, []⟩) a₁₁ stkL m₁₁) ∧
      Cfg.Step instrSem [] E [] (.run [] (.jump ⟨0, []⟩) a₁₁ stkL m₁₁) none (.run [] (.ret none []) a₁₂ stkL m₁₁) ∧
      Cfg.Step instrSem [] E [] (.run [] (.ret none []) a₁₂ stkL m₁₁) none (.run [] (.ret none) caller [] m₁₃) ∧
      a₃.slots 9 = some 0 ∧ a₆.live = [] ∧ (m₆.blocks 0).bind (·.died) = some 1 ∧
      a₈.slots 9 = some 1 ∧ a₈.live = [1] ∧ m₈.aliveB 0 = false ∧ m₈.aliveB 1 = true ∧
      a₁₁.live = [] ∧ (m₁₁.blocks 1).bind (·.died) = some 3 :=
  ⟨rfl, rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    .op rfl rfl (.set (v := .int 0) (by decide)),
    .jump (blk := blk loopBody2 tl) ⟨rfl, [], rfl, rfl, rfl⟩,
    .dynAlloc (sz := 4) (d := { id := 9 }) (by decide) rfl rfl rfl ⟨_, consistent_spread (spread_empty.allocDyn (by decide) _)⟩,
    .op rfl rfl (.set (v := .int 1) (by decide)),
    .branch (b := false) (blk := blk [.free [9]] (.jump ⟨1, []⟩)) rfl rfl ⟨rfl, [], rfl, rfl, rfl⟩,
    .free,
    .jump (blk := blk loopBody2 tl) ⟨rfl, [], rfl, rfl, rfl⟩,
    .dynAlloc (sz := 4) (d := { id := 9 }) (by decide) rfl rfl rfl
      ⟨_, consistent_spread (((spread_empty.allocDyn (by decide) _).freeAll _).allocDyn (n := 4) (by decide) _)⟩,
    .op rfl rfl (.set (v := .int 2) (by decide)),
    .branch (b := true) (blk := blk [.free [9]] (.jump ⟨0, []⟩)) rfl rfl ⟨rfl, [], rfl, rfl, rfl⟩,
    .free,
    .jump (blk := blk [] (.ret none [])) ⟨rfl, [], rfl, rfl, rfl⟩,
    .retInternal (v := .void) rfl (by simp [C.Val.Indet]), rfl, rfl, by decide, rfl, rfl, by decide,
    by decide, rfl, by decide⟩

/-- The code of `ptrFn`. -/
def ptrCode : List Cfg.Inst :=
  [.op (.set st (sz 4)), .dynAlloc 9 (sz 8) [sz 8], .op (.ptrAddDyn xp (.slot 9) (ci32 1) false (.temp st)),
   .op (.ptrDiffDyn xd (.temp xp) (.slot 9) (.temp st)), .free [9]]

/-- `ptrAddDyn` by the runtime stride 4 lands at offset 4 of 9's block,
and `ptrDiffDyn` back to the start counts one element. -/
theorem lin_ptr_dyn (E : EnvSpec) :
    (lineariseFunc ptrFn).blocks = [(0, blk ptrCode (.ret none []))] ∧
    entryState ptrFn stkL Mem.empty = some (.run ptrCode (.ret none []) (startAct ptrFn) stkL Mem.empty) ∧
    ∃ a₁ a₂ a₃ a₄ a₅ m₂ m₃ m₄ m₅ m₆, Cfg.Step instrSem [] E []
        (.run ptrCode (.ret none []) (startAct ptrFn) stkL Mem.empty) none (.run (ptrCode.drop 1) (.ret none []) a₁ stkL Mem.empty) ∧
      Cfg.Step instrSem [] E [] (.run (ptrCode.drop 1) (.ret none []) a₁ stkL Mem.empty) none
        (.run (ptrCode.drop 2) (.ret none []) a₂ stkL m₂) ∧
      Cfg.Step instrSem [] E [] (.run (ptrCode.drop 2) (.ret none []) a₂ stkL m₂) none
        (.run (ptrCode.drop 3) (.ret none []) a₃ stkL m₃) ∧
      Cfg.Step instrSem [] E [] (.run (ptrCode.drop 3) (.ret none []) a₃ stkL m₃) none
        (.run (ptrCode.drop 4) (.ret none []) a₄ stkL m₄) ∧
      Cfg.Step instrSem [] E [] (.run (ptrCode.drop 4) (.ret none []) a₄ stkL m₄) none (.run [] (.ret none []) a₅ stkL m₅) ∧
      Cfg.Step instrSem [] E [] (.run [] (.ret none []) a₅ stkL m₅) none (.run [] (.ret none) caller [] m₆) ∧
      a₃.temps ⟨_, xp⟩ = .ptr (.blk 0 4 .whole) ∧ a₄.temps ⟨_, xd⟩ = .int 1 ∧ a₄.live = [0] ∧
      a₅.live = [] ∧ (m₅.blocks 0).bind (·.died) = some 1 :=
  ⟨rfl, rfl, _, _, _, _, _, _, _, _, _, _,
    .op rfl rfl (.set (v := .int 4) (by decide)),
    .dynAlloc (sz := 8) (d := { id := 9 }) (by decide) rfl rfl rfl ⟨_, consistent_spread (spread_empty.allocDyn (by decide) _)⟩,
    .op rfl rfl (.ptrAddDyn (q := .blk 0 0 .whole) (n := 1) (sz := 4) (by decide) (by decide) (by decide)
      (.blk rfl rfl rfl (by decide) (by decide) (by decide))),
    .op rfl rfl (.ptrDiffDyn (pv := .blk 0 4 .whole) (qv := .blk 0 0 .whole) (o₁ := 4) (o₂ := 0) (sz := 4) (by decide) (by decide) (by decide)
      (.blk ⟨_, rfl, rfl, rfl⟩) (by decide) (by decide) (by decide)),
    .free,
    .retInternal (v := .void) rfl (by simp [C.Val.Indet]), rfl, rfl, by decide, rfl, by decide⟩

/-- The code of `allocaScopeFn`. -/
def allocaCode : List Cfg.Inst :=
  [.alloc [0], .op set1, .alloca xp n4, .free [0], .op (.store (.temp xp) (ci32 7) 4)]

/-- The alloca (block 1) survives the end of slot 0's scope, is stored to
after it, and dies at the return. -/
theorem lin_alloca_scope (E : EnvSpec) :
    (lineariseFunc allocaScopeFn).blocks = [(0, blk allocaCode (.ret none []))] ∧
    entryState allocaScopeFn stkL Mem.empty = some (.run allocaCode (.ret none []) (startAct allocaScopeFn) stkL Mem.empty) ∧
    ∃ a₁ a₂ a₃ a₄ m₁ m₃ m₄ m₅ m₆, Cfg.Step instrSem [] E []
        (.run allocaCode (.ret none []) (startAct allocaScopeFn) stkL Mem.empty) none
        (.run (allocaCode.drop 1) (.ret none []) a₁ stkL m₁) ∧
      Cfg.Step instrSem [] E [] (.run (allocaCode.drop 1) (.ret none []) a₁ stkL m₁) none
        (.run (allocaCode.drop 2) (.ret none []) a₂ stkL m₁) ∧
      Cfg.Step instrSem [] E [] (.run (allocaCode.drop 2) (.ret none []) a₂ stkL m₁) none
        (.run (allocaCode.drop 3) (.ret none []) a₃ stkL m₃) ∧
      Cfg.Step instrSem [] E [] (.run (allocaCode.drop 3) (.ret none []) a₃ stkL m₃) none
        (.run (allocaCode.drop 4) (.ret none []) a₄ stkL m₄) ∧
      Cfg.Step instrSem [] E [] (.run (allocaCode.drop 4) (.ret none []) a₄ stkL m₄) none
        (.run [] (.ret none []) a₄ stkL m₅) ∧
      Cfg.Step instrSem [] E [] (.run [] (.ret none []) a₄ stkL m₅) none (.run [] (.ret none) caller [] m₆) ∧
      a₃.live = [0, 1] ∧ a₄.live = [1] ∧ (m₄.blocks 0).bind (·.died) = some 2 ∧ m₄.aliveB 1 = true ∧
      (m₆.blocks 1).bind (·.died) = some 3 := by
  refine ⟨rfl, rfl, _, _, _, _, _, _, _, _, _,
    .alloc (.cons rfl ⟨_, consistent_spread (spread_empty.alloc (by decide) (by decide) (by decide) _ _ _ _)⟩ .nil),
    .op rfl rfl (.set (v := .int 1) (by decide)),
    .alloca (sz := 4) (by decide) ⟨_, consistent_spread ((spread_empty.alloc (by decide) (by decide) (by decide)
      _ _ _ _).allocDyn (by decide) _)⟩,
    .free,
    .op rfl rfl (.store (q := .blk 1 0 .whole) (v := .int 7) (by decide) (by decide)
      (.mk (.blk rfl rfl rfl (by decide) ?_) rfl (by writable_bytes) rfl) (.of_none fun blk h => by cases h; exact C.Block.not_volatileAt_of_volFree (by decide +kernel))),
    .retInternal (v := .void) rfl (by simp [C.Val.Indet]), rfl, rfl, by decide, by decide, by decide⟩
  intro pl ⟨hc, _⟩
  have := (hc.1 1 _ rfl).1
  simp only [DynDecl.align] at this
  simp only [C.Ptr.loc, Mem.locOf]
  omega

/-- The run fixtures' functions pass the checker and the `DynScoped`
decision. -/
theorem run_fns_ok : ∀ f ∈ [gotoLive false, gotoLive true, exitLiveFn, swScopeFn, loop2Fn, ptrFn, allocaScopeFn],
    f.check = true ∧ f.DynScoped := by decide

end run

/-- A `dynExit`'s jump keeps its own checks, each beside a control: an
`exit` within the depth (`block`), and not past it; a `ret` of the
function's result type (`none`, then `int`), and not of another; a
`goto` with the scopes on its way, and not other ones; and the jump is
not itself a `dynExit`. -/
theorem lc_dynExit_child :
    (dynFn (.seq A (.block (.seq (.dynExit [9] (.exit 0)) F)))).check = true ∧
      (dynFn (.seq A (.seq (.dynExit [9] (.exit 0)) F))).check = false ∧
      (dynFn (.seq A (.dynExit [9] (.ret none)))).check = true ∧
      (dynFn (.seq A (.dynExit [9] (.ret (some ⟨_, .temp x0⟩))))).check = false ∧
      ({ dynFn (.seq A (.dynExit [9] (.ret (some ⟨_, .temp x0⟩)))) with
          sig := { params := [], ret := some .cint } } : Lc.Func).check = true ∧
      (dynFn (.seq A (.dynExit [9] (.dynExit [8] (.ret none))))).check = false ∧
      (dynFn (.scope [0] (.seq A (.seq (.dynExit [9] (.goto 0 [[0], [1]])) (.seq F (.scope [1] (.label 0 (.ret none)))))))).check = true ∧
      (dynFn (.scope [0] (.seq A (.seq (.dynExit [9] (.goto 0 [[1]])) (.seq F (.scope [1] (.label 0 (.ret none)))))))).check = false := by
  decide

/-- A wrapped `goto` (`dynExit ss (goto 0)`) out of the region of slot 8
to label 0, where 9 is still live: `label 1: ; A; if (x0) { dynAlloc 8;
dynExit ss (goto l); dynFree [8] } L0: F; return`. Accepted for `ss =
[8]` and `l = 0`; refused when `ss` also frees 9 or is empty, and when
the target is label 1, before `A`. One site per slot, so the residual
stacks alone decide. -/
def gotoOut (ss : List SlotId) (l : Label) : Lc.Func :=
  dynFn (.seq (.label 1 .skip) (.seq A (.seq (.ite (.temp x0)
    (.seq (.dynAlloc 8 n4 [n4]) (.seq (.dynExit ss (.goto l [])) (.dynFree [8]))) .skip)
    (.label 0 (.seq F (.ret none))))))

theorem dynScoped_goto_live :
    (gotoOut [8] 0).DynScoped ∧ ¬ (gotoOut [8, 9] 0).DynScoped ∧ ¬ (gotoOut [] 0).DynScoped ∧
      ¬ (gotoOut [8] 1).DynScoped ∧ (gotoOut [8, 9] 0).check = true ∧ (gotoOut [8] 1).check = true := by
  decide

/-- `switch c { case 0: A; default: F }`: the first `default` is the
dispatch target, reached with no instance, but its fallthrough from
`case 0` has 9 live; refused. The control frees 9 before the
`default`. -/
theorem dynScoped_first_default :
    ¬ (dynFn (.switch (.temp x0) (.seq (.case 0 0 0 A) (.dflt 1 F)))).DynScoped ∧
      (dynFn (.switch (.temp x0) (.seq (.case 0 0 0 (.seq A F)) (.dflt 1 .skip)))).DynScoped := by
  decide

/-- An `exit`'s target is the construct at its depth, each pair flipped
by the depth or the `dynExit` alone: `block { A; block { dynExit [9]
(exit 1) }; F }` leaves the outer `block` (stack `[]`), while `exit 0`
leaves the inner one (stack `[9]`); a `switch` is an exit target (`case
0: A; dynExit [9] (exit 0); F`, not bare `exit 0`); a static `scope` is
not one (`block { A; scope { dynExit [9] (exit 0) }; F }`, not bare). -/
theorem dynScoped_exit_depth :
    (dynFn (.block (.seq A (.seq (.block (.dynExit [9] (.exit 1))) F)))).DynScoped ∧
      ¬ (dynFn (.block (.seq A (.seq (.block (.dynExit [9] (.exit 0))) F)))).DynScoped ∧
      (dynFn (.switch (.temp x0) (.case 0 0 0 (.seq A (.seq (.dynExit [9] (.exit 0)) F))))).DynScoped ∧
      ¬ (dynFn (.switch (.temp x0) (.case 0 0 0 (.seq A (.seq (.exit 0) F))))).DynScoped ∧
      (dynFn (.block (.seq A (.seq (.scope [0] (.dynExit [9] (.exit 0))) F)))).DynScoped ∧
      ¬ (dynFn (.block (.seq A (.seq (.scope [0] (.exit 0)) F)))).DynScoped := by
  decide

/-- Jumps that keep the live 9, with `[9]` at both ends: a bare `goto`
(`A; goto L; L: F; return`), a bare `exit 0` out of a `block` (`A; block
{ exit 0 }; F`), and a wrapped one leaving slot 8 only (`A; block {
dynAlloc 8; dynExit [8] (exit 0); dynFree [8] }; F`). -/
theorem dynScoped_jump_live :
    (dynFn (.seq A (.seq (.goto 0 []) (.label 0 (.seq F (.ret none)))))).DynScoped ∧
      (dynFn (.seq A (.seq (.block (.exit 0)) F))).DynScoped ∧
      (dynFn (.seq A (.seq (.block (.seq (.dynAlloc 8 n4 [n4]) (.seq (.dynExit [8] (.exit 0)) (.dynFree [8])))) F))).DynScoped := by
  decide

/-- `switch c { case 0: A; switch c { case 0: ; case 1: ; } F }`: the
inner `case`s (stack `[9]`) are the inner `switch`'s dispatch targets,
not the outer's (stack `[]`); accepted. -/
theorem dynScoped_nested_switch :
    (dynFn (.switch (.temp x0) (.case 0 0 0 (.seq A (.seq
      (.switch (.temp x0) (.seq (.case 1 0 0 .skip) (.case 2 1 1 .skip))) F))))).DynScoped := by
  decide

/-- `switch c { case 0: skip; A; case 0: F }`: the second `case 0` is
shadowed on dispatch, yet `DynScoped` checks its dispatch stack `[]`
against the fallthrough's `[9]` and refuses the function. The refusal is
deliberate: C17 6.8.4.2p3 forbids duplicate case values, and lowering
never emits them. -/
theorem dynScoped_duplicate_case :
    (dynFn (.switch (.temp x0) (.seq (.case 0 0 0 (.seq .skip A)) (.case 1 0 0 F)))).check = true ∧
      ¬ (dynFn (.switch (.temp x0) (.seq (.case 0 0 0 (.seq .skip A)) (.case 1 0 0 F)))).DynScoped := by
  decide

/-- The label table (`Lc.labelTab`): an array for dense labels, the list
for sparse ones, so that `.label 1000000000 .skip` is decided without a
table of 10^9 entries; first entry wins in both. -/
theorem labelTab_cases :
    (Lc.labelTab [(0, []), (1, [9])]).dense.isSome = true ∧ (Lc.labelTab [(1000000000, [])]).dense = none ∧
      (Lc.labelTab [(1, [9]), (1, [8])]).get 1 = [9] ∧ (Lc.labelTab [(1000000000, [9]), (1000000000, [8])]).get 1000000000 = [9] ∧
      (Lc.labelTab [(1000000000, [9])]).get 0 = [] := by
  decide

#guard decide (dynFn (.label 1000000000 (.seq A (.seq F (.ret none))))).DynScoped

/-! #### The compiled dynamic statements -/

/-- `A; F; alloca xp n4; return`. -/
def insFn : Lc.Func := dynFn (.seq A (.seq F (.seq (.alloca xp n4) (.ret none))))
/-- `block { { slot 0: A; dynExit [9] (exit 0); F } } return`. -/
def exitFn : Lc.Func := dynFn (.seq (.block (.scope [0] (.seq A (.seq (.dynExit [9] (.exit 0)) F)))) (.ret none))
/-- `{ slot 0: A; dynExit [9] (goto L); F } L: return`. -/
def gotoExitFn : Lc.Func := dynFn (.seq (.scope [0] (.seq A (.seq (.dynExit [9] (.goto 0 [])) F))) (.label 0 (.ret none)))
/-- `A; dynExit [9] (return x0)` in an `int` function. -/
def retValFn : Lc.Func :=
  { dynFn (.seq A (.dynExit [9] (.ret (some ⟨_, .temp x0⟩)))) with sig := { params := [], ret := some .cint } }

/-- `insFn` is one block: `dynAlloc`, `free [9]` and `alloca` in order. -/
theorem lin_dyn_insts : (lineariseFunc insFn).blocks = [(0, blk [.dynAlloc 9 n4 [n4], .free [9], .alloca xp n4] (.ret none []))] :=
  rfl

/-- A wrapped `exit` or `goto` leaving slot 9 and the static slot 0: the
jump's one `free` lists 9, then 0. -/
theorem lin_dynExit_merged :
    (lineariseFunc exitFn).blocks =
      [(0, blk [] (.ret none [])), (1, blk [.alloc [0], .dynAlloc 9 n4 [n4], .free [9, 0]] (.jump ⟨0, []⟩))] ∧
    (lineariseFunc gotoExitFn).blocks =
      [(0, blk [] (.ret none [])), (1, blk [.alloc [0], .dynAlloc 9 n4 [n4], .free [9, 0]] (.jump ⟨0, []⟩))] :=
  ⟨rfl, rfl⟩

/-- `A; dynExit [9] (goto L); F; { slot 0: L: return }`: the jump frees
only 9, in a new `free` before entering slot 0's scope. -/
def enterFn : Lc.Func :=
  dynFn (.seq A (.seq (.dynExit [9] (.goto 0 [[0]])) (.seq F (.scope [0] (.label 0 (.ret none))))))

theorem lin_dynExit_enter :
    (lineariseFunc enterFn).blocks =
      [(0, blk [] (.ret none [])), (1, blk [.dynAlloc 9 n4 [n4], .free [9], .alloc [0]] (.jump ⟨0, []⟩))] ∧
      enterFn.DynScoped :=
  ⟨rfl, by decide⟩

/-- A wrapped return's `first` is `[9]`. -/
theorem lin_dynExit_ret : (lineariseFunc retValFn).blocks = [(0, blk [.dynAlloc 9 n4 [n4]] (.ret (some ⟨_, .temp x0⟩) [9]))] :=
  rfl

/-- `A; dynExit [9] (return)`: the void return's `first` is `[9]`. -/
def voidFn : Lc.Func := dynFn (.seq A (.dynExit [9] (.ret none)))

theorem lin_dynExit_void : (lineariseFunc voidFn).blocks = [(0, blk [.dynAlloc 9 n4 [n4]] (.ret none [9]))] := rfl

/-- Two dynamic operands, innermost first: `dynAlloc 8; A; dynFree [9, 8];
return` frees `[9, 8]`; `block { { slot 0: dynAlloc 8; A; dynExit [9, 8]
(exit 0); dynFree [9, 8] } } return` frees `[9, 8, 0]`; and `dynAlloc 8;
A; dynExit [9, 8] (return x0)` returns with `first` `[9, 8]`. -/
def free2Fn : Lc.Func := dynFn (.seq (.dynAlloc 8 n4 [n4]) (.seq A (.seq (.dynFree [9, 8]) (.ret none))))
def exit2Fn : Lc.Func :=
  dynFn (.seq (.block (.scope [0] (.seq (.dynAlloc 8 n4 [n4]) (.seq A (.seq (.dynExit [9, 8] (.exit 0)) (.dynFree [9, 8]))))))
    (.ret none))
def ret2Fn : Lc.Func :=
  { dynFn (.seq (.dynAlloc 8 n4 [n4]) (.seq A (.dynExit [9, 8] (.ret (some ⟨_, .temp x0⟩))))) with
    sig := { params := [], ret := some .cint } }

theorem lin_dyn_two :
    (lineariseFunc free2Fn).blocks = [(0, blk [.dynAlloc 8 n4 [n4], .dynAlloc 9 n4 [n4], .free [9, 8]] (.ret none []))] ∧
    (lineariseFunc exit2Fn).blocks =
      [(0, blk [] (.ret none [])), (1, blk [.alloc [0], .dynAlloc 8 n4 [n4], .dynAlloc 9 n4 [n4], .free [9, 8, 0]] (.jump ⟨0, []⟩))] ∧
    (lineariseFunc ret2Fn).blocks = [(0, blk [.dynAlloc 8 n4 [n4], .dynAlloc 9 n4 [n4]] (.ret (some ⟨_, .temp x0⟩) [9, 8]))] :=
  ⟨rfl, rfl, rfl⟩

/-- A dynamic slot keeps its declaration: the linearised function's
`dyns` is the source's. -/
def roFn : Lc.Func := { fnOf (.seq A (.seq F (.ret none))) with dyns := [{ id := 8 }, { id := 9 }] }

theorem lin_dyns_header : (lineariseFunc roFn).dyns = [{ id := 8 }, { id := 9 }] := rfl

-- These are checked `Lc` functions, and `Cfg.checkFunc` accepts their
-- linearisations.
#guard [insFn, exitFn, gotoExitFn, enterFn, retValFn, voidFn, free2Fn, exit2Fn, ret2Fn, roFn].all fun f => f.check && Cfg.checkFunc (lineariseFunc f)

end VerifiedCC.Compile.LineariseTests
