/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Linearise
import VerifiedCC.IR.Cfg.Check
import VerifiedCC.IR.Cfg.SemTests
import VerifiedCC.IR.Instr.Sem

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
linearised dynamic code run with the `Cfg` semantics: the death order of
`int a[n]; { int x = 1; return x; }` (`lin_death_order`), a loop's
`break` with one merged `free` (`lin_loop_merged_free`), two zero-byte
arrays live at once (`lin_zero_twice`), a `const` array's block
(`lin_const_vla`), and a return under two arrays, a static local and
`alloca` blocks (`lin_ret_death_order`).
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

/-! ### The dynamic stack discipline (`Lc.Func.DynScoped`) -/

def n4 : Expr .size := .const (BitVec.ofNat 64 4)

/-- A function with the dynamic slot 9 (and 8). -/
def dynFn (body : Lc.Stmt) : Lc.Func := { fnOf body with dyns := [⟨8, true⟩, ⟨9, true⟩] }

/-- `Lc.Func.DynScoped`'s counterexamples (docs/design/VLA.md section
4.1), each beside an accepted control: two instances of one slot live at
once; a `goto` into the region of an allocation (its label's stack has
the instance, the `goto`'s has not); a `switch` dispatch into such a
region; a second `dynFree` of an ended instance; a `dynExit` of one; a
`ret` in the region without a `dynExit`; and the controls `dynAlloc 9;
dynFree [9]; ret`, the `goto` and `switch` targets before the
allocation, and `dynExit [9] ret` in the region. A jump's fall-through
(unreachable) keeps the stack it starts with, so the region's closing
`dynFree` follows it, as in structured code. -/
theorem dynScoped_cases :
    ¬ (dynFn (.seq (.dynAlloc 9 n4) (.seq (.dynAlloc 9 n4) (.seq (.dynFree [9, 9]) (.ret none))))).DynScoped ∧
      (dynFn (.seq (.dynAlloc 9 n4) (.seq (.dynFree [9]) (.ret none)))).DynScoped ∧
      ¬ (dynFn (.seq (.goto 0 []) (.seq (.dynAlloc 9 n4) (.label 0 (.seq (.dynFree [9]) (.ret none)))))).DynScoped ∧
      (dynFn (.seq (.goto 0 []) (.label 0 (.seq (.dynAlloc 9 n4) (.seq (.dynFree [9]) (.ret none)))))).DynScoped ∧
      ¬ (dynFn (.switch (.temp x0) (.seq (.dynAlloc 9 n4) (.case 0 0 0 (.dynFree [9]))))).DynScoped ∧
      (dynFn (.switch (.temp x0) (.case 0 0 0 (.seq (.dynAlloc 9 n4) (.dynFree [9]))))).DynScoped ∧
      ¬ (dynFn (.seq (.dynAlloc 9 n4) (.seq (.dynFree [9]) (.seq (.dynFree [9]) (.ret none))))).DynScoped ∧
      ¬ (dynFn (.seq (.dynAlloc 9 n4) (.seq (.dynFree [9]) (.dynExit [9] (.ret none))))).DynScoped ∧
      ¬ (dynFn (.seq (.dynAlloc 9 n4) (.ret none))).DynScoped ∧
      (dynFn (.seq (.dynAlloc 9 n4) (.seq (.dynExit [9] (.ret none)) (.dynFree [9])))).DynScoped := by
  decide

/-- Innermost first: `dynAlloc 8; dynAlloc 9` is ended by `dynFree [9, 8]`
and by `dynExit [9, 8] ret`, not in the other order; an `exit` out of a
`loop` from the region of an allocation inside it needs a `dynExit`. -/
theorem dynScoped_order :
    (dynFn (.seq (.dynAlloc 8 n4) (.seq (.dynAlloc 9 n4) (.seq (.dynFree [9, 8]) (.ret none))))).DynScoped ∧
      ¬ (dynFn (.seq (.dynAlloc 8 n4) (.seq (.dynAlloc 9 n4) (.seq (.dynFree [8, 9]) (.ret none))))).DynScoped ∧
      (dynFn (.seq (.dynAlloc 8 n4) (.seq (.dynAlloc 9 n4)
        (.seq (.dynExit [9, 8] (.ret none)) (.dynFree [9, 8]))))).DynScoped ∧
      ¬ (dynFn (.seq (.dynAlloc 8 n4) (.seq (.dynAlloc 9 n4)
        (.seq (.dynExit [8, 9] (.ret none)) (.dynFree [9, 8]))))).DynScoped ∧
      ¬ (dynFn (.block (.loop (.seq (.dynAlloc 9 n4) (.seq (.exit 1) (.dynFree [9])))))).DynScoped ∧
      (dynFn (.block (.loop (.seq (.dynAlloc 9 n4) (.seq (.dynExit [9] (.exit 1)) (.dynFree [9])))))).DynScoped := by
  decide

/-! #### One allocation site per dynamic slot

`Stmt.dyn` names instances by their slots, so `Func.OneDynSite` refuses a
second `dynAlloc` site of a slot. Below, `A` is `dynAlloc 9 n4` and `F`
is `dynFree [9]`. Each refused function has two sites of slot 9. The
stacks agree at every boundary, but at some boundary they hold
different instances. -/

def A : Lc.Stmt := .dynAlloc 9 n4
def F : Lc.Stmt := .dynFree [9]

/-- A `goto` arriving with the other arm's instance:
`if c { A; goto L; F } else { A; L: F }`, bare and through `dynExit`
(`dynAlloc 8; dynExit [8] (goto L); dynFree [8, 9]` in the first arm). -/
theorem oneSite_goto :
    ¬ (dynFn (.seq (.ite (.temp x0) (.seq A (.seq (.goto 0 []) F)) (.seq A (.label 0 F))) (.ret none))).DynScoped ∧
      ¬ (dynFn (.seq (.ite (.temp x0)
          (.seq A (.seq (.dynAlloc 8 n4) (.seq (.dynExit [8] (.goto 0 [])) (.dynFree [8, 9]))))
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
      ¬ (dynFn (.seq A (.seq (.block (.seq F (.seq A (.seq (.dynAlloc 8 n4)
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

/-- An `alloca` while a dynamic slot is live is refused; after its free,
accepted. -/
theorem dynScoped_alloca :
    ¬ (dynFn (.seq A (.seq (.alloca xp n4) (.seq F (.ret none))))).DynScoped ∧
      (dynFn (.seq A (.seq F (.seq (.alloca xp n4) (.ret none))))).DynScoped := by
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
  each the only undeclared operand;
* a dynamic slot whose identifier is a static slot's;
* the same dynamic slot declared twice;
* a scope binding a dynamic slot, and a parameter bound to one;
* a `dynExit` whose second part is not a jump. -/
theorem lc_dyn_checked :
    (dynFn (.seq (.dynAlloc 9 n4) (.dynExit [9] (.ret none)))).check = true ∧
      (dynFn (.seq (.dynAlloc 7 n4) (.dynExit [9] (.ret none)))).check = false ∧
      (dynFn (.dynExit [9] (.ret none))).check = true ∧
      (dynFn (.dynExit [7] (.ret none))).check = false ∧
      (dynFn (.seq (.dynFree [9]) (.ret none))).check = true ∧
      (dynFn (.seq (.dynFree [7]) (.ret none))).check = false ∧
      ({ fnOf (.seq (.dynAlloc 3 n4) (.dynExit [3] (.ret none))) with dyns := [⟨3, true⟩] } : Lc.Func).check = false ∧
      ({ fnOf (.seq A (.dynExit [9] (.ret none))) with dyns := [⟨9, true⟩, ⟨9, true⟩] } : Lc.Func).check = false ∧
      (dynFn (.scope [0] (.ret none))).check = true ∧
      (dynFn (.scope [9] (.ret none))).check = false ∧
      ({ dynFn (.ret none) with sig := { params := [.cint], ret := none }, params := [(0, .cint)] } : Lc.Func).check = true ∧
      ({ dynFn (.ret none) with sig := { params := [.cint], ret := none }, params := [(9, .cint)] } : Lc.Func).check = false ∧
      (dynFn (.seq (.dynAlloc 9 n4) (.dynExit [9] .skip))).check = false := by
  decide

/-! ### Running linearised dynamic code (milestone 9)

The linearised code of small dynamic functions, run with the `Cfg`
semantics and the instruction rules `instrSem`, from the empty memory
(or one with a static object), returning into a caller (`stkL`). Each
function is well formed and `DynScoped`, so `Linearise.correct` covers
it. -/

section run
open VerifiedCC.C (Mem EnvSpec)
open VerifiedCC.IR.Cfg.SemTests (Spread spread_empty consistent_spread spread_mem1 mem1 caller)

def intSigL : Sig := { params := [], ret := some .cint }
def sz (v : Nat) : Expr .size := .const (BitVec.ofNat 64 v)
def rx0 : Option AExpr := some ⟨_, .temp x0⟩

/-- The activation a call of the linearisation of `f` starts with. -/
def startAct (f : Lc.Func) : Cfg.Act :=
  { unit := 0, fn := lineariseFunc f, slots := fun _ => none, live := [], temps := Cfg.Temps.init }

/-- The caller the tests return into. -/
def stkL : List Cfg.Frame := [.internal none [] (.ret none) caller]

/-- `int a[n]; { int x = 1; return x; }` with `n = 1`: slot 9 is `a`,
slot 0 is `x`, whose value is `x0`. -/
def deathFn : Lc.Func :=
  { dynFn (.seq (.dynAlloc 9 n4) (.seq (.scope [0] (.seq (.instr set1) (.dynExit [9] (.ret rx0)))) (.dynFree [9])))
    with sig := intSigL }

/-- The death order of `deathFn`: one block allocates `a` (block 0), then
`x` (block 1), and returns with `first = [9]`, so `a` dies (at clock 2)
before `x` (at clock 3), although `x` is the newer. -/
theorem lin_death_order (E : EnvSpec) :
    deathFn.check = true ∧ deathFn.DynScoped ∧
    (lineariseFunc deathFn).blocks = [(0, blk [.dynAlloc 9 n4, .alloc [0], .op set1] (.ret rx0 [9]))] ∧
    ∃ a₁ a₂ a₃ m₁ m₂ m₃, Cfg.Step instrSem [] E []
        (.run [.dynAlloc 9 n4, .alloc [0], .op set1] (.ret rx0 [9]) (startAct deathFn) stkL Mem.empty) none
        (.run [.alloc [0], .op set1] (.ret rx0 [9]) a₁ stkL m₁) ∧
      Cfg.Step instrSem [] E [] (.run [.alloc [0], .op set1] (.ret rx0 [9]) a₁ stkL m₁) none
        (.run [.op set1] (.ret rx0 [9]) a₂ stkL m₂) ∧
      Cfg.Step instrSem [] E [] (.run [.op set1] (.ret rx0 [9]) a₂ stkL m₂) none (.run [] (.ret rx0 [9]) a₃ stkL m₂) ∧
      Cfg.Step instrSem [] E [] (.run [] (.ret rx0 [9]) a₃ stkL m₂) none (.run [] (.ret none) caller [] m₃) ∧
      a₃.live = [1, 0] ∧ a₃.slots 9 = some 0 ∧ a₃.slots 0 = some 1 ∧
      (m₃.blocks 0).bind (·.died) = some 2 ∧ (m₃.blocks 1).bind (·.died) = some 3 :=
  ⟨by decide, by decide, rfl, _, _, _, _, _, _,
    .dynAlloc (sz := 4) (d := ⟨9, true⟩) (by decide) rfl ⟨_, consistent_spread (spread_empty.allocDyn (by decide) _)⟩,
    .alloc (.cons rfl ⟨_, consistent_spread ((spread_empty.allocDyn (by decide) _).alloc (by decide) (by decide)
      (by decide) _ _ _ _ _)⟩ .nil),
    .op rfl rfl (.set (v := .int 1) (by decide)),
    .retInternal (v := .int 1) (by decide) (by simp [C.Val.Indet]), rfl, rfl, rfl, by decide, by decide⟩

/-- `while (1) { int x = 1; int a[n]; use(a, x); break; }` with `n = 1`
(`use(a, x)` stands in as `x1 := 2`): the `break` is a `dynExit [9]`
of the `exit` out of the loop. -/
def loopFn : Lc.Func :=
  dynFn (.seq (.block (.loop (.scope [0] (.seq (.instr set1) (.seq (.dynAlloc 9 n4)
    (.seq (.instr set2) (.seq (.dynExit [9] (.exit 1)) (.dynFree [9])))))))) (.ret none))

/-- The `break` frees `a` and `x` with one merged `free [9, 0]`, and
that one step ends both, `a` (block 1) first. -/
theorem lin_loop_merged_free (E : EnvSpec) :
    loopFn.check = true ∧ loopFn.DynScoped ∧
    (lineariseFunc loopFn).blocks =
      [(0, blk [] (.ret none [])),
       (1, blk [.alloc [0], .op set1, .dynAlloc 9 n4, .op set2, .free [9, 0]] (.jump ⟨0, []⟩)),
       (2, blk [] (.jump ⟨1, []⟩))] ∧
    ∃ a₁ a₂ a₃ a₄ a₅ m₁ m₃ m₅, Cfg.Step instrSem [] E []
        (.run [.alloc [0], .op set1, .dynAlloc 9 n4, .op set2, .free [9, 0]] (.jump ⟨0, []⟩) (startAct loopFn) stkL
          Mem.empty) none
        (.run [.op set1, .dynAlloc 9 n4, .op set2, .free [9, 0]] (.jump ⟨0, []⟩) a₁ stkL m₁) ∧
      Cfg.Step instrSem [] E [] (.run [.op set1, .dynAlloc 9 n4, .op set2, .free [9, 0]] (.jump ⟨0, []⟩) a₁ stkL m₁)
        none (.run [.dynAlloc 9 n4, .op set2, .free [9, 0]] (.jump ⟨0, []⟩) a₂ stkL m₁) ∧
      Cfg.Step instrSem [] E [] (.run [.dynAlloc 9 n4, .op set2, .free [9, 0]] (.jump ⟨0, []⟩) a₂ stkL m₁) none
        (.run [.op set2, .free [9, 0]] (.jump ⟨0, []⟩) a₃ stkL m₃) ∧
      Cfg.Step instrSem [] E [] (.run [.op set2, .free [9, 0]] (.jump ⟨0, []⟩) a₃ stkL m₃) none
        (.run [.free [9, 0]] (.jump ⟨0, []⟩) a₄ stkL m₃) ∧
      Cfg.Step instrSem [] E [] (.run [.free [9, 0]] (.jump ⟨0, []⟩) a₄ stkL m₃) none
        (.run [] (.jump ⟨0, []⟩) a₅ stkL m₅) ∧
      a₄.live = [1, 0] ∧ a₄.instances [9, 0] = [1, 0] ∧ a₅.live = [] ∧
      (m₅.blocks 1).bind (·.died) = some 2 ∧ (m₅.blocks 0).bind (·.died) = some 3 :=
  ⟨by decide, by decide, rfl, _, _, _, _, _, _, _, _,
    .alloc (.cons rfl ⟨_, consistent_spread (spread_empty.alloc (by decide) (by decide) (by decide) _ _ _ _ _)⟩ .nil),
    .op rfl rfl (.set (v := .int 1) (by decide)),
    .dynAlloc (sz := 4) (d := ⟨9, true⟩) (by decide) rfl
      ⟨_, consistent_spread ((spread_empty.alloc (by decide) (by decide) (by decide) _ _ _ _ _).allocDyn (by decide) _)⟩,
    .op rfl rfl (.set (v := .int 2) (by decide)), .free, rfl, by decide, by decide, by decide, by decide⟩

/-- Two `int a[0]` arrays (slots 8 and 9). -/
def zeroFn : Lc.Func :=
  dynFn (.seq (.dynAlloc 8 (sz 0)) (.seq (.dynAlloc 9 (sz 0)) (.seq (.dynExit [9, 8] (.ret none)) (.dynFree [9, 8]))))

/-- Two zero-byte allocations live at once: each is a live block of one
byte (`C.vlaBytes`), and no placement puts them at the same base. -/
theorem lin_zero_twice (E : EnvSpec) :
    zeroFn.check = true ∧ zeroFn.DynScoped ∧
    (lineariseFunc zeroFn).blocks = [(0, blk [.dynAlloc 8 (sz 0), .dynAlloc 9 (sz 0)] (.ret none [9, 8]))] ∧
    ∃ a₁ a₂ m₁ m₂, Cfg.Step instrSem [] E []
        (.run [.dynAlloc 8 (sz 0), .dynAlloc 9 (sz 0)] (.ret none [9, 8]) (startAct zeroFn) stkL Mem.empty) none
        (.run [.dynAlloc 9 (sz 0)] (.ret none [9, 8]) a₁ stkL m₁) ∧
      Cfg.Step instrSem [] E [] (.run [.dynAlloc 9 (sz 0)] (.ret none [9, 8]) a₁ stkL m₁) none
        (.run [] (.ret none [9, 8]) a₂ stkL m₂) ∧
      a₂.slots 8 = some 0 ∧ a₂.slots 9 = some 1 ∧ a₂.live = [1, 0] ∧
      (m₂.blocks 0).map (fun b => (b.size, b.alive)) = some (1, true) ∧
      (m₂.blocks 1).map (fun b => (b.size, b.alive)) = some (1, true) ∧
      ∀ pl, Mem.Consistent m₂ pl → pl 0 ≠ pl 1 :=
  ⟨by decide, by decide, rfl, _, _, _, _,
    .dynAlloc (sz := 0) (d := ⟨8, true⟩) (by decide) rfl ⟨_, consistent_spread (spread_empty.allocDyn (by decide) _)⟩,
    .dynAlloc (sz := 0) (d := ⟨9, true⟩) (by decide) rfl
      ⟨_, consistent_spread ((spread_empty.allocDyn (by decide) _).allocDyn (by decide) _)⟩,
    rfl, rfl, rfl, by decide, by decide, fun pl hc => by
      rcases hc.2.1 0 1 _ _ (by decide) rfl rfl trivial trivial with h | h <;>
        simp [C.vlaBytes] at h <;> omega⟩

/-- `const int a[2]`: slot 6, read-only. -/
def constFn : Lc.Func :=
  { fnOf (.seq (.dynAlloc 6 (sz 8)) (.seq (.dynExit [6] (.ret none)) (.dynFree [6]))) with dyns := [⟨6, false⟩] }

/-- The `const` array's block: exactly its 8 bytes, at the dynamic
alignment 16, read-only, so that a store into `a[0]` has no step
(C17 6.7.3p6). -/
theorem lin_const_vla (E : EnvSpec) :
    constFn.check = true ∧ constFn.DynScoped ∧
    (lineariseFunc constFn).blocks = [(0, blk [.dynAlloc 6 (sz 8)] (.ret none [6]))] ∧
    ∃ a₁ m₁, Cfg.Step instrSem [] E [] (.run [.dynAlloc 6 (sz 8)] (.ret none [6]) (startAct constFn) stkL Mem.empty)
        none (.run [] (.ret none [6]) a₁ stkL m₁) ∧
      a₁.slots 6 = some 0 ∧ (m₁.blocks 0).map (fun b => (b.size, b.align, b.kind)) = some (8, 16, .object false) ∧
      ¬ ∃ ρ' m', InstrStep (a₁.ctx []) a₁.temps (.store (.slot 6) (.const (s := true) (w := .b32) 7) 4) m₁ ρ' m' :=
  ⟨by decide, by decide, rfl, _, _,
    .dynAlloc (sz := 8) (d := ⟨6, false⟩) (by decide) rfl ⟨_, consistent_spread (spread_empty.allocDyn (by decide) _)⟩,
    rfl, by decide, by
      rintro ⟨ρ', m', h⟩
      cases h with
      | store hp _ hs =>
        simp only [Expr.eval, Cfg.Act.ctx, Cfg.setSlot] at hp
        cases hp
        cases hs with
        | mk hr hb hw _ =>
          cases hr with
          | blk hb' =>
            rw [hb] at hb'; cases hb'
            simp [allocDyn, Mem.alloc, Mem.update, Mem.empty] at hb
            subst hb
            simp [C.Block.isWritable] at hw⟩

def xq : Temp .ptr := ⟨6⟩

/-- The code of `retFn`. -/
def retCode : List Cfg.Inst :=
  [.alloca xp (sz 4), .alloca xq (sz 4), .dynAlloc 8 (sz 8), .dynAlloc 9 (sz 8),
   .op (.store (.slot 9) (.const (s := true) (w := .b32) 5) 4), .op (.load x0 (.slot 9) 4 .plain)]

/-- `p = alloca(4); q = alloca(4); int a[2]; int b[2]; b[0] = 5;
return b[0];`, in the scope of a static local (block 0 of the starting
memory, `mem1`): slots 8 and 9 are `a` and `b`. -/
def retFn : Lc.Func :=
  { dynFn (.seq (.alloca xp (sz 4)) (.seq (.alloca xq (sz 4)) (.seq (.dynAlloc 8 (sz 8)) (.seq (.dynAlloc 9 (sz 8))
      (.seq (.instr (.store (.slot 9) (.const (s := true) (w := .b32) 5) 4))
        (.seq (.instr (.load x0 (.slot 9) 4 .plain)) (.seq (.dynExit [9, 8] (.ret rx0)) (.dynFree [9, 8]))))))))
    with sig := intSigL }

/-- `retFn` reads the live element `b[0]` (5) and returns it; the
return frees `b` (block 4, at clock 5), then `a` (block 3, at 6), then
the `alloca` blocks in allocation order (1 and 2, at 7 and 8), and
leaves the static local (block 0) alive. -/
theorem lin_ret_death_order (E : EnvSpec) :
    retFn.check = true ∧ retFn.DynScoped ∧
    (lineariseFunc retFn).blocks = [(0, blk retCode (.ret rx0 [9, 8]))] ∧
    ∃ a₁ a₂ a₃ a₄ a₆ m₁ m₂ m₃ m₄ m₅ m₇, Cfg.Step instrSem [] E []
        (.run retCode (.ret rx0 [9, 8]) (startAct retFn) stkL mem1) none (.run (retCode.drop 1) (.ret rx0 [9, 8]) a₁ stkL m₁) ∧
      Cfg.Step instrSem [] E [] (.run (retCode.drop 1) (.ret rx0 [9, 8]) a₁ stkL m₁) none
        (.run (retCode.drop 2) (.ret rx0 [9, 8]) a₂ stkL m₂) ∧
      Cfg.Step instrSem [] E [] (.run (retCode.drop 2) (.ret rx0 [9, 8]) a₂ stkL m₂) none
        (.run (retCode.drop 3) (.ret rx0 [9, 8]) a₃ stkL m₃) ∧
      Cfg.Step instrSem [] E [] (.run (retCode.drop 3) (.ret rx0 [9, 8]) a₃ stkL m₃) none
        (.run (retCode.drop 4) (.ret rx0 [9, 8]) a₄ stkL m₄) ∧
      Cfg.Step instrSem [] E [] (.run (retCode.drop 4) (.ret rx0 [9, 8]) a₄ stkL m₄) none
        (.run (retCode.drop 5) (.ret rx0 [9, 8]) a₄ stkL m₅) ∧
      Cfg.Step instrSem [] E [] (.run (retCode.drop 5) (.ret rx0 [9, 8]) a₄ stkL m₅) none
        (.run [] (.ret rx0 [9, 8]) a₆ stkL m₅) ∧
      Cfg.Step instrSem [] E [] (.run [] (.ret rx0 [9, 8]) a₆ stkL m₅) none (.run [] (.ret none) caller [] m₇) ∧
      a₆.temps ⟨_, x0⟩ = .int 5 ∧ a₆.live = [4, 3, 1, 2] ∧ a₆.retFrees [9, 8] = [4, 3, 1, 2] ∧
      (m₇.blocks 4).bind (·.died) = some 5 ∧ (m₇.blocks 3).bind (·.died) = some 6 ∧
      (m₇.blocks 1).bind (·.died) = some 7 ∧ (m₇.blocks 2).bind (·.died) = some 8 ∧ m₇.aliveB 0 = true := by
  have s₁ := spread_mem1.allocDyn (n := 4) (by decide) (.object true)
  have s₂ := s₁.allocDyn (n := 4) (by decide) (.object true)
  have s₃ := s₂.allocDyn (n := 8) (by decide) (.object true)
  have s₄ := s₃.allocDyn (n := 8) (by decide) (.object true)
  refine ⟨by decide, by decide, rfl, _, _, _, _, _, _, _, _, _, _, _,
    .alloca (sz := 4) (by decide) ⟨_, consistent_spread s₁⟩,
    .alloca (sz := 4) (by decide) ⟨_, consistent_spread s₂⟩,
    .dynAlloc (sz := 8) (d := ⟨8, true⟩) (by decide) rfl ⟨_, consistent_spread s₃⟩,
    .dynAlloc (sz := 8) (d := ⟨9, true⟩) (by decide) rfl ⟨_, consistent_spread s₄⟩,
    .op rfl rfl (.store (q := .blk 4 0) (v := .int 5) (by decide) (by decide)
      (.mk (.blk rfl rfl rfl (by decide) ?_) rfl rfl rfl) (.of_nil fun blk h => by cases h; rfl)),
    .op rfl rfl (.load (q := .blk 4 0) (by decide) (Mem.Load.mk (.blk rfl rfl rfl (by decide) ?_) rfl
      (.int (ints := [5, 0, 0, 0]) ?_ ?_)) (.of_nil fun blk h => by cases h; rfl)),
    .retInternal (v := .int 5) (by decide) (by simp [C.Val.Indet]), ?_, rfl, by decide, by decide, by decide,
    by decide, by decide, by decide⟩
  · intro pl ⟨hc, _⟩
    have := (hc.1 4 _ rfl).1
    simp only [DynDecl.align] at this
    simp only [Mem.locOf]
    omega
  · intro pl ⟨hc, _⟩
    have := (hc.1 4 _ rfl).1
    simp only [Mem.setBytes, DynDecl.align] at this
    simp only [Mem.locOf]
    omega
  · exact .other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h)
      (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h) .nil)))
  · rfl
  · rfl

end run

/-- A `dynExit`'s jump keeps its own checks, each beside a control: an
`exit` within the depth (`block`), and not past it; a `ret` of the
function's result type, and not of another; a `goto` with the scopes on
its way, and not other ones. -/
theorem lc_dynExit_child :
    (dynFn (.seq A (.block (.seq (.dynExit [9] (.exit 0)) F)))).check = true ∧
      (dynFn (.seq A (.seq (.dynExit [9] (.exit 0)) F))).check = false ∧
      (dynFn (.seq A (.dynExit [9] (.ret none)))).check = true ∧
      (dynFn (.seq A (.dynExit [9] (.ret (some ⟨_, .temp x0⟩))))).check = false ∧
      (dynFn (.scope [0] (.seq A (.seq (.dynExit [9] (.goto 0 [[0], [1]])) (.seq F (.scope [1] (.label 0 (.ret none)))))))).check = true ∧
      (dynFn (.scope [0] (.seq A (.seq (.dynExit [9] (.goto 0 [[1]])) (.seq F (.scope [1] (.label 0 (.ret none)))))))).check = false := by
  decide

end VerifiedCC.Compile.LineariseTests
