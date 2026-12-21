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

/-! ### The dynamic stack discipline (`Lc.Func.DynScoped`) -/

def n4 : Expr .size := .const (BitVec.ofNat 64 4)

/-- A function with the dynamic slot 9 (and 8). -/
def dynFn (body : Lc.Stmt) : Lc.Func := { fnOf body with dyns := [⟨8, true⟩, ⟨9, true⟩] }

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
    ¬ (dynFn (.seq (.dynAlloc 9 n4) (.seq (.dynAlloc 9 n4) (.seq (.dynFree [9, 9]) (.ret none))))).DynScoped ∧
      (let f := dynFn (.seq (.dynAlloc 9 n4) (.seq (.dynAlloc 9 n4) (.seq (.dynFree [9, 9]) (.ret none))))
       f.body.dyn f.dynLabels [] [] = none) ∧
      (dynFn (.seq (.dynAlloc 9 n4) (.seq (.dynFree [9]) (.ret none)))).DynScoped ∧
      ¬ (dynFn (.seq (.goto 0 []) (.seq (.dynAlloc 9 n4) (.label 0 (.seq (.dynFree [9]) (.ret none)))))).DynScoped ∧
      (dynFn (.seq (.goto 0 []) (.label 0 (.seq (.dynAlloc 9 n4) (.seq (.dynFree [9]) (.ret none)))))).DynScoped ∧
      ¬ (dynFn (.switch (.temp x0) (.seq (.dynAlloc 9 n4) (.case 0 0 0 (.dynFree [9]))))).DynScoped ∧
      (dynFn (.switch (.temp x0) (.case 0 0 0 (.seq (.dynAlloc 9 n4) (.dynFree [9]))))).DynScoped ∧
      ¬ (dynFn (.seq (.dynAlloc 9 n4) (.seq (.dynFree [9]) (.seq (.dynFree [9]) (.ret none))))).DynScoped ∧
      ¬ (dynFn (.seq (.dynAlloc 9 n4) (.seq (.dynFree [9]) (.dynExit [9] (.ret none))))).DynScoped ∧
      ¬ (dynFn (.seq (.dynAlloc 9 n4) (.seq (.ret none) (.dynFree [9])))).DynScoped ∧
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
    (dynFn (.seq (.dynAlloc 9 n4) (.dynExit [9] (.ret none)))).check = true ∧
      (dynFn (.seq (.dynAlloc 7 n4) (.dynExit [9] (.ret none)))).check = false ∧
      (dynFn (.dynExit [9] (.ret none))).check = true ∧
      (dynFn (.dynExit [7] (.ret none))).check = false ∧
      (dynFn (.seq (.dynFree [9]) (.ret none))).check = true ∧
      (dynFn (.seq (.dynFree [7]) (.ret none))).check = false ∧
      (dynFn (.seq (.dynFree [9, 8]) (.ret none))).check = true ∧
      (dynFn (.seq (.dynFree [9, 7]) (.ret none))).check = false ∧
      (dynFn (.dynExit [9, 8] (.ret none))).check = true ∧
      (dynFn (.dynExit [9, 7] (.ret none))).check = false ∧
      ({ fnOf (.seq (.dynAlloc 3 n4) (.dynExit [3] (.ret none))) with dyns := [⟨3, true⟩] } : Lc.Func).check = false ∧
      ({ fnOf (.seq A (.dynExit [9] (.ret none))) with dyns := [⟨9, true⟩, ⟨9, true⟩] } : Lc.Func).check = false ∧
      (dynFn (.scope [0] (.ret none))).check = true ∧
      (dynFn (.scope [9] (.ret none))).check = false ∧
      ({ dynFn (.ret none) with sig := { params := [.cint], ret := none }, params := [(0, .cint)] } : Lc.Func).check = true ∧
      ({ dynFn (.ret none) with sig := { params := [.cint], ret := none }, params := [(9, .cint)] } : Lc.Func).check = false ∧
      (dynFn (.seq (.dynAlloc 9 n4) (.dynExit [9] .skip))).check = false := by
  decide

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
    (.seq (.dynAlloc 8 n4) (.seq (.dynExit ss (.goto l [])) (.dynFree [8]))) .skip)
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
      (dynFn (.seq A (.seq (.block (.seq (.dynAlloc 8 n4) (.seq (.dynExit [8] (.exit 0)) (.dynFree [8])))) F))).DynScoped := by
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

/-! #### The compiled dynamic statements -/

/-- `A; F; alloca xp n4; return`. -/
def insFn : Lc.Func := dynFn (.seq A (.seq F (.seq (.alloca xp n4) (.ret none))))
/-- `block { { slot 0: A; dynExit [9] (exit 0); F } } return`. -/
def exitFn : Lc.Func := dynFn (.seq (.block (.scope [0] (.seq A (.seq (.dynExit [9] (.exit 0)) F)))) (.ret none))
/-- `{ slot 0: A; dynExit [9] (goto L); F } L: return`. -/
def gotoFn : Lc.Func := dynFn (.seq (.scope [0] (.seq A (.seq (.dynExit [9] (.goto 0 [])) F))) (.label 0 (.ret none)))
/-- `A; dynExit [9] (return x0)` in an `int` function. -/
def retFn : Lc.Func :=
  { dynFn (.seq A (.dynExit [9] (.ret (some ⟨_, .temp x0⟩)))) with sig := { params := [], ret := some .cint } }

/-- `insFn` is one block: `dynAlloc`, `free [9]` and `alloca` in order. -/
theorem lin_dyn_insts : (lineariseFunc insFn).blocks = [(0, blk [.dynAlloc 9 n4, .free [9], .alloca xp n4] (.ret none []))] :=
  rfl

/-- A wrapped `exit` or `goto` leaving slot 9 and the static slot 0: the
jump's one `free` lists 9, then 0. -/
theorem lin_dynExit_merged :
    (lineariseFunc exitFn).blocks =
      [(0, blk [] (.ret none [])), (1, blk [.alloc [0], .dynAlloc 9 n4, .free [9, 0]] (.jump ⟨0, []⟩))] ∧
    (lineariseFunc gotoFn).blocks =
      [(0, blk [] (.ret none [])), (1, blk [.alloc [0], .dynAlloc 9 n4, .free [9, 0]] (.jump ⟨0, []⟩))] :=
  ⟨rfl, rfl⟩

/-- `A; dynExit [9] (goto L); F; { slot 0: L: return }`: the jump frees
only 9, in a new `free` before entering slot 0's scope. -/
def enterFn : Lc.Func :=
  dynFn (.seq A (.seq (.dynExit [9] (.goto 0 [[0]])) (.seq F (.scope [0] (.label 0 (.ret none))))))

theorem lin_dynExit_enter :
    (lineariseFunc enterFn).blocks =
      [(0, blk [] (.ret none [])), (1, blk [.dynAlloc 9 n4, .free [9], .alloc [0]] (.jump ⟨0, []⟩))] ∧
      enterFn.DynScoped :=
  ⟨rfl, by decide⟩

/-- A wrapped return's `first` is `[9]`. -/
theorem lin_dynExit_ret : (lineariseFunc retFn).blocks = [(0, blk [.dynAlloc 9 n4] (.ret (some ⟨_, .temp x0⟩) [9]))] :=
  rfl

/-- `A; dynExit [9] (return)`: the void return's `first` is `[9]`. -/
def voidFn : Lc.Func := dynFn (.seq A (.dynExit [9] (.ret none)))

theorem lin_dynExit_void : (lineariseFunc voidFn).blocks = [(0, blk [.dynAlloc 9 n4] (.ret none [9]))] := rfl

/-- Two dynamic operands, innermost first: `dynAlloc 8; A; dynFree [9, 8];
return` frees `[9, 8]`; `block { { slot 0: dynAlloc 8; A; dynExit [9, 8]
(exit 0); dynFree [9, 8] } } return` frees `[9, 8, 0]`; and `dynAlloc 8;
A; dynExit [9, 8] (return x0)` returns with `first` `[9, 8]`. -/
def free2Fn : Lc.Func := dynFn (.seq (.dynAlloc 8 n4) (.seq A (.seq (.dynFree [9, 8]) (.ret none))))
def exit2Fn : Lc.Func :=
  dynFn (.seq (.block (.scope [0] (.seq (.dynAlloc 8 n4) (.seq A (.seq (.dynExit [9, 8] (.exit 0)) (.dynFree [9, 8]))))))
    (.ret none))
def ret2Fn : Lc.Func :=
  { dynFn (.seq (.dynAlloc 8 n4) (.seq A (.dynExit [9, 8] (.ret (some ⟨_, .temp x0⟩))))) with
    sig := { params := [], ret := some .cint } }

theorem lin_dyn_two :
    (lineariseFunc free2Fn).blocks = [(0, blk [.dynAlloc 8 n4, .dynAlloc 9 n4, .free [9, 8]] (.ret none []))] ∧
    (lineariseFunc exit2Fn).blocks =
      [(0, blk [] (.ret none [])), (1, blk [.alloc [0], .dynAlloc 8 n4, .dynAlloc 9 n4, .free [9, 8, 0]] (.jump ⟨0, []⟩))] ∧
    (lineariseFunc ret2Fn).blocks = [(0, blk [.dynAlloc 8 n4, .dynAlloc 9 n4] (.ret (some ⟨_, .temp x0⟩) [9, 8]))] :=
  ⟨rfl, rfl, rfl⟩

/-- A read-only dynamic slot keeps its declaration: the linearised
function's `dyns` is the source's, `writable` included. -/
def roFn : Lc.Func := { fnOf (.seq A (.seq F (.ret none))) with dyns := [⟨8, true⟩, ⟨9, false⟩] }

theorem lin_dyns_header : (lineariseFunc roFn).dyns = [⟨8, true⟩, ⟨9, false⟩] := rfl

-- These are checked `Lc` functions, and `Cfg.checkFunc` accepts their
-- linearisations.
#guard [insFn, exitFn, gotoFn, enterFn, retFn, voidFn, free2Fn, exit2Fn, ret2Fn, roFn].all fun f => f.check && Cfg.checkFunc (lineariseFunc f)

end VerifiedCC.Compile.LineariseTests
