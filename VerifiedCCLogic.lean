/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.ConstFree
import VerifiedCCLogic.VolFree
import VerifiedCCLogic.Exec
import VerifiedCCLogic.Cells
import VerifiedCCLogic.MonoTac
import VerifiedCCLogic.PtrCells
import VerifiedCCLogic.Pure
import VerifiedCCLogic.Arrays
import VerifiedCCLogic.Lvalue
import VerifiedCCLogic.AssignLv
import VerifiedCCLogic.InitAgg
import VerifiedCCLogic.ExprStep
import VerifiedCCLogic.Stmt
import VerifiedCCLogic.Assign
import VerifiedCCLogic.IncDec
import VerifiedCCLogic.Compound
import VerifiedCCLogic.Rules
import VerifiedCCLogic.PtrStmt
import VerifiedCCLogic.Cond
import VerifiedCCLogic.Tactic
import VerifiedCCLogic.FunSpec
import VerifiedCCLogic.IncCmp
import VerifiedCCLogic.PEAvoid
import VerifiedCCLogic.IncAsg
import VerifiedCCLogic.SubVals
import VerifiedCCLogic.AssignC
import VerifiedCCLogic.AssignAgg
import VerifiedCCLogic.DoWhile
import VerifiedCCLogic.CompoundLv
import VerifiedCCLogic.IncLv
import VerifiedCCLogic.AssignPreInc
import VerifiedCCLogic.Forms
import VerifiedCCLogic.PtrCompound
import VerifiedCCLogic.Comma
import VerifiedCCLogic.AssignChain

/-!
# Proof tools for C units (milestone 14, #241)

Not trusted: nothing the compiler or the specification imports uses
this library (`scripts/logic-imports.sh`). It imports the specification
only.

* `Exec`: every execution from a state reaches a postcondition by
  silent steps, never undefined, stuck or making an event on the way.
* `exec_pure`, `exec_assign`: pure integer expressions and assignments
  to integer variables, evaluated once and for all against `C.Step`.
  "Integer" here is the frontend's `.int k` other than `_Bool`
  (`intTy`), with an access chunk: enumerated types are not covered.
* `exec_incDec`: prefix and postfix `++` and `--` on an integer
  variable (as above), signed overflow undefined (the rule's
  side condition).
* `exec_compound`: compound assignment `x op= e` to an integer variable
  (as above) of a pure value, with integer conversions and arithmetic,
  signed overflow undefined (the rule's side condition).
* `Arrays`: the read of an element of a named array, `a[k]`.
* `Lvalue`: the runtime designator of a member (`e.i`, `p->i`) or of
  `*p` (`locVal`); integer reads through `*p` and through a member
  (of integer bytes), pointer reads of a pointer member only (an object,
  `void` or function pointer, of a whole stored pointer's fragments; no
  pointer-valued `*p`); `&e` when `locVal` computes `e`'s
  designator (not `&s.a[0]`, whose subscript needs the decay of the
  member array `s.a`, which `decayPtr` does not cover); and the frontend's
  `.conv .pointerToPointer` conversions between object pointer types,
  to and from `void *` included (C17 6.3.2.3p1), in a supported subset (`castPtr`: adding qualifiers or converting from
  `void *`, for any pointer, null, foreign and ambiguous ones included;
  an ambiguous pointer to a type of alignment 1; or otherwise a block
  pointer of a live block, one past its end included, whose offset suits
  the target and whose block is aligned to it by its recorded alignment
  or its fixed address, `BlkAligned`; other pointers, null among them,
  are not covered). An identity cast such as
  `(unsigned *)p` for `unsigned *p` is elaborated as `.conv .cast`, not
  `.pointerToPointer`, and keeps its pointer (`castSameB`,
  `ptrVal_cast`); a null pointer constant's conversion
  (`.nullToPointer`) is not covered. The
  implicit removal of a qualifier from an operand of a comparison, a
  `.pointerToPointer` node too, gets `castPtr`'s ordinary checks: it is
  covered where they pass (an aligned block pointer), not where only
  `Red.convQualImplicit`'s exemption from the alignment check applies. (Sketch; the definition is normative.)
* `exec_assignLStmt`: assignment `lhs = e` of an integer or of an
  object or `void` pointer (a `.ptr` access chunk; not a function
  pointer, whose chunk is `.fnPtr`) through such an lvalue, of a right
  operand whose value `pureVal` or `ptrVal` computes (so not
  `s.p = next()`, a call) (`AssignLv`). (Sketch; the definition is normative.)
* `exec_initZeros`: a declaration of a local structure, union or array
  of them whose initialiser leaves it all zero (`struct rec t = { 0, 0 };`):
  at least one step, each a store of a value `pureVal` computes as `0`
  into a non-bit-field integer subobject other than `_Bool` (`IntDestOK`,
  an `.int` access chunk) or an ordinary zero step (`ZeroStepOK`: no
  bit-field zero step, `initZeroBF`, so not
  `struct S { int n; unsigned f : 3; } s = {0};`), which leaves its bytes
  zero, padding included by the model's prefill (`Step.initAgg`), on
  every evaluation order of the values (`Step.initEarly`), in a live
  object block of sufficient size with no volatile range whose recorded
  alignment suits each stored member (`ReadOK`; so not
  `volatile struct S { int n; } s = {0};`); `exec_initZeroAgg` is its
  instance for `T x = {0};` (`InitAgg`). (Sketch; the definition is normative.)
* `Rules`: the statement rules `c_exec` applies.
* `Cond`: conditions (`condVal`): pointer `==` and `!=` within one live
  block, which ends in an observed memory (`Observed`), and `!`, `&&`
  and `||`; their `while`, `for`, `if` and `return` rules.
* `FunSpec`: specifications of function bodies, reused across units
  only when the bodies and their resolved bindings are equal.
* `exec_cmpInc`, `exec_whileInc`: `I op c` for `I` a `++`/`--` on an
  integer variable and `c` an integer constant (`while (d-- > 0)`), its
  store made at once or deferred (`IncCmp`).
* `PEAvoid`: the accesses a step of a pure expression adds (a read of an
  object an lvalue it converts may designate, `red_PE_touched`), and its
  forms in a memory where its subexpressions have the same values
  (`PE.agree`).
* `exec_asgInc`, `exec_asgIncStmt`: `*(O + I) = R` (`out[len++] = c`),
  `O` and `R` pure and reading nothing of `I`'s variable, each store
  made at once or deferred (`IncAsg`).
* `AllSub`, `loadsAvoid_of`: those premises of `IncAsg` proved node by
  node, for variables, constants, arithmetic, comparisons, decays,
  pointer additions and loads through pointers (`SubVals`).
* `exec_assignC`, `exec_assignCStmt`: `x = c` for `c` a condition with
  `&&`, `||` or `!` (`condVal`), stored in a memory the start observes
  (`AssignC`).
* `exec_assignAgg`, `exec_assignAggStmt`: `lhs = src` for lvalues
  `locVal` locates of one structure or union type without volatile parts
  or padding bytes, the right operand `src`'s lvalue conversion, the
  objects overlapping exactly or not at all (C17 6.5.16.1p2, p3), and
  `step_inertA`, `step_inert` for redexes on structure values
  (`AggNodeIn`) that have a step (`AssignAgg`).
* `exec_compoundL`, `exec_compoundLStmt`: compound assignment
  `lhs op= e` (`s[i] |= bit[j]`, `*s |= w`) through an lvalue `locVal`
  locates, of a non-volatile integer type other than `_Bool`, of a pure
  value, its read made at once or early and held, its store made at once
  or deferred (`CompoundLv`).
* `exec_incL`, `exec_incLStmt`: `++lhs`, `--lhs`, `lhs++`, `lhs--`
  (`++bucket[v1]`) through an lvalue `locVal` locates, of a non-volatile
  integer type other than `_Bool`, its store made at once or deferred
  (`IncLv`).
* `exec_asgPInc`, `exec_asgPIncStmt`: `*I = R` (`*--p = 0`) for `I` a
  `++`/`--` on a pointer variable and `R` pure and reading nothing of
  `I`'s variable, the object `I`'s value points to not that variable,
  each store made at once or deferred (`AssignPreInc`).
-/
