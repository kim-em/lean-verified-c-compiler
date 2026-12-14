# Language slices

PLAN.md (milestone 4) adds the C language one slice at a time: all the
integer types, structs and unions, bit-fields, `switch`/`goto`, floats,
varargs, volatile, the builtins. This note records how a slice extends
the compiler, so that each slice keeps the main theorems' structure and
later slices follow the same route.

## One cumulative intake

The main theorems (`VerifiedCC/Main/Correctness.lean`) quantify over the
units of the intake, `InSlice1 p ∧ Typed1 p ∧ Scoped1 p` (with
`Bounds1` and `Names1` for totality). A slice **widens these predicates
in place**; it does not add a parallel `InSlice2`. The names stay those
of the first slice: `InSlice1` is "the slice this compiler accepts", not
"milestone 3's slice".

Why in place rather than a new predicate per slice:

* the four theorem statements do not change shape, only the meaning of
  the intake grows, so `scripts/statement-deps.sh` shows exactly the
  trusted definitions a slice touched;
* every proof about the intake (the lowering's simulation, the
  progress facts, totality) is proved once, for the whole intake; a
  disjunction `InSlice1 p ∨ InSlice2 p` would need every lemma twice or a
  common generalisation anyway;
* slices developed at the same time (milestone 4's lanes) each add new
  cases to the same predicates, which merge as additions rather than as
  competing predicates.

The cost is that a slice's change to `Slice1.lean` and `Typed1.lean` is a
trusted change (docs/TRUST.md): the commit is marked `TRUSTED`, kept
small, and the statement-dependency goldens are regenerated with it.

## What a slice changes

In order, each step checked before the next:

1. **Semantics** (`VerifiedCC/C/`, `docs/C-SEMANTICS.md`). The semantics
   is deliberately larger than the intake, so a slice often needs no
   change here. Each new rule gets its C17 clause in `C-SEMANTICS.md`,
   each new implementation-defined choice a row in its table and in
   `docs/PROFILE.md`, and each rule a semantics test.
2. **Intake** (`Frontend/Slice1.lean`, `Frontend/Typed1.lean`). Add
   new cases (a type constructor, an expression node, a conversion kind)
   rather than reorganising existing ones. `Slice1` says which
   constructs are in; `Typed1` states the typing facts the proofs need
   that the frontend's `WellTyped` does not give. Keep each `Typed1`
   clause's conjunct shape where possible: proofs project conjuncts by
   position.
3. **Compiler.** The IR and the back end are already width- and
   type-general where they can be (the lowering's `Sty`, the selector's
   extensions); a slice adds lowering cases.
4. **Proofs.** Repair the simulation and the progress and totality facts
   for the new cases; the main theorems must stay proved with only the
   standard axioms.
5. **Tests.** Accept and reject fixtures (`tests/slice1/accept`,
   `tests/slice1/reject`, run end to end against gcc by `tests/run.sh`
   and by `LowerTests`), mutations for the new intake rules
   (`scripts/mutation_check.py`), difftest with the generator extended to
   the slice, ABI interop for anything passed across calls, Cerberus
   probes where Cerberus covers the construct.

A rejection fixture that a slice makes acceptable moves to (or is
replaced by) an accept fixture; the rejection is kept with a construct
that is still outside the intake, so the check and its message stay
tested.

## The integer types (milestone 4, first slice)

The intake now accepts every standard integer type (`_Bool` since the
second step, below): `char`, `signed char`, `unsigned char`, `short`, `unsigned short`, `int`,
`unsigned`, `long`, `unsigned long`, `long long`, `unsigned long long`,
with the LP64 layouts of `Target.x86_64_linux` (docs/PROFILE.md, *Data
model*).

* `Slice1.Ty.int` carries the frontend's `IntKind`; `Slice1.intKindOk`
  excludes `__int128` and `unsigned __int128`.
* Integer-to-integer conversions (`intPromotion`, `usualArith`,
  `assign`, `cast`) between any two of these types whose target is not
  `_Bool` are in the intake; their meaning is the semantics' `convInt`
  (C17 6.3.1.3). An argument of a prototyped call is converted as if by
  assignment to its parameter's type (C17 6.5.2.2p7), and the frontend
  tags it `assign` (`convertAssign`). A conversion to `_Bool` (by
  assignment, cast, a prototyped call's argument or a return) is tagged
  `toBool` instead and means C17 6.3.1.2 (0 or 1), not `convInt`; an
  integer conversion tagged otherwise with target `_Bool` is refused
  (`Slice1.intToIntConv`; see *`_Bool`* below). The intake also accepts the tag
  `defaultArgPromotion` between integer types (`Slice1.checkConv`, with
  the same meaning, `convInt`), but the frontend makes it only for the
  arguments of a call without a prototype and the trailing arguments of
  a variadic call (6.5.2.2p6, p7), both outside the slice, so no in-slice
  call has one.
* Arithmetic, comparisons, compound assignment and `++`/`--` are in the
  intake at the frontend's `ArithKind` (`signed`/`unsigned` 32 and 64):
  `Typed1.arithOk` states that the operation's kind is the one of its
  (promoted, converted) operands' type. A shift's right operand may have
  any integer type (C17 6.5.7p3: the promotions apply to each operand
  separately).
* An integer constant has any of the types, and `Typed1.constOk` states
  that its value is in that type's range (C17 6.4.4.1p5).
* Pointer arithmetic takes an index of any integer type; `Typed1` asks
  that the element size be positive, so an index that does not fit
  `ptrdiff_t` is undefined in C (no `Mem.PtrAdd` result) and the
  lowering's 64-bit arithmetic need not match it.
* Initialisers of globals: data items of 1, 2, 4 and 8 bytes.

The back end needed no change: its loads and stores, its extensions of
narrow arguments, parameters and results (`Mx.width`, `argExt`, the
prologue's extensions) were already width-general.

### `_Bool` (milestone 4, second step)

* `_Bool` is lowered to the unsigned 8-bit type (`Lower.styOf?`, when
  the target's `_Bool` is one byte). Its values in the lowered program
  are 0 and 1.
* A conversion to `_Bool` (the frontend's `toBool` conversion: from an
  integer or pointer type, by assignment, cast, argument passing or
  return, C17 6.3.1.2) is in the intake when its source type is in the
  slice (`Slice1.QualType.slice?`: an unqualified integer type other
  than `__int128`, or an unqualified pointer to a slice type; so not
  from a floating type, a structure or a `void *`; issue #62)
  (`Slice1.toBoolConv`,
  `Typed1`'s `.conv .toBool` clause) and is lowered as the truth of its
  operand: `x != 0` (`Lower`'s `.conv .toBool` case, via `condOf`), so
  `(_Bool)256` and `(_Bool)p` for a non-null pointer `p` are 1, and
  `(_Bool)p` for a null pointer is 0. A `_Bool` operand is promoted to
  `int` by the frontend's `intPromotion`, a `convInt` (zero extension).
* A load of a `_Bool` reads one byte; the semantics' `.bool` chunk has
  no value for a byte other than 0 or 1 (C17 6.2.6.1p5), so such a load
  is undefined and the proof (`load_bool_int`, `step_loadBool`) needs the
  lowered byte load to agree only on bytes 0 and 1. A `_Bool` stored by
  the program is always 0 or 1.
* Outside the intake (docs/C-SEMANTICS.md, *Restrictions of the
  supported domain*): a compound assignment or `++`/`--` on a `_Bool`
  (its conversion back is `toBool`, not the `convInt` the lowering of
  those operators uses), and a function definition with a `_Bool`
  parameter (the lowering's entry does not normalise the incoming byte,
  and the proof's parameter binding does not yet know that the caller's
  value is 0 or 1). A declaration with a `_Bool` parameter, a call of
  it and a `_Bool` result are in.

## `do`, `for`, `break` and `continue` (milestone 4, lane B)

The intake now accepts `do body while (c);`, `for (init; c; step) body`
(each part may be omitted; a declaration in `init` is the frontend's
block around the loop), `break` and `continue` (C17 6.8.5, 6.8.6.2,
6.8.6.3). The semantics had their rules already (*Statements* in
`docs/C-SEMANTICS.md`), and the lowering its cases (`Lower.stmt`:
`loop`, `block` and `exit`); only the intake and the proofs changed.

* `Slice1.checkStmt` checks the condition, the step and the body.
* `Typed1.stmt`: the condition of `do` and of `for` is typed and scalar
  (6.8.5p2), as `while`'s is; the step of a `for` is a typed expression
  of any type, its value discarded; the bodies are typed.
  `Typed1.stmtScoped` and `Scoped1` (`scS`) scope the condition, the
  step and the body.
* `Typed1.jumps`, a new conjunct of `Typed1.func`: every `break` and
  `continue` of a function body is inside a loop of it (6.8.6.2p1,
  6.8.6.3p1). The frontend already rejects one outside a loop (as gcc
  does: `tests/run.sh`), but the proofs need it of the AST: in such a
  state the C semantics' `Cont.breakOut` and `Cont.continueAt` find the
  loop (`Proof/Progress/Jumps.lean`, `JInv`, the invariant of progress
  that carries it along the steps), and the lowering its exit (`X.brk`,
  `X.cont`). For now a `switch` body is treated as part of the context
  around it, so a `break` inside a `switch` must also be inside a loop;
  the `switch` slice widens this.

In the proofs, the simulation of the lowering (`Proof/Lower`) relates the
end of a loop's body to the lowered code that has left the `block`
around it (`StR.ahead`, for every loop now), and the start of the body of
a `do`, or of a `for` without a condition, to the lowered code about to
enter that `block` (`StR.enter`); the continuations of the bodies
(`LowK.loopDo`, `loopForTest`, `loopForNone`) are known up to `kflat`,
as `while`'s was.
