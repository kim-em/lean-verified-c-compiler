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

The intake now accepts every standard integer type other than `_Bool`:
`char`, `signed char`, `unsigned char`, `short`, `unsigned short`, `int`,
`unsigned`, `long`, `unsigned long`, `long long`, `unsigned long long`,
with the LP64 layouts of `Target.x86_64_linux` (docs/PROFILE.md, *Data
model*).

* `Slice1.Ty.int` carries the frontend's `IntKind`; `Slice1.intKindOk`
  excludes `_Bool`, `__int128` and `unsigned __int128`.
* Integer-to-integer conversions (`intPromotion`, `usualArith`,
  `assign`, `cast`, `defaultArgPromotion` at prototyped calls) between
  any two of these types are in the intake; their meaning is the
  semantics' `convInt` (C17 6.3.1.3).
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
prologue's extensions) were already width-general. `_Bool` is left for a
later step: its loads must check the stored byte (C17 6.2.6.1p5, the
semantics' `.bool` chunk) and its conversions are `toBool` rather than
`convInt`.
