# The C semantics

**Status: draft for the first slice (milestone 3), awaiting human review.**
This document is part of the trusted base (PLAN.md, *The source
semantics*; *Changes that wait for the human*). It explains every design
choice of the definitions in `VerifiedCC/C/`, with the clauses of the
standard that justify them. Clause numbers are those of ISO/IEC 9899:2011
(WG14 N1570); C17 does not change them for anything used here, though
its final draft N2176 numbers a few paragraphs differently (6.7.3p6 and
p9 here are its p7 and p10). Citations, the *More defined than C17*
annotations' included, use N1570's numbers, except these, which use
C17's: 6.7.5p8 (N1570's 6.7.5p7), footnote 97 (N1570's footnote 95),
and 7.17.7.4p3 where it is cited for comparing memory contents (C17's
normative wording; N1570's p2 compares values, with `memcmp` only in the
note in p3). Making this list complete is part of the inventory's
mechanical check (docs/design/C17-PROFILE.md, *Open for the
inventory*). Pointer
provenance follows ISO/IEC TS 6010 (PNVI-ae-udi). Where the semantics
fixes something the standard leaves to the implementation, or restricts
the supported domain beyond the standard, this is said explicitly
(*Implementation-defined behaviour*, *Restrictions*).

## Conventions

**More defined than C17.** Where the semantics defines what C17 leaves
undefined, or fixes one of the results it leaves unspecified (other than
the implementation-defined choices of *Implementation-defined behaviour*
and docs/PROFILE.md), the entry says so in one sentence of the form
"*More defined than C17 (clause): forbids* the optimisation", naming
the optimisation the compiler may therefore never make, or "*forbids no
optimisation*" with the reason. Such a choice is sound for the
compiler (every behaviour it allows is one C17 allows), but it costs
what it forbids, and *The profile and its costs* lists them all
(decision 51; docs/design/C17-PROFILE.md). The reverse, an entry **less**
defined than C17 (a spurious undefined behaviour, the unsafe direction),
is listed under *Restrictions of the supported domain* or *Known
imprecisions*, as before. Where an entry of the inventory also has a
part in that direction (undefined where C17 is defined, or an outcome
C17 excludes), that part cannot only be annotated (decision 72): it
says, in a sentence of the form "*Less defined than C17 (clause): kept
out by* the refusal", which intake refusal keeps such programs out,
with its code and a test, or "*Less defined than C17 (clause):
blocking* follow-up", naming the refusal PR, listed as blocking in
docs/design/C17-PROFILE.md's Open items, or "*Less defined than C17
(clause): not yet kept out*", for a case no syntactic refusal short of
refusing common programs keeps out, listed under *The decision-72
refusals*, *Not yet kept out*. Where the baseline is not C17 the
sentence names it (for example GCC's builtins, `asm` or images, GNU C
or the project's GNU sequencing convention, TS 6010's disambiguation,
C23, the loaded image, or the environment's contract). *The profile and its costs*
indexes a selection of them in its less-defined table; the in-place
sentences are the inventory, as far as the decision-72 audit has tagged
it (later finds are added in batches: docs/design/C17-PROFILE.md, *Open
for the inventory*).

The memory model is the one fixed by the milestone-2 spike
(`docs/design/MEMORY-SPIKE.md`, `VerifiedCCSpec/Spike/Mem.lean`), generalised
as described under *Memory*. Decisions taken there and reviewed there are
summarised here, not re-argued.

## Contents of `VerifiedCC/C/`

| File | Defines |
|---|---|
| `BitField.lean` | bit-field reads and read-modify-write stores (`Mem.BFRead`, `Mem.BFWrite`), the bounds of a bit-field's initialisation (`BFInit`) |
| `Mem.lean` | blocks, pointer values, bytes, values, placements, loads and stores, pointer operations, sharing with the environment |
| `Float.lean` | floating point: formats, constants, arithmetic, negation, comparisons, truth values, conversions (the C view of `lean-hardware-float`) |
| `Complex.lean` | the complex types: values, negation, equality, truth values, GCC's multiplication and division as nondeterministic floating computations (`FComp`) |
| `FltCompound.lean` | floating compound assignment and `++`/`--`: the constant `1.0` of each format, the nodes of the slice |
| `Value.lean` | the slice's types, type compatibility, integer arithmetic, conversions, truth values, ABI-level values, the arguments of calls |
| `Program.lean` | linked translation units, symbols, linking checks (`Linked.WF`), the startup memory (`InitMem`) |
| `Strings.lean` | the startup block of a string literal (`StrBlock`) and the bytes of an array initialised from one (`strInitBytes`) |
| `Env.lean` | trace events, the environment's memory operations, external contracts |
| `Profile.lean` | the profile of a translation unit: its implementation choices and its edition of C (`Std`, `Profile.ofStd`, `Profile.base`) |
| `Subobject.lean` | the subobject or bit-field at an initialiser's path (`subobject`, `bfSubobject`), volatile parts, the aggregate types an initialisation zeroes first |
| `Varargs.lean` | variadic functions: the abstract variadic arguments, their System V layout, the `va_list` structure, the type check of `va_arg` |
| `Asm.lean` | inline assembly: what a block receives from its operands, its memory permissions, the stores of its outputs |
| `EvalOrder.lean` | the node classes of the evaluation-order rules: the stores that may be deferred (`storeLhs`), the compound reads that may be early (`compoundLhs`), the nodes a pending store is lifted out of (`liftThrough`, `liftSeqd`), call-freedom (`exprEarlyOk`, `seqRestEarlyOk`), and the read-modify-writes (`rmwNode`) |
| `Builtins.lean` | the unknown object size, the overflow predicates' range check, the contract shape of the checking functions (`Contract.chk`) |
| `Expr.lean` | runtime expressions, evaluation positions (`Plug`), footprints, redex rules (`Red`) |
| `Volatile.lean` | an object's volatile bytes (`volRanges`, `VolHit`) |
| `Atomic.lean` | atomic operations under the sequential semantics (`AtomicStep`, the atomic memory operations, the labels the concurrency milestone refines) |
| `Step.lean` | statements, calls, returns, volatile accesses, atomic operations, the environment's steps, multi-event steps (`State.emit`); the open semantics `openLTS` |
| `VolRMW.lean` | volatile read-modify-write: compound assignment and `++`/`--` of a volatile lvalue (`VolRMW`) |
| `Args.lean` | the program's arguments (`ProgArgs`), their objects at startup (`ArgsMem`), the parameters of `int main(int argc, char *argv[])` (`ArgvParams`) |
| `Vla.lean` | helpers of the variable length array and `alloca` rules: run-time lengths, the operands of the VLA nodes, alignments, the declaration of `__builtin_alloca` |
| `Closed.lean` | linking (`Linked.link`) and closing: the whole-program semantics `closedLTS` |
| `EnumFloat.lean` | the conversions between the enumerated types and the floating types: the compatible integer type (`enumCompat`), the types of the conversion (`enumFltConvTys`) |
| `SmallGaps.lean` | helpers of the small constructs (*Small constructs*): enumerated types across units, the 128-bit integer types' floating conversions, `nullptr_t`'s value, range designators' temporaries |
| `LinkAttrs.lean` | GNU linkage attributes and inline-only definitions: symbol resolution (`Linked.Resolves`) and the semantics of units that have them (`openLTSA`, `closedLTSA`) |
| `Tls.lean` | thread storage duration: the threads' instances of the thread-local objects (`TlsMap`, `TlsInstance`), the designation of a name by the evaluating thread (`Linked.resolveIn`), the end of a thread (`TlsExit`) |
| `SemTests.lean`, `SemTestsR1.lean`, `SemTestsR2.lean`, `SemTestsR3.lean`, `SemTestsR4.lean`, `SemTestsR5.lean`, `SemTestsQualCmp.lean`, `SemTestsConvAlign.lean`, `SemTestsOverflow.lean`, `SemTestsBuiltins2.lean`, `SemTestsJump.lean`, `SemTestsVolatile.lean`, `SemTestsVolRMW.lean`, `SemTestsFloat.lean`, `SemTestsFltCompound.lean`, `SemTestsComplex.lean`, `SemTestsVarargs.lean`, `SemTestsStrings.lean`, `SemTestsMainArgv.lean`, `SemTestsCompoundCall.lean`, `SemTestsSmallGaps.lean`, `SemTestsInt128Float.lean`, `SemTestsAsm.lean`, `SemTestsCompLit.lean`, `SemTestsCompat.lean`, `SemTestsCompLitBF.lean`, `SemTestsAtomics.lean`, `SemTestsEnumAbi.lean`, `SemTestsVla.lean` | definitions-only regression tests (see *Validation*) |
| `SemTestsLinkAttrs.lean` | definitions-only regression tests of symbol resolution |
| `SemTestsJumpFrontend.lean`, `SemTestsVolatileFrontend.lean`, `SemTestsVolRMWFrontend.lean`, `SemTestsFloatFrontend.lean`, `SemTestsFltCompoundFrontend.lean`, `SemTestsVarargsFrontend.lean`, `SemTestsMainArgvFrontend.lean`, `SemTestsSmallGapsFrontend.lean`, `SemTestsAsmFrontend.lean`, `SemTestsCompLitFrontend.lean`, `SemTestsLinkAttrsFrontend.lean`, `SemTestsAtomicsFrontend.lean`, `SemTestsEnumAbiFrontend.lean`, `SemTestsVlaFrontend.lean` | tests at the frontend boundary, on C source run through the pinned frontend |
| `SemTestsMultidim.lean` | arrays of arrays: definitions-only tests, and tests at the frontend boundary |
| `SemTestsEnumFloat.lean` | the conversions between the enumerated types and the floating types: definitions-only tests, and tests at the frontend boundary |
| `SemTestsBitfields.lean` | bit-fields, at the frontend boundary (layouts and startup bytes against GCC's) and on the rules |
| `SemTestsTls.lean` | thread-local storage, from the definitions and at the frontend boundary |
| `SemTestsEdition.lean` | the edition of each unit and the edition-indexed library clauses: definitions-only tests |

The semantics is relational (Plotkin-style small steps): each step is a
relation between states, nondeterministic where C is. It is a labelled
transition system in the sense of `VerifiedCCSpec/Sem/Behaviour.lean`, whose
behaviours are termination, divergence (silent or reactive), undefined
behaviour after a trace prefix, environment contract violation after
a trace prefix, and a trap after a trace (`Beh.trap`, `__builtin_trap()`).

## The input: the frontend's elaborated AST

The semantics is defined directly over `LeanCFrontend.Ast` (lean-c-frontend,
Lake package `LeanCFrontend`, at `f8a2f9da` on its `main`, docs/TOOLCHAIN.md; its `docs/AST.md`
and `docs/INTERFACE.md`). The frontend makes
every implicit conversion an explicit, tagged `conv` node and resolves
every operator to a typed form (`ArithKind`, `CmpKind`), so the semantics
never applies C's conversion rules itself (C11 6.3.1.1, 6.3.1.8): it gives
each tagged node its meaning. Sizes, alignments and signedness come from
the frontend's `Target` record (`Target.x86_64_linux`), never from the
semantics.

## Scope of the first slice

The slice is `int` (and the other integer types, which cost nothing
extra), pointers, structures and unions (milestone 4: *Structures and
unions*), one-dimensional fixed-size arrays of scalars and of structures
and unions (the semantics also has arrays of arrays, which the intake
refuses for now: *Arrays of arrays*),
functions, `if`/`while` (and `do`, `for`, `break`, `continue`,
`switch`, `case`, `default`), blocks, initialisations, `return`,
globals, external calls and callbacks.

Precisely, the expression nodes with rules are: variables, integer
constants and `float` and `double` constants, the conversions `lvalue`,
`arrayDecay`, `functionDecay`, `intPromotion`, `usualArith`,
`defaultArgPromotion`, `assign`, `cast` (between integer types;
between `float`, `double` and the integer types; between `float
_Complex` or `double _Complex` and each other, those real types or the
integer types, as for `assign`, while under `usualArith` a complex
operand converts only to a complex type, never discarding an imaginary
part, and for `+`, `-`, `*` and `/` a real operand stays real, though it
may widen to another real type (`float x + double _Complex z` converts
`x` to `double`), 6.3.1.8p1, while for `==`, `!=` and the arms of `?:`
it converts to the complex type (`z == x`, `c ? z : x`; 6.5.9p4,
6.5.15p5);
*Complex types*, though the intake refuses complex types; and a `cast` to the
operand's own pointer or structure type: *Small constructs*), `toBool`,
`nullToPointer`, `pointerToInt`, `intToPointer`, `pointerToPointer`,
`toVoid`; `unary`, `logNot`, `arith` and `cmp` on integers and on
`float` and `double` (*Floating point*: of the `unary` operators only `-`,
not `long double`, and no
floating `%`) and on `float _Complex`
and `double _Complex` (*Complex types*: `+ - * /`, unary `-`, `==` and
`!=`), complex constants, `__real__`/`__imag__` (`complexPart`) and
`__builtin_complex`, `cmp` on pointers,
`ptrAdd`, `ptrDiff`, `logAnd`,
`logOr`, `cond`, `comma`, `deref`, `addrOf`, `assign`, `compoundAssign`,
`ptrCompoundAssign`, `incDec`, `ptrIncDec` (`compoundAssign` and `incDec`
also with a floating computation type: *Floating compound assignment and
`++`/`--`*), `member` (of an lvalue, and of a structure or union value),
`stringLit` (*String literals*), `intPtrAddAssign` (GNU `i += p`), the
`nullptr_t` loads, stores and comparisons (*Small constructs*), and `call` (direct, through a function pointer, internal or external);
also `compoundLit` and `stmtExpr`, with the refusals of *Compound
literals and statement expressions* (the intake still rejects both
nodes), and structure and union values (lvalue conversion, assignment,
arguments and results: *Structures and unions as values*; the intake
does not accept them yet).
Statements: `expr`, `init` (scalar stores into the object, an element or
a member, at any depth, zero steps, arrays initialised from a string
literal, and stores of structure and union values), `block`, `ite`,
`while`, `doWhile`, `for`, `break`, `continue`, `ret`, `null`, `pragma`, and (milestone 4) `switch`,
`case`, `default`, labelled statements and `goto` (*`switch`, labels
and `goto`*), and `asm` (*Inline assembly*, outside the intake).

A construct outside this set has no rule; an execution that reaches one
is stuck (`Beh.stuck`). This is not undefined behaviour: the theorems
will restrict their domain by the compiler's slice predicate
(`InSlice`, `VerifiedCCSpec/Frontend/Slice.lean` on the frontend-intake
branch), which accepts a subset of what the semantics covers (it rejects,
for example, a `switch` or `goto` whose jump would skip an
initialiser, a backward `goto` that reaches a declaration again in its
block (one without an initialiser, or a structure's, union's or array's
initialiser), function pointers, pointer–integer casts and pointer
subtraction). The semantics is deliberately the larger of the two, so
that widening the compiler's slice does not change the trusted
definitions.

The intake also rejects a function declared with internal linkage
(`static`), never defined in its unit and used by it (`C.usedSyms`;
`slice.static`, `Slice.checkStaticDecl`). C17 6.9p3 makes a used one a
constraint violation; the back end's symbol placement has no case for an
internal symbol without a definition. An unused one (`static int
unused(void);`) is accepted (PR 21's third review): the lowering keeps a
body-less declaration only when `C.usedSyms` has it (`Lower.unit`), so it
takes no part in the program (`tests/intake/accept/static-unused.c`). The check runs on the unit the intake keeps, after an
unused header definition is pruned; since the frontend records one
declaration per symbol, merged with its definition, a static prototype
whose definition was pruned goes with it.

The intake rejects every static function without a body, whatever its
`definition` field says (the frontend gives none such; the AST admits
one), and so every function without a body whose linkage is not
external: a function has internal or external linkage (C17 6.2.2p3,
p5), so no linkage is an AST the frontend never gives. A static forward declaration followed by its definition is one
entity with a body (`tests/intake/accept/staticfwd.c`).

**Implementation limits of totality.** The totality theorem
(`Main.TotalIntakeStatement`) asks that every unit within the intake
and two further decidable source predicates compiles. Both are limits of
this implementation, not of C:

* `Frontend.Names` (`VerifiedCCSpec/Frontend/Names.lean`): every symbol of
  the unit (the objects and functions it defines, or declares and uses,
  and the symbols its initialisers take the address of) is an ASCII
  identifier that is neither `_GLOBAL_OFFSET_TABLE_` nor starts with
  `__vcc_`, and no two objects or functions of the unit share a symbol.
  Identifiers beginning with an underscore and an uppercase letter, or
  with two underscores, are reserved (C17 7.1.3), so a strictly
  conforming program declares neither name; the assembler gives the GOT
  symbol a meaning and the compiler's own labels start with `__vcc_`.
  Every other reserved identifier is accepted (`int __ordinary(void) {
  return 1; }` links and is called normally), though 7.1.3p1, p2 make
  its declaration undefined. <a id="c17-1"></a>*More defined than C17 (7.1.3p1, p2): forbids* discarding a definition or an execution solely because an otherwise accepted identifier is reserved.
  Other symbols are restricted only through `__asm__` labels (a GNU
  extension outside C17): a label starting with `.L` is an assembler
  local label, one with a `.` collides with section names and with the
  compiler's `tag.name` labels of internal symbols. The frontend gives
  one entity per symbol (C17 6.2.2), so distinctness costs a C program
  nothing. Unused declarations are not symbols of the unit and are not
  checked.
* `Frontend.Bounds` (`VerifiedCCSpec/Frontend/Bounds.lean`): no function
  the unit defines, or declares and uses, and no call, has more than six parameters (all in
  registers, until the ABI slice), and no object the unit defines, or
  declares and uses, nor its initialiser, is of `2 ^ 62` bytes or more.
  5.2.4.1 only bounds what an implementation must support (65535 bytes
  in an object), and no such object fits the `2 ^ 47` user address space
  (`Mem.addrBound`). And every global's alignment, declarations
  included, used or not, is a positive power of two (`Bounds.alignPow2`,
  `bounds.align`): C17 6.2.8p4 allows no other, but the frontend's
  `WellTyped` does not state it, so it is a named restriction rather than
  a typing fact (PR 21's fourth review).

TODO (later slices): copies, arguments and results of structures and
unions, bit-field accesses (the semantics has them, *Bit-fields*, but
for volatile ones),
floating point in the intake (the semantics has its rules: *Floating
point*; the intake refuses it), variadic functions in the intake (the
semantics has their rules: *Variadic functions*), volatile objects in the intake
(volatile reads, stores, and integer and pointer compound assignment and
`++`/`--` have rules: *Volatile accesses*, *Volatile read-modify-write*;
those with a floating computation type have none yet), string literals as
expressions in the intake (the semantics has their rules: *String
literals*; for the intake's admission see `Slice.intake`, `Slice.prune`
and `InSlice.strings`), compound literals and
statement expressions in the intake (the semantics has their rules: *Compound literals and statement
expressions*), the builtins other than those of *Builtins*,
atomics (the semantics has their rules: *Atomics*; the
intake refuses them). Thread-local storage has its semantics (*Thread-local
storage*) ahead of the compiler, whose intake still refuses it.

## Values

`Val` (`Mem.lean`) is one of:

* `int v`: an integer, a mathematical `Int`. Its type is the type of the
  expression it is the value of, and the semantics maintains that it is
  representable in that type (C11 6.2.5, 6.2.6.2). Using `Int` rather
  than bit vectors keeps the undefined cases of arithmetic (results not
  representable, 6.5p5) visible as range checks.
* `ptr p`: a pointer value with provenance (*Memory*).
* `undef`: an indeterminate value (3.19.2), from a byte-sized read of an
  indeterminate byte.
* `mixed bs`: a partly indeterminate value, from a wider read of bytes
  some of which are indeterminate; it carries its bytes.
* `f32 b`, `f64 b`: a `float` or `double`, its IEEE 754 binary32 or
  binary64 bit pattern (*Floating point*). Every NaN keeps its sign and
  payload.
* `c32 re im`, `c64 re im`: a `float _Complex` or `double _Complex`, the
  bit patterns of its real and imaginary parts (*Complex types*).
* `void`: the value of an expression of type `void`.
* `agg bs`: a structure or union, its object representation: its
  `objSize` bytes, padding and indeterminate bytes included (*Structures
  and unions as values*).

## Memory

### Blocks and provenance (`Mem.lean`)

Every object is a block (TS 6010 storage instance): a size, an alignment,
byte contents, a lifetime (`alive`, `born`, `died`), an address once
revealed, and the flags `exposed` (TS 6010) and `shared` (reachable by the
environment). Pointer values are the spike's: `blk b off` (provenance `b`,
`off ≤ size`), `addr a` (empty provenance; the null pointer is `addr 0`),
and `amb b₁ b₂ i` (TS 6010 user disambiguation: an integer-to-pointer
conversion of an address one past the end of exposed `b₁` and the start of
exposed `b₂`; the first use that tells them apart picks one, and memory
records the pick under `i`).

Generalisations of the spike, each needed by C:

* **Per-block alignment** (`Block.align`). The spike aligned every block
  to 8. C objects have their own alignment (6.2.8), which the frontend
  records for globals and locals; placements (`Mem.Consistent`,
  `Mem.ValidAddr`) put each block at a nonzero multiple of its own
  alignment. Functions have alignment 1: the semantics asserts nothing
  about function addresses beyond distinctness.
* **Kinds** (`BlockKind`). A block is an object, writable or not, or the
  designator of a function. Function blocks (size 1, no accessible bytes)
  give function pointers provenance and an address, so that a function
  whose address escapes can be called back, and so that pointer equality
  and exposure treat function pointers uniformly. A function block is
  never a candidate of an integer-to-pointer conversion to an object
  pointer type; a conversion to a function pointer type, or a function
  pointer from the environment, finds the function exposed at exactly
  that address (`Mem.IntToFunPtr`).
* **Owners** (`Owner`). A block belongs to the units, to the environment
  (an external object or function, static storage), or to the environment
  as an object it allocated (`envHeap`), which only the environment may
  free.
* **Volatile bytes** (`Block.volatile`, milestone 4). The byte ranges of
  the block that belong to a volatile-qualified subobject of the object
  defined there (`volRanges`). An access through a non-volatile lvalue
  that does not name its object (through a pointer) and touches one is
  undefined (6.7.3p6); one that names its object (`u.i`) is decided by
  the designation instead (*Volatile accesses*).
  Every allocation sets them; there is no default.

### Lazy addresses, exposure, placements

See MEMORY-SPIKE.md, *Addresses are revealed lazily* and *Pointer
equality never reveals*. For when an address is chosen, see
`Mem.Reveal` and its users, among them the `asm` entry rules (`Step.asmEnter`, `Step.asmS0`),
and for the conditions, `Mem.ValidAddr`, `Mem.addrBound` and
`Target.X64.Canonical`. For the result of a conversion to an integer
(C17 6.3.2.3p6), see `SemTestsDeep.ptrToInt_below_bound` and
`RedUB.ptrToIntRange`. For recorded comparisons,
see `Mem.observe`. For where blocks may lie, see `Block.Fits`,
`Mem.Consistent` and `Mem.Placement` (issue #309,
docs/design/RESOURCE-FAULT.md). A recursion
as deep as C17's abstract machine allows
(`unsigned f(unsigned n) { return f(n + 1u); }`, C17 6.5.2.2p11, 6.2.4p6,
6.2.5p9) has an infinite silent execution with no undefined step from an
activation of `f` satisfying `SemTestsRecursion.Inv`, at any depth
(`SemTestsRecursion.recursion_diverges`, an existential suffix witness;
that no execution is undefined is #350); for placements of many
blocks, see `SemTestsDeep.deep_places` and `deep_recursion_places` (a
synthetic placement witness, not an execution of a terminating
recursion, which is #350 too). For the target's stack
exhaustion, see `Open.Step.guard` (PLAN.md *Finite stack*); for when the
theorems allow it, `Beh.Improves`. For what is undefined, see
*Restrictions*, 1.

**Bounded placements:** see `Mem.Placement` and `placement_of_consistent`. The
reason is decision 72 (`SemTestsPlacement.two_holes_reveal`, `cmp_high_false`,
`cmp_high_then_reveal`, `forced_aligned`).

**Environment allocation, arguments and startup:** see `EnvOps.alloc`,
`EnvBadOps.allocBad`, `ArgsMem.mk`, `Mem.KeepsBound`
(`env_alloc_keeps_bound`, `argv_keeps_bound`) and `InitMem.placed`; the
reason for `KeepsBound` is decision 72. For the bridge, see
`Bridge.MemInv.placement` (*Startup state*).

**Resource fallbacks:** see *Restrictions*, 1 (b), and each constructor.
A fallback that fired on a bad
choice while a good one exists would make undefined a program that need
not be (decision 72). What a step computes from the addresses it picks
is not angelic, below. The legacy per-placement rules are not changed
for exhaustion: that is #375.

**Placements are not angelic.** The placement is the implementation's
choice (TS 6010, PNVI-ae-udi), so a step must be defined for every
placement it may pick. A step that reveals or exposes a block and
computes with its address in the same step (`Red.compound`, `Red.incDec`,
`Red.ptrCompound`, `Red.ptrIncDec`, `Red.fcompound`: a load whose decoding exposes or
reveals, then arithmetic; `Red.load` of a `_Bool` from a pointer's byte;
the pointer-to-integer conversion) is undefined if fixing some
addresses not yet revealed (`Mem.RevealMore`) leaves it with no step
(`RedUB.placed`, `Step.exprUBSome`): `x += 4`, where `x` holds the low
byte of a pointer to an unrevealed block and `ff ff 7f`, overflows when
that block is at `0x7ffffffc` and is undefined, although other
placements give it a result (`compound_placement_ub`).
`RedUB.ptrToIntRange` is the instance for the conversion. Calls are not
redexes: see `CallStep` and `callUB`.

### Bytes and the uninitialised-read rule

Bytes are indeterminate, an integer byte, or byte `i` of a pointer's
representation. Unchanged from the spike (*Bytes and the uninitialised-
read rule*):

* a byte-sized read (`Chunk.isByte`) of an indeterminate byte yields
  `undef`; a wider read containing one yields `mixed bs`;
* indeterminate values may be copied: assigned (stored) into an object,
  including through an initialiser; storing `mixed bs` writes its bytes
  back unchanged, so a word-wise copy of a partly initialised object keeps
  its initialised bytes;
* any other use (arithmetic, conversion, comparison, branching,
  dereference, passing to or returning from a function) has no rule, and
  is undefined (`Step.exprUB`, `Step.callUB`, `Step.condUB`,
  `Step.retIndetUB`, `Step.retOutUB`). Justification: 6.2.4p6, 6.7.9p10
  (indeterminate initial values), 6.2.6.1p5, 6.3.2.1p2, J.2; this is a
  concrete choice within the latitude DR 451 leaves.

Passing an indeterminate value to a function, or returning one, is
undefined in this semantics where C would pass it on: this is an explicit
restriction (*Restrictions*), kept from the spike so that internal calls
and the environment boundary treat indeterminate values alike. It is
applied uniformly (`Step.Passable`): an indeterminate value (`undef`,
`mixed`) and a pointer to an object whose lifetime has ended (whose value
is indeterminate, 6.2.4p2) are both rejected as arguments of internal and
external calls and as values returned into the units or to the
environment. A returned pointer is checked while the returning
activation's objects are still alive, so `return &local;` is not itself
undefined; the caller receives a dangling pointer.

The semantics does **not** make reading an uninitialised automatic object
whose address is never taken undefined (6.3.2.1p2 does): it yields an
indeterminate value as for any object. This is more defined than C, so it
only restricts the compiler, which must not exploit 6.3.2.1p2. <a id="c17-2"></a>*More defined than C17 (6.3.2.1p2): forbids* treating the read of an uninitialised automatic object whose address is never taken as undefined (deleting the path that makes it, even when the value read is discarded or only copied). <a id="c17-127"></a>*Less defined than C99 (N1256 6.7.8p10, 6.2.6.1p3), a C99-only departure:* in a C99 unit (`Profile.std = .c99`: a `-std=c99`, `-std=gnu99` or `-std=iso9899:1999` input; *The edition and the C99 citations*), a use that needs a determinate value (`x + 1`; a copy or a discarded value stays defined when no read or write in the operation needs a determinate value, as a volatile source or destination does for its event) of an uninitialised automatic `unsigned char` object whose address is never taken goes `wrong`, as in C11/17 units (the departure is that rejection; a use undefined in C99 whatever the value, such as `1 / (0 * x)`, is not part of it), although C99 has no 6.3.2.1p2 rule and gives the object an unspecified value. It is deliberate. The pre-PR-3 indeterminate-read fix keeps it (its 6.3.2.1p2 case is edition-independent), and the widening milestone decides it: either an lvcc-side C99 rule that defines these uses, or an explicit exclusion from the domain of the internal bridge, the widened statements and the external C99 bridge (docs/design/CHOICE-ORACLE.md, sections 4 and 9). The widening's strict 6.3.2.1p2 rule is C11/C17-only.

`_Bool` (`Chunk.bool`): a byte other than 0 or 1 read as `_Bool` is a
non-value representation (6.2.6.1p5, 6.2.5p2), and the read is undefined
(no `Decode.bool` rule). An indeterminate `_Bool` byte reads as `undef`.

### Pointers through bytes

Unchanged from the spike (*Pointers through bytes*): a whole-pointer copy
keeps provenance; reading a pointer's bytes as integers exposes its block;
bytes that are not one pointer's eight fragments in order, read as a
pointer, get the provenance of an integer-to-pointer conversion of the
integer they spell, and the load itself exposes nothing. A pointer to a
function type is accessed with its own chunk (`Chunk.fnPtr`, `chunkOf`):
its whole-pointer copies keep provenance as well (`Decode.fnWhole`), and
other bytes designate the function exposed at the address they spell, as
an integer-to-pointer conversion to a function pointer type does
(`Decode.fnInts`, `Mem.IntToFunPtr`), so a callback whose address the
environment wrote into shared memory as integer bytes can be called
(`env_callback_bytes`; PR 10's fourth review).

### Effective types

Not enforced (the spike's decision): an object may be accessed through an
lvalue of any type. The compiler must therefore never use type-based
alias analysis. The structures and unions slice keeps this decision
(*Structures and unions*): a member is accessed as an lvalue of its own
type at an address in the object, and the access is the scalar access of
that type, whatever the object's declared type. So reading a union
member other than the one last stored reinterprets the stored bytes, as
6.5.2.3p3 (footnote 97) and 6.2.6.1 say, and an access that 6.5p7 makes
undefined (an `int` member of one structure read through a pointer to
another structure type that overlaps it) is defined here: more defined
than C, which only restricts the compiler (no type-based alias analysis,
no assumption that pointers to distinct structure types do not alias). <a id="c17-3"></a>*More defined than C17 (6.5p7): forbids* type-based alias analysis (GCC's `-fstrict-aliasing`, on from `-O2`), the profile field `aliasing` (*The profile and its costs*).

### Alignment

For an access's alignment, see `Mem.Resolve` and `Mem.Aligned`. C makes the conversion that
produces a misaligned pointer undefined (6.3.2.3p7), whatever is then
done with the result (it may be discarded, or converted back): so the
pointer-to-pointer conversion itself checks the alignment of the
referenced type (`Conv.ptrToPtr`, `ptrAlign`, in the unit's program: a
structure's or union's from its composite table, an enumerated type's
from its compatible type, an array's its innermost element's, and at
least every alignment the frontend keeps along the type, `Quals.align`
on the pointee and on each element type at any depth, from an `aligned`
typedef or an `aligned` attribute on a pointer declarator (GNU
extensions: `(int * __attribute__((aligned(16))) *)p` asks 16 too;
`Matrix *` for `typedef int Row[8]
__attribute__((aligned(32))); typedef Row Matrix[2];` asks 32). The
natural alignment falls back to 1, no requirement, where neither the
table nor the frontend's layout gives one, before the maximum with
`Quals.align`: for `void`, function types, incomplete structures and
unions (C17), an `_Atomic` of one, and an incomplete enumerated type
(`enum E;`, a GNU forward declaration, which ISO C17 6.7.2.3p3 rules
out); `ptr_conv_misaligned_ub`, SemTestsConvAlign). A conversion **from** `void *` is not checked
(`fromVoidPtr`): the value may be a pointer to the destination type
converted to `void *`, which converts back to a pointer equal to it
(6.3.2.3p1) even when it is not aligned (an `int *` from the integer 1,
6.3.2.3p5): `int *p = (int *)1; void *v = p; (int *)v == p` is defined here
(`void_ptr_round_trip`). This is more defined than C for every
misaligned result, the round trip included: 6.3.2.3p7 applies to a
conversion from `void *` whatever the value's history, so it only
restricts the compiler. <a id="c17-4"></a>*More defined than C17 (6.3.2.3p1, p7): forbids* inferring the destination type's alignment from the conversion alone (folding a later test of the pointer's low bits, say); a direct load or store of the destination type through the pointer still has that alignment (`Mem.Aligned`), so alignment-based loads and stores at such an access stay allowed; a member access does not (`Red.member` forms the member's designator from a misaligned structure pointer and `Mem.Load` checks only the member's alignment, *Pointer arithmetic within a structure*), so a `char` member read through a `struct S *` from `void *` is no evidence of `struct S`'s alignment. A
conversion to the same pointee type with at least its qualifiers and
the same GNU alignment (`int *` to `const int *`) is not checked either
(`addsQuals`): 6.3.2.3p2 defines it, so a misaligned `int *` (from the
integer 1, 6.3.2.3p5, or from a foreign function) converts to `const
int *` (`qual_conv_misaligned_ok`); `int *` to `const unsigned *` and
the cast `(int *)q` of a `const int *q` are checked
(`qual_conv_other_type_ub`, `qual_conv_drop_ub`). The removal of a
qualifier between pointees of the same type and GNU alignment is not
checked when it is implicit (`Red.convQualImplicit`), which in the
driver's intake only a comparison's operand conversion makes: `p == q`
for `int *p` and `const int *q` has no alignment requirement (6.5.9p2,
p6; SemTestsQualCmp).
The check is also made at the access, which a
pointer from an integer or from bytes can still fail. Since
the placement is unspecified, a program whose access is aligned in one
placement and misaligned in another has an execution with undefined
behaviour; the semantics makes the access undefined in that case. For a
pointer into an object whose alignment is a multiple of `al`, the
condition is just that `al` divides the offset (`misaligned_int_ub`,
`byte_access_unaligned_ok`). The same holds at a checked pointer
conversion (`Conv.ptrToPtr`), for every checked conversion (scalar,
structure, union, array and atomic aggregate pointees, for example): for `struct S { int x; };`, in `char a[8]; void *v
= a; int *p = v; struct S *s = (struct S *)p;` (and with `(unsigned
*)p`), `a`'s block has alignment 1 and its address is unrevealed, so the
conversion has no step and is undefined in every execution. In C17 the
outcome depends on the placement: where `a` is placed at a multiple of 4
both conversions are defined (6.3.2.3p7), and elsewhere the program is
already undefined at `int *p = v` (6.3.2.3p7, `c17-4`), which the model
exempts (`fromVoidPtr`), so that the model's first undefined step there
is the later cast (GCC guarantees neither placement for an 8-byte
character array). The loss is of the aligned executions. <a id="c17-129"></a>*Less defined than C17 (6.3.2.3p7): blocking* the
choice-oracle work: docs/design/CHOICE-ORACLE.md (#267's design; its
Correctness.lean changes await ledger item 82) gives the mechanism, a
placement record that keeps the aligned executions, and
[#433](https://github.com/kim-em/lean-verified-c-compiler/issues/433)
tracks the compiler's instance (`σ_gcc` permits every placement, so it
still loses them until its placements are pinned).
For a memory with no bounded placement (issue #309), see `Mem.Aligned`
and `Mem.Placement`, and compare `SemTestsPlacement.forced_aligned` (a
bounded memory) with `unbounded_misaligned` (no bounded placement;
decision 72).

### Accesses (`Mem.Load`, `Mem.Store`, `Mem.Resolve`)

An access is defined only through a pointer into a live object, in
bounds, aligned (above): otherwise undefined (6.5.3.2p4: invalid pointer;
6.2.4p2: object outside its lifetime; TS 6010: empty provenance). A store
also needs a writable object: modifying an object defined with a
`const`-qualified type is undefined (6.7.3p6), through any lvalue. Objects with static
storage are read-only when their declared type, or for an array its
element type, is `const`-qualified (`objKind`, `constObj`), the units'
definitions and the environment's objects alike: the frontend's
`GlobalVar.readOnly` says where an initialised definition is placed, not
whether C lets it be modified, and is false for a tentative
`const int x;` and for `extern const int y;`
(`tentative_const_readonly`, `extern_const_readonly`); automatic objects and parameters are read-only when their type, or for an
array its element type, is `const`-qualified (`localKind`, `constObj`), so
`const int x = 1; *(int *)&x = 2;` is undefined (`const_local_readonly`,
`const_param_readonly`). Their initial value is written by initialisation
(`Mem.Initialise`: a store that may write a read-only object, used by
`Step.initV` and by `BindParams` for the argument on entry), which is no
modification (`const_local_init_ok`).

### Pointer operations

* **Arithmetic** (`Mem.PtrAdd`, `Red.ptrAdd`): the operand and the
  result must both point into the same object or one past its end
  (6.5.6p8: the operand must point to an element of an array object, so
  a pointer already out of bounds cannot be brought back,
  `ptradd_input_bound`); a non-array object is an array of one element
  (6.5.6p7); the scaling by the element size is the frontend's
  (`elemSize`). The null pointer plus anything, zero included, is
  undefined (it points to no object). On an unresolved ambiguous pointer
  a nonzero offset picks a candidate.
* **The bound is the whole object, also for a character view of an
  element.** Converting `&a[0]` (for `int a[2]`) to `unsigned char *`
  gives a pointer to "the lowest addressed byte of the object" (6.3.2.3p7),
  and successive increments "up to the size of the object" reach the bytes
  of `a[0]`. That sentence guarantees a range; it does not say that the
  bytes of `a[0]` are the only array the result is an element of, which is
  what 6.5.6p8 needs to bound it. The semantics reads the byte as an
  element of the object representation of the complete object, an
  `unsigned char[sizeof a]` (6.2.6.1p4), so `(unsigned char *)&a[0] + 5`
  is defined (`char_view_whole_array`). Reasons: the library is specified
  on exactly such pointers (7.24.1p1: each character "as if it had the
  type `unsigned char`", and the length of "the array" is the `n`
  argument), and `memcpy(d, a, sizeof a)`, in which `a` decays to `&a[0]`
  (6.3.2.1p3), must reach all of `a`; the pointer value carries no record
  of having been derived from `&a[0]` rather than `(unsigned char *)&a`,
  which is the same address with the same provenance (TS 6010: the
  storage instance); and for an object that is a scalar or a
  one-dimensional array of scalars the block is exactly the array
  object 6.5.6p8 speaks of for element pointers (for a row of an array
  of arrays it is not: *Arrays of arrays*). The narrower,
  element-bounded reading would be more undefined than the standard
  requires; this reading only restricts the compiler (it must not assume
  that a character pointer into `a[0]` never reaches `a[1]`). <a id="c17-5"></a>*More defined than C17 (6.3.2.3p7, 6.5.6p8): forbids* using the first element's representation as the bound of a character pointer derived from it (`(unsigned char *)&a[0] + 5` for `int a[2]`), to rule out its reaching the next element; the library's rule for `memcpy` covers only the library's accesses, not ordinary character-pointer arithmetic.
  Subobjects of structures and unions are bounded the same way, by the
  complete object (*Structures and unions*).
* **Equality** (`Mem.PtrEq`, `Red.ptrEq`): the spike's (6.5.9p6). An
  unspecified outcome is recorded as a placement constraint.
* **Relational comparison and subtraction** (`Mem.SameObj`, `Red.ptrRel`,
  `Red.ptrDiff`): defined only for two pointers into the same live object
  (or one past it): 6.5.8p5, 6.5.6p9. An unresolved ambiguous operand is
  read as the candidate the other operand points into (the use tells them
  apart; the pick is recorded). A difference must be a multiple of the
  element size and representable in `ptrdiff_t` (6.5.6p9), else
  undefined.
* **Truth values** (`truth`): a pointer is true unless null (6.3.2.3p3,
  6.8.4.1p2); a pointer to a dead object has no truth value (6.2.4p2).

## Integers (`Value.lean`, `intArith`, `intUnary`, `convInt`)

Arithmetic is performed in the frontend's `ArithKind`: `signed w` or
`unsigned w`, on operands already converted. Undefined cases, each with
its clause:

| Case | Clause |
|---|---|
| signed `+`, `-`, `*`, unary `-` not representable | 6.5p5 |
| division or remainder by zero | 6.5.5p5 |
| signed quotient not representable (`INT_MIN / -1`), and then `%` too | 6.5.5p6 |
| shift by a negative amount or at least the width | 6.5.7p3 |
| pointer converted to an integer type that cannot represent it | 6.3.2.3p6 |

Unsigned arithmetic is modulo `2^w` (6.2.5p9). Signed division truncates
toward zero (6.5.5p6). Bitwise operators act on two's-complement
representations (6.2.6.2p2). Comparisons compare the values (6.5.8p6,
6.5.9p3) and yield `int` 0 or 1.

A shift whose count is negative or at least the width `w` of the
promoted left operand stays undefined (6.5.7p3). A signed left shift
`E1 << E2` with `0 ≤ E2 < w` is GCC's (the GCC manual, *Integers
implementation*: "GCC does not use the latitude given in C99 and C11
only to treat certain aspects of signed '<<' as undefined", the sign of
`E1` and the range of the product): the two's-complement reading of
`E1 × 2^E2` modulo `2^w` (`1 << 31` is `INT_MIN`, `-1 << 1` is -2;
decision 43). Where constant expressions are required, GCC with
`-pedantic` warns about such a shift with a negative `E1` or a product
not representable, and `lean-cc` refuses the frontend's `const.overflow`
for it (#450). <a id="c17-137"></a>*More defined than C17 (6.5.7p4): forbids* taking the sign of `E1`, or that `E1 × 2^E2` is not representable, alone as the reason a signed left shift `E1 << E2` of evaluated operands with `0 ≤ E2 <` the width of the promoted left operand is undefined (deleting its path, or inferring from the operator alone that the result is non-negative or equals `E1 × 2^E2` as an integer).

### Implementation-defined behaviour

| Behaviour | Clause | Choice |
|---|---|---|
| conversion of an out-of-range value to a signed integer type | 6.3.1.3p3 | reduction modulo `2^N` into the type's range (no signal) |
| right shift of a negative signed value | 6.5.7p5 | arithmetic shift (floor division by `2^n`) |
| integer to pointer | 6.3.2.3p5 | the integer's 64-bit pattern is the address, with TS 6010 provenance |
| pointer to integer | 6.3.2.3p6 | the address |
| representation of the null pointer | 6.3.2.3p3 | all-zero bits (psABI) |
| sizes, alignments, signedness of `char` | 6.2.5, 6.2.8 | the frontend's `Target.x86_64_linux` (docs/PROFILE.md, *Data model*) |
| signedness of a plain `int` bit-field | 6.7.2p5 | signed, as GCC (*Bit-fields*) |
| bit-field types other than `_Bool`, `int`, `signed int` and `unsigned int` | 6.7.2.1p5 | every integer type and the enumerated types are allowed, as GCC (the semantics covers the integer types and `_Bool`; an enumerated bit-field is stuck: *Bit-fields*) |
| order of bit-fields within a unit, and whether a bit-field that does not fit straddles units | 6.7.2.1p11 (implementation-defined) | System V x86-64 rules as GCC applies them: from the least significant bit; in an unpacked structure a field does not cross a unit of its declared type, and starts the next one (*Bit-fields*, *Layout*) |
| alignment of a bit-field's addressable storage unit | 6.7.2.1p11 (unspecified) | the placement is GCC's System V one, in units of the declared type at that type's alignment; the unit the frontend records (`BitFieldLayout.unitOffset`, `unitSize`) is that unit when the declared type's alignment is at most the composite's, the unit lies within the composite and, in a structure, shares no byte with another memory location (in a union it may overlap other members), and otherwise only the bytes covering the field (`unsigned f:4` after a `char` in `struct S1`: one byte at offset 9) (*Bit-fields*, *Layout*) |
| a signed bit-field's out-of-range value | 6.3.1.3p3 | reduction modulo `2 ^ width`, as GCC (*Bit-fields*, *Storing*) |

`docs/PROFILE.md` (*Integers*) records these choices, the bit-field ones
included.

### The integer types in the intake (milestone 4)

The semantics covered every integer type from the start; since the
integer-types slice the intake does too, but for the 128-bit types
(docs/design/SLICES.md; `_Bool` with the restrictions in *Restrictions of
the supported domain*). The rules the intake now reaches, with
their clauses:

| Rule | Clause | Where |
|---|---|---|
| sizes, alignments and signedness of the types (LP64; `char` signed) | 6.2.5, 6.2.8 | `Target.x86_64_linux.intLayout`, `isSigned` |
| integer promotions (rank below `int` to `int`) | 6.3.1.1p2 | the frontend's `intPromotion` nodes, `convInt` |
| usual arithmetic conversions | 6.3.1.8p1 | the frontend's `usualArith` nodes, `convInt` |
| conversion to an unsigned type: modulo `2^N` | 6.3.1.3p2 | `convInt` |
| conversion of an out-of-range value to a signed type: implementation-defined, modulo `2^N` | 6.3.1.3p3 | `convInt`, docs/PROFILE.md |
| conversion on assignment, argument passing (prototyped) and return | 6.5.16.1p2, 6.5.2.2p7, 6.8.6.4p3 | `assign` conversions, `ToAbi`/`OfAbi` |
| the type of an integer constant from its value and suffix | 6.4.4.1p5 | the frontend; `Typed.constOk` states the value is in range |
| shifts: each operand promoted separately, the result of the left one's type | 6.5.7p3 | `intArith` (`shl`, `shr`) |
| shift by a negative amount or at least the width: undefined | 6.5.7p3 | `intArith` |
| left shift of a signed type (after promotion), by `0 ≤ E2 < N`: the two's-complement reading of `E1 × 2^E2` modulo `2^N`, GCC's, also for a negative `E1` or a result not representable (more defined than C17, *Integers*), at run time: where the frontend evaluates such a shift (a negative `E1`, or `E1 × 2^E2` not representable) in a constant expression and reports `const.overflow`, the driver refuses the file (#450; `1 << 30` and an unevaluated `sizeof(1 << 31)` are accepted); of an unsigned type: reduced modulo `2^N` (`3UL << 63` is defined) | 6.5.7p4 | `intArith` (`shl`) |
| right shift of a negative value: implementation-defined, arithmetic | 6.5.7p5 | `intArith` |
| signed overflow: undefined; unsigned arithmetic modulo `2^N` | 6.5p5, 6.2.5p9 | `intArith`, `intUnary` |
| division and remainder by zero, `INT_MIN / -1` and `INT_MIN % -1` (in any signed type: the quotient is not representable): undefined | 6.5.5p5, p6 | `intArith`; a `%` the frontend folds is refused by the driver (`Driver/FoldedRem.lean`, *Known restrictions*) |
| `sizeof` of an integer type: its size, of type `size_t` (`unsigned long`) | 6.5.3.4p2, p5 | the frontend folds it to a constant |
| pointer arithmetic with an index of any integer type, scaled by the element size; undefined outside the array object | 6.5.6p8 | `Mem.PtrAdd` |
| compound assignment: the operation in the common type, converted back | 6.5.16.2p3 | `compoundAssign` (`convInt` twice) |
| `++`/`--`: as `+= 1`/`-= 1` | 6.5.3.1p2, 6.5.2.4p2 | `incDec` |

Each rule has its semantics tests (`VerifiedCC/C/SemTests*.lean`), and the
intake's end-to-end fixture `tests/intake/accept/ints.c` runs every
type through the compiler against gcc, and
`tests/intake/accept/signed-shl.c` the signed left shift (c17-137).

### Builtins (`Value.lean`, `bitBuiltin`, `Red.builtin`, milestone 4)

GCC's builtins are not C17; the semantics follows GCC's manual (*Other
Builtins*) for the ones in the slice.

The frontend (lean-c-frontend `LeanCFrontend/Elab/Body.lean`, `docs/AST.md`,
*Builtins*) gives each byte swap or bit count one operand, converted to
an exact parameter type, and an exact result type:

| Builtin | Operand converted to | Result type |
|---|---|---|
| `__builtin_bswap16` | `unsigned short` | `unsigned short` |
| `__builtin_bswap32` | `unsigned int` | `unsigned int` |
| `__builtin_bswap64` | `unsigned long` | `unsigned long` |
| `__builtin_clz`, `ctz`, `popcount` | `unsigned int` | `int` |
| `__builtin_clzl`, `ctzl`, `popcountl` | `unsigned long` | `int` |
| `__builtin_clzll`, `ctzll`, `popcountll` | `unsigned long long` | `int` |

`Typed` (`bitOperandOk`, `bitBuiltinOk`) checks less than these exact
types, only what the semantics and the lowering rely on. The operand
must be of an unsigned integer type, not `_Bool`, whose width is the
builtin's (16, 32 or 64). A byte swap's result type must be its
operand's, and a count's must be `int`. So `unsigned long long` would
pass for `__builtin_bswap64` and `unsigned long` for `clzll`, since they
have the same width. The semantics reads only the operand's value at the
builtin's width (`bitBuiltin`), so it does not depend on which of the
two types the operand has.

A byte swap or bit count is evaluated like a call (GCC documents them
as functions). Its operand's accesses are settled when it returns its
value (`Red.builtin`, `Footprint.settleCall`; C17 6.5.2.2p10, as for
`Step.retInternal`). So `x = __builtin_popcount(x++)` is defined and
stores `3` when `x` is `7`, as GCC gives (`builtin_return_settles` and
`assign_builtin_ok` in `SemTestsR1.lean`; `tests/intake/accept/builtins.c`).

GCC folds a byte swap or bit count of a constant to an integer constant
expression, so it can use one where C requires a constant expression,
such as an enumeration constant or a case label. lean-c-frontend folds
them the same way, and the intake sees only the folded constant
(`tests/intake/accept/builtin-const.c`). In the static initialiser of an
integer object one is still refused, before the intake, by lean-cc's scan
of the initialiser's tokens, which allows no identifier there. Operands that are
not evaluated are mostly accepted: `sizeof(__builtin_clz(0))` is
`sizeof(int)`, since `sizeof` does not evaluate its operand (C17
6.5.3.4p2), and a `_Generic` controlling expression is not evaluated
either (6.5.1.1p3) and contributes only its type. Neither evaluates an
increment in the builtin's operand (all in
`tests/intake/accept/builtins.c`). One more restriction applies there:
the driver refuses a `%` or `%=` whose node elaboration folded to a
constant or discarded (`Driver/FoldedRem.lean`, *Restrictions of the
supported domain*). An operand of `sizeof` and a `_Generic` controlling
expression are discarded, so `sizeof(__builtin_popcount(x % 2))`, or a
`_Generic` whose controlling expression contains a `%`, is refused. A
`%` that stays in the program but is not evaluated, as in
`0 && __builtin_popcount(7 % 3)`, is accepted.

| Builtin | Value | Where |
|---|---|---|
| `__builtin_bswap16/32/64(x)` | `x` with its 2, 4 or 8 bytes in reverse order, of the builtin's fixed parameter type (`unsigned short`, `unsigned int`, `unsigned long`) | `bitBuiltin`, `byteSwap` |
| `__builtin_clz`, `clzl`, `clzll` | the number of leading zero bits of the 32- or 64-bit operand, an `int`; undefined for `0` | `bitBuiltin` (`BitVec.clz`) |
| `__builtin_ctz`, `ctzl`, `ctzll` | the number of trailing zero bits, an `int`; undefined for `0` | `bitBuiltin` (`BitVec.ctz`) |
| `__builtin_popcount`, `popcountl`, `popcountll` | the number of one bits, an `int` | `bitBuiltin` (`BitVec.cpop`) |
| `__builtin_unreachable()` | none: reaching it is undefined | no `Red` rule, in `NodeInSlice` |
| `__builtin_trap()` | none: the program ends abnormally, a trap (`Beh.trap`) | `Step.trap`, to the state `trapped` |
| `__builtin_add_overflow(a, b, p)`, `sub`, `mul` | stores `a op b`, computed in infinite precision and wrapped into the type of `*p`, to `*p`; the value, a `_Bool`, is whether it did not fit | `Red.overflow`, `ovfOp`, `convInt`, `InRange` |

`clz` and `ctz` of zero, and `__builtin_unreachable()`, are undefined as
any redex of the slice with no step is (*Redex rules and undefined
behaviour*). `__builtin_expect(e, c)` (the value of `e`, converted to
`long`), `__builtin_constant_p(e)` and `offsetof` (`__builtin_offsetof`)
never reach the semantics: the frontend elaborates them to a conversion
and to constants. GCC's manual guarantees only that `__builtin_trap()`
makes the program terminate abnormally (it may also call `abort`, and the
instruction it uses is GCC's choice). The `ud2` and the resulting `SIGILL`
are not part of that guarantee: `ud2` is lean-cc's x86-64 lowering, and
`SIGILL` is what GCC happens to do on the test toolchain. Reaching it is
not undefined: it is the observable behaviour `Beh.trap tr` after the
trace so far. The refinement goes one way. A target trap (the open target
semantics' `trap`, which only `ud2` reaches, docs/TARGET-SEMANTICS.md)
requires a source trap after the same trace, unless the source can reach
UB or `envBad` after a prefix of that trace (`Beh.Improves`). A source
trap does not have to be matched: the target may stop earlier, for
example by exhausting its stack, which is a permitted fault.
`Step.trap` takes the step once the call is the whole of what is left to
evaluate at its position (it has no operands), unless an unsequenced
conflict makes the expression undefined first. `kidsOf` (`builtinKids`)
unfolds it, with no operands, so that `Step.trap` sees it.

`__builtin_memcpy(d, s, n)` (`Red.memcpy`; C17 7.24.2.1) copies the `n`
bytes at `s` to `d` as abstract bytes (`Mem.getBytes`, `Mem.setBytes`):
a pointer's fragments keep their provenance, an indeterminate byte stays
indeterminate, and nothing is exposed (`memcpy_copies`). Its value is
`d`, and the destination's other bytes are unchanged (`memcpy_partial`).
Both pointers must reach `n` bytes of a live object (`Mem.Resolve`, at
alignment 1; `memcpy_oob_ub`, `memcpy_src_oob_ub`). The destination must
be writable (6.7.3p6), and the ranges must not overlap (7.24.2.1p2;
`memcpy_overlap_ub`; `memcpy_adjacent_ok`, the destination just above
the source and just below it). A copy picks the block of an
ambiguous pointer, as an access does (`Mem.commit`). **A copy of 0
bytes** (`Red.memcpyZero`) accesses nothing: C17 7.24.1p2 still requires
valid pointers (`Mem.ZeroArg`), so a null or dangling pointer, or one
beyond just past an object, is undefined and a pointer just past an
object is not (`memcpy_zero_null_ub`, `memcpy_zero_beyond_ub`,
`memcpy_zero_past_ok`), but the memory is unchanged. An ambiguous
pointer is valid if either of its blocks makes it so, just past the
lower one or at the start of the upper one, and keeps both, by the
first-use rule (`docs/design/MEMORY-SPIKE.md`): it may be a destination
just past a writable object although the next object is read-only
(`memcpy_zero_amb_lo_ok`), and a later `p - 1` stays defined
(`memcpy_zero_keeps_amb`). The value is `d` with the operands
settled (`memcpy_zero_result`). The source must be valid too
(`memcpy_zero_null_src_ub`), and the destination writable: a pointer to
storage that cannot be modified is an invalid argument for the builtin's
`void *` destination (7.1.4p1), even when nothing is written
(`memcpy_zero_readonly_ub`). The check is of the block, so a
`const` member of a writable object passes it: `memcpy((void *)&s.x,
&src, 0)` for `struct { const int x; int y; } s` has a step, though
7.1.4p1 and 7.24.1p2 still ask for a destination in modifiable storage. A
nonempty copy checks only the block too (`Red.memcpy`,
`blkd.isWritable`), so `memcpy((void *)&s.x, &src, sizeof s.x)` changes
the `const` member, where 6.7.3p6 makes it undefined (the intake's
refusal of `const` members limits reachability, not the semantic
difference). <a id="c17-6"></a>*More defined than C17 (6.7.3p6): forbids* discarding the path of a nonempty copy into a `const` member of a writable object, or assuming the member unchanged across it (PR 3's `WritableAt` makes the structure case undefined; a union whose overlapping member is writable, `union { const int x; int y; } u` copied into through `(void *)&u.x`, still passes until decision 52 (whose designation, kept apart from a `void *` cast's widened bounds, judges it), though the expression names `u.x`, and a copy of the whole union whose writable witnesses come from an alternative other than the one last stored (`{ .x = 1 }` copied to through `&u`, or bits spread over alternatives) stays defined beyond it, until the semantics records the union's last-stored member, and so does a copy into a `const` flexible array element that lies within the structure's size, which also has an unqualified padding witness (a copy through `&s.a[0]` until decision 52; a copy of the whole structure through `&s` beyond it, a separate follow-up): PR 3 keeps #162's designation check for volatility only, and adds none for `const`). <a id="c17-7"></a>*More defined than C17 (7.1.4p1, 7.24.1p2): forbids* using a zero-length copy's `const`-member destination to discard the path (PR 3 keeps it for a pointer that may also designate a writable enclosing object, and decision 52's designated subobject makes it exact; docs/design/C17-PROFILE.md section 4.4). A nonempty copy picks the upper block of
each ambiguous operand (`memcpy_commits_amb`, with the two operands the
casts of two boundaries of three adjacent exposed objects,
`chain_casts`). Any
other copy is undefined, as the builtin is in the slice of the semantics
(`NodeInSlice`, `RedUB.placed`). The operands are unsequenced with each
other and settled when it returns (`memcpy_count_settled`; a count
that writes what a pointer operand reads is undefined,
`memcpy_count_conflict_ub`); the copy is a callee's accesses, as the
overflow builtins' store is (see above), so it is not in the value's
footprint. A copy of `n > 0` bytes from or to an object defined
`volatile` (`VolTouch`: by designation when the operand is `&e` or an
array `e`, through conversions to a pointer to the same type,
qualifiers aside (those of an array's elements too, `array_qual_designation`;
a compatible array of unknown length, `array_compat_designation`), or to
the corresponding signed or unsigned type (`signPointee`,
`sign_cast_designation`), to
`void *` or to a character pointer, and round trips through `void *` or
a character pointer, only, `addrObj`, `addrObj_conversions`,
`char_trip_designation`,
with `p + k`, `&p[k]` and `&*p` taken as what `p` points to, so `a + 0`,
`&a[0]` and `&(&a[0])[0]` as the array `a`, `memcpy_ptr_add_array`,
`memcpy_nested_element_array`; so a copy from `&u.i` beside a volatile `u.v` is defined,
`memcpy_member_not_volCopy`, and one of `s.a`'s bytes from `&s` meets no
volatile member of `s`, while one byte of `volatile int a[1]` meets `a`,
`memcpy_named_partial`, `memcpy_named_one_byte`; otherwise by the bytes,
`VolHit`) is undefined, whatever the operands' pointer types: the
rule judges the bytes the copy reads and writes, through a pointer
converted at the call or already a `void *` or `const void *`
(`RedUB.volCopy`, `memcpy_volatile_dst_ub`, reached from the call in
`memcpy_volatile_dst_wrong`, `memcpy_volatile_src_ub`): the
semantics models the copy as accesses to the bytes through non-volatile
`unsigned char` lvalues (C17 7.24.1p3 has each character interpreted as
`unsigned char`; it does not say how the library accesses them, so this
is the model's reading), which 6.7.3p6 makes undefined (*Volatile
accesses*). A copy of the ordinary bytes only is defined
(`memcpy_ordinary_part_not_volCopy`), and a copy of 0 bytes accesses
none, and steps (`memcpy_volatile_zero_ok`, `memcpy_volatile_zero_steps`).
Semantics tests: `VerifiedCC/C/SemTestsMemcpy.lean`. The compiler's slice
accepts `__builtin_memcpy` whose size is an integer literal (possibly
cast) or a `sizeof` from 0 to 4096 (`Slice.memcpyLen?`; other constant
expressions are refused), whose pointers are of slice types, and whose
value is discarded (`docs/design/SLICES.md`, *`__builtin_memcpy`*).

The varargs builtins (`va_start`, `va_end`, `va_copy`) and `va_arg`
have rules: *Variadic functions*. The object sizes and the overflow
predicates have rules of their own (*Object sizes, overflow predicates
and the checking functions*), and so do `__builtin_fabs` and
`__builtin_sqrt` (*Floating builtins*). `__builtin_complex` has a rule
too, `Red.builtinComplex` (*Complex types*): `kidsOf` unfolds it, so its
operands are evaluated, with the same conflict checks as any operator's;
the intake still refuses it, like every complex form (`Slice`,
`ExprNode.forbidden?`: `slice.complex`). The other builtins
(`__builtin_va_arg_pack`, the embedder's, and `__builtin_copysign`, the
roundings to an integral value and Clang's elementwise minimum and maximum,
lean-c-frontend#230, #195; the elementwise ones are nodes only with the
frontend's `Options.elementwiseBuiltins`, which the driver does not set,
so from the driver an undeclared use of one is the frontend's
`unsupported.builtin`, and a use of one the program declares as a
function is an ordinary call) are
outside the slice (`slice.builtin`), and outside the semantics
too: `kidsOf` does not unfold them, so their operands are not evaluated.
At the builtin's own position the execution is stuck, not undefined in an
operand (`unsupported_builtin_stuck`; for `copysign`, the roundings and the
elementwise builtins, `nodes_without_rule_stuck`). An operand of the
enclosing expression that is unsequenced with the builtin (C17 6.5p3) may
still be evaluated, and can be undefined: in
`__builtin_copysign(1.0, 1.0) + *(double *)0` the right operand's
indirection is (6.5.3.2p4). One sequenced after it is never reached: in
`(__builtin_copysign(1.0, 1.0), *(double *)0)` the comma's right operand
(6.5.17p2) is not, as `kidsOf` exposes only its left operand first. The same holds for a byte swap or bit
count at a width outside this slice's set (`bitWidthOk`: 16, 32 and 64
bits for a byte swap, 32 and 64 for a count), such as an AST node for a
128-bit byte swap, which the frontend never gives: `kidsOf` does not
unfold it and `NodeInSlice` excludes it, so it is stuck
(`bswap128_stuck`). 
The overflow-checking builtins follow GCC's manual (*Integer Overflow
Builtins*), for the untyped forms only (`__builtin_add_overflow`,
`__builtin_sub_overflow`, `__builtin_mul_overflow`; the frontend refuses
the typed forms such as `__builtin_sadd_overflow`). The frontend accepts
the `_p` forms, `__builtin_add_overflow_p` and the others; they have a
rule of their own (*Object sizes, overflow predicates and the checking
functions*), and the compiler's intake refuses them (`slice.builtin`).
The frontend promotes `a` and `b`, gives the call type `_Bool`, and
requires `p` to point to a non-`const` integer type other than `_Bool`
or an enumerated type. The operation is on the values of `a` and `b` as
mathematical integers (`ovfOp`). Its result, converted to the type of
`*p` modulo `2^N` (`convInt`), is stored to `*p`. The value is 1 if the
result is not representable in that type (`InRange`), else 0. The
operands are unsequenced with each other, like a call's arguments, and
are settled when the builtin returns (`Footprint.settleCall`, as for the bit
counts). Storing is undefined as any store is (`Mem.Store`: a null,
dead, misaligned or out-of-bounds pointer, or a read-only object;
`ovf_null_ub`, `ovf_readonly_ub`). A pointer to a `volatile` object is
outside the slice (`NodeInSlice`), so that redex is stuck
(`ovf_volatile_stuck`). C17 does not say how the builtin's store is
sequenced. This is our reading: the builtin is a function call, both in
the syntax and in GCC's manual, so its store is a callee's access. It is
indeterminately sequenced with every evaluation in the calling function
that is not otherwise sequenced before or after the call (C17
6.5.2.2p10), not unsequenced with them, and it is not in the value's
footprint. Its operands are evaluated before it, and an operation that
uses its value (an assignment of it, say) comes after it. So `x = __builtin_add_overflow(a, b, &x)` is defined, and the
assignment's store comes last (`ovf_assign_same_ok`). In
`*p + __builtin_add_overflow(a, b, p)`, both plug orders are allowed:
the read of `*p` may come before the store or after it, and neither
order is undefined (`ovf_both_orders`). Semantics tests:
`VerifiedCC/C/SemTestsOverflow.lean` (values at the 32- and 64-bit edges
and with operands of mixed signs, `ovf_values`; the steps, `ovf_add_step`
and `ovf_unsigned_step`). All three are in the
compiler's slice (`docs/design/SLICES.md`, *The overflow-checking
builtins*).

Semantics tests: `VerifiedCC/C/SemTests.lean`
(*Byte swaps and bit counts*); end to end, `tests/intake/accept/builtins.c`
and `tests/intake/accept/trap.c`, which prints where it is before it
traps. tests/run.sh checks from the wait status that lean-cc's programs
die by `SIGILL`, and that gcc's terminates abnormally (by any signal,
since GCC may call `abort`), each after the same output.

### Object sizes, overflow predicates and the checking functions (`Builtins.lean`, `Red.objectSize`, `Red.overflowP`, `Contract.chk`)

This part (builtins2) gives a semantics to `__builtin_object_size` and
`__builtin_dynamic_object_size`, to the overflow predicates, and to
`__builtin_fabs` and `__builtin_sqrt` (under *Floating point*, *Floating
builtins*), and the contract shape of the checking functions. It leaves
without a rule the varargs builtins, `__builtin_va_arg_pack` and
`__builtin_va_arg_pack_len`, and the embedder's builtins
(`__builtin_complex` has its own rule, `Red.builtinComplex`, under
*Complex types*). The intake still refuses all of these (`Frontend/Slice`:
`slice.builtin` for the object sizes and the overflow predicates,
`slice.expr` for `fabs` and `sqrt`), so no compiled program reaches the
new rules yet. Semantics tests:
`VerifiedCC/C/SemTestsBuiltins2.lean`.

**`__builtin_object_size(p, type)` and `__builtin_dynamic_object_size(p,
type)`** (`Builtin.objectSize type dynamic`). GCC's manual (*Object Size
Checking*) specifies the value as an upper bound (`type` 0 and 1) or a
lower bound (2 and 3) on the number of bytes from `p` to the end of the
object it points to. `type & 1` selects the closest enclosing subobject
instead of the whole object (types 1 and 3), and `type & 2` selects the
lower bound instead of the upper one (types 2 and 3). Where
the object is not determined at compile time, the value is the "unknown"
answer: `(size_t)-1` for `type` 0 and 1, and `(size_t)0` for 2 and 3. The
dynamic form may also compute the size at run time. The same rule holds
for both.

- **Model choice: the answer is always the unknown one** (`objSizeUnknown`).
  It is a correct answer. GCC's manual gives the remaining byte count only
  for the objects `p` can point to that are known at compile time, and the
  unknown answer otherwise. What is known at compile time is the
  implementation's choice, and GCC's own answer depends on its analysis
  and the optimisation level.
- **This is a deliberate difference in observable results from GCC.** Even
  at `-O0`, GCC folds `__builtin_object_size(a + 2, 0)` for a local
  `char a[8]` to 6. This semantics, and a compiler that conforms to it,
  gives `(size_t)-1`. A program whose output depends on the answer
  therefore prints something different when GCC compiles it. That
  folding is an optimisation of GCC's, not a constant expression of C: see
  the last item. The
  frontend's interpreter answers the same way (lean-c-frontend
  `docs/AST.md`, *Builtins*).
- **The answer is deterministic.** A program's behaviour can depend on
  the answer, as in `if (__builtin_object_size(p, 0) < 4)`. The semantics
  therefore does not leave it as a choice among the answers GCC could
  give: it fixes the unknown answer, and a compiler conforming to this
  semantics must give exactly that one.
- **The operand is not evaluated.** GCC's manual says that `p`'s side
  effects are not evaluated, and the frontend gives the node one operand
  that it does not evaluate. `kidsOf` does not unfold the node.
  `Red.objectSize` steps the source node as a whole to the value, with no
  access in its footprint and the memory unchanged, as `Red.sizeofType`
  does (C17 6.5.3.4p2). So `__builtin_object_size(p++, 0)` leaves `p`
  unchanged, and `__builtin_object_size(*(int **)0, 0)` is defined.
- **Refused: an object of incomplete type named only in an operand
  that is not evaluated.** At the linking boundary the operand still
  refers to the symbols it names (`nodeRefs`), as does an effect-free
  witness `c` of an overflow predicate. So their declarations are
  symbols of the program, and declarations in different units are
  checked for compatibility (C17 6.2.7p2, `Linked.WF`). GCC emits no
  reference for them. With `struct S; extern struct S s;` and `s` named
  only in `__builtin_object_size(&s, 0)`, the program has no initial
  state (`Linked.WF.objTypes`), and is outside the semantics
  (`frontend_unevaluated_refs`). Separating the declarations that are
  checked from the symbols that get storage would model it. That is
  not done for this corner.
- The value has the node's type, `size_t` (`unsigned long`).
  `(size_t)-1` is `convInt` of `-1` into it, `2^64 - 1`. The frontend
  gives only `type` 0 to 3. A node with another `type` has no rule and is
  stuck.
- The call is not an integer constant expression (C17 6.6), for GCC or
  the frontend: it cannot appear where a constant is required, such as a
  case label, the bound of an array that is not a variable length array,
  or a static initialiser. At block scope it may still be the bound of a
  variable length array (`int a[__builtin_object_size(p, 2) + 1];`, C17
  6.7.6.2p4), a run-time bound that is evaluated as any other. GCC's
  folding of it is an optimisation of a run-time value, and the frontend
  never folds it.

**`__builtin_add_overflow_p(a, b, c)`, `sub` and `mul`** (`Builtin.overflowP
op signed width`; GCC's manual, *Integer Overflow Builtins*). The value is
a `_Bool`: 1 if the infinitely precise `a op b` (`ovfOp`) does not fit the
range, and 0 if it does. The range is the signed or unsigned range of
`width` bits (`FitsBits`), which the frontend takes from the type of `c`,
or from the width of its bit-field. Nothing is stored.

- `a` and `b` are evaluated, unsequenced with each other as a call's
  arguments are. A conflict between them is undefined (C17 6.5p2,
  `NoConflict`). Their accesses are settled when the builtin returns
  (6.5.2.2p10), as for the other builtins.
- GCC does not evaluate the value of `c`. When `c` has no side effect
  (`Expr.effectFree`), the frontend says that it is not evaluated at all,
  and `builtinKids` unfolds only `a` and `b`.
- **Refused: a `c` with a side effect** (`__builtin_add_overflow_p(a, b,
  i++)`). GCC evaluates its side effects but not its value, and the
  frontend lets a consumer read the value or not. The semantics does not
  model a side-effect-only evaluation. `builtinKids` gives none, so the
  node does not unfold, and an execution that reaches it is stuck (not
  undefined). This is outside the semantics.
- The redex with both operands evaluated is in `NodeInSlice`. Operands
  that are not integers, which the frontend never gives, are undefined.
- An overflow predicate is an integer constant expression when `a` and
  `b` are. The witness `c` need not be one: only its type is used, so
  the frontend requires it to be effect-free, and it may name a
  variable (`int y = __builtin_add_overflow_p(2147483647, 1, x);` with
  `x` a variable folds to 1, `frontend_overflow_p_witness`). The
  frontend folds it where C requires a constant, and
  in a static scalar initialiser
  (`static int x = __builtin_add_overflow_p(1, 2, 0);`), which it gives
  as an integer constant (`staticScalar`): no `overflowP` node is left
  there for `RedStar` to evaluate. `Red.overflowP` is the rule for the
  nodes the frontend keeps, in run-time expressions.

**The checking functions** `__memcpy_chk`, `__memmove_chk`,
`__mempcpy_chk`, `__memset_chk`, `__strcpy_chk`, `__stpcpy_chk`,
`__strcat_chk`, `__strncpy_chk`, `__stpncpy_chk`, `__strncat_chk`,
`__sprintf_chk`, `__vsprintf_chk`, `__snprintf_chk`, `__vsnprintf_chk`,
`__printf_chk` and `__vprintf_chk`.

- **They are ordinary calls of functions of the environment.** The
  frontend makes `__builtin___memcpy_chk(d, s, n, os)` a `call` of the
  function `__memcpy_chk`, with GCC's prototype (`Ast.chkBuiltinType`),
  as GCC emits when it does not expand the builtin. The semantics gives
  them no rule of their own. A call is an `extCall` event, and its
  contract is part of the environment (*External contracts*), when the
  external-call ABI covers its arguments. A `double` or `float` variadic
  argument, as in `__builtin___printf_chk(0, "%f", 1.0)`, is covered: it
  is passed as an SSE value (`ToAbi`, `AbiVal.sse`). A `long double`
  argument is not (`noAbiTy`). Such a call is outside the semantics, as
  any external call with an argument of that type is (`FltCallOut`,
  *Floating point*). `FltCallOut` still requires the contract's
  precondition: a call that meets it is stuck, and its responses are
  never consulted, while one that does not is undefined (`Step.callUB`).
  The compiler's intake has restrictions of its own on floating types,
  separate from these.
- **The contract shape** is `Contract.chk c k ty`, built from the contract
  `c` of the unchecked function (`memcpy`, ...), the description `k` of
  the check (`chkSpec?`), and the prototype `ty` with the unit whose
  tables it is read in (`Contract.type`). `ChkSpec.baseArgs`
  gives the unchecked function's arguments: the call's arguments without
  `os`, and without `flag` for the formatted output functions.
- **A check decided by an argument fires exactly when `os` is smaller
  than that argument.**
  - For `memcpy`, `memmove`, `mempcpy` and `memset`, the bytes needed are
    the length argument `n`: the function writes `n` bytes (C17
    7.24.2.1p2, 7.24.2.2p2, 7.24.6.1p2).
  - For `strncpy` and `stpncpy` they are also `n`, since the function
    always writes `n` bytes (7.24.2.4p2-3).
  - For `snprintf` and `vsnprintf` the check compares the caller's limit
    `n`, which bounds what the function may write (7.21.6.5p2,
    7.21.6.12p2), with `os`, not the bytes it would actually write. So
    it fires even when the output would fit: `__snprintf_chk(buf, 8, 0,
    4, "")` aborts, although `snprintf` would write only the null
    character.
  - For these functions (`ChkNeed.arg`), when `os < n` (`Fires`), the
    call is defined whatever the unchecked function requires. Its only
    permitted response is an abort after output alone (`ChkAbort`: the
    diagnostic, whose text and stream are the library's; no memory is
    read or written). It may not diverge (`Contract.diverge`). This
    constrains the responses only: as for any pending external call, the
    environment may also stay idle forever (`Step.envIdle`), which is
    not a response, so a trace that is silent after the call remains
    possible. When `os ≥ n`, the size check
    does not fire, and the call has the unchecked function's
    precondition and responses. For `snprintf` and `vsnprintf` the flag
    check is separate: with a nonzero `flag` the call may still abort
    late (`MayFire`, below), so it is the unchecked call only when `flag`
    is 0 as well.
- **Model choice: a check decided by memory is not credited.** For
  `strcpy`, `stpcpy`, `strcat`, `strncat`, `sprintf` and `vsprintf`, the
  bytes needed depend on the contents of memory: the lengths of strings,
  or of the formatted output (`ChkNeed.content`, `ChkNeed.zeroFirst`). A
  contract does not see the memory when it judges a response.
  - `strcat`, `strncat`, `sprintf` and `vsprintf` (`ChkNeed.zeroFirst`):
    glibc's checking functions refuse an `os` of 0 before they read
    either string or the format, even for `strncat` with `n` 0. This is
    the library's order of work, not a consequence of a write: a
    successful `strncat` with `n` 0 may leave the destination's
    terminator as it is. But an object of size 0 can hold neither the
    string appended to nor `sprintf`'s terminating null character (C17
    7.24.3.1p2, 7.24.3.2p2, 7.21.6.6p2, 7.21.6.13p2). For these
    functions an `os` of 0 is decided by the argument: the check fires
    (`Fires`), the call is defined, and its only response is an early
    abort, as for `os < n` above (`chk_content_zero`, `chk_strcat_zero`).
  - `strcpy` and `stpcpy` (`ChkNeed.content`): glibc's `__strcpy_chk`
    takes the length of the source before it compares. For them, an
    `os` of 0 is treated as any other known size: the precondition is
    the unchecked function's, and the abort may come late
    (`chk_content_zero`).
  - Otherwise the precondition is the unchecked function's, so a call whose
    destination is too small is undefined if the unchecked call is.
  - The environment may respond as the unchecked function does. When
    `os` is known (not `(size_t)-1`), it may instead abort (`MayFire`).
    Such a check may fire after work has started, so the abort may carry
    any of the environment's operations, also writes to the destination
    (`ChkLate`). The operations must still be valid ones of the
    environment (`Mem.EnvOps`).
  - **Model choice: the work is carried on the abort.** A late abort is
    one response, `.abort ops`, not `envStep` responses followed by an
    abort. A contract judges each response on the trace so far and does
    not record a commitment to abort, so an `envStep` allowed only
    because the check may fire could be followed by a return the
    unchecked function allows, a behaviour the library does not have.
    `envStep` responses that the unchecked function's contract allows
    stay allowed, and a late abort may follow them.
  - This is weaker than the library's exact check, but it is sound for
    it.
- **Model choice: a nonzero `flag` may abort.** `flag` is passed on
  unchanged and may ask for implementation-specific further checks
  (GCC's manual: "such as handling `%n` differently"). With a nonzero
  `flag`, the environment may also abort late, as for a check decided by
  memory (`ChkLate`). An example is glibc's rejection of `%n` in a
  writable format string, after earlier output. A `flag` of 0 turns off
  this further check only. The size check stays (`os < n` still fires
  for `snprintf`), and so does the late abort of a check decided by
  memory with a known `os`.
- **The unchecked function's contract sees a consistent trace.** The trace
  that a contract is given contains the call of the checking function
  (`.extCall "__memcpy_chk"` with four arguments). `Contract.chk` passes
  the unchecked function's contract the trace and the call's history
  with every call of a checking function replaced by the call of its
  unchecked function, on its own arguments (`chkProjLog`, `chk_proj`).
  So a `memcpy` contract that reads the call it answers finds a `memcpy`
  call.
- **With the unknown size the check never fires.** GCC's manual says that
  a call whose `os` is `(size_t)-1` is replaced by the unchecked
  function. With `os = (size_t)-1` and `flag` 0, `Contract.chk` is the
  unchecked function's contract on `baseArgs`: its precondition, its
  responses and its divergence, on the projected trace
  (`chk_unknown_never_fires`). Every needed size is a `size_t` value, at
  most `(size_t)-1`, so the check `os < n` never fires. The equivalence
  needs both conditions:
  - `os` must be the `(size_t)-1` sentinel. `__builtin_object_size` gives
    it for types 0 and 1, which glibc's wrappers use. Types 2 and 3 answer
    0, and an `os` of 0 makes every nonempty copy fire.
  - `flag` must be 0. At `_FORTIFY_SOURCE=2` glibc passes `flag` 1 to the
    formatted output wrappers, and those calls may still abort
    (`MayFire`) with the unknown size.
  
  So the environment may answer a program fortified at level 1 as it
  answers the unfortified program, and one fortified at level 2 likewise
  except for the further checks of the formatted output functions. The
  equivalence is of the contracts, on the projected trace (`chkProjLog`).
  The program's own trace still differs: its event is
  `.extCall "__memcpy_chk"` with the extra arguments, not
  `.extCall "memcpy"`.
- **Model choice: a response is judged by its effect.** When glibc's
  `__sprintf_chk` or `__vsprintf_chk` does not abort, it first stores
  `s[0] = '\0'`, which plain `sprintf` does not, and then formats. The
  checked contract allows the unchecked function's responses only. The
  store is within one response, whose operations are the call's effect
  on shared memory, and it is overwritten by the output's first byte or
  by its terminating null character. So the response that reports the
  net effect, which the unchecked contract allows, describes the same
  behaviour, and an environment reports that one.
- **Refused: `__builtin_va_arg_pack()`** as the last argument of a
  checking call (`Frontend/Slice`: `slice.builtin`). It is meaningful
  only in an inline-only definition that is inlined. A consumer may
  always call the external definition instead (lean-c-frontend
  `docs/AST.md`), so the semantics does not model it, and the same holds
  for `__builtin_va_arg_pack_len()`. Neither has a rule: `kidsOf` does
  not unfold them.

**Builtins that the frontend resolves or refuses** (checked against the
pinned frontend in `SemTestsBuiltins2.lean`, `frontend_*`):

- `__builtin_expect(e, c)` is `e` converted to `long`. `e` is evaluated,
  and the hint `c` is not part of the program. The conversion keeps no sequencing
  boundary for `e`. *Less defined than GCC's builtins read as callees
  (C17 6.5.2.2p10, 6.5.16p3): not yet kept out* (*The decision-72
  refusals*, *Not yet kept out*; issue #358).
- `__builtin_constant_p(e)` is an integer constant: 1 for an operand the
  frontend folds to a constant, and 0 otherwise, also for `x++`, whose
  side effect is not evaluated. GCC may answer 1 for more operands after
  optimisation. 0 is the answer its manual permits whenever it cannot
  show that the operand is constant, so the frontend's answer is a
  correct one.
- `__builtin_assume_aligned` and `__builtin_prefetch` are rejected by the
  frontend (`unsupported.builtin`), so they have no node and no rule
  here. When the frontend adds them, the intended meanings are as
  follows. `__builtin_assume_aligned(p, a)` is `p`, and undefined when
  `p` is not aligned to `a` (GCC's manual: the compiler may assume it).
  The three-argument form `__builtin_assume_aligned(p, a, off)` assumes
  instead that `(char *)p - off` is aligned to `a` (`p` itself need not
  be), and is undefined when that does not hold. `__builtin_prefetch(p,
  ...)` evaluates its operands and has no other effect.
- The frontend has no volatile helper builtins. Its builtins declared by
  the embedder (`Builtin.embedder`) have no meaning known to the
  frontend, and stay refused.

## Structures and unions (`Value.lean`, `Red.member`, milestone 4)

The layout is the frontend's: each unit carries a composite table
(lean-c-frontend `docs/AST.md`, *The composite table*), one entry per
structure or union type with its size, alignment, completeness and
members (name, type, byte offset, bit-field data), computed under the
System V x86-64 rules; composite types name their entry by index. The
semantics never recomputes a layout: `compSize`, `compAlign`,
`memberOf`, and `objSize`/`objAlign` (an object of scalar, structure or
union type, or a fixed array of any of these, arrays included: *Arrays
of arrays*) read the table of
the unit the code belongs to (`Linked.comps`, the activation's unit). The
old `sizeOf`/`alignOf` are kept for the scalar types and their
one-dimensional arrays (`objSize` agrees with them where they have a
result, `Proof.CStep.objSize_of_sizeOf`); for an array of arrays they
have none (`int [2][3]`), so only `objSize`/`objAlign` give its layout.

| Rule | Clause | Where |
|---|---|---|
| members of a structure at increasing offsets, of a union at offset 0; size and alignment with padding (System V) | 6.7.2.1p15–p17, 6.2.8 | the frontend's table (`compSize`, `memberOf`) |
| `e.f` and `p->f` (the frontend's `(*p).f`): the member's designator, at the entry's offset within the object designated by `e` | 6.5.2.3p3, p4 | `Red.member` |
| the member found by pointer arithmetic within the object: undefined if `e` designates no live object (null or dangling `p`), or no whole structure (the entry's size does not fit from `e`'s address, as for `p` one past the end of an array of structures, even for `&p->f` with `f` at offset 0), or the member lies beyond its end | 6.5.2.3p4, 6.5.6p8 | `Red.member` (`Mem.PtrAdd`, twice) |
| an ambiguous `e` (TS 6010: an integer converted to a pointer that is both one past the end of one object and the start of the next) is committed to the object after it: the access is defined only if a whole structure fits there from its address (one past the end of the object before holds none), and commits by the structure's size (`Mem.commitAdd`), so also for a member at offset 0 (the member's offset is at most that size, 6.7.2.1p15, p16), and `&p->f - 1` cannot reach back into the object before it (`member_amb_ok`, `member_amb_sub_ub`). Without the member access, `p - 1` may pick the object before, when one `struct` fits in it (`Mem.PtrAdd.ambDown`, `amb_sub_ok`) | 6.5.2.3p4, 6.5.6p8 | `Red.member` |
| the member's lvalue has the member's type; reading and writing it are the scalar accesses (`Mem.Load`, `Mem.Store`) | 6.5.2.3p3, 6.3.2.1p2 | the `lvalue` conversion, `assign` |
| arrays of structures: elements `objSize` apart | 6.2.5p20, 6.5.2.1p2 | `objSize`, `arrayExtent`, `Mem.PtrAdd` |
| a store to a member leaves the other bytes (padding, other members) as they were | 6.2.6.1p6, p7 | `Mem.Store` (a store changes only the member's bytes) |
| union type punning: a member read reinterprets the bytes last stored through another member | 6.5.2.3p3 (footnote 97), 6.2.6.1 | byte semantics (*Bytes*) |
| initialisers: a store into a member of a member of an element, by the path of the frontend's step | 6.7.9p17–p20 | `subobject` (elements and members, recursively) |
| zero initialisation of a structure, union or array of them: every byte zero, padding included | 6.7.9p10, p21 | `Step.initZero` with `objSize` |
| initialisation of an automatic structure, union or array of them: every byte zero first, then the frontend's steps | 6.7.9p21, 6.2.6.1p6, p7 | `Step.initAgg` (*Padding*) |
| a local array of at least 16 bytes: aligned to 16 | System V AMD64 ABI §3.1.2 | `localAlign` in `AllocLocals` |
| a static initialiser: the frontend's flattened items, padding zero | 6.7.9p10 | `initBytes` (*The startup state*) |
| `sizeof`, `_Alignof` and `offsetof`: integer constants | 6.5.3.4, 6.5.3.4p3, 7.19p3 | the frontend folds them |

**Padding.** A member store writes only the member's bytes, so the
padding keeps whatever it held (6.2.6.1p6 lets it take unspecified
values; keeping them is one choice of those values, and the compiler's
stores, which are those of the member's width, make the same one). <a id="c17-9"></a>*More defined than C17 (6.2.6.1p6, p7): forbids* a store wider than the member that changes the padding next to it, or the bytes of a union beyond the stored member, when a character read can observe them. A
static object's padding is zero (6.7.9p10 for the bytes no initialiser
names; for an explicitly initialised object C leaves them unspecified,
and the frontend's items, which the compiler emits too, give zero), and
a zero initialisation step zeroes the whole subobject, padding included.
The bytes of a union beyond its initialised member, and those of an
unnamed bit-field (6.7.9p9: indeterminate), are zero in the startup
image too: more defined than C, a choice the compiler makes as well. <a id="c17-10"></a>*More defined than C17 (6.7.9p9, 6.7.9p10, 6.2.6.1p6): forbids* emitting other values for those bytes, or folding a character read of one (byte 1 of a static `struct { char tag; int value; } s = { 1, 2 };`, explicitly initialised, say; an implicitly initialised one already has zero padding under 6.7.9p10) to a value other than zero.
An automatic object of structure or union type (or an array of them)
with an initialiser list is zeroed whole before the initialiser's steps
run (`Step.initAgg`; the lowering emits the same zero step first,
`C.initPre`, as a loop of stores, `Lower.zeroLoop`; the lowering has
only initialiser lists, the intake refusing a structure-valued
initialiser; a whole-object initialiser `struct s l = e;` is not zeroed
first, `wholeInit`), each time its
declaration is reached, so a loop body entered again (`while`, `do`,
`for`, after `continue` too) zeroes it again (6.8p3): its padding and, for a union, the bytes of the other
members than the initialised one take unspecified values (6.2.6.1p6,
p7), not indeterminate ones, and zero is the value chosen, so a read of
another member of an initialised union (`union u v = { .c = 1 }; v.i`)
is defined, as C17 has it (`union_init_zeroes`). The zeroing also covers the members the initialiser then stores, so an initialiser reading its own object reads zero: in `struct S { int x; } s = { s.x + 1 };` it reads 0 and stores 1, where C17 supplies no prior zero for `x`. <a id="c17-11"></a>*More defined than C17 (6.7.9p10, p23): forbids* leaving out the zero write to an explicitly initialised member when an initialiser can observe it. On main, that covers a first entry only. A backward `goto` within the block that reaches the declaration again does not end the object's lifetime (6.2.4p6), so C17 reads the previous value there (`struct S s = { again ? s.x + 1 : 41 };` reads 41 and stores 42), where the prefill would read 0 and store 1: a mismatch on defined input, not a refinement. The same holds for a first run after a jump past the declaration and a store into the object (`goto set; init: ; struct S { int x; } s = { s.x }; return s.x; set: s.x = 42; goto init;` returns 42 in C17, 6.8p3, and 0 here). *Less defined than C17 (6.2.4p6, 6.8p3): kept out by* `slice.goto-reinit` (tests/intake/reject/goto-reinit.c) and `slice.jump-init` (tests/intake/reject/goto.c). The PR 3 prefill change of docs/design/C17-PROFILE.md removes it, keeping determinate bytes on re-entry; it still zeroes bytes C17 leaves indeterminate there (6.2.4p6, 6.7.9p10), which this entry then also covers. <a id="c17-12"></a>*More defined than C17 (6.2.6.1p6, p7): forbids* leaving out the zero stores to an initialised automatic aggregate's padding and to a union's bytes beyond its initialised member, when a later byte read can observe them, for the bytes whose observed value the prefill determines (padding inside a member written by a whole-value step, `Step.initAggV` with `PadStore` in `struct Outer { struct S s; } o = { .s = seed };`, may hold any value), and the zeroing of an omitted union subobject's whole representation by its implicit zero step (`Step.initZero`: in `struct Outer { int tag; union { unsigned char c; unsigned char bytes[2]; } u; } o = { (o.u.bytes[1] = 42, 1) };` it overwrites the 42, which 6.2.6.1p7 lets the byte beyond `c` keep; the intake's refusal of that initialiser limits reachability, not the semantic cost). An automatic object
of structure or union type (or an array of them) without an initialiser
is outside the intake (`Slice.checkCompInit`). In the semantics,
reaching its declaration runs the frontend's initialisation with no
steps (`struct S s;` is `.init x #[]`), which has two alternatives:
`Step.initIndet` makes every byte indeterminate, as C17 6.7.9p10 has it,
and `Step.initAgg` zeroes the object, more defined than C (*Known
imprecisions*). <a id="c17-13"></a>*More defined than C17 (6.7.9p10): forbids no optimisation* (`Step.initIndet` stays an alternative, so a compiler may leave the bytes as they are; `Step.initAgg` only adds behaviours). Through the first, and after a jump past the declaration
(the bytes as allocated), its bytes are indeterminate, and member stores
write only the member's bytes (`Mem.Store`), so its padding stays
indeterminate: a character-typed load of it (through a union of a
`struct s *` and an `unsigned char *`, say) yields `.undef`
(`Mem.Decode.indet`), which a copy carries, and a use that needs its
value (an integer promotion of the byte read) is undefined, where C17
6.2.6.1p6 makes the value unspecified; so is a read of a union's other member
after a store to
a shorter one (6.2.6.1p7). Nothing else leaves an object's padding
indeterminate in the intake: static objects are zero, whole-object
assignment, copies, arguments and results are outside the step, and the
intake refuses a jump past an initialiser (`slice.jump-init`, which C17
permits, leaving the object indeterminate, 6.2.4p6, 6.8p3; 6.8.4.2 and
6.8.6.1 constrain only jumps into a variably modified object's scope; a
block entered again runs its initialisers again). *Less defined than C17 (6.2.6.1p6, p7): kept out by* `slice.init` (`Slice.checkCompInit`; tests/intake/reject/struct-uninit-padding.c, struct-union-uninit.c, `comp_init`) and `slice.jump-init` (tests/intake/reject/goto.c). An uninitialised scalar
(an `unsigned char` buffer, say) is still indeterminate and its read
undefined, the semantics' general choice (*Bytes and the uninitialised-read rule*).

**Pointer arithmetic within a structure.** As for arrays (*Pointer
operations*), pointer arithmetic and comparisons are bounded by the
complete object (the block), not by the member: `&s.a[0] + 3` may reach
the next member. 6.5.6p8 bounds an element pointer by its array, so this
is more defined than C, which only restricts the compiler. <a id="c17-14"></a>*More defined than C17 (6.5.6p8, J.2): forbids* field-sensitive alias analysis (`s.a[i]` does not alias `s.b`), treating as unreachable the formation of a pointer past a member array's bounds without an access (`s.a + 3` evaluated and discarded for `struct { int a[2], b[2]; } s` has a step under `Red.ptrAdd` and `Mem.PtrAdd.blk`), treating as unreachable the subtraction of pointers to distinct members (`&s.b - &s.a` for `struct { int a, b; } s`, defined by `Red.ptrDiff` and `Mem.SameObj.blk` as both are in one block, where 6.5.6p9 asks for one array), treating as unreachable a relational comparison of pointers into different member arrays (`&s.a[0] < &s.b[0]` for `struct { int a[2], b[2]; } s` steps under `Red.ptrRel` and `Mem.SameObj.blk`, where 6.5.8p5 orders only members of one structure and elements of one array), and using a subobject's size (what `__builtin_object_size(p, 1)` reports; the intake refuses the builtin) as a bound on later accesses, which decision 52's subobject provenance will allow.

**Writability.** A structure with a `const` member is a writable object
(`objKind`: only a `const`-qualified object type is read-only, 6.7.3p6),
which would make a store to the `const` member through a pointer
(`*(int *)&s.k = 1`, undefined by 6.7.3p6) defined. Such structures and
unions, with a `const` member at any depth, are therefore outside the
intake (`Slice.memberOk`), until the semantics tracks `const` per
member. <a id="c17-15"></a>*More defined than C17 (6.7.3p6): forbids* assuming that a `const` member keeps its value across a store through a pointer to the enclosing object (no compiled program pays it: the intake refuses such members; the typed blocks of docs/design/C17-PROFILE.md make the store undefined, except where overlapping union alternatives supply a writable witness for each bit written, or into a flexible array element within the structure's size, as for a copy (*Builtins*); decision 52 makes a store through a member pointer, `&s.a[0]` included, exact (its designation, not a cast's widened bounds, judging the qualifiers), a byte write over a whole union with writable witnesses from an alternative other than the one last stored waits for a record of the union's last-stored member, and a byte write through the whole structure over the flexible element's bytes for a separate follow-up; a typed whole-object assignment to either is already a constraint violation, 6.3.2.1p1, 6.5.16p2).

**Alignment checks.** The checked branch of `Conv.ptrToPtr` (a
pointer-to-pointer conversion not from `void *` and not one that only
adds qualifiers, *Alignment*) to a pointer to a structure or union, or
to an array (of arrays) of them, checks the structure's or union's
alignment from the unit's composite table (`Conv` takes the unit's
program; `ptrAlign`, `rowAlign`; SemTestsConvAlign `struct_conv_ub`,
`union_conv_ub`, `struct_arr_conv_ub`, `red_struct_conv_ub`), as
6.3.2.3p7 asks; for a pointer to an incomplete structure or union the
natural alignment is 1, so it asks only the alignment the frontend keeps
on the pointee type (`Quals.align`, none for a plain `struct opaque *`:
`incomplete_conv_ok`, below). An identity cast
(`Conv.castPtr`), a null pointer constant's conversion and an implicit
qualifier-only conversion at a comparison (`Red.convQualImplicit`)
check none, as for every pointer type. `Red.member` checks none of the
structure (only that it fits in a live object from the pointer): a
use of the member checks the alignment of what it uses, at the address
it is at (`Mem.Aligned`): a scalar load or store its type's (`accessOf`,
the scalar type's alignment, not a GNU `aligned` typedef's kept
`Quals.align`), a whole-aggregate one the aggregate's (`objAlign`), a
bit-field none (`BFAt` resolves the enclosing extent at alignment 1;
C17 6.7.2.1p11 leaves the storage unit's alignment unspecified;
*Bit-fields*), and an array
member's decay the array's (`decayExtent`, `rowAlign`: for `struct S {
int a[2]; }`, `(void)(p->a)` at an address 2 modulo 4 is undefined). A
misaligned structure pointer that reaches a member access without a
checked conversion (from `void *`, from an integer, from reinterpreted
bytes, or from the environment) is therefore not undefined by itself:
its access is undefined for misalignment only if the selected member's
address is misaligned for the member's type (and, as any access, if the
object is dead or too small). Such pointers arise in the semantics
(the intake refuses this route, `slice.ptr-bytes`): a union of a
`struct s *` and an `unsigned long` can expose an object's address,
change the integer's bytes, and read the pointer back, and a `char`
member at offset 0 can then be read through it whatever its alignment. This is
more defined than C (the pointer there comes from reinterpreted bytes or
from an integer, 6.3.2.3p5, as `(struct s *)((uintptr_t)buf + 1)` for an
exposed, large enough `char buf[16]`, a misaligned address inside a live
block, which `Mem.IntToPtr` resolves to it, so that, of the model's
checks, only the missing aggregate-alignment one is at issue (C17
6.5.2.3p4 asks a structure object there too, which a `char` buffer does
not supply); a conversion by the checked
branch of `Conv.ptrToPtr` that yields a misaligned one is p7's case,
checked above (6.3.2.3p7); a conversion from `void *` is not checked
(*Alignment*, `c17-4`: a suitably aligned result meets 6.3.2.3p7's
alignment condition in C17 too, whatever the value's history (for a
valid operand: a pointer to a dead object is indeterminate, 6.2.4p2); a misaligned one, a genuine
round trip of a misaligned pointer to the type included, is undefined
in C17 by 6.3.2.3p7, and the model, which gives the equal pointer of
6.3.2.3p1, is more defined there);
for every route, `Red.member` checks the designator and its extent, not
the structure's alignment, and only a later use of the member checks an
alignment, that of what it uses (an access, or an array member's decay;
`&p->x` makes none), so the missing
aggregate check is also at the `->`, which designates a structure through a pointer that is not validly aligned for it, 6.5.2.3p4 and 6.5.3.2p4 with its footnote). <a id="c17-16"></a>*More defined than C17 (6.3.2.3p7, 6.5.2.3p4, 6.5.3.2p4): forbids* using the enclosing structure's alignment, rather than the accessed member's, at an access through a member (widening or merging accesses to a `char` member to the structure's alignment, say).

**Incomplete pointees.** A conversion to a pointer to an incomplete
structure or union type (`struct opaque *`, whose entry in the unit's
table is incomplete: the unit never completes the tag, C17 6.7.2.3p4; a
tag completed later in the same unit has a complete entry, as the table
is the whole unit's) has natural alignment 1 (the unit has no layout of
the type, C17 6.2.5p1), so `ptrAlign` asks only the alignment the
frontend keeps on the pointee type (`Quals.align`, at least 16 when it
is 16: an AST case only, as the pinned frontend refuses an `aligned`
typedef of an incomplete type, `unsupported.attribute`), and for a plain
`struct opaque *` nothing: `(struct opaque *)((char *)&x + 1)`
converts here (SemTestsConvAlign `incomplete_conv_ok`). C17 6.3.2.3p7
judges the conversion by the referenced type's alignment, which the
type's completion in another unit (compatible by 6.2.7p1) may make
stricter; the semantics judges the unit as it sees the type. The intake
admits such conversions from a pointer read from an object (`char *p =
(char *)&x + 1; return (struct opaque *)p;`: `Slice.checkCompCast`
counts an incomplete destination as alignment 1, and `checkBackCast`
admits a pointer read from an object; tests/intake/accept/struct-base-cast.c;
the direct spelling above is refused by `checkBackCast`), and the
compiled code keeps the pointer unchanged, as `Conv.ptrToPtr` does
where it is defined. Where the pointer is then used as the completed
type, a checked conversion uses the acting unit's table, a whole-aggregate
access checks the aggregate's alignment (`objAlign`), and a member access
follows the member rule above. <a id="c17-128"></a>*More defined than C17 (6.3.2.3p7): forbids* inferring, beyond any alignment the conversion checks (`Quals.align`), the alignment of a pointer to an incomplete structure or union type from its conversion (folding a later test of its low bits) where the unit has no layout of the type; a later checked conversion to the completed type or a whole-aggregate access checks it there, and a use of a member checks only what it uses (*Alignment checks*).

**Across units.** Structure and union types of two units are compared
member by member through their tables (`Linked.CompatTy`, `CompMatch`;
*Type compatibility*), wherever they sit in the tables; within one unit,
two entries are two types (6.7.2.3p5). Linking also asks the sizes of an
object's declarations to agree (`Linked.WF.sameSize`), so that its
startup block has one size; compatible complete types have one layout
(`CompMatch` compares the frontend's sizes and offsets, which the
System V rules determine from the members).

**Out of this step** (the intake rejects them, docs/design/SLICES.md):
assignment, copy and initialisation of a whole structure or union from
another (`x = y`, `struct s l = g;`), structure and union arguments and
results (the semantics has them, *Structures and unions as values*; the
intake does not yet), bit-field accesses (the semantics has them:
*Bit-fields*), flexible array members,
packed structures and members (a member with its own `packed` attribute,
misaligned for its type; a bit-field member's alignment is not checked,
so a packed bit-field member of an unpacked structure is accepted,
*Bit-fields*), explicit alignments other than the type's own
(of objects, and of members: `Member.align` must be the member type's
alignment), alignment specifiers and `aligned` attributes on members
even of the type's own alignment (C17 6.2.7p1 compares the specifiers
across units, which the frontend does not keep: the driver refuses them
on the syntax tree, `Driver.alignedMemberAt`, in system headers too,
but for GCC's `max_align_t`)
and alignments above 16, `const` and `volatile` members
(and arrays of such elements; a structure with a `volatile` member is
outside the slice whatever its objects' initialisers store), members of
a type naming an enumerated type, `_Bool` members (and arrays of `_Bool`
as members: `CType.boolHeld`; for now, as a restriction: a `_Bool`
member's byte can be written through a union's other members or left by
the zeroing and padding rules, and those paths have not been checked
against `_Bool`'s two values; a pointer to `_Bool` as a member is in),
automatic structures and unions
without an initialiser, compound literals. Each restriction covers
the structures and unions held by value at any depth (`Slice.compOk`),
and applies wherever such a type is used: objects, member accesses, and
pointer arithmetic on pointers to it (`Slice.checkPtrComp`). The
enumerated members, and members holding a complex or atomic type
(`Slice.linkFree`), are refused more widely, over every structure or
union reachable from the type of any global or function the unit
defines, or declares and uses, through members, pointer members included
(`Slice.checkLinkReach`, `reachAll`): the link check compares those
(`Driver.CLinkCheck.memberPairs`), and the semantics has no values of
these types (no enumerated objects, *Small constructs*; a restriction:
`Linked.CompatTy` compares the types as C17 6.2.7p1 does). An unused declaration is compared only
if another unit contributes its symbol; the driver's link check then
refuses it if its type reaches an enumerated, complex or atomic member
(`Driver.CLinkCheck.enumOK`), so that an unused header declaration
(`<expat.h>`'s, say) leaves the unit in the slice. A
static structure or union's initialiser is folded member by member as an
integer object's is (`StaticInit.staticScalar`), so the driver refuses a
cast to `_Bool` in it, written, through a typedef name or by `typeof`
(`Driver.BoolInit.compInitBad`), as it does in integer objects'
initialisers (*Restrictions of the supported domain*).

## Arrays of arrays (`Value.lean`, `objSize`)

An array's element type may itself be an array type, to any depth (C17
6.7.6.2p3; 6.5.2.1p4's example `int x[3][5]` is "an array of three
element objects, each of which is an array of five `int`s"). The frontend
gives `int a[2][3]` as an array of 2 of an array of 3 of `int`, with the
qualifiers on `int` (6.7.3p9). The semantics reads every such type
structurally, through each dimension; nothing about it is
one-dimensional. The intake (`Slice.QualType.object?`) still refuses an
object (static or automatic) whose type is an array of arrays, and an
automatic initialiser whose path goes through a member that is one
(`Slice.rowsOnPath`, *Refused* below). A structure with such a member is
otherwise in the slice as before: a static `struct S { int m[2][3]; int
x; } g = {{{1}}, 7};` is the frontend's flattened data (`initBytes`), and
reading `g.x` never involves the member. The compiler's handling of these
is unchanged.

| Rule | Clause | Where |
|---|---|---|
| size: `n` elements of the element type's size, to any depth (`int a[2][3]` is 24 bytes, `sizeof a[0]` 12) | 6.2.5p20, 6.5.3.4p6 | `objSize` |
| alignment: the element type's, to any depth, for arrays of fixed length (`objAlign` of `int [][3]` is `none`, as of `int []`); the alignment `ptrAlign` computes for a pointer to an array (the requirement of a checked conversion, not the alignment of the pointer object) is the innermost element type's through any lengths, and at least every `Quals.align` the frontend keeps along the array type and on the pointee itself (`ptrAlign` of `int (*)[][3]` asks 4; with the GNU `typedef int Row[8] __attribute__((aligned(32))); typedef Row Matrix[2];`, `Matrix *` asks 32) | System V AMD64 ABI §3.1.2 ("an array uses the same alignment as its elements") | `objAlign`; `ptrAlign`, `rowAlign` |
| a local array of at least 16 bytes, of any rank, is 16-aligned | System V AMD64 ABI §3.1.2 | `localAlign` (the whole object's `objSize`) |
| `a[i][j]` is `*(*(a + i) + j)`: `a` decays to `int (*)[3]`, `a + i` moves `i` rows of 12 bytes, `*(a + i)` designates the row, an `int [3]`, which decays to `int *` | 6.5.2.1p2, p3, 6.3.2.1p3, 6.5.6p8 | the frontend's nodes (its `ptrAdd` scale), `Red.ptrAdd`, `Red.deref`, `Red.arrayDecay` |
| a row designator decays only if a whole row's bytes are there, aligned for the element: `a[2]`, one past the last row, does not (so `a[2][0]` is undefined, `&a[2][0]` too); neither does a designator with fewer than 12 bytes left. This is a check of a byte range, not that a row starts there (*Known imprecisions*) | 6.5.6p8, 6.5.3.2p4 | `arrayExtent` (the row's `rowSize`), `Mem.Resolve` |
| a checked conversion (`Conv.ptrToPtr` from an object pointer other than `void *`, not adding only qualifiers; an identity cast, `Conv.castPtr`, checks none) to a pointer to an array of arrays (`(int (*)[2][3])(char *)p`) is undefined unless the pointer is aligned for the element type at its innermost depth and for every alignment the frontend keeps along the type (`ptrAlign`; a conversion from `void *` is not checked, as for any pointer type: *Alignment*), a structure or union there included (its table entry's alignment, as for a pointer to a structure: *Structures and unions*, *Alignment checks*) | 6.3.2.3p7 | `Conv.ptrToPtr`, `ptrAlign`, `rowAlign` |
| `p - q` of row pointers counts rows, and is undefined unless the distance is a whole number of rows | 6.5.6p9 | `Red.ptrDiff` (the frontend's scale) |
| `sizeof a`, `sizeof a[0]`: integer constants | 6.5.3.4p2 | the frontend folds them |
| `const int a[2][3]` is a read-only object, automatic or static | 6.7.3p6, p9 | `constObj`, `localKind`, `objKind` |
| initialisers: the frontend resolves brace elision and designators (`[1][2] = 5`, `[0] = {1, 2}`, `[1][0].x = 3`) into one step per scalar or zeroed subobject, with its path; the path of `[i][j]` is `i` rows and `j` elements in | 6.7.9p6, p17–p21 | `subobject` (recursively through elements and members), `Step.initStore`, `Step.initZero` |
| an automatic array of arrays of structures or unions is zeroed whole before its steps, as a one-dimensional one is | 6.7.9p21, 6.2.6.1p6, p7 | `holdsComp`, `Step.initAgg` |
| a zero step over an array of arrays of volatile scalars splits into one per element, recursively, down to the scalars' volatile writes (a volatile structure or union element has no rule, as one-dimensionally: *Volatile accesses*) | 6.7.9p10 | `Step.initZeroSplit`, `Step.initZeroVol`, `hasVolatile` |
| a static array of arrays: its block has the type's size, its bytes the frontend's flattened items; the link check asks the size of every definition and that the declarations' sizes agree | 6.9.2, 6.2.7p2, 6.7.6.2p6 | `Linked.WF.defTypes`, `sameSize`, `initOK`, `InitBlock.objUnit`, `Driver.CLinkCheck.wfCore` |

**Model choice: a row is bounded by the whole object.** C17 bounds
`a[0] + j` by the row `a[0]` (6.5.6p8: "the result points to an element
of the array object" that the operand points into), and J.2 lists the
case: "an array subscript is out of range, even if an object is
apparently accessible with the given subscript (as in the lvalue
expression `a[1][7]` given the declaration `int a[4][5]`)". Here a
pointer carries the provenance of its block and an offset, not the
subobject it was derived from, so `Mem.PtrAdd` bounds `a[0] + 3` by the
whole of `a`, and `a[0][3]` is `a[1][0]` (`row_overrun_whole_object`).
This is the reading the semantics already takes for a character view of
an element and for an array member of a structure (*Pointer operations*,
*Structures and unions*), and it is more defined than C: it only
restricts the compiler, which must not assume that an index stays within
its row. The same holds for the other operations bounded by the object:
`&a[1][0] - &a[0][0]` is `3` and `&a[0][0] < &a[1][0]` is `1`
(`Red.ptrDiff`, `Red.ptrRel`: `Mem.SameObj` asks one block), where 6.5.6p9
and 6.5.8p5 ask both pointers to be into, or one past, the same array
(the row). <a id="c17-17"></a>*More defined than C17 (6.5.6p8, p9, 6.5.8p5, J.2): forbids* assuming that an index, a pointer difference or a relational comparison stays within one row (dependence analysis that interchanges or vectorises loops over `a[i][j]`, or treating `&a[1][0] - &a[0][0]` or `&a[0][0] < &a[1][0]` as undefined). Modelling row bounds would need pointers that record the
array they point into, a change to `Ptr` and `Mem.PtrAdd` that every
pointer rule would have to follow (*Known imprecisions*).

**Automatic arrays of arrays of structures without an initialiser.**
`Step.initAgg` zeroes an object for which `holdsComp` holds whenever its
declaration is reached, also with no steps (no initialiser): for `struct
S a[2][3];` at block scope, as already for `struct S s;` and `struct S
a[2];`, the semantics gives the members the value zero, where C17
6.7.9p10 leaves them indeterminate. More defined than C; the intake
refuses every such declaration (`struct S s;` and `struct S a[2];` by
`Slice.checkCompInit`, *Structures and unions*; `struct S a[2][3]` by
its type, `Slice.checkObjTy`, with or without an initialiser), so no
compiled program meets it (*Known imprecisions*). <a id="c17-18"></a>*More defined than C17 (6.7.9p10): forbids no optimisation* (`Step.initIndet` stays an alternative for these objects too, its `objSize` premise covering nested arrays, so a compiler may leave the bytes as they are; `Step.initAgg` only adds behaviours).

**Inherited limitations.** These limitations hold for arrays of arrays
as for one-dimensional arrays and structures. The intake refuses the
first four (for arrays of arrays, all of them by type); the last two are
more defined than C, and reach the compiler through one-dimensional
arrays (the intake accepts `register int a[3]` and `int b[static 2]`):

* an initialiser reached again by a backward `goto` inside the object's
  block runs on the same object after `initAgg`'s pre-zeroing, so for a
  `struct S a[1][1]` whose initialiser reads `a[0][0].x` the second pass
  reads 0, not the value the first pass stored (`slice.goto-reinit`;
  *`switch`, labels and `goto`*);
* the volatile writes of a designated initialiser are made in the
  frontend's step order, list order since lean-c-frontend 63fa194
  (kim-em/lean-c-frontend#166: `volatile int a[2][2] = {[1][1] = 7,
  [0][0] = 9}` writes `a[1][1]` first, as C17 6.7.9p19 allows), where GCC
  11 at `-O0` makes two row-sized 8-byte stores, row 0 first, so its
  volatile accesses differ from the semantics' scalar writes in width
  and order (what a volatile access is, is implementation-defined,
  6.7.3p7), and decision 43 follows GCC; `lean-cc` refuses a designator in such an
  initialiser, *Volatile accesses*, `Driver/VolInit.lean`;
* a zero step over a structure or union with a `volatile` member is one
  plain store of zeros, not the member's volatile writes, because
  `hasVolatile` does not look into members: for `struct S { volatile int
  x; }; struct S a[2][1] = {{{3}}};` the omitted row `a[1]` is zeroed
  silently, as an omitted element of `struct S a[2] = {{3}}` is (6.7.9p10,
  p21; the intake refuses every structure with a `volatile` member,
  `Slice.compositeOk`, *Structures and unions*);
* a store into a member of a `volatile` structure or union in its
  initialiser is a plain store: `subobject` gives a member its declared
  type, without the enclosing object's qualifiers (6.5.2.3p3), so the
  four stores of `volatile struct S { int m[2][2]; } s = {{{1, 2}, {3,
  4}}};` are not volatile writes, as the one store of `volatile struct T
  { int x; } t = {1};` is not (the intake refuses every `volatile`
  object, `QualType.slice?`);
* an array declared `register` decays as any other: the frontend's nodes
  do not record the storage class, so `register int a[2][3] = {{1}};
  return a[0][0];` is defined here, as `register int a[3]` indexed is,
  where C17 6.3.2.1p3 makes the decay of a `register` array undefined.
  It restricts only the compiler. <a id="c17-19"></a>*More defined than C17 (6.3.2.1p3): forbids* treating a path as unreachable because it indexes or passes a `register` array;
* a parameter declared with `static` in its outermost bound (`int
  a[static 2][3]`) is an `int (*)[3]`: the frontend drops the bound, so
  a call passing an `int [1][3]` is defined here, as one passing an `int
  [1]` to `int b[static 2]` is, where C17 6.7.6.3p7 makes it undefined.
  It restricts only the compiler. <a id="c17-20"></a>*More defined than C17 (6.7.6.3p7): forbids* assuming that a `[static n]` parameter points to `n` elements, as under *Known imprecisions*.

A string literal initialises a row of an automatic array (`char a[2][4]
= {"ab", "cd"};`, 6.7.9p14): the frontend gives one `InitStep.string`
per row, and `Step.initString` writes each row through its path
(`init_string_rows`), unless the rows are volatile (`volatile char
a[2][4] = {"ab", "cd"};` has no step: `initString` asks `hasVolatile`
false, a refusal of *String literals*, as for a one-dimensional
volatile array); a static one is the frontend's flattened data,
`initBytes`, as any static initialiser. The intake refuses the
declaration with every array of arrays.

**Refused.** An automatic initialiser through an array of arrays
is refused by the intake also where it is a member of a structure
(`Slice.rowsOnPath`: `void f(void) { struct S { int m[2][3]; } s =
{.m[1][2] = 7}; }`); a static one is flattened data, as before.
An incomplete array whose element is an array (`extern int
m[][3];`) is not a declared type of the slice (`DeclTypeOK` asks a
scalar element of an incomplete array, as it does for structures; the
environment's block is sized by `scalarSize` of the element,
`InitBlock.objEnv`, `Target.Open.objAlignsOf`, `volsOf`); a declaration
of it its unit uses fails the link check, also where another unit defines
the object (`int m[2][3]`, a compatible type, 6.7.6.2p6). Arrays of variable length are
the VLA slice's.

Semantics tests: `VerifiedCC/C/SemTestsMultidim.lean`; the link check of
such globals: `link_check_multidim` (tests/lean/DriverTests).
## Structures and unions as values (`Red.loadAgg`, `Red.assignAgg`, milestone 4)

This semantics represents a structure or union value by an object
representation (the bytes 6.2.6.1p4 names): `Val.agg bs`, the `objSize`
bytes of the object it was read from, as they are, pointer fragments
and indeterminate bytes included. That is the model's choice, not
6.2.6.1p4's: C does not equate a value with its bytes, and as padding
may change on a store (p6), two representations may stand for the same
value. A
structure or union value is never a trap representation (6.2.6.1p6), and
this semantics makes copying, passing and returning one defined whatever
its bytes hold. A member whose bytes are uninitialised is as an
uninitialised scalar (*Bytes and the uninitialised-read rule*): it may
be copied (read from the value, `Red.memberVal` decoding it to `undef`
or `mixed`, and stored), and only an operation that needs its value
(arithmetic, a conversion, a branch, a call) is undefined. Not so a
member holding a trap representation, also an indeterminate value
(3.19.2): a `_Bool` member holding 2 is copied with its structure, but
selecting it has no `Mem.Decode` step and is undefined
(`Step.exprAggUB`, `member_bool_trap_wrong`). That is more defined than C17 in one case: 6.3.2.1p2
makes the lvalue conversion of an uninitialised automatic object that
could have been declared `register` (its address never taken)
undefined, which the semantics does not track, for structures as for
scalars (*Bytes and the uninitialised-read rule*). <a id="c17-21"></a>*More defined than C17 (6.3.2.1p2): forbids* treating the member read, or the whole-object read (`struct S s; struct S t = s;`, `Red.loadAgg`), of such an object as undefined, as for scalars. The semantics has these rules ahead of the compiler (PLAN.md,
*Milestones*: a slice's source semantics may land first): the intake still refuses every whole-structure operation,
so no compiler theorem covers them yet.

| Rule | Clause | Where |
|---|---|---|
| lvalue conversion of a complete structure or union: its bytes, with the checks of a scalar access (a live object, in bounds, aligned for the type, not empty provenance, no unsettled side effect on the object in the designator's evaluation, `s[s[0].x++]`) | 6.3.2.1p2, 6.2.6.1p4, p6, 6.5p2 | `Red.loadAgg`, `Mem.LoadAgg`, `WriteClash` |
| simple assignment: the right operand's bytes are stored; the value is the stored value | 6.5.16.1p2, 6.5.16p3 | `Red.assignAgg`, `Mem.StoreAgg` |
| storing a structure or union value (assignment, initialisation, a parameter): its padding bytes take unspecified values, so an indeterminate one is stored as some byte | 6.2.6.1p6 | `PadStore`, `PadAt` |
| assignment to a read-only object: undefined | 6.7.3p6 | `Mem.StoreAgg` (`isWritable`) |
| assignment from an object that overlaps the left one, not exactly: undefined, also through `?:` and the comma (`u.a = (0, u.b)`); `s = s` is defined; not when the value passes through a non-lvalue with an array part, which refers to an object of temporary lifetime | 6.5.16.1p3, 6.2.4p8 | `AggSrcOverlap` (the right operand's footprint ends with the read its value comes from), `TmpFp`, `tmpMark` (a value through a temporary ends with a mark, so no read is found: `cond_tmp_branch`, `cond_lvalue_branch`) |
| a whole access touches every byte (one access of size 1 per byte), so it overlaps every member: an unsequenced access to a member conflicts with it if one of the two writes (two reads, as in `f(s, s.x)`, do not); a whole read also reads every bit, as bit-field accesses number them, and a whole write writes every bit, so it conflicts with an unsequenced access to a bit-field member if one of the two writes (`g(s, s.b = 1)`, `g(s = t, s.a)`; a bit-field access has no byte entries) | 6.5p2 | `aggTouches`, `aggBits`, `aggBitWrites`, `NoConflict`, `WriteClash` |
| GNU's cast of a structure or union to its own type (`(struct S)s`): the value, unchanged, from an object of temporary lifetime when the type has an array part (`TmpFp`, so `u.a = (struct S)u.b` is no inexact overlap); of the missing value of a call: undefined | 6.5.4p2 (constraint, GNU extension), 6.2.4p8, 6.9.1p12 | `Red.castAgg` |
| a member of a value that is no lvalue (`f().x`): the member's bytes in the value, read as its type, for a member of scalar type with an access (volatile or not, with no event) or of structure or union type, volatile parts or not (a bit-field is a `.bitField` node, with no rule); a `.member` of the missing value of a call, whatever the member: undefined | 6.5.2.3p3, 6.9.1p12 | `Red.memberVal`, `Red.memberValAgg`, `AggNodeIn` |
| initialisation of an object by a value of its type (`struct s l = g;`, `struct s l = f();`): the value is evaluated first, the object not zeroed before (`e` may read the value a jump back to before the declaration left, 6.2.4p6) | 6.7.9p13 | `Step.initS` (`wholeInit`), `Step.initAggV`, `Mem.InitAgg` |
| a member of an initialiser list of structure type (`{ .s = g }`): its bytes stored at the member, after the object is zeroed (*Known imprecisions*: after a jump back, the list's expressions read the zeroed object) | 6.7.9p13 | `Step.initAgg`, `Step.initAggV` |
| a structure or union parameter holds the argument's bytes; a parameter whose type has a volatile part is not bound (outside the domain) | 6.9.1p10, 6.5.2.2p4 | `BindParams.consAgg` |
| reaching the `}` of a structure function whose value the caller uses: undefined (`init_agg_missing_wrong`); returned to the environment, any bytes of the right number | 6.9.1p12 | `Step.exprAggUB`, `Step.initAggUB`, `ToAbiRet.missingAgg` |
| an operation on structure values with its operands evaluated and no step: undefined | the rows above | `AggNodeIn`, `Step.exprAggUB` |

A non-`void` function called from foreign code that reaches its `}`
returns normally with arbitrary result bytes (`ToAbiRet.missingAgg`,
`Step.retOut`; the scalar and floating `ToAbiRet` cases alike), where
C17 makes the execution undefined if the foreign caller uses the value
(6.9.1p12). <a id="c17-22"></a>*More defined than C17 (6.9.1p12): forbids* replacing such a return with a trap or an unreachable path on the ground that the foreign caller uses the result (the result bits themselves stay arbitrary).

**The boundary.** A structure or union crosses the boundary as
`AbiVal.agg vs`, its bytes in memory order; where the System V ABI puts
them (registers, the stack, a hidden result pointer) is the target's
business (docs/TARGET-SEMANTICS.md), and both sides agree on the type.
Passed to the environment (`ToAbi.agg`: an argument of an external call,
a result returned to it), its padding bytes first take unspecified
values as a store gives them (`PadStore`; a padding byte written through
a character type need not reach the environment). For an argument, that
is the parameter's initialisation (6.5.2.2p4: the parameter is assigned
the argument's value); for a returned value (6.8.6.4p3, which is no
assignment), it is this model's choice: the bytes travel as the
callee's parameter would receive them, and the target's copy of a
result need not keep padding. Then
the blocks of the live pointer fragments among the bytes are exposed, as
for a pointer argument, and each byte is its integer value, or, if
indeterminate, any byte (`AbiBytes`). Received from it
(`OfAbi.agg`: an external result, an argument of a callback), the value
must have as many bytes as the type's size in the unit's table,
otherwise the environment broke the ABI. A `_Bool` member's byte is not
checked: a structure holding a non-value representation of a member
(written through a character type) is no trap representation
(6.2.6.1p6), and reading the member is what is undefined
(`Mem.Decode`). The bytes are integer bytes, so a pointer member read
later gets its provenance as from an integer (`Mem.Decode.ptrInts`):
unlike a scalar pointer result (`OfAbi.ptr`), it is tied to no object
when it crosses, so after its object's lifetime ends it is not
indeterminate here (6.2.4p2), a known imprecision (more defined than
C17), until the boundary maps aggregate bytes to slots. <a id="c17-23"></a>*More defined than C17 (6.2.4p2): forbids* assuming that a pointer member received from the environment is dead after its object's lifetime ends (dead-pointer reasoning on such values). A
pointer passed only as a structure's bytes exposes its block
(`Mem.ExposeFrags`), so the call's sharing closure (`ExposeClosure`)
shares it, as for a pointer argument.

**Padding.** A stored structure or union value's padding bytes
(`PadAt`: within its size, covered by no member, or only as padding of
the members covering them; a named bit-field covers the bytes holding
its bits, not the rest of its storage unit, and an unnamed one covers
nothing, its bits being padding, 6.7.2.1p12; a member covers the bytes of its
type's storage, `layoutSize`, arrays of any dimension and `long double`
included; within a `long double`, the six bytes after the x87 format's
ten are padding, `PadAt.flt`, `fmtBytes`)
take unspecified values (6.2.6.1p6, `PadStore`): each is stored as any
integer byte, and only an integer byte may also be kept as it is; an
indeterminate byte or a pointer fragment there (one a character copy put
in the padding) becomes an integer byte, so that reading the
destination's padding through a character type is defined. Indeterminate member bytes are stored as they are.

**Restrictions** (each a choice the compiler need not make; see also
*Restrictions of the supported domain*):

* A structure or union with a member whose storage size `layoutSize`
  does not give (an enumerated type, whose size is the enum table's) is
  not laid out (`LaidOut`): where its padding is is unknown, so the rules
  that store it whole (`PadStore`: assignment, initialisation by a
  value, binding a parameter, passing to the environment) have no step
  for it, and the undefined behaviour rules that such a missing step
  would otherwise trigger leave it out too (`AggNodeIn` for assignment,
  `AggsLaidOut` in `Step.callUB`, `Step.callInUB` and `Step.retOutUB`,
  and `Step.initAggUB`): outside the domain, not undefined. In
  `Step.callUB` the exemption covers only a call that could be made but
  for the layouts (`CallReady`: a live callee, operands not conflicting,
  passable arguments, none the missing value of a call, and a
  compatible type with agreeing arguments, or the environment's
  `ExtCallOK` and precondition). A call through a null or dangling
  pointer, with unsequenced operands, or through an incompatible
  function type is undefined whatever its arguments' layouts, and so is
  one passing the missing value of a call (`callUB_dead_callee`,
  `callUB_incompat`, `callUB_missing_arg`). Likewise, initialising or
  assigning such a structure from the missing value of a call is
  undefined, with no bytes to lay out (`Step.initAggUB`, `AggNodeIn`;
  `init_enum_missing_wrong`, `assign_enum_missing_node`). The intake
  refuses enumerated members. The missing value is undefined in the
  same way for a structure or union with a volatile part, before any
  volatile store would be made (`init_vol_missing_wrong`,
  `assign_vol_missing_node`); a value assigned to one has no step
  (`assign_vol_value_out`).
* A structure or union passed to the environment as a variadic argument
  (past the parameters of the environment function's prototype,
  `g(1, s)` for `void g(int, ...)`, read by `va_arg(ap, struct S)`) has
  no rule (`VarAggs` in `CallStep.external`):
  its bytes (`AbiVal.agg`) carry no type, and the System V placement and
  the callee's `va_arg` (7.16.1.1p2) depend on it. Such a call is
  outside the domain, not undefined (`ExtVarAggs` in `Step.callUB`;
  `var_aggs_variadic`, `var_aggs_not_ub`). The intake refuses structure
  arguments.
* A variadic definition of the units with a structure or union among
  its named parameters (`int h(struct pt p, ...)`, called as `h(t, 5)`)
  is entered by no rule, even if it never calls `va_start`: the named
  parameters must have a `va_list` layout (`vaFixed`, for
  `CallStep.internalVa`), and `vaWords` gives a structure none. The call
  is outside the domain, not undefined (`VaCallOut`,
  `call_va_named_agg_out`), though C17 defines it. A structure or union
  variadic argument to one, or a structure or union result, is outside
  the domain in the same way (*Variadic functions*).
* A structure or union with a volatile part (a volatile member at any
  depth, `VolIn`), or volatile-qualified itself, is left out of the
  rules that access it whole (lvalue conversion, assignment,
  initialisation by a value): its whole access would access its
  volatile members, whose accesses are events (*Volatile accesses*),
  and C does not say how many. Such an operation has no step: outside
  the domain, not undefined. A member inherits its object's
  qualifiers (6.5.2.3p3), so a structure member of a volatile object
  initialised by a value has no step either, even if its declared type
  is unqualified (`volAbove` in `Step.initStore`,
  `init_vol_outer_member_stuck`). The steps are taken in list order
  (*Volatile accesses*), so a later step whose subobject's type has a
  volatile part comes after such a store, which has no rule itself: the
  initialisation is stuck there (`init_vol_inner_waits`). The implicit
  zeroing of an omitted structure or union member with a volatile part
  is one plain store of zeros (`Step.initZero`, with no event), as in
  *Arrays of arrays* above, taken in its place among the steps. A
  scalar member of a volatile object does not yet inherit the qualifier
  (*Known imprecisions*). A parameter is assigned its argument
  (6.5.2.2p4), a whole store, so a structure or union parameter with a
  volatile part is not bound (`BindParams.consAgg`,
  `bind_vol_member_param`), and a call into such a function, from the
  program or from the environment, is outside the domain, not undefined
  (`VolAggParams`, `IntVolAgg` in `Step.callUB`; from the environment,
  the definition is not `DefCovered`, so its call in is
  `callInUncovered`, *The ABI relation's C side*;
  `int_vol_agg_not_ub`, `callIn_vol_agg_no_ub`). That covers a
  `volatile` structure parameter too (`VolIn.here`): the call stops at
  binding, before `volEntry`. A flexible array member is ignored
  (6.7.2.1p18): its volatile elements give the structure no volatile
  part (`fam_vol_novol`), and a copy makes the bytes from its offset to
  the structure's end padding (`PadAt.fam`, `fam_tail_pad`). Elements
  that lie there (`struct S { _Alignas(16) int n; void *p[]; }`) "might
  be copied or simply overwritten with indeterminate values" (6.7.2.1,
  EXAMPLE 2): the model takes the second, so a copied pointer element
  loses its provenance; GCC's copy of the bytes refines it. Selecting a
  member of a value already computed (`f().x`, `Red.memberVal`,
  `Red.memberValAgg`) accesses no object, so its siblings are not
  checked, and a volatile scalar member is selected too (6.5.2.3p3: a
  volatile-qualified result that is no lvalue; no volatile event), and
  so is a structure or union member with a volatile part. `f().x` steps
  for a structure from the environment with a non-volatile `x` and a
  volatile `y`, and so does `f().y` (`member_val_volatile`); so does
  `f().inner` when `inner` has a volatile member (`member_val_agg_vol`),
  and then `.x` of it. Nor does any rule select a bit-field member (`f().bits`,
  elaborated as a `.bitField` node, which has no evaluation rule) or an
  enumerated one (no `accessOf`): such a selection has no step, outside
  the domain, where C17 6.5.2.3p3 defines it. A `.member` selection
  from the missing value of a call is undefined whatever the member
  (`AggNodeIn`, `agg_node_enum_member`); a `.bitField` one is outside the
  domain too. The intake refuses bit-field and enumerated members.
* An empty structure (a GNU extension; 6.7.2.1p8 makes one undefined)
  is no parameter (`BindParams.consAgg` asks a positive size).
* A store to a member of a union, of structure type as of scalar type,
  writes only the member's bytes: the bytes of other members it does not
  cover keep their values, and so stay indeterminate if they were, where
  6.2.6.1p7 makes them unspecified (*Padding* under *Structures and
  unions*: the intake zeroes every automatic structure and union first).
* A structure with a `const` member is a writable object, so a whole
  store into the member through a cast (`*(struct s *)&w.k = v`,
  undefined by 6.7.3p6) is defined, as for a scalar `const` member
  (*Writability* under *Structures and unions*; the intake refuses
  `const` members). <a id="c17-24"></a>*More defined than C17 (6.7.3p6): forbids* assuming that a `const` member keeps its value across a whole store into it through a cast.
* A pointer member of a structure received from the environment gets
  its provenance when it is read (`Mem.Decode.ptrInts` on the integer
  bytes, TS 6010's integer-to-pointer rule), not on receipt as a scalar
  pointer does (`OfAbi.ptr`): read after its object has died, it is an
  address with no provenance, or that of an object then at that address,
  where C17 6.2.4p2 makes it indeterminate (and its use undefined). Each
  read resolves afresh, so for an address both one past an array `a` and
  the start of the object after it, `s.p - a` and a later `*s.p` are both
  defined, where the pointer the environment stored has one provenance
  and one of them is undefined. More defined than C in both cases. <a id="c17-25"></a>*More defined than C17 (6.2.4p2, 6.5.6p9, 6.5.3.2p4): forbids* the same lifetime assumption for pointers the environment stores in a structure, and carrying the provenance one use of such a pointer resolved to another use of it (each load resolves afresh, so `s.p - a` and `*s.p` are both defined).
  Resolving the provenance on receipt belongs with the target boundary's
  aggregate slots (milestone 4, the ABI step).
* A whole access counts every byte as accessed, padding included
  (`aggTouches`), so it conflicts with an unsequenced character store to
  a padding byte (`f(s, ((unsigned char *)&s)[1] = 42)`), which 6.5p2
  arguably does not make undefined (the copy uses no scalar object
  there). Less defined than C, a refusal of an obscure corner: the
  footprints are lists computed without the layout. *Less defined than C17 (6.5p2): kept out by* `slice.type` (tests/intake/reject/struct-param.c, struct-assign.c, struct-copyinit.c, struct-return.c): the slice has no whole access to a structure or union (no lvalue conversion, assignment, argument or result of one); that whole access keeps the example out. A character store through a converted pointer alone is admitted since #221: written inline it is refused by `slice.pun` (tests/lean/VoidPtrTests `voidptr_outside`), and through a pointer held in a variable it is admitted, and here, being a store to padding, it reconstructs no pointer; a store through such a pointer that rewrites pointer storage is in the *Not yet kept out* entry for converted-pointer views, whose remaining gap is a later relational comparison of distinct unresolved ambiguous pointers that share a candidate under which it is defined (#440).
* A whole access to an aggregate member of a union is a representation
  access to every byte and bit of it (`aggTouches`, `aggBits`,
  `aggBitWrites`), so it conflicts with an unsequenced access to an
  overlapping scalar member, bit-field or not (`f(u.s, u.a = 1)` with
  `struct { unsigned char c; } s` a member, `agg_bf_conflict`; `f(u.s,
  u.c = 1)`, as on main). Under the distinct-member reading of 6.5p2
  (*Bit-fields*), reading `u.s` does not access `u.a`, so this may be a
  spurious undefined behaviour (the unsafe direction), kept as a model
  limitation: the whole access's footprint records every byte and bit
  of its storage range (`aggBits` makes the read meet `u.a`), not which
  declared subobjects it contains. A character read of the same byte
  through `unsigned char *` does not conflict with `u.a` (*Character
  accesses to a bit-field's bytes*). *Less defined than C17 (6.5p2): kept out by* `slice.type` (tests/intake/reject/struct-param.c, struct-assign.c, struct-copyinit.c, struct-return.c): the slice has no whole access to a structure or union (no lvalue conversion, assignment, argument or result of one), and bit-fields (`slice.expr`, tests/intake/reject/bitfield.c).
* An array member of a value that is no lvalue (`f().a`, 6.2.4p8: an
  object with temporary lifetime) has no rule: outside the domain.
* The boundary events carry structure and union values as their bytes
  (`AbiVal.agg`, floating members included), but the target semantics
  (docs/TARGET-SEMANTICS.md) does not yet map those bytes to ABI slots:
  it reads scalar INTEGER and SSE values (`AbiVal.mk`, `AbiVal.sse`)
  only, so no target execution matches an event with a structure value.
  That mapping comes next (PLAN.md, milestone 4; docs/design/SLICES.md)
  and covers the INTEGER and SSE subset of the System V classification:
  each eightbyte of a structure passed in registers (its members'
  classes merged into one, INTEGER winning over SSE; a structure may
  have eightbytes of different classes), and the MEMORY class for the
  others (more than two eightbytes, as `struct { long a, b, c; }`),
  passed on the stack and returned through a hidden pointer. Aggregates
  with x87 classes (a `long double` member: passed on the stack, but
  `struct { long double x; }` returned in `%st(0)`, not through a hidden
  pointer) are outside that mapping and will be refused. Transparent unions,
  which the ABI passes as their first member, will be refused. On the C
  side, scalar `float` and `double` arguments and results are SSE values
  (`ToAbi.f32`, `ToAbi.f64`); a `long double` one is outside the domain
  (`noAbiTy`, `FltCallOut`).
* A whole read or assignment through a non-volatile structure lvalue
  designating a volatile object (`*(struct s *)&v` for `volatile struct
  s v`, 6.7.3p6) is undefined (`RedUB.volAgg`, *Volatile accesses*).

## Bit-fields (`BitField.lean`, `Red.bfLoad`, milestone 4)

A bit-field member (C17 6.7.2.1p9–p12) is an object of its own of a
given number of bits inside the bytes of its structure or union. The
semantics covers reads, stores, compound assignment (with an integer or
a floating computation type, `s.a += 1.5`: `Red.bfFCompound`), `++`/`--`
and initialisation, of non-volatile bit-fields of integer type. A field
whose declared type is a 128-bit type converts to and from the floating
types as an `__int128` object does (`Conv.wideToFlt`, `Conv.fltToWide`):
`unsigned __int128 b:5` holding 0 with `s.b += 1.5` stores 1
(`bf_fcompound_int128`), and the result must fit the field's 5 bits. The intake
still refuses every bit-field access (*Structures and unions*, *Out of
this step*; `SemTestsStructs.bitfield_no_subobject`), so the rules are
the semantics for a later intake step. The tests are in
`SemTestsBitfields.lean`.

**Layout.** As for other members, the frontend computes it and the
semantics never recomputes it: each bit-field member carries a
`BitFieldLayout`, its storage unit (byte offset `unitOffset` and size
`unitSize` within the structure), the position of its least significant
bit within the unit, read as a little-endian integer (`bitPos`), its
`width`, and whether it is signed. The *placement* of the bits (which
bits of the structure the field occupies) follows the System V x86-64
ABI (§3.1.2, *Bit-Fields*) as GCC applies it; the tests check the
frontend's layouts and startup bytes against GCC's
(`frontend_s1_layout`, `frontend_startup_bytes`). The *recorded unit* is
a separate choice of the frontend (`LeanCFrontend.Layout.bitFieldUnit`): the
naturally aligned unit of the declared type that contains the field
when the declared type's alignment is at most the composite's, that
unit lies within the composite and, in a structure, shares no byte with
another memory location, and otherwise only the bytes that cover the
field (in `struct S1`, the `unsigned f:4` after a `char` has a one-byte
unit at offset 9). In a union the unit may overlap other members,
since only the union's bounds are checked: in `union U1 { unsigned a:3;
unsigned char b; }`, `a`'s unit is the four bytes at offset 0, not the
one byte that holds its bits. The semantics reads and writes only the bytes that
hold the field's bits (`bfBytes`), whatever the unit; the unit bounds
an initialisation (`BFInit`). The placement rules:

* fields are allocated from the least significant bit of a unit of
  their declared type's size and alignment; a field that would cross
  such a unit boundary starts the next one (`struct { unsigned a:30;
  unsigned b:4; }`: `b` at byte 4), but consecutive fields of different
  types share bytes (`int a:3; unsigned b:5; _Bool c:1;` in one byte
  and the next), and a field may extend past the bytes of the previous
  unit into a wider one (`unsigned long d:40` from bit 9 of an 8-byte
  unit at offset 0) (implementation-defined, 6.7.2.1p11). This is the
  rule for a bit-field that is not packed. A packed bit-field (one in a
  packed structure, or one with its own `packed` attribute) skips the
  unit check: the frontend places it at the next bit after any explicit
  alignment of the member (`Layout.placeField`), so it may cross a unit
  boundary. The intake refuses packed structures and explicit member
  alignments (*Structures and unions*), but not a bit-field member with
  its own `packed` attribute in an unpacked structure: `Slice.memberOk`
  does not check a bit-field's alignment, so such a structure reaches
  the intake (in a static initialiser, say) with the crossing layout.
  The semantics takes whatever layout the frontend gives (`BFAt` and
  `bfSubobject` do not ask whether the composite or member is packed),
  and reads and writes the bytes that hold the field's bits either way;
* a zero-width bit-field ends its unit: no later bit-field is packed
  into the unit of the bit-field before it (6.7.2.1p12). That the next
  member, bit-field or not, moves to the next boundary of the zero-width
  field's declared type is GCC's System V layout, not a requirement of
  C17 (docs/PROFILE.md);
* an unnamed bit-field is padding (6.7.2.1p12, footnote 126), and does
  not raise the structure's alignment (`struct { char c; int :4; }` has
  size 2 and alignment 1);
* a plain `int` bit-field is signed (implementation-defined, 6.7.2p5;
  GCC's choice, docs/PROFILE.md); `_Bool`, signed and unsigned integer
  types of any width are allowed (6.7.2.1p5, implementation-defined
  beyond `_Bool`, `int` and `unsigned int`; GCC allows them all);
* a union's bit-fields are at its start.

**Reading** (`Mem.BFRead`, `Red.bfLoad`; 6.3.2.1p2, 6.7.2.1p10). The
value is the field's `width` bits, as an unsigned integer or, for a
signed field, as a two's complement one (`bfValue`), of the field's
declared type; the frontend's integer promotion of a bit-field follows
as an ordinary conversion (6.3.1.1p2: to `int` if `int` represents
every value of the field, so `unsigned a:31` promotes to `int`; to
`unsigned int` otherwise, so `unsigned a:32` promotes to `unsigned int`
and `s.a < -1` compares as `unsigned`; and per GCC a field wider than
`int`, `unsigned long d:40`, to the bit-precise type of its `width`
bits). Only the
bytes that hold the field's bits are read (`bfBytes`: from
`unitOffset + bitPos / 8`, `bfCoverLen` of them); a pointer fragment
among them is exposed as for any read of a pointer's bytes as an
integer (`Mem.ExposeFrags`, *Pointers through bytes*), and if one of
them is indeterminate the value is indeterminate (`.undef`), so using it
is undefined as for any indeterminate value (*Bytes and the
uninitialised-read rule*). Bytes are determinate or indeterminate as a
whole, and a store makes every byte it writes determinate (below), so a
byte holding some of a field's bits is indeterminate only if those bits
are: none of the stores that wrote it gave them a value.

**Storing** (`Mem.BFWrite`, `Red.bfAssign`; 6.5.16.1p2, 6.3.1.3). The
value, already converted to the field's declared type by the frontend
(as if by assignment), is reduced modulo `2 ^ width` (`bfWrap`) and its
bits replace the field's bits in the bytes that hold them, every other
bit kept (`bfMerge`): the read-modify-write of those bytes, as one step.
*Compiler obligation:* the semantics, whose store is one step, gives
only the results of the orders in which one store follows the other
(*Unsequenced accesses* below), and the compiled code must give one of
them: a store to another member over the bytes a bit-field's
read-modify-write reads and writes (another bit-field of those bytes,
or an overlapping member of a union) must not be placed between its
load of the bytes and its store of them where the write-back would lose
it. `(u.a = 1) + (u.c = 0x80)` from a zero byte leaves `0x80` or
`0x81`, not the `0x01` of a stale write-back; an interleaving that
leaves one of the allowed results (a store of `1` there, from a zero
byte) is not observable. The same holds for a character store to one of those
bytes unsequenced with the field's store (`(s.a = 1) + (*(unsigned char
*)&s = 2)`), which the semantics defines too (*Known imprecisions*,
*Character accesses to a bit-field's bytes*).
*Model choice:* only the bytes of which the store keeps some bits are
read (`bfKept`, byte by byte): a byte the field fills is overwritten
unread, so a pointer fragment in it is not exposed
(`bf_write_full_no_expose`, `bf_write_mixed_no_expose`), while one in a
byte that is kept in part is, as by any integer read of pointer bytes
(`bf_write_frag`). This is not GCC's access width (for `unsigned a:12`,
GCC 11.5 at `-O0` loads and stores both bytes; for a field that fills
its only byte it stores it unread). In C a store reads no byte; the model
reads the bytes it keeps bits of only to keep them, and reading one as
an integer exposes a pointer fragment in it (TS 6010), so it reads no
byte the store overwrites whole, the closest to C a byte model gets.
The width of the machine's access is not the semantics' concern.
For an unsigned field the reduction is 6.3.1.3p2's; for a signed field a
value out of range is implementation-defined (6.3.1.3p3), and GCC
reduces it modulo `2 ^ width` (GCC manual, *Integers implementation*;
`s.a = 5` for `int a:3` stores −3, `bf_assign_wraps`). The reduction
applies to integer sources only: a real floating value converted to the
field (the frontend's implicit conversion, `bfFromFloat`) converts to a
type of `width` bits (6.7.2.1p10), which is undefined if its integral
part does not fit (6.3.1.4p1): `s.a = 8.0` for `int a:3` is undefined,
`s.b = 8.0` for `unsigned b:5` stores 8 (`bf_assign_float`); an explicit
cast converts to its own type first (`s.a = (unsigned)8.0` stores 0;
`frontend_float_sources`). A `_Bool` field is no exception to the
conversion rule of `_Bool` (6.3.1.4p1 excludes it): the frontend
converts to `_Bool` first (6.3.1.2, `s.c = 2.0` stores 1), and that
conversion is no `bfFromFloat` one. The value of the
assignment is the value of the field after the store (6.5.16p3), so the
reduced one. Compound assignment (`Red.bfCompound`) reads the field once
(6.5.16.2p3), computes in the computation type and stores the result
converted back to the field's type and reduced (`s.b += 1` with
`unsigned b:5` holding 31 stores 0, `bf_compound_wraps`). Its read is
checked against the right operand as an ordinary compound assignment's
is (`BFCompoundNoConflict`, as `CompoundNoConflict`): `s.b += (s.b = 3,
4)` is undefined (`bf_compound_read_conflict_ub`), and `s.b += f(s.b =
3)` defined, the call's settled accesses preceding the compound's
operation (6.5.2.2p10, `bf_compound_call_ok`), as is `s.b += (s.b = 3,
f())`, the comma's first operand settled by the call's return
(`PlugRet`, `bf_compound_comma_call_ok`). With a
floating computation type (`Red.bfFCompound`, as `Red.fcompound`:
*Floating compound assignment and `++`/`--`*) the result converts back
to the field's declared type and must fit its width, the field being of
a type of `width` bits (6.7.2.1p10, 6.3.1.4p1): `s.b += 1.5` with `b`
holding 0 stores 1 (`bf_fcompound`), and with `b` holding 31 it is
undefined, since 32 does not fit (`bf_fcompound_range_ub`,
`bf_fcompound_range_no_step`; `RedUB.bfFcompoundBack` where
`FltArith` permits several results and some do not fit). `++` and `--`
likewise (`Red.bfIncDec`; a prefix operator's value is the reduced new
value, a postfix one's the old value, 6.5.2.4p2, 6.5.3.1p2;
`bf_postinc`, `bf_preinc`). The tests replay GCC's stores on GCC's
startup bytes and compare the bytes (`frontend_stores_gcc`).

*Model choice (indeterminate neighbours).* If a byte the store writes is
indeterminate, its bits outside the field take arbitrary values
(`fill`): the store makes the whole byte determinate, nondeterministically
(`bf_store_indet_fill`). C leaves those bits' representation as it was
(indeterminate), so this is more defined than C, and holds of the
compiler, whose read-modify-write of the unit writes some value into
them. <a id="c17-26"></a>*More defined than C17 (6.2.4p6, 6.7.9p10): forbids* giving the never-written neighbouring bits different values at different uses: the model fixes them at the store, where C17 leaves them indeterminate (an unspecified value at each use, or undefined to use where 6.3.2.1p2 applies); PR 4's per-bit determinacy (docs/design/C17-PROFILE.md, section 6) keeps the choice, and retiring it is a later PR of its own (section 9 there, the retirement obligation). Objects without an initialiser have their bits settled in this way
too: when a `goto` jumps past the declaration of an automatic structure,
its bytes stay indeterminate (6.2.4p6, 6.8p3), as they are after
`Step.initIndet`. A store to `s.a` then gives
`s.b`, in the same byte, an arbitrary determinate value, so a later
branch on `s.b` is defined (on an arbitrary value) where C makes it
undefined (*Known imprecisions*). Per-bit determinacy would need bytes
whose bits are determinate one by one, a change to `Mem`'s bytes.

*Model choice (indeterminate values copied).* An indeterminate value
(`undef`, or a partly indeterminate `mixed`: `bfIndetVal`) may be copied
(*Bytes and the uninitialised-read rule*). The frontend gives the right
operand of an assignment to a bit-field, or its initialiser, without a
conversion when it already has the field's declared type (`s.b = s.a`,
both `unsigned` fields, or `unsigned u; s.b = u;`). Such a copy is
defined (`Red.bfAssignIndet`, `Step.initBFIndet`): the field's bits take
an arbitrary value of its width, as the neighbouring bits do above, and
the assignment's value is indeterminate (`bf_store_indet_copy`,
`bf_init_indet`). C leaves the field indeterminate, so this is more
defined than C, and holds of the compiler, which copies some bits. <a id="c17-27"></a>*More defined than C17 (6.2.4p6, 6.7.9p10): forbids* giving the field different values at different uses: the model fixes its bits at the copy, where C17 leaves it indeterminate (an unspecified value at each use, or undefined to use where 6.3.2.1p2 applies): the field holds determinate bits in the model. With
a conversion (`s.a = u` for `int a:3`), the conversion has no rule for an
indeterminate operand, so the use is undefined.

**Undefined behaviour** (`BFRedex`, `RedUB.bitField`, `RedUB.bitFieldAt`). A bit-field
access is undefined if the structure or union does not designate a live
object large enough for the entry's size from its address (`BFAt`, as
`Red.member` asks: a null or dangling pointer, `bf_null_ub`; a pointer
into an object too short, `bf_too_short_ub`; and the designator alone,
once its operand is a value, whatever the state of the access's other
operands: `RedUB.bitFieldAt`, `bf_null_designator_ub`. The operands are
unsequenced, so for `p->a = f()` with `p` null an execution may
evaluate `p` first and be undefined before `f` is called, or call `f`
first: the rule allows the undefined step as soon as the designator is
evaluated, and does not force that order), if a store writes a
read-only object (6.7.3p6, `bf_readonly_ub`), if the value stored is
indeterminate and needs a conversion (above), or if its footprint
conflicts (below). These redexes are
not `RedInSlice` (their operand, the bit-field designator, is no
value), so `RedUB.bitField` makes a bit-field redex with no step
undefined, as `Step.exprUB` does for the others. No alignment is checked:
the structure's accesses in C are of its members, and the semantics
reads only bytes, so a misaligned structure pointer gives a defined
access, more defined than C (6.3.2.3p7 makes the pointer's conversion
undefined, or, for a pointer from an integer or from bytes, the designation 6.5.2.3p4 and 6.5.3.2p4 require), as for members (*Structures and unions*, *Alignment checks*). <a id="c17-28"></a>*More defined than C17 (6.3.2.3p7, 6.5.2.3p4, 6.5.3.2p4): forbids* assuming a structure's alignment for a bit-field access through a misaligned structure pointer.

**Unsequenced accesses** (6.5p2). A bit-field is a scalar object of its
own, distinct from every other member: 6.5p2 speaks of "the same scalar
object". Distinct declared members are distinct objects whatever their
storage, the other bit-fields of its memory location as much as
overlapping members of a union (the standard treats overlap where it
wants it undefined, 6.5.16.1p3). The memory location (3.14, a maximal
run of adjacent bit-fields) concerns data races between threads
(5.1.2.4p4), not unsequenced evaluation; the semantics has no notion of
it until the concurrency model needs one for races (M10). Footprints are
compared at the granularity of bits where a bit-field is involved. A
bit-field access's footprint (`bfFoot`) is its own bits (`bfTouch`: a
member access whose offset and size number bits, in a range of offsets
above every byte offset, `bfTouchBase`; bit `n` of the object is at
`bfTouchBase + n`), and `Touch.Same` relates it to:
* an access to the same bit-field (the same first bit and width): `s.a
  = s.a++` is undefined (`bf_assign_same_incdec`, `bf_assign_clash_ub`,
  `bf_same_field_conflict`);
* a whole access to a structure or union holding it, which reads
  (`aggBits`) or writes (`aggBitWrites`) every bit of the object, one
  touch per bit (a one-bit touch inside the field's range): `g(s, s.b =
  1)` and `g(s = t, s.a)` are undefined (`agg_bf_conflict`,
  `load_agg_bitfield_conflict`, `load_agg_bf_clash_ub`, *Structures and
  unions*). So, a model limitation, is `f(u.s, u.a = 1)` with `struct {
  unsigned char c; } s` a member of the union, as a whole access to a
  structure overlapping an ordinary member is (*Known imprecisions*: a
  whole access to an aggregate member of a union). *Less defined than C17 (6.5p2): kept out by* `slice.type` (tests/intake/reject/struct-param.c, struct-assign.c, struct-copyinit.c, struct-return.c): the slice has no whole access to a structure or union (no lvalue conversion, assignment, argument or result of one).

It is related to nothing else:
* another bit-field of a structure, even in the same byte or memory
  location, or after a zero-width bit-field (`bf_conflicts`,
  `bf_distinct_fields_defined`): `s.a = s.b++` is defined
  (`bf_assign_other_incdec`), and so are `(s.a = 1) + (s.b = 2)` and
  `s.a + (s.b = 1)`;
* an overlapping member of a union, of any width, bit-field or not:
  `((u.i = 2) != 0) + u.a`, `(u.a = 1) + u.c` and `(u.a = 1) + (u.b =
  2)` for `union { unsigned a:3; unsigned b:5; unsigned i; unsigned char
  c; }` are defined (two members with the same first bit and width are
  the exception, *Known imprecisions*, *Union members of the same size
  at the same offset*; `union_member_bf_defined`,
  `bf_union_overlap_defined`, `union_member_bf_steps` through the
  reduction rules), and so is `u.c = 1 + u.a++`
  (`union_member_store_defined`; `u.c = u.a++` also reads the value from
  an overlapping member, which 6.5.16.1p3 restricts separately, *Known
  imprecisions*); their result follows the semantics' order of the
  accesses (*Known imprecisions*, *Overlapping members of a union*);
* a model choice, more defined than C: a character access to a byte
  holding it, in either direction. The semantics cannot tell a character
  view of the object's representation (`*(unsigned char *)&s`) from an
  access to a declared character member through a pointer (`unsigned
  char *q = &u.c; (u.a = 1) + *q`, which C17 defines;
  `union_member_ptr_defined`), so it takes the defined side for both:
  `(s.a = 1) + *(unsigned char *)&s`, `(s.a = 1) + (*(unsigned char *)&s
  = 2)`, `s.a = (*(unsigned char *)&s = 2)`, `*(unsigned char *)&s =
  s.a++` and `((unsigned char *)&s)[s.a++ - 1]` are defined
  (`bit_char_defined`, `bf_byte_store_defined`, `load_byte_bf_defined`;
  *Known imprecisions*, *Character accesses to a bit-field's bytes*). <a id="c17-29"></a>*More defined than C17 (6.5p2): forbids* treating an unsequenced character access to a byte holding a bit-field, in either direction, as undefined when the character lvalue is the structure's representation.

The bit-level tests are in `VerifiedCC/C/SemTestsBitFoot.lean`. A load,
too, asks that its designator's footprint have no write clashing with
the field (`BFClash`): `s[s[0].a++].a` with `s[0].a` zero is undefined
(`bf_load_clash`). Two unsequenced stores to two bit-fields of one byte
compose in either order (`bf_merge_keeps`), because each is one step
that reads and writes the bytes at once. *Compiler obligation:* the
compiled code must not interleave two such read-modify-writes (load
both units, then store both), which would lose one of the stores; the
semantics, which has no state between the read and the write, does not
allow it.

**Initialisation.** A static object's bit-fields are in the frontend's
flattened initialiser, byte by byte, the bits of unnamed bit-fields and
padding zero (*The startup state*; `frontend_startup_values` reads them
back). For an automatic object, whose bytes are zeroed first
(`Step.initAgg`), each initialiser step at a path that ends at a
bit-field (`bfSubobject`: through elements and members, as `subobject`
for other members, which gives none for a bit-field) evaluates its
initialiser for the field (`Step.initStoreBF`, then `Step.initBFV`
stores it as `Mem.BFWrite` does, `bf_init_store`), or zeroes it
(`Step.initZeroBF`, `bf_init_zero`), the other steps kept for later
(`bf_init_store`), the first pending step only, as `Step.initStore`
takes them (in the frontend's order, initialiser-list order; *Known
imprecisions*); the frontend gives no step for an unnamed bit-field
(6.7.9p9; `frontend_init_steps`). An initialiser of indeterminate
value is copied (`Step.initBFIndet`, `bf_init_indet`: the field takes an
arbitrary value of its width, the model choice above); the missing value
of a call is undefined (`Step.initBFUB`, `bf_init_indet`), as is a
floating initialiser that does not fit the field (as for assignment;
`ExprCont.initBF` records whether the initialiser is one,
`bf_init_float`), and a unit beyond the object (`BFInit`,
`bf_init_bounds`), which the frontend's layouts never give. A path
through a volatile structure, union or array, or to a volatile
bit-field, gives no bit-field (`bfSubobject`, `bf_subobject`): the
initialisation of a volatile bit-field is stuck, as its stores are.
Ordinary members of a volatile structure are still found (`subobject`
is unchanged). A zero step for a whole subobject that contains a
volatile bit-field (`struct O { int x; struct S s; } o = { 1 };`, with a
volatile bit-field in `S`: the frontend zeroes `o.s` in one step) is the
ordinary `Step.initZero`, silent, as for a structure with a volatile
ordinary member (`hasVolatile` does not look inside structures;
structures with volatile members are outside the intake, *Structures
and unions*). A compound literal's bit-fields are initialised by the
same steps, as `Red` rules (`Red.litPickBF` to `Red.litZeroBF`;
*Compound literals*).

*Objects without an initialiser.* The frontend gives `struct S s;` an
initialisation with no steps, which has the two alternatives of every
such structure (*Structures and unions*): `Step.initIndet` makes its
bytes indeterminate, so its bit-fields read indeterminate (6.7.9p10) and
an execution that uses such a value is undefined, as in C; `Step.initAgg`
zeroes it, so they read 0 (*Known imprecisions*: that alternative should
go). The intake refuses such objects (`Slice.checkCompInit`).

**Outside the semantics.**

* *Volatile bit-fields* (6.7.3p7) are stuck (`bf_volatile_stuck`): the
  bit-field rules ask a non-volatile lvalue, and neither `VolStep` nor
  `Step.initStoreBF` takes one (`bfSubobject` gives none for one). A
  store that must keep other bits of the bytes it writes is a
  read-modify-write, so two events (GCC reads the bytes, then writes
  them), as volatile compound assignment is (a field that fills its
  bytes, `volatile unsigned char a:8`, is stored by GCC with a single
  byte store, no read). Multi-event steps (`State.emit`, *Multi-event
  steps*) can carry those events; the rules for volatile bit-fields are
  a later change.
  The width of GCC's accesses is not the frontend's unit either, nor
  determined by where `volatile` is written: it depends on the layout.
  Observed with GCC 11.5 on x86-64 (`-O0`), each store a load and a
  store of the same width: through a `volatile struct { int a:3; int
  b; } *`, 1 byte for `a`; `volatile int a:12` as the first member of a
  non-volatile structure, 2 bytes; a member `b:5` of a `volatile struct
  { unsigned a:3, b:5, c:24; }`, 4 bytes (and a read of it, a 4-byte
  load); `volatile unsigned a:3` followed by `unsigned b:5`, 1 byte.
  These are observations, not a rule: the later change must fix the
  address and width of each access from GCC's documented behaviour
  (and test them against GCC), not from `unitOffset`/`unitSize`.
* *Bit-fields of an enumerated type* (allowed by GCC, implementation-defined
  under 6.7.2.1p5) are not bit-field redexes (`bf_enum_not_redex`), as
  enumerated objects are outside the semantics.
* `&` of a bit-field, and `sizeof` of one, are constraint violations
  (6.5.3.2p1, 6.5.3.4p1) the frontend rejects, and `offsetof` of one
  (`__builtin_offsetof`) is undefined (7.19p3) and also rejected
  (`frontend_bitfield_rejects`), so no rule applies to them.

## Conversions (`Conv`)

Each tagged conversion node of the frontend has one meaning:

* integer to integer (`intPromotion`, `usualArith`, `defaultArgPromotion`,
  `assign`, `cast`): `convInt` (6.3.1.1–6.3.1.3; to `_Bool`, 6.3.1.2);
* `toBool`: 0 if the scalar compares equal to 0, else 1 (6.3.1.2): a
  floating NaN is 1 and `-0.0` is 0 (`fltTruth`);
* integer to floating (`usualArith`, `assign`, `cast`), floating to
  integer (`assign`, `cast`; never to `_Bool`, which is `toBool`) and
  between the floating types (`usualArith`, `assign`, `cast`,
  `defaultArgPromotion`): *Floating point*; for `__int128` and
  `unsigned __int128`, *Small constructs*;
* between an enumerated type and a floating type (`usualArith`, `assign`,
  `cast`): the conversion of its compatible integer type, *Enumerated
  types and the floating types* (`Red.convEnumFlt`);
* `cast` to the operand's own type, a pointer type or a structure or
  union type: the value, unchanged (*Small constructs*);
* `nullToPointer`: the null pointer (6.3.2.3p3);
* `pointerToInt`: the address, exposing the block (6.3.2.3p6, TS 6010);
  undefined for a dead pointer (6.2.4p2) or if not representable. For a
  block whose address is not yet revealed, see `Mem.PtrToInt` and
  `RedUB.ptrToIntRange` (`(int)&x`: `ptrToInt_high_placement_ub`);
* `intToPointer`: to a pointer to an object type, `Mem.IntToPtr`
  (6.3.2.3p5, TS 6010 PNVI-ae-udi); to a pointer to a function type,
  the function exposed at exactly that address, or empty provenance
  (`Mem.IntToFunPtr`; implementation-defined, 6.3.2.3p5);
* `pointerToPointer`: see `Conv.ptrToPtr`, *Alignment* and, for an
  implicit qualifier-only conversion at a comparison,
  `Red.convQualImplicit` (6.3.2.3p1, p2, p7, p8, 6.5.9p2);
* `toVoid`: the value is discarded (6.3.2.2);
* `lvalue`: reading the object (6.3.2.1p2), `Red.load`; undefined if a
  side effect on it in the designator is unsettled (6.5p2, *Unsequenced
  accesses*);
* `arrayDecay`: a pointer to the initial element, which has the array's
  address (6.3.2.1p3). The array designator must be a live object, in
  bounds for the array's size (for an array of unknown length, one
  element: an array object has at least one, 6.2.5p20, so `*p` for
  `int (*p)[] = &a + 1` is undefined, `one_past_incomplete_decay_ub`) and
  aligned for its element (`arrayExtent`, `Mem.Resolve`): the designator
  of an evaluated `*p` of array type is checked by no access when it
  decays, so a null, dangling, one-past-the-end or misaligned `p` is an
  invalid indirection here (6.5.3.2p4, 6.5.6p8; `int (*p)[2] = 0; int *q
  = *p;` is undefined, `null_array_decay_ub`). `&*p` involves no decay
  and stays defined (6.5.3.2p3, `addr_deref_null_ok`). The alignment
  check makes the decay of a misaligned array member of a packed
  structure (`int a[2]` at offset 1) undefined, where on the pinned
  GNU target the decay forms the pointer (GNU `packed` gives the
  layout; GCC warns that the pointer may be unaligned, and an `int` load
  through it is a separate matter, 6.5.3.2p4). *Less defined than GNU C (the decay is C17 6.3.2.1p3; the
  offset-one placement is GNU `packed`'s): kept out by*
  `slice.type` (tests/intake/reject/packed.c, packed-array.c; `slice.member` also refuses a packed member selected through a pointer, `compOk`);
* `functionDecay`: the function's pointer (6.3.2.1p4).

A conversion in the slice with no result (an indeterminate operand, the
undefined cases above) is undefined.

## Floating point (`Float.lean`, milestone 4)

`float` and `double` are IEEE 754 binary32 and binary64 (C17 6.2.5p10,
F.2; docs/PROFILE.md, *Floating point*), of 4 and 8 bytes, aligned to
their size; `long double` has no values on the default target (no
chunk: the frontend refuses it as a value there); on
`x86_64_linux_ldbl64` it is binary64 (`fltFmt`), and the ABI excludes it
on every target (`abiFmt`). The operations are those of
`lean-hardware-float`'s C view (`X86Float.C`, `IEEEFloat.C`), which
models the profile's dialect: `FLT_EVAL_METHOD == 0`, round to nearest,
ties to even, no `FENV_ACCESS`. The control modes are fixed: they are
at their defaults whenever compiled code runs, and compiled code never
changes them (docs/PROFILE.md, *MXCSR*). The sticky status flags do
change (an inexact operation sets one), but they are outside what the
semantics observes. That includes foreign code: reading the flags is not
part of the environment's interface, so an execution's behaviour
assumes no foreign observer depends on them (docs/PROFILE.md, *Floating
point at external calls*). Where the C
view leaves a choice, the semantics is a relation and the compiler may
take any permitted result; a choice is never undefined.

The semantics does not claim Annex F conformance (docs/PROFILE.md), but
it takes F.3's IEEE operations where they define what ordinary C leaves
undefined:

* **Representation** (6.2.6.1): a value is its bit pattern. A load reads
  the bytes as the pattern, little-endian, without canonicalising
  (`Decode.flt`, `fltOfBytes`), and a store writes it (`Mem.encode`); a
  NaN's bits survive a store, a load and an initialiser
  (`nan_bytes`, `init_double_bytes`).
* **Constants** (6.4.4.2): the frontend's bit pattern, in the format of
  the constant's type (`Red.floatConst`, `floatConst_double`).
* **Arithmetic** `+ - * /` (6.5.5, 6.5.6, `FltArith`): any result the C
  view permits (`BinPermitted`). Never undefined: division by zero,
  overflow and invalid operations have their IEEE results (F.3, replacing
  the undefined behaviour of 6.5p5 and 6.5.5p5 for floating operands;
  `1.0 / -0.0` is `-∞`, `div_negZero`). A NaN result may be any quiet
  NaN (`0.0 / 0.0` is either sign's, `zero_div_zero`), and an operation
  with a signalling-NaN operand may give any result (F.2.1, the library's
  reading; `snan_any`). Where there is no NaN or signalling operand the
  result is the correctly rounded one (`permitted_det`). <a id="c17-30"></a>*More defined than C17 (6.5p5, 6.5.5p5): forbids* treating a floating division by zero, an overflow or an invalid operation as unreachable. `%` has no
  floating form (6.5.5p2: a constraint), so it is no node of the slice
  (`slice_no_fmod`).
* **Unary minus** (6.5.3.3p3, `fltNeg`): the sign bit flipped, NaNs
  included (IEEE 754-2019 §5.5.1): `-x` is not `0 - x`, which is `+0` at
  `x = +0` (`neg_not_sub`).
* **Comparisons** (6.5.8p6, 6.5.9p3, `fltCmp`): every ordered comparison
  with a NaN is false, `!=` with a NaN is true, `-0.0 == +0.0`
  (`compare`); the result is the `int` 0 or 1.
* **Truth values** (6.3.1.2, 6.8.4.1p2, `fltTruth`): whether the value
  compares unequal to 0: a NaN is true, `-0.0` false (`truth_float`).
* **Integer to floating** (6.3.1.4p2, `intToFlt`): from an integer of at
  most 64 bits, rounded to nearest, ties to even, when not exact (the
  implementation-defined choice; `fromInt`). Always defined. From
  `__int128` and `unsigned __int128` (`wideToFlt`) and back (`fltToWide`)
  the conversions are *Small constructs*' (`int128_toFlt_not_low64`).
* **Floating to integer** (6.3.1.4p1, `fltToInt`): the value truncated
  toward zero if that is in the type's range, otherwise undefined, and
  for a NaN or an infinity (C11 4p2: 6.3.1.4p1 defines the conversion
  of finite values only). Ordinary C, not Annex F's unspecified value
  (F.4; docs/PROFILE.md, *Out-of-range float→integer conversion*). The
  range is the type's: `(unsigned)-0.9` is 0 (the footnote's range of
  portable values, `(-1, UINT_MAX + 1)`), `(int)2147483648.0` and
  `(signed char)300.0` are undefined (`toInt_boundaries`,
  `conv_toInt_ub`). To `_Bool` the conversion is `toBool`, a comparison
  with 0, not a truncation (`conv_toBool_not_trunc`). The usual
  arithmetic conversions never convert a floating operand to an integer
  (6.3.1.8p1, `usualArith_not_toInt`).
* **Between the floating types** (6.3.1.5, `FltConv`): any result the C
  view permits. To the same format it is the identity, bit for bit,
  signalling NaNs included (6.5.4; IEEE 754-2019 §5.5.1); `float` to
  `double` is exact for numbers; `double` to `float` rounds to nearest
  and overflows to an infinity (F.3, replacing the undefined behaviour of
  6.3.1.5p1 for values out of range: `(float)1e300` is `+∞`, `convert`). <a id="c17-31"></a>*More defined than C17 (6.3.1.5p1): forbids* treating a `double` to `float` conversion out of range as unreachable.
* **Conflicting unsequenced accesses** (a side effect and another access
  to the same object) in the operands of a floating operator or
  comparison are undefined, as for integers (6.5p2;
  `farith_conflict_ub`, `cmpFlt_conflict_ub`); two reads, as in `x + x`,
  are not.
* **Volatile accesses** of a `float` or `double` object are events whose
  value is the bit pattern, at the object's full width (`VolAbi.f32`,
  `VolAbi.f64`, `vol_double_bits`; *Volatile accesses*).

* **The boundary** (psABI §3.2.3): a `float` or `double` crosses it as
  an SSE value of its bit pattern, `AbiVal.sse 32` or `AbiVal.sse 64`,
  unchanged (a NaN keeps its sign and payload): `ToAbi.f32`,
  `ToAbi.f64` for the arguments of a call of the environment's function
  and a value returned to it, `OfAbi.f32`, `OfAbi.f64` for its result
  and the arguments of its calls in, any bit pattern (`toAbi_flt`,
  `ofAbi_flt`, `external_dbl`, `retOut_dbl`, `extRet_dbl`,
  `callIn_dbl_readable`, `callIn_dbl`). An INTEGER value is no floating value, nor an
  SSE value an integer or a pointer (`ofAbi_class_mismatch`), so a
  callback whose argument for a `double` parameter is of class INTEGER
  does not have the parameter's shape: it is impossible, not even the
  environment's violation (`CallInShape`, `callIn_dbl_readable`). A `double` function that reached its
  closing `}` returns any SSE bits (`ToAbiRet.missingFlt`).

Restrictions (later PRs of the slice): the intake refuses floating point
(no program of the theorems' domain has a floating value yet); `long
double` has no ABI value (`noAbiTy`, `abiFmt`), by the slice's policy
(PLAN.md), whatever its format: on the default target it is of class
X87 (an argument passed in memory and a result returned in `%st(0)`,
psABI §3.2.3, neither of which the slice models) and the frontend
refuses its values; on `x86_64_linux_ldbl64` (GCC's `-mlong-double-64`,
which passes it as SSE) it is still excluded, so a callback with a
`long double` parameter there is outside the domain whether or not its
parameters can be placed. So a call of a function of the environment
with a `long double` argument or result, a return of one to the
environment, and the environment's call of a function with a `long
double` parameter are outside the domain. That call in is to a
definition that is not `DefCovered`, so its event is `callInUncovered`,
and a `callIn` there is impossible (*The ABI relation's C side*;
`callIn_flt_uncovered`).
Each is outside the domain only where it would otherwise be defined:
returning an indeterminate `long double` to the environment stays
undefined, as does such a call with an indeterminate or missing
argument (a callback into `int f(long double x)` stays outside the
domain, `callIn_ldouble_no_ub`). They have no undefined behaviour rule
(`Step.callUB` excludes `FltCallOut`, `Step.retOutUB` a `long double`
result; `CallStep.external` makes no call with a `long double` result),
so they are stuck, not undefined. A call of a
definition of the units through an incompatible type stays undefined
whatever its arguments (`((int (*)(double))g)(1.0)` for `int g(int)`,
6.5.2.2p9; `not_fltCallOut_unit`). A K&R definition with a `float`
parameter, called by the units or the environment, receives a `double`
(promoted by a call without a prototype, 6.5.2.2p6, or converted to the
`double` of a compatible prototype such as `int g(double)`, 6.5.2.2p7,
6.7.6.3p15) and converts it on entry as if by assignment (6.9.1p10,
6.3.1.5): any result the *Between the floating types* rule above
permits, so a `double` whose rounding to `float` overflows enters as an
infinity (F.3; one only just above `FLT_MAX` may round to `FLT_MAX`) and
a NaN converts as a cast of it does (`BindParams.consFlt`;
`bindParams_knr_float`, `knr_float_param_bind`: `16777217.0` is bound as
`16777216.0f`, `knr_float_param_bind_overflow`: `2^128` as `+∞`,
`knr_float_param_bind_nan`: the default NaN as `float`'s; `callIn_knr_float`). With `g` linked
and its function block shared, `knr_float_bind_linked`,
`knr_float_callIn_linked` (the environment's call, the `double` in an
SSE register) and `knr_float_internal_linked` (a call from the units,
through `g`'s own type or the prototype `int (double)`) all enter the
body with `16777216.0f` stored in `x` (`g` is the frontend's
elaboration of `int g(x) float x; { return 0; }`,
`frontend_knr_float_def`; with `int g(double);` visible the frontend
converts `g(1)`'s argument to `double`, `frontend_knr_float_proto`, and
it rejects `int g(float);` as incompatible, 6.7.6.3p15,
`frontend_knr_float_proto_float`). That callback has no step to undefined
behaviour (`knr_float_callIn_linked_no_ub`); one whose parameters cannot
be placed does (`callIn_knr_float_unplaceable_ub`). The parameter's
`fenvAccess` flag is ignored, as for every floating operation (the
intake refuses such a parameter, `slice.fenv`). Compound assignment and
`++`/`--` with a floating computation type have their own section
(*Floating compound assignment and `++`/`--`*). `#pragma STDC FENV_ACCESS` is not supported, so the
`<fenv.h>` functions that set a control mode or test a status flag are
outside the dialect (C17 7.6.1p2); reading the rounding mode
(`fegetround`) and writing flags are not (docs/design/FLOATS.md,
section 3). The intake does not refuse any of them yet: today `lean-cc`
compiles a call of `fegetround` or `fesetround` as an ordinary call of
an external function. A return or call from foreign code into compiled
code with a control mode not at its default breaks the profile's premise on concrete executions
(docs/PROFILE.md, *Floating point at external calls*), so such an
execution is outside the theorems. Refusing the mode-setting and
flag-testing functions in the intake is proposed, not implemented
(docs/design/FLOATS.md, section 3). Until then a call of `fetestexcept(FE_INVALID)` with
`FENV_ACCESS` off, undefined under 7.6.1p2, is an ordinary external call
that `CallStep.external` admits under `Contract.any`. <a id="c17-32"></a>*More defined than C17 (7.6.1p2): forbids* discarding a path because it tests status flags or sets control modes with `FENV_ACCESS` off (reading the rounding mode, `fegetround`, or clearing flags, `feclearexcept`, is not undefined on that ground), and treating as undefined a function of a unit whose `FENV_ACCESS` state is off, entered from a foreign caller under a non-default mode (`Step.callIn` does not check the mode, and `FltArith` evaluates in the default one; docs/PROFILE.md's concrete-execution premise keeps that callback out of the theorem, not out of the source relation).
By default `__STDC_IEC_559__` is defined on neither preprocessing path,
as the profile claims no Annex F conformance (docs/PROFILE.md): the driver
selects the frontend's profile without Annex F
(`Driver.Frontend.frontendProfile`), and passes `-U__GCC_IEC_559
-D__GCC_IEC_559=0 -U__GCC_IEC_559_COMPLEX -D__GCC_IEC_559_COMPLEX=0` to
the host preprocessor of `lean-cc -E` and the dependency modes
(`Driver.Args.profileCppArgs`), so that its `stdc-predef.h` does not
define it either (docs/design/FLOATS.md, section 3). A user's `-D` or
`-U` of these macros is refused when compiling
(`Driver.Frontend.profileMacroNames`), not by `lean-cc -E` or the
dependency-only modes, where `-D__GCC_IEC_559=2` restores the macro.

## Complex types (`Complex.lean`, milestone 4)

`float _Complex` and `double _Complex` (C17 6.2.5p11) have the
representation and alignment of an array of two elements of the
corresponding real type, the real part first (6.2.5p13; they are not
array types): 8 bytes aligned to 4, and 16 aligned to 8 (the frontend's
`Target.complexLayout`; `layout`). A value is its two parts' bit patterns
(`Val.c32`, `Val.c64`), each a value of the real type's format
(*Floating point*); a load reads the bytes as the two patterns, real
first, without canonicalising (`Chunk.cplx`, `Decode.cplx`,
`cplxOfBytes`), and a store writes them (`Mem.encode`; `encode_parts`,
`decode_parts`). `long double _Complex` has no values here, on every
target (`cplxFmt`; the frontend refuses it as a value): on the default
one, as `long double` has none (no size or chunk); and also where `long
double` has the format of a `double` (`x86_64_linux_ldbl64`), although
there a real `long double` does have a size, a chunk and values (it is
only kept from the environment boundary, `abiFmt`), while `long double
_Complex` has none (`layout_ldbl64`).
The operations follow Annex G as GCC applies it by default (`-O0`, no
`-ffast-math`, `-fcx-fortran-rules` or `-fcx-limited-range`), where GCC
departs from Annex G too (**model choice**, GCC compatibility:
`(FLT_MAX + FLT_MAX i)/(∞ + ∞i)` is `NaN + 0i` as GCC 14 computes it,
the binary32 recovery's sum overflowing before its product with zero,
though G.5.1p4 asks for a complex zero; `annexG_f32_overflow`), as
lean-c-frontend's `docs/AST.md` (*Complex arithmetic*) and `docs/INTERP.md`
(*Complex multiplication and division*, the agreed profile entry,
lean-c-frontend issue #11) describe them, which match GCC 13 and 15 on
x86-64 (the frontend's tests), except at three boundaries of `double
_Complex` division, where the semantics follows GCC (**model choice**:
GCC 14's results, measured black-box, not the profile entry's; below,
and lean-c-frontend issue #145); older GCCs differ in both formats:
GCC 11's libgcc divides `double _Complex` without the scaling, so
`(DBL_MAX + DBL_MAX i)/(DBL_MAX + DBL_MAX i)` is `NaN + 0i` there and
`1 + 0i` here, and divides `float _Complex` in binary32, without the
widening to binary64, so a run-time `(FLT_MAX + FLT_MAX i)/(FLT_MAX +
FLT_MAX i)` is `NaN + 0i` with the host's GCC 11.5 at `-O0` and `1 +
0i` here and with GCC 14 (both checked black-box on x86-64). The semantics does not claim
Annex G conformance (docs/PROFILE.md); like the floats' operations, its
results are those of a GCC-compiled program in the profile's dialect.

* **Constants** (6.4.4.2; GNU imaginary constants): the frontend's two
  bit patterns, in the format of the type's parts (`Red.complexConst`,
  `complexConst_double`); `2.0i` is `+0 + 2i` (`frontend_parts`).
* **Parts** (GNU `__real__`, `__imag__`; lean-c-frontend `docs/AST.md`,
  *Parts*): of a complex rvalue, its part (`Red.complexPartVal`,
  `complexPart_rvalue`); of a complex lvalue, the part's object, the real
  part at offset 0 and the imaginary part at the size of the real type
  (6.2.5p13: the second element; `Red.complexPartLoc`,
  `complexPart_lvalue`). As for a member, the operand must designate a
  whole complex object, as far as the model's bounds see one: a range of
  the complex type's size and alignment within the allocated block
  (`Mem.PtrAdd` by its size); the model does not check the extent of
  the complex subobject itself, so for `struct { double _Complex z[1];
  double pad[2]; } s`, `&__real__ *(s.z + 1)` gives the address of
  `pad`, though `*` on the one-past pointer is undefined (6.5.6p8), as
  pointer arithmetic within a block is in general here:
  `__real__ *p` with `p` pointing to an 8-byte object is undefined, as
  `(*p)` designates no `double _Complex` (6.5.3.2p4, 6.5.6p8;
  `complexPart_small_ub`), and so is `__real__ *p` with `p` not aligned
  for the complex type, though the whole object fits and no access
  follows (6.3.2.3p7: `(*p)` designates no object of that type;
  `complexPart_misaligned_ub`). A member operand is not checked for
  alignment, as `Red.member` checks none: for `struct
  __attribute__((packed)) { char c; double _Complex z; } s`, `&__real__
  s.z` is the address at offset 1, as GCC 14 gives it, and so are
  `&__real__ ({ s.z; })`, `&__real__ *&s.z` (`*&E` is `E`, 6.5.3.2p4
  and its footnote) and `&__real__ *((&s.z + 0) + 0)` (`isMemberLv`, the
  forms of `lvThrough`), and so is an element of a member array
  (`&__imag__ s.w[1]` for `double _Complex w[2]`, 6.5.2.1p2: `lvThrough`'s
  decayed array plus an index), though the array's decay itself checks
  the array's alignment (`Red.arrayDecay`), so a misaligned packed member
  array is undefined before any part is designated (*Known
  imprecisions*; `complexPart_packed_member`,
  `complexPart_packed_stmtExpr`, `complexPart_packed_derefAddr`,
  `frontend_member_part_forms`). A conversion of the misaligned address
  that only adds qualifiers is defined (6.3.2.3p2, `Conv.ptrToPtr`;
  `packed_qualcast_ok`), and
  `isMemberLv` recognises the operand of `&__real__ *(const double
  _Complex *)&s.z`. The
  operand is recognised by its form: through a pointer object, as in
  `p = &s.z, &__real__ *p`, the part designation is undefined, since
  `*p` with `p` misaligned designates no complex object. An access of the part is decided by
  the access, as for any packed member: a load or store of the `double`
  at offset 1 asks for its type's alignment (`Mem.Load`, `Mem.Store`),
  so it is undefined here where GCC reads and writes it. This is the
  existing treatment of every misaligned packed scalar member (packed
  members are outside the semantics' structures, and the intake refuses
  packed structures), not a rule of the complex types. An ambiguous `p` (one past one object and the
  start of another) is committed to the object after it, the one that
  holds the whole complex object (`complexPart_amb_commits`). The
  frontend gives `__real__ e` of a real operand as `e` itself, and
  `__imag__ e` as `(void)e, 0` when `e` has side effects (a comma
  expression: `e` is still evaluated, so `__imag__ f()` calls `f`), and
  as `0` alone otherwise, with no `complexPart`: `__imag__ (*p)` with a
  `double *p` has no dereference in the elaborated AST, so it is `0`
  even for a null `p` (lean-c-frontend, `LeanCFrontend/Elab/Body.lean`).
  C17 does not specify the GNU `__imag__`, so whether its operand is
  evaluated is the dialect's: the pinned frontend evaluates no
  dereference there, and GCC 11 at `-O0` emits no load, so the result
  is `0`. The dereference would be undefined (6.5.3.2p4) only if it
  were evaluated.
* **`__builtin_complex(x, y)`** (GCC's manual, *Other Builtins*): the
  complex value with parts `x` and `y`, of one real type, without
  arithmetic (`Red.builtinComplex`, `builtinComplex_pair`). Its operands
  are unsequenced, so a conflict between them is undefined (6.5p2,
  `builtinComplex_conflict_ub`). GCC documents it as a built-in
  function, so it is sequenced as the other builtins are (*Builtins*,
  `RExpr.isBuiltin`): its value settles the sequenced operators before
  it as a call's return does, and `x += (x = 3.0, __real__
  __builtin_complex(y, 0.0))` is defined, as `x += (x = 3,
  __builtin_popcount(15u))` is (`builtinComplex_settles`); like them it
  lets no pending store pass and admits no early compound read
  (`liftThrough`, `exprEarlyOk`, `builtin_complex_holds_order`, *Deferred
  stores and early reads*), so that read comes after the store. (GCC 14's
  `-Wsequence-point` warns on both alike.) The sequencing is the
  builtin's, and the semantics sees only what the frontend leaves: the
  pinned frontend folds `__builtin_complex` of two constants into a
  complex constant (`frontend_builtin_fold`), so `x += (x = 3.0, __real__
  __builtin_complex(2.0, 0.0))` has no builtin and is undefined, though
  GCC 14 gives `5.0`. C17 does not specify `__builtin_complex`, so it
  does not classify the source expression: 6.5.16p3 (the operands of
  `+=` are unsequenced) and 6.5p2 make undefined only the folded
  expression, with a constant in the builtin's place. That is not a
  refusal: the program is classified undefined (`.wrong`), so the
  compiler may do anything with it, where the model's builtin sequencing
  would define it. The elaboration loses the sequencing the model gives
  the builtin, so the classification is spurious undefined behaviour.
  This is listed with the known imprecisions. `creal` and `cimag` are library
  functions here, not builtins: calls to the environment, which pass a
  complex argument, so they are outside the domain (`FltCallOut`, the
  environment boundary below) and no program of the domain calls them;
  `__real__` and `__imag__` are the slice's way to a part.
* **Conversions** (6.3.1.6, 6.3.1.7): an integer of at most 64 bits or a
  real floating value converts to a complex type as to the corresponding
  real type, with an imaginary part of `+0` (`Conv.intToCplx`,
  `fltToCplx`; `int_to_cplx`, `flt_to_cplx`); between the complex types
  each part converts as between the real types (`cplxToCplx`,
  `cplx_to_cplx`); to a real floating or integer type the imaginary part
  is discarded and the real part converted (`cplxToFlt`, `cplxToInt`,
  `cplx_to_real`), undefined where that conversion is (an out-of-range
  real part to an integer type, 6.3.1.4p1; `cplx_to_int_ub`). The
  implicit conversion to a bit-field (assignment, initialiser) is to the
  field itself (6.7.2.1p10), so its truncated real part must fit the
  field's width, as for a real floating source (`bfFromFloat`,
  `bf_from_cplx`, and from C source `frontend_bf_from_cplx`); an
  explicit cast converts to its own type first. That check is of the
  assignment and of the run-time initialisation (`Red.bfAssign`,
  `Step.initBFV`). A static initialiser is the frontend's bytes, as every
  static object's is (`InitBlock.objUnit`), and no rule of the semantics
  checks it: for `static struct { unsigned a : 3; } x = {
  __builtin_complex(8.0, 1.0) };` (a constant out of the field's range,
  against 6.6p4) the frontend gives zero bytes, as it does for the real
  initialiser `8.0`. The
  integers of more than 64 bits (`__int128`, `unsigned __int128`)
  convert the same way, through the real conversions of *Small
  constructs* (`wideIntToFlt` to, `fltToInt` from: `Conv.wideToCplx`,
  `cplxToWide`; `wide_to_cplx`, `cplx_to_wide`,
  `int128_toCplx_not_low64`). An enumerated type converts as its
  compatible integer type (`Red.convEnumFlt`, `enumFltConvTys`; *Enumerated
  types and the floating types*). To `_Bool`
  the conversion is `toBool` (6.3.1.2): true when either part is nonzero
  (`cplxTruth`, `cplx_to_bool`). The usual arithmetic conversions of
  `+ - * /` keep each operand's domain (6.3.1.8p1): a complex operand
  converts to a complex type, a real or integer one to the real type
  (`usualArith_keeps_domain`, `frontend_mixed`). Where the operation
  needs one complex type, the real operand does convert to it, with an
  imaginary part of `+0`: the operands of `==` and `!=` (`z == 1`
  compares `z` with `1 + 0i`, 6.5.9p4), the arms of `?:` with a complex
  and a real arm (the result has the common type, 6.5.15p5;
  `frontend_ops`), and the right operand of an assignment (6.5.16.1p2;
  `frontend_convs`); the default argument
  promotions do not apply to a complex value (6.5.2.2p6 promotes only
  `float`; `slice_convs`).
* **Arithmetic** `+ - * /` (6.5.5, 6.5.6, G.5.1, G.5.2; `Red.carith`,
  `CplxArith`): the frontend's `arith op complexFloat|complexDouble`, each
  operand of the complex type or of its corresponding real type. The
  computation is GCC's on x86-64. Off x86-64 a `double _Complex`
  quotient by a complex value (`z / w`, `x / z`) evaluated at run time
  is outside the slice, so it is stuck (`CplxOpOk`, `cplx_div_target`);
  a quotient of constants the frontend folds (`(8.0 + 4.0i) / (2.0 +
  1.0i)`, a complex constant in the AST) has no division node and is
  not affected, while `x / (2.0 + 1.0i)` is a division and is: AArch64 GCC contracts
  the multiply-adds of that algorithm into fused ones, which `CplxArith`
  does not model (lean-c-frontend `docs/INTERP.md`). The quotient by a
  real value (`z / x`, two divisions), the product, and the `float
  _Complex` quotient (computed in binary64) are the same on both
  targets. A real
  operand takes part as a real value, not as a complex value with a zero
  imaginary part (the formulas for a real and a complex operand, as GCC
  computes them: G.5.1p2 for multiplication, G.5.1p3 for division by a
  real operand, G.5.2p2 for addition and subtraction): `x + (a + bi)` is `(x + a) + bi`, `x - (a +
  bi)` is `(x - a) - bi`, `x · (a + bi)` is `xa + xbi`, `(a + bi)/x` is
  `a/x + (b/x)i`; so `1.0 + (2 - 0i)` keeps the imaginary part `-0`, where
  `(1 + 0i) + (2 - 0i)` has `+0` (`mixed_table`). Two complex values add
  and subtract part by part. The product of two complex values, their
  quotient, and a real value divided by a complex one are GCC's
  algorithms (**model choice**, GCC's: `x / z` is computed as `(x +
  0i)/z`, by the complex division) (`cmul`, `cdiv`), exactly as
  lean-c-frontend's `docs/INTERP.md` specifies them for x86-64, except
  as said for `double _Complex` `/`: for `*`,
  the products and sums of the textbook formula, then, when both parts
  are NaN, G.5.1 Example 1's recovery of infinite factors and of an
  overflowed product (`(∞ + NaN i)(1 + 0i)` is infinite, `muldiv`); for
  `float _Complex` `/`, the formula in binary64 with each part narrowed,
  then G.5.1 Example 2's recovery in binary32 on the original parts; for
  `double _Complex` `/`, GCC's scaling by the divisor's larger part as
  Smith's branch picks it (`|d|` if `|c| < |d|`, else `|c|`, a NaN `c`
  included): all four parts halved when it is at least `DBL_MAX/2`;
  multiplied by `2^52` when it is below `2^-52`, or when it is below
  `DBL_MAX/2/2^52` and one dividend part's magnitude is below `DBL_MIN` while the
  other is below `DBL_MAX/2/2^52`. Then Smith's algorithm, with GCC's
  alternative formula unless the ratio's magnitude is above `DBL_MIN`,
  each `p·q + s` a product and then a sum (no fused multiply-add), and
  then the recovery on the scaled values (`(DBL_MAX + DBL_MAX i)/(DBL_MAX
  + DBL_MAX i)` is `1 + 0i`, `muldiv`). The profile entry (and so the
  pinned frontend's interpreter) differs from GCC in three places, and
  the semantics follows GCC. The entry scales by `max(|c|, |d|)`; it
  scales up whenever both operands' larger parts are below
  `DBL_MAX/2/2^52`; and it takes the alternative formula only when the
  ratio is below `DBL_MIN`. `gcc_boundaries` has a quotient for each,
  for the ratio one in each of Smith's branches, with GCC 14's bits:
  `(0 + DBL_MAX i)/(DBL_TRUE_MIN + DBL_EPSILON i)` is `∞ + ∞i`.
  `tests/complex-gcc/profile.c` restates the whole profile, both formats'
  `*` and `/` and the mixed real/complex operations (a real operand
  taking part as a real value: `(∞ + 1i)·2.0` is `∞ + 2i`, while `(∞ +
  1i)·(2 + 0i)` is `∞ + NaN i`, `mixed_vs_complex`), in C and compares
  it with the compiler's results. These are cross-checks against a host
  compiler, not lvcc's reference compiler (the pinned GCC 11 of decision
  43, which divides without the scaling, so the profile is not its
  arithmetic). Which division lvcc's compiled code follows is decided
  when complex arithmetic reaches the compiler (the slice refuses complex
  types until then), under three constraints: decision 43 points to the
  pinned GCC 11, but C17 Annex G does not fix the algorithm, so a
  semantics permitting the outcomes of both GCC 11's and the scaled
  algorithm would be faithful too, as a GCC-compatibility choice
  (**model choice**) and not as Annex G conformance: G.5.1p4 still asks
  for a complex zero from a finite value divided by a complex infinity,
  and `(DBL_MAX + DBL_MAX i)/(∞ + ∞i)` is `NaN + 0i` with the host's GCC
  11.5 at `-O0` (`0 + 0i` with GCC 14), as the binary32 case already is
  here (`annexG_f32_overflow`); lvcc's runtime routine, like this
  semantics, is clean-room (libgcc is GPL: neither may be derived from
  its source, only from public papers and black-box behaviour); and the
  compiled routine must refine the semantics. With the host's
  GCC 14.2 at `-O0` on x86-64 there is no mismatch on 20 million operand
  quadruples (special values, the ends of the range, these boundaries,
  random bit patterns and random powers of two; the `float` operands
  narrowed from these, or one time in four a random binary32 pattern,
  signalling NaNs included), nor on the fixed
  quotients of `gcc_boundaries`, `nan_sign_scaled` and
  `annexG_f32_overflow` and `mixed_vs_complex`, which it checks first,
  nor on the eight mixed operations of each quadruple (`z * x`, `x *
  z`, `z / x`, `x / z`, and `z + x`, `x + z`, `z - x`, `x - z` in both
  orders, whose real part is computed and whose imaginary part is
  copied or negated), nor on the parts that those copy or negate
  (compared bit for bit, a signalling and a quiet NaN with a payload in
  each format: `sub_copy_table`). The profile entry as
  written had 2245 mismatches on the quadruples, as sampled before the
  raw binary32 patterns were added. Since the C restatement could
  agree with GCC while the Lean computation does not, the compiler's
  bits on the first 48 quadruples of each format (`profile.c --corpus`,
  the host's GCC 14 at `-O0`, a cross-check as above) are checked in as `gccCorpus64` and `gccCorpus32`,
  and `gcc_corpus` runs the semantics' `cmul` and `cdiv` on them
  (`FComp.runX86`) and compares, every NaN one value. The corpus records
  a NaN result as the default quiet NaN and draws each operand in its
  own statement, so it does not depend on the compiler's NaN payloads or
  evaluation order, and `run.sh` checks the checked-in block is the
  output of the compiler under test.
  Each floating operation of these computations has the results the C
  view permits (*Floating point*: the correctly rounded result where it
  is not a NaN, any quiet NaN where it is, any result for a signalling
  NaN operand), chosen independently (`FComp.Results`: `results_nan`,
  `results_widen`), and the branches follow the chosen results; where no
  choice arises the result is the correctly rounded one
  (`carith_add_only`). The scaling keeps a NaN part as that NaN,
  quietened, its sign and payload kept (the profile entry; x86's
  multiplication of a NaN does so). This is not left to the NaN choice
  rule, because the recovery reads the sign: `(-0 + 1i)/(∞ + NaN i)` has
  the real part `+0` for a positive NaN (`nan_sign_scaled`). Never undefined, except on an indeterminate operand (no
  rule): division by zero, overflow and invalid operations have their
  IEEE results, then the recovery (`(1 + 1i)/(0 + 0i)` is `∞ + ∞i`,
  `muldiv`). The kind of the operator gives the format: a
  `complexFloat` operation on `double _Complex` values has no step
  (`carith_mismatch`). Conflicting unsequenced accesses in the operands
  are undefined, as for real operands (6.5p2, `carith_conflict_ub`).
  The run of `cmul` and `cdiv` that takes x86's result for every
  operation (`FComp.runX86`, a result the semantics permits,
  `runX86_results`) is checked against the frontend's interpreter
  (`LeanCFrontend.Float.Complex`, validated against GCC 13 and 15) on every
  combination of special parts, the ends of the range and pseudo-random
  operands of the frontend's `tests/interp/progs/complex_muldiv.c`
  (`differential`). Some of these inputs take different branches in
  the two algorithms (`specialChecks`' `c = NaN, d = +∞`: the
  interpreter's `fmax` picks the infinity and scales, `cdiv64` the NaN
  and does not), but none gives a different result; the three
  boundaries where the results differ are `gcc_boundaries`' and the GCC
  harness's.
* **Unary minus** (6.5.3.3p3): both parts' signs flipped, NaNs included
  (`cplxNeg`, `Red.cneg`): `-(0 + 0i)` is `-0 - 0i` (`neg`, `cneg_zero`).
* **Equality** (6.5.9p4; `Red.cmpCplx`, `cplxEq`): two complex
  values are equal when both parts are (a NaN part is unequal to
  everything, `-0 == +0`; `eq_values`, `cmpCplx_nan`, `cmpCplx_zero`); a
  real operand is converted to the complex type first (`usualArith`,
  `frontend_ops`). The ordered comparisons are constraint violations
  (6.5.8p2), so no node of the slice (`slice_nodes`).
* **Truth values** (6.3.1.2, 6.8.4.1p2): true when either part is
  nonzero (a NaN part is nonzero, `-0` is zero; `truth`, `cplxTruth`,
  `truth_values`), so `!z`, `if (z)`, `z && w` take it.
* **Calls within the units**: a complex parameter is bound and a complex
  value passed and returned as any scalar is (`bind_complex_param`;
  bound, read back from the parameter and returned to an internal
  caller, `cplx_param_call`; its bytes read back as the value,
  `cplx_round_trip`). This is for a non-variadic
  definition (`CallStep.internal`, `cplx_call_enters`). A variadic
  definition of the units may return a complex value: `double _Complex
  f(int n, ...)` called as `f(0)` enters and returns as a non-variadic one
  does on x86-64 (`CallStep.internalVa`, which asks the System V
  `va_list`, `L.target.vaList = .sysvX86_64`, and excludes structure and
  union results only); on AArch64 every call to a variadic definition of
  the units is outside the domain, `f(0)` included.
  A call to a variadic definition of the units with a complex argument,
  named or variadic, is outside the domain (stuck, `VaCallOut`: a complex type is
  a floating one for it, `isFltTy`, and `vaWords` has no layout for it),
  whether or not the function reads the argument, and so is `va_arg(ap,
  double _Complex)` (outside the slice: no `vaWords`).
* **Static initialisers**: the frontend gives a complex object's
  initialiser as its two parts' items, real first (`frontend_static`,
  `init_complex_bytes`).

Restrictions: the intake refuses complex types (`slice.complex`, and
complex types as `CType.unmodelled`). In the semantics, these are outside
the domain (stuck, not undefined), each where it would otherwise be
defined:

* the calls and returns that pass a complex value to or from the
  environment (a call of a function of the environment with a complex
  argument or result, a return of a complex value to the environment, the
  environment's call of a function with a complex parameter): complex
  types have no ABI value yet, so they are excluded as `long double`
  is: for `FltCallOut` and `Step.retOutUB` (`noAbiTy`,
  `noAbiTy_complex`), and for a call in by `DefCovered`, whose event is
  `callInUncovered` (`callIn_cplx_uncovered`), with the same exceptions (an indeterminate value
  stays undefined; `cplx_boundary`), though `float` and `double` now
  cross the boundary as SSE values (*Floating point*). The SysV ABI
  passes a `float _Complex` in one SSE register and a `double _Complex`
  in two; that comes in a later PR;
* volatile accesses of a complex object, and the run-time
  initialisation of a volatile one with automatic storage duration
  (implicit zeros included): they have no event yet (`VolRedex`,
  `Step.initVolUB`, `Step.initZeroVol`; `vol_cplx_outside`,
  `initVol_cplx_not_ub`, `initZeroVol_cplx_none`). That is a zero step
  of the volatile complex object itself (or of an aggregate whose element
  type is volatile). A zero step of an enclosing structure is not: for
  `struct I { volatile double _Complex z; }; struct S { int n; struct I
  i; };`, `struct S s = {1};` zeroes `s.i` by one step of `struct I`,
  which `Step.initZero` takes without an event, since `hasVolatile` does
  not look into members. That is the existing treatment of every
  volatile member under an omitted aggregate, shared with the volatile
  scalars, not a rule of the complex types. A volatile complex
  object with static storage duration is initialised before program
  startup with its initialiser's bytes, as every static object is
  (`InitBlock.objUnit`, 5.1.2p1, 6.7.9p10), with no event:
  `static volatile double _Complex z = 1.0;` is in the domain.
  An access that would be undefined without the volatile qualifier
  stays undefined, as far as the access itself shows: a read that no load can make, or that clashes with
  an unsettled write of the object in its designator (C17 6.5p2, as
  `Red.load`; `vol_cplx_load_clash_ub`), or a store that no
  store can make or whose operands conflict, for some placement
  (`RedUB.volCplxLoad`, `RedUB.volCplxStore`, through `Step.exprUBSome`;
  `*(volatile double _Complex *)0`, `vol_cplx_null_ub`); a read of an
  indeterminate value and a store of one, as for a volatile scalar
  (restriction 2: no ABI value; `vol_cplx_indet_ub`); an
  initialisation that cannot be stored (`Step.initUB`); and an
  initialisation with an indeterminate value, as for a volatile scalar
  (`Step.initVolCplxUB`; `double _Complex x; volatile double _Complex y
  = *&x;`, `vol_cplx_init_indet_ub`). A valid one is
  stuck: no step to `.wrong` (`vol_cplx_valid_stuck`), and no other
  step, with or without an event (`vol_cplx_no_step`), outside an `asm`
  operand (where a conflict with an operand evaluated before is still
  undefined, `Step.asmConflictUB`). Since the access has no step, a
  conflict with a sibling operand that only the enclosing operator would
  check is not seen: for a volatile `z`, `z + (__real__ z = 1.0)` is
  stuck, though without the qualifier its unsequenced whole read and
  part write make it undefined (6.5p2). That is in the safe direction
  (outside the domain, not given a meaning) and goes with the volatile
  complex events;
* compound assignment with a complex kind (`y *= z`, `d += z`), and
  atomic complex objects (`_Atomic double _Complex`; the non-complex
  atomic objects have their rules, `Step.atomic`, `Step.atomicVol`,
  *Atomics*): no rule (`slice_nodes`; an atomic complex object has no
  chunk, `atomic_cplx_no_chunk`, so `BindParams` binds no atomic complex
  parameter, and a call into a definition with one that `CallReady`
  admits, `f(1.0)` into `int f(_Atomic(double _Complex) z)`, is outside
  the domain, not undefined: `AtomicCplxParams`, `IntAtomicCplx`,
  `CallUBGuard`, `atomic_cplx_call_not_ub`,
  `frontend_atomic_cplx_param`), and the intake refuses them as
  it refuses every complex type (`tests/intake/reject/complex-compound.c`,
  `complex-compound-real.c`), so no program the theorems cover has one;
  complex compound assignment is left to its own change. A
  part is a floating lvalue, so for a non-volatile `z`, `__real__ z +=
  1.0` and `(__imag__ z)++` are floating compound assignments (`Red.fcompound`, `Red.fincDec`,
  *Floating compound assignment and `++`/`--`*) whose accesses are
  `.part` touches (`touchKind`), conflicting with an unsequenced access
  of the whole of `z` as any other part access does. For a volatile `z`
  the part keeps the qualifier, and these updates are outside the domain
  (`Red.fcompound` and `Red.fincDec` take non-volatile lvalues, and
  `VolRMW` has no floating case).

The frontend refuses `~z` (GCC's conjugation), `++` and `--` on a complex
lvalue, integer complex types (`_Complex int`), and `long double _Complex`
values (`frontend_refused`).

### Floating builtins (`Red.fltBuiltin`, `fltBuiltinOp`; builtins2)

`__builtin_fabs(x)` and `__builtin_sqrt(x)` (`Builtin.fabs`,
`Builtin.sqrt`) are the floating builtins with a node and a rule. For
them the frontend converts the operand to `double`, and the result is a
`double`. GCC's manual (*Other Builtins*) gives them the meaning of the
library functions `fabs` and `sqrt` (C17 7.12.7.2, 7.12.7.5). On a
`double` operand, and with the node at type `double`, `Red.fltBuiltin` gives a result the C view permits
(`X86Float.C.Double.UnPermitted`, with `fltBuiltinOp`). The NaN and
signed-zero rules are docs/PROFILE.md's (*NaN results*):

- **`fabs` is exact**: the sign bit is cleared, and nothing else changes.
  `fabs(-0.0)` is `+0.0`, and a NaN keeps its payload and its quiet bit,
  so a signalling NaN stays signalling (IEEE 754-2019 §5.5.1 `abs`, a
  quiet operation; F.10.4.2).
- **`sqrt` is correctly rounded** in the default environment.
  `sqrt(-0.0)` is `-0.0`, and `sqrt(+inf)` is `+inf` (F.10.4.5). A
  negative operand, including `-inf`, is an invalid operation. It gives a
  quiet NaN, and the C view permits any quiet NaN, of either sign and with
  any payload, but `__builtin_sqrt` on it is stuck (see below). A quiet NaN
  operand gives any quiet NaN. A signalling NaN operand may give
  anything, a non-NaN included (`sqrt_values`). As for the arithmetic, the choice is
  made at the operation, and the value is then data.
- `fabs` is never undefined, except on an indeterminate operand, which
  is in the slice of the semantics (`NodeInSlice`) and has no step, as
  for any use of an indeterminate value. The operand's accesses are
  settled when the builtin returns, as for the other builtins (C17
  6.5.2.2p10).
- **Stuck: a `__builtin_sqrt` with a domain error** (`sqrtDomainError`: a
  negative operand other than `-0.0`, `-inf` included; C17 7.12.7.5p2).
  The profile has `math_errhandling & MATH_ERRNO`: `lean-cc` accepts
  `-fmath-errno`, GCC's default, and rejects `-fno-math-errno`. So such a
  call sets `errno` to `EDOM` (7.12.1p2), and GCC calls the library's
  `sqrt` to do so. `errno` is the environment's state, and the semantics
  does not model that effect. `Red.fltBuiltin` has no step there, and
  `__builtin_sqrt` is not in `NodeInSlice`, so such a call is stuck:
  outside the semantics, not undefined (`sqrt_step`). A NaN operand of
  either kind is no domain error and leaves `errno` alone; only a quiet
  one is sure to give a quiet NaN.
  - **This is a known gap, not a property of C.** C17 defines the
    library function's call, and GCC's builtin means it: it returns an
    implementation-defined value, a NaN on this profile, and with
    `math_errhandling & MATH_ERRNO`, as on this profile, sets `errno` to
    `EDOM` (7.12.1p2, 7.12.7.5p2). Being
    stuck makes a defined program fall outside the semantics. No program
    of the theorems' domain reaches it, because the intake refuses
    `__builtin_sqrt` (`slice.expr`). It stays stuck until `errno` is
    modelled, which belongs with the contracts of the C library's
    functions (math domain errors set `errno`), and gets a step then.
- A `__builtin_sqrt` on an indeterminate operand (`.undef`, `.mixed`) is
  undefined, as for `fabs` and any use of an indeterminate value. As it is not in
  `NodeInSlice`, this is a rule of its own, `RedUB.sqrtOperand`, for an
  operand that is not a `double` value (`sqrt_indet_ub`).
- `__builtin_inf()`, `__builtin_huge_val()` and their `f` forms, and
  `__builtin_nan("")` and `__builtin_nanf("")`, are constants for the
  frontend: positive infinity, and the default quiet NaN, which is
  positive. They are `floatConst` nodes, which `Red.floatConst`
  evaluates. A `__builtin_nan` with a non-empty payload string is
  refused by the frontend.
- **Refused by the frontend** (`unsupported.builtin`), so they have no
  rule: `__builtin_sqrtf`, `__builtin_fmin` and `__builtin_fmax`. The C
  view already has their operations (`IEEEFloat.C.BinOp.fmin`, `fmax`),
  for when the frontend gives them nodes.
- **Nodes without a rule** (lean-c-frontend#230, #195): `__builtin_fabsf`
  and `__builtin_fabsl`, the `fabs` node at `float` and `long double`;
  `__builtin_copysign` and the roundings to an integral value
  (`__builtin_floor`, `ceil`, `trunc`, `round`, `rint`, with their `f` and
  `l` forms; `Builtin.copysign`, `Builtin.toIntegral`); and Clang's
  elementwise minimum and maximum, `__builtin_elementwise_minimum`,
  `maximum`, `minimumnum` and `maximumnum` (`Builtin.elementwise`), which
  are Clang extensions (C17's `fmin` and `fmax` are 7.12.12.2–3) and nodes
  only with the frontend's `Options.elementwiseBuiltins`, which the driver
  does not set (from the driver an undeclared use is `unsupported.builtin`,
  and a use of one the program declares as a function is an ordinary
  call). Where each one
  gets stuck (outside the semantics, not undefined) differs:
  - `fabsf` and `fabsl`: `kidsOf` unfolds `fabs`'s operand at every type
    (`nodes_without_rule_kids`), so the operand is evaluated first, and
    that evaluation can itself be undefined or stuck, as
    `__builtin_fabsf(*(float *)0)` is undefined in its operand (C17
    6.5.3.2p4; `nodes_without_rule_operand_boundary` shows it for any
    operand redex in the slice with no step, which the null load
    illustrates). Once the operand is a value, the node is stuck.
    `Red.fltBuiltin` asks for the node's type to be `double`, so
    `fabsf` and `fabsl` have no step on any operand value, a `.f64`
    included. Such a value is a `long double` of `double`'s format
    (`Target.x86_64_linux_ldbl64`), where `fabsl` of a `.f64` would
    compute the right value. So the rule is more conservative, not more
    correct: it is restricted to `double` until a `long double` `fabs` is
    admitted. They also have no `RedUB` rule of their own, and
    `NodeInSlice` has `fabs` only at `double` (`fabs_off_double_stuck`,
    `fabsf_fabsl_stuck`).
  - The others are stuck as source expressions, at their own position,
    before any of their operands is evaluated: `kidsOf` does not unfold
    them, `Plug` reaches nothing inside them, no rule steps them, there
    is no `RedUB`, and they are not in `NodeInSlice` at any type
    (`nodes_without_rule_kids`, `nodes_without_rule_stuck`,
    `nodes_without_rule_operand_boundary`).
- **The intake** (`Frontend/Slice`, `ExprNode.forbidden?`) refuses
  `__builtin_fabs`, at every type (`fabsf` and `fabsl` included), and
  `__builtin_sqrt` under `slice.expr`, and the other nodes without a rule
  under `slice.builtin` (tests/intake/reject/builtin-fabsf.c,
  builtin-rounding.c, builtin-copysign.c).
  Tests: `VerifiedCC/C/SemTestsBuiltins2.lean` (`fabs_values`,
  `sqrt_values`, `sqrt_domain`, `fabs_step`, `sqrt_step`, `sqrt_indet_ub`, `fltb_indet_ub`,
  `fabs_off_double_stuck`, `fabsf_fabsl_stuck`, `nodes_without_rule_kids`,
  `nodes_without_rule_stuck`, `nodes_without_rule_operand_boundary`,
  `frontend_float_builtins`).

## Floating compound assignment and `++`/`--` (`Red.fcompound`, `Red.fincDec`, `FltCompound.lean`, milestone 4)

`l op= r` is `l = l op (r)` with `l` evaluated once (C11 6.5.16.2p3), and
`++l`, `--l` are `l += 1`, `l -= 1` (6.5.3.1p2; the postfix forms the
same, with the old value as the result, 6.5.2.4p2). The frontend gives
each compound assignment its computation type `ct`, the kind of `ct`,
and the two conversions: `tc` of `l`'s value to `ct` and `fc` of the
result back to `l`'s type. For the operators with a floating form
(`+ - * /`) and a floating operand, `ct` is the common real type of the
usual arithmetic conversions of `l`'s type and `r`'s (6.3.1.8p1), a
floating type, and `r` is already converted to it
(`SemTestsFltCompoundFrontend`); the shifts promote their operands
separately (6.5.7p3), but have no floating form. When `ct` is a floating
type with a modelled target format (`fltFmt`), the node has the floating rules, separate from the integer ones
(`Red.compound`, `Red.incDec`) but with the same accesses:

* **Compound assignment** (`Red.fcompound`): `l` is read once
  (`Mem.Load`), converted to `ct` by `tc` (`Conv`), combined with `r` by
  `FltArith` in `ct`'s format (any result the C view permits, *Floating
  point*), converted back by `fc` and stored; the value is the stored
  value (6.5.16p3). `op` is one of `+ - * /`: the others need integer
  operands (6.5.16.2p2 with 6.5.5p2, 6.5.7p2, 6.5.10p2–6.5.12p2), and the
  frontend rejects them (`frontend_rejected`). The format is the node's
  kind (`arithFltOf`), not the operands' (`fcompound_kind_mismatch`).
  The conversion of `l`'s value to `ct` is exact when the value is
  representable in `ct`, and otherwise rounds to nearest (6.3.1.4p2):
  `int i = 16777217; i += -16777216.0f;` computes in `float`, so `i` is
  first rounded to `16777216.0f` and the result is `0`, not `1`
  (`fcompound_input_rounds`). The mixed cases follow from the
  conversions, and need no rule of their own:
  * `d += 1.5` for a `double d` computes in `double`
    (`fcompound_double_add`);
  * a `float` object with a `double` right operand computes in `double`,
    and the operand is not narrowed first:
    `float x = 0x1p24f; x += -16777217.0;` stores `-1.0f`, where
    narrowing `-16777217.0` to `float` first would give `+0.0f`
    (`fcompound_no_early_narrow`);
  * `i += 1.5` for an `int i` computes in `double` too and truncates the
    sum back to `int` toward zero (6.3.1.4p1): from `0`, the result is
    `1` (`fcompound_int_trunc`). If the truncated sum is out of `int`'s
    range, or is a NaN or an infinity, the conversion back is undefined
    (6.3.1.4p1; C11 4p2 for NaNs and infinities, which it does not
    define), so the redex, a node of the slice, has no step:
    `i += 3e9` and `i += INFINITY` are undefined
    (`fcompound_int_range_ub`, `fcompound_int_inf_ub`). Ordinary C, not
    Annex F's unspecified value (F.4; *Floating point*). Where the
    placement of a block decides the sum, as for an `int` holding a
    pointer's byte, the step is undefined if some placement puts it out
    of range (`RedUB.placed`, `fcompound_placement_ub`);
  * `f += 1.0` for a `float f` computes in `double` (the constant is a
    `double`), widening `f` exactly and narrowing the sum by rounding to
    nearest (6.3.1.5p1, F.3): `f += 16777217.0` from `0.0f` stores
    `16777216.0f`, not `16777218.0f` (`fcompound_float_rounds`), and an
    out-of-range sum becomes an infinity, not undefined (F.3, as for a
    cast: `f += 1e300` stores `+∞`, `fcompound_float_narrow`);
  * `f *= 2` computes in `float`, the right operand the `int` `2`
    converted to `float` by the frontend;
  * `x -= 1.0f` for a `long long x` computes in `float`: `x` is rounded
    to `float` (6.3.1.4p2, `intToFlt`), and the result truncated back;
  * `double d = 1.0; d /= 0.0;` stores and gives `+∞` (F.3; a negative
    `d` gives `-∞`, a zero `d` a NaN; `fcompound_div`);
  * `_Bool b = 0; b += 0.5;` converts the sum back by a comparison with 0
    (6.3.1.2), so `b` becomes `1`, not the truncation `0`
    (`fcompound_bool_step`). The frontend tags that conversion `assign`,
    which for a floating value to `_Bool` means the comparison; the
    semantics has it only as `toBool` (`Conv.fltToInt` excludes
    `_Bool`), so the rule converts back by `fltBack`: `toBool` to
    `_Bool`, the node's own tag otherwise.

  The read of `l` takes part in the conflict check with the right
  operand's footprint, and the store in the write check with both
  operands', exactly as for integers (*Unsequenced accesses*:
  `CompoundNoConflict`; `fcompound_read_conflict_ub`, `fcompound_clash_ub`,
  and `fcompound_after_call_ok` for `d += f(d = 0.0)`).
* **`++`/`--`** (`Red.fincDec`): on a floating `l`, `ct` is `l`'s own
  type (the usual arithmetic conversions of a floating type and `int`,
  6.3.1.8p1), so there is no conversion: the value read, plus or minus
  `1.0` in `l`'s format (`fltOne`, the `int` `1` converted exactly,
  6.3.1.4p2) by `FltArith`, is stored. A prefix operator's value is the
  stored value, a postfix one's the value read, bit for bit
  (`fincDec_post`, `fincDec_pre_dec`, `fincDec_float`). The arithmetic
  is total: with `double d = DBL_MAX;`, `++d` gives and stores `DBL_MAX`,
  and `--x` of a variable holding an infinity an infinity (F.3,
  `fincDec_dblMax`, `fincDec_edges`); the update is undefined only
  through the access (an indeterminate value, an unsequenced write
  clash). A quiet NaN gives a quiet NaN; a
  signalling NaN may give any value, a number included (F.2.1, the C
  view's reading), while a postfix operator's value is still the
  signalling NaN's bits (`fincDec_snan`). There is no conversion back, so
  no result is undefined. The update is unsequenced with the operand's
  side effects, as for integers (`fincDec_clash_ub`).

The rules are relations, through `FltArith` and `FltConv`: where the
C view permits several results (a NaN of either sign, anything for a
signalling-NaN operand), the step may take any of them (*Floating
point*). The choice is the implementation's, not the program's, so it
is not angelic: `Step.exprUBSome` can add an undefined branch when some
permitted result has no conversion back (under `RedUB.fcompoundBack`'s
premises; docs/design/FLOATS.md, *The compound step's undefined
branches*). `int i = 0; i += x;` with `x` a signalling NaN may compute
`0.0`, which converts back, or a NaN, which does not: undefined
(`fcompound_snan_ub`). `RedUB.fcompoundBack` applies only to a node of
the slice (`FltCompoundInSlice`), so a node outside it, whose
conversion back has no result for any value, stays stuck
(`fcompound_back_out_no_ub`). Where every permitted result converts
back, as to `_Bool` (6.3.1.2: a comparison with 0, defined for NaNs and
infinities too), `RedUB.fcompoundBack` does not apply:
`_Bool b = 0; b += x;` with `x` a signalling NaN is undefined at most
through a placement (`fcompound_bool_back_total`). No step is undefined
for a reason the integer rules do not have, except the conversion back
to an integer type other than `_Bool`.

`NodeInSlice` covers a floating compound assignment when, besides the
non-volatile lvalue with an access, `op` has a floating form, `ct` is
a floating type whose modelled target format (`fltFmt`) is the kind's, and both conversions are
conversions of the slice (`FltCompoundInSlice`, `ConvInSlice`, the
conversion back taken as `fltBack`; `fcompound_back_out`,
`fcompound_tc_out`); and a
floating `++`/`--` when `l`'s type is a floating type with a modelled
target format (`fltFmt`), `ct` is that type and the kind is its format (`FltIncDecInSlice`). So such a node
with no step is undefined (`fcompound_inSlice`, `fincDec_inSlice`; an
`__int128` left operand too, whose floating conversions are in *Small
constructs*, `fcompound_int128_inSlice`).
Outside the slice, and so stuck rather than undefined, are (each a
refusal, not a claim about C):

* a volatile left operand (`fcompound_volatile_out`), as for integers
  (*Volatile accesses*): the rules ask a non-volatile lvalue, so such a
  node has no step (`fcompound_volatile_stuck`);
* a floating type with no modelled format (`fltFmt` is `none`: `long
  double` on the default target, x87 extended).

The `fenvAccess` flag of the nodes is ignored, as for `arith`: a
floating operation in the scope of `#pragma STDC FENV_ACCESS ON` is
refused by the intake (`slice.fenv`), and the profile's dialect has the
default environment (*Floating point*). The intake refuses floating
types altogether for now, so no program of the theorems' domain reaches
these rules yet.

## Enumerated types and the floating types (`EnumFloat.lean`, `Red.convEnumFlt`, `RedUB.enumFlt`)

An enumerated type is an integer type (C17 6.2.5p17), so a conversion
between it and a real floating type is one of 6.3.1.4. Its values are
taken to be those of its compatible integer type (6.7.2.2p4: `char`, a
signed or an unsigned integer type, implementation-defined, able to
represent every constant), *(choice, as GCC; C23 6.7.2.2 makes it the
underlying type's)*. That type is GCC's choice: `unsigned
int` when no constant is negative, `int` otherwise, a wider type when
the constants need it, the smallest that holds them with GCC's `packed`
attribute, or a C23 fixed underlying type as written (GCC's
`-fshort-enums` would make every enumeration short; the driver refuses
it as ABI-changing, so the frontend's choice is `packed`'s only). The
frontend records it as `EnumInfo.compatible`, and
`enumCompat` reads it from the unit's enum table. So the conversion is
`Conv`'s between the compatible type and the floating type
(`enumFltConvTys` replaces the enumerated type by it):

* to the floating type (`usualArith`, `assign`, `cast`; `Conv.intToFlt`,
  `Conv.wideToFlt` for `enum W : __int128`): exact when representable,
  otherwise rounded to nearest, ties to even (6.3.1.4p2, F.3), as GCC
  (a C23 `enum : unsigned __int128` value that rounds beyond `float`'s
  range gives `+∞`, `Conv.wideToFlt`'s choice under *Small constructs*,
  where 6.3.1.4p2 alone would make it undefined):
  `float f = e;` with `e` holding `16777217` is `16777216.0f`, and
  an `enum U` value holding `4294967295` (`enum U` compatible with
  `unsigned int`) converts to `4294967295.0` (`enum_to_float_rounds`,
  `enum_uintmax_to_double`; `enum_to_double`, `senum_to_double`,
  `wenum_to_double`, `benum_to_double`);
* from the floating type (`assign`, `cast`; `Conv.fltToInt`,
  `Conv.fltToWide`): truncated toward zero when the result is in the
  compatible type's range (`enum U e = 2.9;` is `2`; `(enum U)-0.9` is
  `0`, inside the footnote's `(-1, UINT_MAX + 1)`; `255.5` to a packed
  enumeration compatible with `unsigned char` is `255`: `double_to_enum`,
  `negPoint9_to_enum`, `double_to_senum`, `double_to_penum`,
  `double_to_wenum`), as GCC gives. Otherwise the integral part cannot
  be represented by the type, which is undefined (6.3.1.4p1): `(enum
  U)-1.0`, `enum U e = 0x1p32;`, `256.0` to the packed enumeration; so
  are a NaN and an infinity (4p2) and, by the model's rule for
  indeterminate values, an indeterminate value (`negOne_to_enum_ub`,
  `two32_to_enum_ub`, `two56_to_penum_ub`, `nan_to_enum_ub`,
  `undef_to_enum_ub`). The range is the compatible type's, not the
  constants': a value that no constant names is a value of the type
  (6.7.2.2p4), as GCC treats it.

The kinds are those of `Conv`'s floating rules (`Red.convEnumFlt` asks
for `usualArith`, `assign` or `cast`; `convEnumFlt_kinds`). The frontend
gives `assign` for a return or an initialiser and `cast` for a cast. In
`e + 1.0` it applies the integer promotions to `e` first
(`intPromotion`: to `unsigned int` for an `enum U` compatible with it,
to `int` for a packed enumeration compatible with `unsigned char`). So
the floating conversion there is from an integer type (`frontend_enum_float_conv`, `promotion_not_enumFlt`).
That promotion has no rule (the integer conversions of an enumerated
value are outside the semantics, below), so mixed arithmetic such as
`(enum U)2.9 + 1.0` is still stuck after the cast: `Red.convEnumFlt`
covers a direct conversion between an enumerated and a floating type,
not the promotion sequence of 6.3.1.8. `Conv` takes
the target only, not a unit's tables, so the enumerated type is replaced
in the redex rule, which has the unit (`X.act.unit`). For the same
reason `NodeInSlice` cannot see the table: a conversion between an
enumerated and a floating type is not `RedInSlice`, and its undefined
cases are `RedUB.enumFlt`, for a conversion of the same kinds with no
step whose conversion on the compatible type is of the slice
(`ConvInSlice`; `enumFlt_ub_kinds`; the table is the activation's
unit's: `unit1_to_enum`, `unit1_to_enum_ub`;
`enum_to_double_not_ub`: a defined one is not undefined). This is the
pattern of `RedUB.nullptrAccess` and `RedUB.bitField`.

A complex type is a floating type too (6.2.5p11), so a conversion
between an enumerated type and a complex type is the same replacement:
`Conv` between the compatible type and the complex type (`intToCplx`,
`wideToCplx`, `cplxToInt`, `cplxToWide`; *Complex types*), the
imaginary part `+0` to the complex type and discarded from it (6.3.1.7):
`(double _Complex)e` for an `enum U` `e` holding `2` is `2 + 0i`, and
`(enum U)(2.9 + 1i)` is `2` (`enum_to_cplx`, `senum_to_cplx`,
`cplx_to_enum`, `frontend_enum_cplx_conv`). The real part is truncated
toward zero first and only the integral part is checked (6.3.1.7p2,
6.3.1.4p1, and 4p2 for an infinity or a NaN; `fltToInt`): it is undefined when that integral part is out
of the compatible type's range, or the real part is an infinity or a NaN,
as from a real floating type (`cplx_to_enum_ub`), so for an enum
compatible with `unsigned int` a real part `-0.5` converts to `0`. From a complex type to a C23 `enum
B : bool` the conversion is `_Bool`'s (`toBool`), stuck as from a real
floating type.

Refused (stuck, not undefined; *Restrictions*):

* an incomplete enumerated type (a GNU forward declaration `enum F;`
  never completed), which has no compatible type (`enumCompat` gives
  none). GCC refuses a conversion to it ("conversion to incomplete
  type"), and so does the frontend since lean-c-frontend 1fc0531
  (`conv.incomplete`, kim-em/lean-c-frontend#176, also when the type is
  completed later in the unit; `frontend_enum_compat`);
  `incomplete_enum_stuck` runs a hand-built cast to one, which is stuck;
* a floating value (real or complex) converted to a C23 enumeration
  with the fixed underlying type `bool`: the frontend tags it `assign`, and `Conv` has
  the conversion of a floating value to `_Bool` (6.3.1.2) by `toBool`
  only, so `ConvInSlice` refuses it (`benum_from_double_stuck`). GCC
  gives the truth value (`0.5` gives `1`). From such an enumeration to a
  floating type is defined (`benum_to_double`);
* `long double` where it has no format: on `x86_64_linux` it is x87's
  80-bit type, which has no values here (the frontend refuses it as a
  value). On a target whose `long double` is binary64
  (`x86_64_linux_ldbl64`), `fltFmt` gives it `.f64`, and these rules
  cover it as they cover `double`.

The other conversions of an enumerated value (to and from the integer
types, the integer promotions) and enumerated objects stay outside the
semantics (*Small constructs*). The conversion to `_Bool` already steps
(`Conv.toBool` looks at the value, not the source type), so `(_Bool)(enum
U)2.9` is `1`; it is not of the slice (`ConvInSlice .toBool` asks for a
scalar source), so on an indeterminate value it is stuck, not
undefined. So a program reaches these
rules through a cast or a function's result: `(double)(enum U)2.9` is
`2.0`. The intake refuses enumerated types (`slice.type`,
`tests/intake/reject/enum-to-float.c` and `float-to-enum.c`), so no
program of the theorems' domain reaches them yet, and the compiler is
unchanged (decision 24: the semantics ahead of compiler support).

## Expressions (`Expr.lean`)

### Evaluation positions and order

A full expression is evaluated by small steps. A runtime expression
(`RExpr`) is the frontend's expression as far as evaluated: `src e`
(untouched), `val v fp` (an rvalue), `loc p fp` (an lvalue or function
designator), `op n ty kids` (the frontend's node `n`, with its operands
as runtime expressions), `seqd` (a sequenced operator past its first
operand), `hole fp` (a call in progress), or `pend st e` (`e` with a
store not yet made, *Deferred stores and early reads*).

`Plug e r r' e'` says that `r` is a subexpression of `e` that may be
evaluated next. Any operand of a node may take the next step, so the
operands of a node interleave in every possible way. This is the
nondeterminism of unspecified evaluation order (6.5p3: the order of
evaluation of subexpressions is unspecified, except as specified; 5.1.2.3p3:
unsequenced evaluations may overlap), exactly as the frontend's
sequencing table (`docs/AST.md`, *Sequencing*) gives it:

* **unsequenced**: the operands of `arith`, `cmp`, `ptrAdd`, `ptrDiff`,
  `assign`, `compoundAssign`, `ptrCompoundAssign`, and a call's function
  designator and arguments: all in `kids`, any may step;
* **sequenced**: the first operand of `&&`, `||`, `?:` and `,` alone
  (6.5.13p4, 6.5.14p4, 6.5.15p4, 6.5.17p2); then `seqd` evaluates the
  operand chosen (for `&&` and `||` only if needed, for `?:` exactly one);
* **function calls** are indeterminately sequenced with the rest of the
  calling expression (6.5.2.2p10): while the callee runs, the caller's
  whole expression waits (`hole`), so the callee's evaluation is never
  interleaved with the caller's;
* **stores** of assignments and increments happen when the node itself
  reduces, after both operands' value computations (6.5.16p3,
  6.5.2.4p2), or later, before the next sequence point (*Deferred stores
  and early reads*).

### Deferred stores and early reads (`Red.defer`, `Red.pendFire`, `Red.pendLift`, `Red.compoundRead`, `Red.compoundHeld`, `Red.compoundDrop`)

C17 orders the side effect of an assignment, a compound assignment or
`++`/`--` (the store) after the value computations of the operands
(6.5.16p3, 6.5.2.4p2) and before a sequence point that is sequenced
after the expression (5.1.2.3p3): the end of the full expression, of
the first operand of `,`, `&&`, `||` or `?:` that holds it, or of the
arguments of a call that holds it (6.5.2.2p10). A sequence point in an
unsequenced sibling does not order it: with `(x = 1) + f()` the store
may come after `f` returns, as `f`'s body is indeterminately sequenced
with it (6.5.2.2p10). The value computation of the enclosing expression
may come before the store. A read-modify-write (a compound assignment,
`++`, `--`) is besides a single evaluation with respect to an
indeterminately sequenced call (6.5.16.2p3, 6.5.2.4p2): no call runs
between its read and its store, so `x++ + f()` does not split the
increment around `f`. The read of a compound assignment's left operand is a
value computation of that operand (6.5.16.2p3: `E1 op= E2` is
`E1 = E1 op (E2)` with `E1` evaluated once), unsequenced with the side
effects of the right operand (6.5p2), but sequenced after any call in the
right operand: with respect to an indeterminately sequenced call, the
operation is a single evaluation (6.5.16.2p3, 6.5.2.2p10). The rules of
the operators make the store when the node reduces, and the read once
the right operand is a value. Two generic rules give the other orders,
except those listed in *Known imprecisions*.
They change no footprint, so the conflict checks are those of the
step they reorder. The tests are in `C/SemTestsEvalOrder.lean` and
`C/SemTestsEvalOrderSteps.lean`.

* **A deferred store** (`Red.defer`). A step of a non-volatile store to
  a scalar object (`storeLhs`: `=`, `op=`, `+=` on a pointer, GNU `i +=
  p`, prefix and postfix `++` and `--`; the designator a `.loc`) may
  leave its store pending: the result is `pend st (val v fp)`, with the
  step's value and footprint, and the memory is the step's with the
  bytes it stored put back. `st` holds those bytes and where they go:
  the step's write, the last access in its footprint, and whether the
  step is a read-modify-write's (`PendStore.rmw`: `op=`, `++`, `--`,
  `rmwNode`) or an assignment's. The write is already in `fp`, so a
  conflict with it is found whether or not the store has been made.
  A store through an ambiguous pointer whose choice is not yet made is
  not deferred (`m.commit p true = m`, `defer_amb_refused`): the choice
  is part of the store, and making it now with the store later would
  let an access in between, a callee's in `(*p = 1) + f()`, see the old
  bytes with the choice already made, an order C17 does not have. That
  store is made at once, conservatively (fewer orders, which cannot
  create undefined behaviour). <a id="c17-33"></a>*More defined than C17 (6.5.16p3, 6.5p2): forbids* treating as undefined an execution whose conflict arises only in the order that uses a store's value through an unresolved ambiguous pointer before the store (`u.bytes[(*p = 1) - 1]` with `p` possibly designating `u.i` cannot read the old byte), and returning the old byte in that order: with `u.i` zero and `p` committing to `u.i`, the read sees the new low byte, 1, never the old 0 (`Red.defer` cannot let the dependent read run before the store).
* **Making it** (`Red.pendFire`): at any later step, the bytes are
  written into the object. It must still be alive (a callee may have
  freed it); otherwise the store is undefined (6.2.4p2: `RedInSlice` of
  `pend`, `Step.exprUB`).
* **How late** (`Red.pendLift`, `Red.pendLiftSeqd`). The value of an
  operand with a pending store is no value yet for its node, so the node
  waits, unless the store is lifted out of it. It is lifted out of an
  operand of an unsequenced operator (`liftThrough`: conversions,
  arithmetic, comparisons, `*`, `&`, members, pointer arithmetic,
  also on a pointer to a VLA, whose element size reads only the saved
  bounds (`vm_ptr_add_lifts_pend`), assignments, `++`/`--`, and the
  parts `__real__` and `__imag__`: `u.d = __real__ (u.z = 2.0) + 1.0`
  may store to `u.z` last, `pend_lift_part`) and out of the last operand of `&&`, `||`,
  `?:` and the comma (`liftSeqd`), after which no sequence point comes.
  It is not lifted out of a call's designator or arguments or a
  builtin's operands, which come before the call (6.5.2.2p10), nor out
  of the first operand of a sequenced operator, which a sequence point
  follows, nor out of anything else (a compound literal's initialiser,
  `va_arg`, conservatively). So the store is made before that call,
  that sequence point, and the end of the full expression: no step
  takes a full expression, or a call's operand or a sequenced
  operator's first operand, until it is done (`.val` or `.loc`), and
  `pend` is not done. So a pending store is never taken as a completed
  operand or a full expression's result (`pend_not_done`,
  `pend_no_completion`); it may be in an expression suspended at a call
  or a statement expression (`Cont.stmtExpr`) in another operand, where
  it is made after the return (`order_call_resume`).
* **Calls in another operand.** An assignment's store pending in one
  operand may still be pending when a call in another starts
  (`(g.i = 1) + f()`). C17 allows that: the store is indeterminately
  sequenced with the call's body (6.5.2.2p10), entirely before it or
  entirely after. The model cannot make it in the middle: `pendFire` is
  a step of the caller's expression, and while the callee runs the
  caller's expression waits (`hole`), so the store comes before the call
  or after its return. If `f` reads `g.i`, it reads the old or the new
  value, both defined (`order_call_reads_old`, `order_call_reads_new`).
  A read-modify-write is different: with respect to an indeterminately
  sequenced call it is a single evaluation (6.5.2.4p2, 6.5.16.2p3), so
  the call comes before its read or after its store, never between. So
  no call or statement expression starts while one is in progress
  (`RExpr.rmwOpen`, a premise of `Step.call` and `Step.stmtExprS`): a
  pending store of one (`g.i++ + f()`), or a compound with its read
  held. Nor is one that cannot start undefined then (`Step.callUB`,
  `Step.stmtExprUB`; `call_ub_rmw_blocked`,
  `stmt_expr_ub_rmw_blocked`): it waits for the read-modify-write as
  its start does. The store is made first, or the compound steps
  (`order_call_rmw_blocked`); after the call returns, the pending store
  of an assignment is still in the suspended expression and is made then
  (`order_call_resume`, and through a store lifted past the `+`,
  `order_call_resume_lifted`). An atomic operation is sequenced like a
  call (*Atomics*), and is treated as one (ruling of 2026-12-17, which
  makes the earlier rule that a pending store is made before any atomic
  operation match the rule for calls): no atomic operation runs while a
  read-modify-write is in progress (`RExpr.rmwOpen`, a premise of
  `Step.atomic` and `Step.atomicVol`; `atomic_rmw_blocked`,
  `atomic_vol_rmw_blocked`; and of their undefined cases,
  `Step.atomicUB`, `Step.atomicVolUB`, `Step.atomicUBSome`;
  `atomic_ub_rmw_blocked`, `atomic_vol_ub_rmw_blocked`,
  `atomic_ub_some_rmw_blocked`), while an assignment's pending store may
  straddle it, `(x = 1) + atomic_load(&a)` making the store after the
  load (`atomic_straddle`). Builtins that act as callees
  (`__builtin_memcpy`, the overflow builtins) are one step, so nothing
  interleaves with them, but they are no call, and a read-modify-write
  in progress does not hold them back (*Known imprecisions*,
  `rmw_builtin_steps`). With threads (PR #149), the store and the call
  are indeterminately sequenced (5.1.2.3p3): the store is before the
  call or after its return, one or the other. When it is before, it is
  sequenced before the callee's actions, and another thread
  synchronising with the callee may see it. What C17 does not guarantee
  is that it is always before.
* **An early read** (`Red.compoundRead`). A compound assignment
  (`compoundLhs`: `op=`, `+=` on a pointer, GNU `i += p`) whose right
  operand is still being evaluated may read its left operand's bytes
  now and hold them as a third operand. The read must have a result
  (`Mem.Load`); when it has none, in some placement of the unplaced
  objects (`Mem.RevealMore`), it is undefined (`RedUB.earlyRead`,
  `early_read_dead_ub`), as that order is, provided no call is left in
  the right operand (`RExpr.earlyOk false`: with one, the read comes
  after it if it is made, conservatively). The read must leave the
  memory as it is: one that would expose an object (pointer fragments
  read as an integer) or commit an ambiguous pointer is not made early
  (`compound_read_expose_refused`), but when the compound steps, with
  its exposures. The bytes are held undecoded. Bytes read as a
  pointer are held only when they are a pointer copied whole
  (`heldBytes`, `Mem.wholePtr`), which decode to it whatever the memory.
  Other bytes read as a pointer are an integer's (`Mem.Decode.ptrInts`,
  `Mem.Decode.fnInts`), whose conversion depends on the memory when it
  is made: the objects exposed and alive, the placement it reveals, and
  the ambiguity identifier it takes (`Mem.ambNext`), none of which the
  early read keeps, as it leaves the memory as it is. So such a read, or
  an indeterminate one, is not made early, conservatively, but when the
  compound steps (`compound_read_ptr_ints_refused`).
  The right operand must have no builtin left to evaluate, as the read
  comes after the builtin's accesses (`RExpr.earlyOk true`, also in the
  later operands of a sequenced operator past its first,
  `seqRestEarlyOk`: conservatively, in both arms of `?:`, and no
  statement expression or atomic operation either, but a compound
  literal's initialisers are looked into, `compound_read_lit`; a
  complex constant has no effect and a part is as its operand, so
  `u.d += (u.z = 2.0, (double)1.0i)` may read `u.d` first,
  `early_ok_cplx_const`, though `__builtin_complex` is a builtin;
  `compound_read_builtin_refused`, `seq_rest_call`). The nodes of a
  variable length array (`vlaSizeof`, `vmPtrAdd`, `vmPtrDiff`) are looked
  into too, with the element size until it is started
  (`SemTestsVla.compound_early_past_vla`: `g.c += (g.i = 2, sizeof a >
  0)` may read `g.c` before the store). A call it may still
  make does not hold the read back, as the call may not be made
  (`compound_read_cond_call`: `g.c += ((g.i = 2, 0) ? f() : 1)`), but
  the read comes after any call in it that is made: when one is ready
  (`CallReadyIn`) the held read is given up (`Red.compoundDrop`), and
  none is made while one is (`compound_read_call_drop`), so `x += f(x =
  4)` reads 4. As the two need opposite conditions, they do not
  alternate without the right operand going on. `Red.compoundHeld`
  then makes the compound's step as if the object held the bytes read;
  the step stores to exactly those bytes, and must make its store (a
  value, not a store deferred by `Red.defer`, which would put back the
  object's present bytes), so its result is the compound with the
  earlier read. Its undefined cases are those of that step
  (`RedUB.held`, `held_placement_ub`); when it has none, neither has
  the node with its read held, which is of the slice, so the order is
  undefined by `Step.exprUB` (`held_no_step_ub`). The read's conflict
  check is the compound's
  (`CompoundNoConflict`), with the same footprint: the right operand's
  accesses after an early read are all unsequenced with it (a call in
  it gives the read up, and none in another operand starts while the
  read is held).

So `g.c += (g.i = 2, 1)`, with `g` a union of `int i` and `char c`
and `g.i` zero, gives 3 (the read after the store to `g.i`) or 1 (the
read before it), and `g.b[g.i++]` reads `g.b[0]` before or after the
increment's store (`order_postfix_old`, `order_postfix_new`,
`order_compound_early`). When the value read selects the object of a
later access, the other order can make a conflict: `a[g.b[g.i++]]++ +
a[0]`, `a[g.b[(g.i = 1) - 1]]++ + a[0]` and `a[g.c += (g.i = 2, 1)]++ +
a[1]` are undefined (6.5p2), each in the order that reads 0 or 1
(`order_postfix_member_ub`, `order_assign_member_ub`,
`order_compound_member_ub`): the pending store is lifted along the whole
path to the `+` (`pend_lift_path`), where `Step.exprConflictUB` finds
the conflict (`order_postfix_member_conflict_ub`). For the first, a
trace from the frontend's expression reads `g.b[0]` under the pending
store, then makes the store (`Red.pendFire`) before the increment of
`a[0]`, which is no less an order that reads 0. Its steps are each a
`Step.exprStep` with no conflict yet, until the read of `a[0]`, after
which `Step.exprConflictUB` gives `.wrong` (`deferred_order_wrong`).

Not reordered (fewer orders than C17, and undefined executions are
missed: *Known imprecisions*, *Stores made when the node reduces* and
*Volatile and bit-field compound assignments read last*): the store of
a bit-field (`Red.bfAssign` and its kin), of a volatile object
(`VolStep`, `VolRMW`: an event, *Volatile read-modify-write*), of a
structure or union (`Red.assignAgg`); the read of a compound
assignment to a bit-field or a volatile object. (A compound literal's
initialisation, `Red.litStore`, is not deferred either, but its value is
the object initialised, 6.5.2.5p5, so no order is lost by it.) The compiler makes every store when its node reduces
and every compound read last, which are among the orders allowed.

### Unsequenced accesses (6.5p2)

Each value carries the footprint of its evaluation in the current full
expression: the reads and writes it made (`Touch`), each marked
`settled` if it is sequenced before the value computation of that
expression. A sequence point inside the expression settles everything
before it: the first operand of `,`, `&&`, `||` and `?:` (6.5.17p2,
6.5.13p4, 6.5.14p4, 6.5.15p4: `Footprint.settle` in `Red.commaL`,
`logAndL`, `logOrL`, `condL`; for `&&` and `||` also when the second
operand is skipped, so `x = (x++ && 1)` is defined,
`and_short_circuit_settles`), and a call's designator and arguments
(6.5.2.2p10: the sequence point before the call; settled when the call's
value fills its `hole`, `Step.retInternal`, `Step.extRet`), and likewise
the operands of a byte swap, a bit count, an overflow-checking builtin or
`__builtin_memcpy` when it returns (`Red.builtin`, `Red.overflow`,
`Red.memcpy`, `Red.memcpyZero`, *Builtins*). Those settled by a call are
marked so (`byCall`, `Footprint.settleCall`), which only the read of a
compound assignment looks at (below). Sibling operands are still checked
against each other whatever settled them (`Conflict`), though an access
made before a call's body is sequenced before every access after the
call (6.5.2.2p10, 5.1.2.3p3); a store is checked against its operands'
unsettled side effects only (`WriteClash`, so `x = h(x = 1)` is
defined). With `x = y = 0` and `pick()` returning `x ? &x : &y`, `*pick() += (x =
1, 1)`, `(*pick() += v) + (x = 1)` and `(p = pick(), *p += v) + (x =
1)` are defined in C17, and go wrong here when `pick` runs after `x =
1` and returns `&x`; so do `(x = 1) + (peek() && x)` with `peek()`
returning `x`, and, with `flag` 0 initially, `((x = 1) + mark()) + (flag
&& x)` with `mark()` doing `flag = x` and returning 0: a call's body can order two accesses of the
expression when one is sequenced before it and the other after it (not two of its own arguments, as in `h(x = 1, x)`, which both precede it). *Less defined than C17 (6.5.2.2p10, 6.5p2): kept
out by* `slice.call-order` (tests/intake/reject/call-order.c). A call's return also marks, as
settled by it, the evaluated first operand of every sequenced operator
on the path from the root of the full expression to the call whose
remaining operand is running (a `.seqd`; `PlugRet`, in
`Step.retInternal` and `Step.extRet`). The call is evaluated in that
remaining operand, after the sequence point that follows the first
operand, so the first operand's accesses come before the execution of
the call's body (5.1.2.3p3: sequenced before is transitive), as the
call's own arguments' do. A sequenced operator whose first operand is
still running, with the call in it (the outer comma of
`((x = 3, f()), 0)`), has nothing to mark yet. An operand of an
unsequenced node on the path is not marked either. It is only
indeterminately sequenced with the call's body (6.5.2.2p10), not
sequenced before it: in `x += (x = 3) + f()` the store to `x` may come
after the call. A builtin's value marks the same first operands as a
call's return does, those of the sequenced operators on the path to it
whose remaining operand is running, and no operand of an unsequenced
node (`x += (x = 3) + __builtin_popcount(15u)` stays undefined,
`sibling_before_builtin_ub`), under
the profile's reading of GCC's builtins as functions, sequenced as
calls are (*Builtins*; `__builtin_complex` too, *Complex types*):
`Step.exprStep` fills the position of a
builtin's redex by `PlugRet`, and that of any other redex by `Plug`
(`PlugRed`, `RExpr.isBuiltin`). So `x += (x = 3,
__builtin_popcount(15u))` is defined, as GCC gives, and so are its
forms with the other byte swaps and bit counts, with the overflow-checking
builtins (`x += (x = 3, __builtin_add_overflow(a, b, &y))`), and with
`__builtin_memcpy` with its value discarded (`x += (x = 3,
(__builtin_memcpy(d, s, n), 1))`), and the forms with `&&`, `||` or
`?:` in place of the comma when they evaluate the builtin. A builtin the
operator skips settles nothing: `x += (x = 3) ||
__builtin_popcount(15u)` stays undefined (`popcount_skipped_or_ub`).

When a node with unsequenced operands reduces, a write in one operand's
footprint and a read or write of the same scalar object in another's
makes it undefined (`NoConflict`, a premise of every such rule), settled
or not: a sequence point inside one operand orders nothing with its
siblings (`(i++, 0) + i` is undefined, `seq_sibling_conflict_ub`). An
assignment's store, and the update of `++`/`--`, are sequenced only after
their operands' value computations, not their side effects (6.5.16p3,
6.5.2.4p2), so an unsettled write among their operands' footprints to the
object they store is undefined too (`WriteClash`: `i = i++`, and
`a[a[0]++]++`, `incdec_clash_ub`); a settled one is sequenced before the
operand's value, hence before the store (`i = (i++, i)` and
`i = f(i++)` are defined: `assign_after_seq_ok`, `call_return_settles`).
Reads never clash with the store: a read is a value computation of an
operand.

The read of an lvalue conversion is checked the same way against its
designator's footprint (`Red.load`, `Red.loadNullptr`, `VolStep.load`:
`¬ WriteClash fp t` with `t` the read). The read is a value computation
using the value of the object, and 6.5p1 sequences only the operand's
value computations before the conversion's, not its side effects
(6.5.2.4p2: the update of `++` comes after its value), so an unsettled
write to the object read is unsequenced with the read and undefined
(6.5p2). So `a[a[0]++]` with `a[0]` zero, which reads `a[0]`, is
undefined; with `a[0]` one it reads `a[1]` and is defined, and so is
`a[i++]` (`load_clash_ub`, `load_other_elem_ok`,
`load_other_object_ok`). The condition is on the object actually read,
which is known only once the designator is evaluated, so it is checked
by the load rule, not statically. A settled write is sequenced before
the designator's value, hence before the read: `a[(a[0]++, 0)]` is
defined (`load_settled_ok`). In `(a[0]++, a[a[0]])` the increment is in
the comma's first operand: `Red.commaL` keeps its footprint, settled,
on the `.seqd` node (merged into the comma's value by `Red.valR`), outside
the load's designator, so the load does not see it
(`load_after_comma_ok`). Traced from the increment (`a[0]` zero), the
increment's footprint reaches the load of `a[a[0]++]`, which is
undefined (`load_clash_steps`), and the comma of `a[(a[0]++, 0)]`
settles it, so the load reads 1 (`load_comma_steps`). Byte accesses count as for
stores (`Touch.Same`): `((unsigned char *)&x)[x++]` with `x` zero is
undefined (`load_byte_clash_ub`). The `nullptr_t` and volatile loads
have the same check (`nullptr_load_clash_ub`, `vol_load_clash_ub`), and
a bit-field load makes it for each touch of its footprint (`Red.bfLoad`,
`BFClash`, which is the same check whether stated with the store's
footprint or the load's: `bfClash_read`; `bf_load_clash`, *Bit-fields*).
A pending bit-field write is in a footprint as its bits (`bfFoot`), which
an ordinary character read of a byte holding one of them does not meet,
so `((unsigned char *)&s)[s.a++ - 1]` with `s.a` one is defined
(`load_byte_bf_defined`): a model choice, more defined than C
(*Bit-fields*; *Known imprecisions*, *Character accesses to a
bit-field's bytes*). <a id="c17-34"></a>*More defined than C17 (6.5p2): forbids* treating the character read as undefined, and, in this dependent form, deferring the field's postfix store past the read: `Red.bfIncDec` commits the store before the old value selects the byte, so the read sees the updated byte. A
load with no step for this reason is undefined as any other
(`Step.exprUB`, `RedUB.nullptrAccess`, `Step.volUB`). Tests are in
`VerifiedCC/C/SemTestsLoadClash.lean`, with the frontend's shapes
(`frontend_load_designator`: the increment of `a[a[0]++]`,
`s[s[0].m++].m` and `*(p + (*p)++)` is inside the outer conversion's
designator). The read that compound assignment makes of its left operand
(6.5.16.2p3) is a value computation of that operand, unsequenced with
the right operand's side effects, so it is added to the left operand's
footprint for the conflict check (`Red.compound`, `Red.ptrCompound`,
`Red.fcompound`):
`x += (x = 3, 4)` is undefined (the comma orders the write only within
the right operand; `compound_read_conflict_ub`). The exception is an
access settled by a call: a touch records whether a call's return
settled it (`Touch.byCall`, set by `Footprint.settleCall` in
`Step.retInternal`, `Step.extRet`, and the builtins' rules; a later
sequence point keeps it), and the read is not checked against such
accesses (`CompoundNoConflict`). With respect to an indeterminately
sequenced call a compound assignment is a single evaluation
(6.5.16.2p3), and its store needs the value of the right operand, so
its operation, the implicit read of the designated object and the
store, comes after every call evaluated in the right operand, and so
after that call's designator and arguments (6.5.2.2p10). The evaluation
of the left operand itself (the address of `a[i]` in `a[i] += f()`) is
not ordered by this and may come before or after the call, so its own
accesses are checked as any operand's are. So `i += id(i++)`, `x += f(x = 4)`,
`x += (f(x = 3), 4)` and `x += __builtin_popcount(x = 7)` are defined and
read the new value (`incr_call_compound_ok`, `assign_call_compound_ok`,
`comma_after_call_compound_ok`, `builtin_call_compound_ok`;
`tests/intake/accept/compound-call.c`). So are `x += (x = 3, f())`,
`x += (x = 3) && f()`, `x += (x = 0) || f()` and `x += (x = 3) ? f() : 0`,
whose write the sequence point orders before the call
(`comma_before_call_compound_ok`, `and_before_call_compound_ok`,
`or_before_call_compound_ok`, `cond_before_call_compound_ok`;
`tests/intake/accept/compound-seq-call.c`). This is sound: a touch marked
by a call's return is in the footprint of a compound assignment's right
operand only if that operand contains the sequenced operator, and so the
call. `x += (x = 3) + f()` stays undefined (`sibling_before_call_ub`). The operands' own accesses are
still checked as for any unsequenced operands: in `a[i] += f(i++)` the
read of `i` in the left operand is unsequenced with the increment
(`lhs_read_call_write_ub`), and a write after the call is not exempt
(`x += (id(y = 1), x = 3, 4)`, `write_after_call_ub`); see also *Known
imprecisions*. The footprints of a callee are not included: they are
indeterminately sequenced, not unsequenced (6.5.2.2p10). At the end of a
full expression the footprint is dropped (6.8p4: a sequence point).

"The same scalar object" (`Touch.Same`): the same bytes of the same
object accessed with the same size (the same region of storage, 3.15),
or a byte access (through a character type, which 6.5p7 permits, or
`_Bool`) that may be to the representation of another object
(`Touch.repr`, below) to one of the bytes of the scalar the other access
covers: it reads or modifies the representation of that scalar, so
`(x = 1) + (*(unsigned char *)&x = 2)` is undefined
(`char_alias_conflicts`; PR 10's fourth review). Accesses that do not
overlap, such as distinct elements of an array, or a byte of one element
and another element, are to different objects (`elements_independent`).
Overlapping accesses of different sizes wider than a byte (an `int` and
a `short` inside it) are not in conflict: they are distinct scalar
objects (6.5p2 speaks of the same scalar object, and overlapping bytes do
not make them one), so no conflict C17 asks for is missed. The semantics
performs each access whole, in one of its orders; C17 too stores each
scalar value whole (6.5.16.1p2), so a hybrid of the two stores in the
shared bytes is no C17 outcome either, and this is exactly C17. The
freedom to change the bytes of a union outside the member stored is
6.2.6.1p7's (*Bytes and the uninitialised-read rule*).

Each access records its kind (`Touch.kind`, `touchKind`). It is `whole` for a
load or store of a whole complex object (`cplx_load_touch`; also a
compound literal's initialisation of a complex subobject, `Red.litStore`,
`lit_cplx_store_whole`, and its zero step over a complex subobject or an
array of them, one write of each complex object, `zeroWrites`,
`lit_cplx_zero_whole`, `lit_cplx_zero_nested`) and `part`
for an access through `__real__` or `__imag__` (`cplx_part_touch`), or
through an lvalue statement expression whose value is one (`isPartLv`:
`({ __real__ z; })`, whose access `Step.stmtExprLoc` leaves to the
enclosing expression, `stmtExpr_part_touch`; and `*({ &__real__ z; })`,
through a statement expression whose value is a pointer to one), or `*&` of one (`*&E` is
`E`, 6.5.3.2p4 and its footnote; `derefAddr_part_touch`), or through
`+ 0` or a qualifier-only or identity cast of its address, or a comma
whose last operand is such an address (`*((void)0, &__real__ z)`), or an
assignment of one (`*(q = &__real__ z)`: its value is the pointer
stored, 6.5.16p3, not a read of `q`; so `(z = w) + *(q = &__real__ z)`
is undefined, and `&__imag__ *(p = &s.z)` for a packed `s` is at the
member's offset, not undefined for its alignment), or a
conditional both of whose arms are (`*(c ? &__real__ z : &__imag__ z)`,
so `z + (*(c ? &__real__ z : &__imag__ z) = 1.0)` is undefined; with one
arm not a part the access is `plain`, *Known imprecisions*) (`lvThrough`;
`qualcast_part_conflict`, `frontend_member_part_forms`), the
parts being the elements of the complex object (6.2.5p13). Otherwise it
is `plain`. A `whole` access and a `part` access at one of its parts'
places (half its size, at its start or its middle) are to the same
object: `z + (__real__ z = 3.0)` and `(z = w) + __real__ z` are
undefined (`SemTestsComplex.part_conflicts`,
`carith_part_conflict_ub`, `carith_whole_part_ub`). Other accesses that
do not cover the same bytes are to different objects: distinct elements
of an array, a byte of one element and another element, the two parts
of a complex object (`elements_independent`), and overlapping union
members of other types (6.5.2.3p3). So `((u.l = 0x100000000L) != 0) +
u.a[1]`, for `union { long l; int a[2]; } u`, is defined, and so is
`((u.z = 2.0) == 2.0) + (u.bits != 0)`, for `union { double _Complex z;
unsigned long bits; } u` (`union_members_defined`), and
`((u.d = 2.0) != 0.0) + (__imag__ u.f != 0.0f)`, for `union { double
_Complex d; float _Complex f; } u`: a part of `u.f` is 4 bytes, not
one of `u.d`'s parts; nor is `__real__ u.d` the object `u.f`, though
it has the same 8 bytes, so `(u.f = 1.0f) + __real__ u.d` is defined
too: a whole access and a part access are related only by the part's
place; and `((u.z = 2.0f) != 0.0f) + (u.bits != 0)`, for `union {
float _Complex z; unsigned long bits; } u`, is defined: a whole complex
access is the same object as another access of its bytes only if that
one is of a whole complex object too (`union_cplx_members_defined`).
Model choice:
as for the other accesses, a scalar object is identified by its bytes,
so a part at the place of one of a whole access's parts is that part,
even when it belongs to another union member: for `union { double
_Complex d; struct { double x; double _Complex z; } s; } u`, `(u.d =
1.0) + __real__ u.s.z` is undefined (that part is at the place of
`u.d`'s imaginary part), as two `double` members at one place are one
object here (`(u.a = 1.0) + u.b`).

**Byte accesses through a member** (`Touch.repr`, `lvRepr`; tests in
`C/SemTestsCharMember.lean`). Each access records whether its lvalue may
access the representation of another object, from the lvalue's syntax
(`lvRepr`): a variable designates its own object (6.5.1p2), a compound
literal its unnamed object (6.5.2.5p4), a member
access (`.` or `->`) the member (6.5.2.3p3, p4), unless its structure
or union is reached through a pointer converted from another type
(`((union u *)&x)->c`, through conditionals, comma expressions, pointer
arithmetic, assignments, `&*`, the address or decay of an intermediate member
(`((struct t *)&x)->a[0].c`) and enclosing members, but not a conversion that only
adds qualifiers, `((const union u *)&g)->c`: `memberBaseCast`,
`ptrCast`, `qualOnlyPtrConv`). C17 makes such an access undefined unless
a `union u` is there (6.5.2.3p4), which the semantics does not check. <a id="c17-35"></a>*More defined than C17 (6.5.2.3p4): forbids* treating a member designation through a pointer to an aggregate type that is not there as unreachable (`((union U *)&x)->c` for `int x`).
(`Red.member`); as a model rule, the access is taken as one that may be
to the representation of whatever object the bytes belong to,
and an element of an
array one of these designates (`u.b[1]`, `*u.b`, `*(u.b + 1)`) that
element (6.5.2.1p2, 6.3.2.1p3, 6.5.6p8), `*&e` what `e` designates
(6.5.3.2p3), and `*(k ? p₁ : p₂)` an object `*p₁` or `*p₂` designates
(6.5.15p4, p6) when neither is flagged, and `*(e, p)` what `*p` designates
(6.5.17p2); these are not flagged, also through
the address of such an element (`*(&g.b[0] + 1)`, `&*q` being `q`) and
through pointer conversions that change only qualifiers
between pointers to the same integer type (`*(const char *)&g.c`,
6.3.2.3p2; `qualOnlyPtrConv`, `elemRepr`, `arrRepr`). A chain of pointer
conversions and identity casts, through the right operands of comma
expressions (whose value is that operand's, 6.5.17p2) and of assignments
(whose value is the pointer stored, 6.5.16p3), both arms of
conditionals (each judged on its own, 6.5.15p4), and the operand `q` of
`&*q` (which is `q`, 6.5.3.2p3) and of a literal `q + 0` or `q - 0` (which is `q`
when it is defined: its evaluation still needs `q` to point into an
object or one past it, 6.5.6p8; the classifier looks through it
regardless), is judged by the
pointer it starts from
(`ptrConvQualOnly`, `ptrCastBase`, `elemReprBase`, `arrReprBase`): a pointer
converted to another type and back, where defined, compares equal to
the original (6.3.2.3p1, p7), and in this model it is the same pointer
(`Conv.ptrToPtr` and `Conv.castPtr` keep the value, provenance
included), so `((union u *)(void *)&g)->c` and `*(char *)(void *)&g.c` are member
accesses as `g.c` is, while `*(unsigned char *)(void *)&g.i` is a
character view of `g.i` (`void_roundtrip_lvalues`). The void-pointer
intake, #221, admits the round trips through `void *`, which access what
their start designates (the first two; conservative: it may refuse other
round trips, #361); it refuses the character view written inline
(`slice.pun`, docs/design/SLICES.md, *`void *`*), as it refuses every
byte access the classification flags only because of such a conversion. This syntactic classification is a
model rule, to be replaced by subobject provenance (ledger decision 52,
after the C17-profile redesign). It is also conservative for a
conditional: an access through `k ? a : b` is flagged if either arm's
would be, though only one arm is evaluated (6.5.15p4). Under a pointer
conversion, where the arms may classify differently
(`*(char *)(k ? (void *)&g.c : (void *)&g.i)`, flagged even when `k`
selects `g.c`; also nested in an arm of another conditional, and for a
member access, by `ptrCast`), and above every conversion when an arm
goes through one between different slice types, qualifiers erased, and
the arms classify differently (`*(k ? &g.c : (char *)&g.i)`; not
`*(k ? (char *)(void *)&g.c : &g.c)`, whose arms are alike, nor
`*(k ? (const char *)&g.c : q)`, whose conversion changes only
qualifiers), the intake refuses the access as an interim measure
(`Slice.checkCondArms`, docs/design/SLICES.md, *`void *`*). Decision 52
lifts the refusal. An index added to
the address of a non-array member (`*(&g.c + 1)`) is flagged: the
pointer is past `g.c` (6.5.6p7, p8), so the semantics does not exempt
it; the constant 0 is not (`*(&g.c + 0)` and `*((&g.c + 0) + 0)`
designate `g.c`). Which other lvalues are flagged: see `C.lvRepr`,
`C.elemRepr`, `C.arrRepr` (`*(unsigned char *)&x` and `*q` are; the
access rules record the flag, the register outputs of an inline
assembly block included, through `AsmItem.repr`). Only a flagged
byte access is checked against
the overlapping wider accesses. With `union u { unsigned i; unsigned
char b[4]; char c; } g;`, `((g.i = 2) != 0) + g.c`,
`((g.i = 2) != 0) + g.b[1]`, `(g.c = 1) + g.i`, `g.c = (g.i = 2)` and
`g.i = (g.c = 1)` are defined (`member_byte_read_step`,
`member_byte_index_step`, `member_byte_write_step`, the assignment step
`assign_member_over_wide_ok`, and for the last the clash check
`member_byte_no_clash`): a union's members are
distinct objects that overlap (6.2.5p20, 6.7.2.1p6), and 6.5p2 makes
undefined only two unsequenced accesses to the same scalar object, one
a side effect. `((g.i = 2) != 0) + *((unsigned char *)&g.i + 1)`,
`g.i = (*q = 1)` and `*q = (g.i = 2)` with `q = (unsigned char *)&g.i`
(a pointer into `g.i`'s representation; with `q = &g.b[0]` they are
undefined too, spuriously, *Known imprecisions*; *Less defined than C17 (6.5p2, 6.2.5p20): kept out by* `slice.union-addr` (tests/intake/reject/union-addr.c), for the pointers the units take (*Restrictions*, *The decision-72 refusals*), except a member reached through a converted pointer, whose member-aware accesses are #455), and
`(g.c = 1) + g.c`, the same byte through the same member, stay undefined
(`repr_byte_read_ub`, `repr_byte_clash`, `assign_repr_over_wide_ub`,
`same_member_byte_ub`). This is a model choice where
C17 is unclear: footnote 97 describes reading another member as
reinterpreting part of the stored representation, which one could read
as an access to the stored value of the other member; the semantics takes
the more defined reading, which only restricts the compiler, and is how
GCC compiles these expressions. <a id="c17-36"></a>*More defined than C17 (6.5p2, 6.5.2.3p3): forbids* treating an unsequenced store to one union member and a read of another of a different size or offset as undefined on the reading of footnote 97 under which the read accesses the stored member's value (C17 does not establish that reading: 6.5.2.3p3 designates the named member, and the footnote explains why the shared bytes affect the result), or assuming that the two do not overlap; either order of the two stays allowed. Two stores to distinct overlapping members (`(u.i = 1) + (u.c = 2)`) are not this case: 6.5p2 does not make them undefined, and their order is the subject of *Overlapping members of a union*. Members of the same size at the same
offset (`union { int i; unsigned u; }`, `(g.i = 1) + g.u`) occupy the
same region of storage, so they are one scalar object here and the
access is undefined, as before (see *Known imprecisions*). C17
6.5.16.1p3 makes an assignment undefined whose stored value is read from
an object that overlaps the destination inexactly or with an
incompatible type (`g.i = g.c`, `g.i = g.c++`); the semantics checks it
for structure and union assignments only, and there only for inexact
overlap (`AggSrcOverlap` excludes equal offsets and compares no types:
an exact overlap of aggregates of incompatible types, reached through a
cast, is accepted, part of the unchecked effective types of
*Effective types*), so these
scalar ones are defined here (more defined than C, which only
restricts the compiler). <a id="c17-37"></a>*More defined than C17 (6.5.16.1p3): forbids* assuming that the source and destination of a scalar assignment do not overlap inexactly, or overlap exactly only with compatible types (or treating such an assignment as undefined: `u.i = u.n` for an `int i` and an initialised `unsigned int n` of one union has a step), and, for a structure or union assignment, assuming that an exactly overlapping source has a compatible type (`AggSrcOverlap` excludes equal offsets and compares no types, so an exact overlap of incompatible aggregates reached through a cast has a step). `g.i = g.c` was already defined before byte
accesses through a member were told apart; `g.i = g.c++` was undefined,
because the increment's pending byte write clashed with the store to
`g.i`, and is now defined. In `g.i = (g.b[1] = 1)` the store to `g.b[1]`
may be made before that to `g.i`, so the byte they share ends up 0,
`g.i`'s, or after it (`Red.defer`), which leaves it 1: C17 allows both
(*Deferred stores and early reads*). A flagged lvalue that in fact
designates a declared byte member (`char *q = &g.c;`, then
`((g.i = 2) != 0) + *q`) is still checked as a representation access:
see *Known imprecisions*. *Less defined than C17 (6.5p2, 6.2.5p20): kept out by* `slice.union-addr` (tests/intake/reject/union-addr.c), for the pointers the units take (*Restrictions*, *The decision-72 refusals*), except a member reached through a converted pointer, whose member-aware accesses are #455.

The conflict is undefined as soon as both conflicting accesses have
been made, not only when the node combining the operands reduces
(`Step.exprConflictUB`, `ExprConflict`, `KidsConflict`: two operands of
a node at an evaluable position whose accesses so far, `RExpr.touched`,
conflict; the element size of VLA pointer arithmetic, which is sequenced
after the two operands, is not one of them, `unseqKids`, *Variable
length arrays and `alloca`*). In
`(i++, f()) + (i++, g())`, both increments may be made before either
call, and that execution is undefined before the event of either call,
whether or not the calls return (`conflict_before_calls_ub`). Once a
conflict is there, the expression makes no other step: redexes and calls
need the expression to have none (`Step.exprStep`, `Step.call`,
`ExprConflict`), so the only step is to undefined behaviour, and in
`(i++, stop()) + (i++, 0)` a `stop` that exits cannot end the execution
normally after both increments (`conflict_only_ub`).

### Redex rules and undefined behaviour

`Red` has one rule per redex form, each documenting when it has no
result. A redex of the slice with all operands evaluated and no `Red`
step is undefined (`RedInSlice`, `Step.exprUB`): this is how the undefined
cases of the integer operators, conversions, accesses and pointer
operations above become undefined behaviour. `RedInSlice` is defined by
node kind and type (`NodeInSlice`), so constructs outside the slice are
stuck, not undefined.

Notable rules: the value of an assignment is the stored value (6.5.16p3);
compound assignment reads `l` once (6.5.16.2p3); prefix `++` yields the
new value and postfix the old (6.5.2.4p2, 6.5.3.1p2); `*e` designates the
pointed-to object, and whether it may be accessed is decided by the
access, or for an array by its decay (6.5.3.2p4; `&*e` is therefore
defined, 6.5.3.2p3).

## Statements (`Step.lean`)

Statements run with an explicit continuation `Cont`: the remaining
statements of a compound statement, the blocks to free on leaving a
block, the enclosing loops, and the remaining initialisation steps of an
object.

* **Blocks.** Entering a block allocates its automatic objects (6.2.4p6:
  their lifetime starts on entry to the block, a new instance each time,
  with indeterminate value, 6.7.9p10). Leaving it by any route (falling
  through, `break`, `continue`, `return`) frees them (6.2.4p6).
* **Initialisations** (`init`): the frontend's steps, which initialise
  disjoint subobjects: storing a converted value into the object or an
  array element (6.7.9p11, p17), or zeroing a subobject (6.7.9p10, p21:
  all bytes zero, which is arithmetic zero and, on this target, the null
  pointer). The evaluations of an initialiser list are indeterminately
  sequenced (6.7.9p23), and the initialisation occurs in list order
  (p19): the steps are taken in the frontend's order, the first first,
  each initialiser evaluated just before its value is stored into its
  own subobject (`Step.initStore`, `Step.initZero`, `init_list_order`,
  `init_first_runs`). Evaluating in list order is one of the orders p23
  allows (*Known imprecisions*). An initialiser overridden by a later
  designator for the same subobject is dropped by the pinned frontend
  (lean-c-frontend's `docs/AST.md`, `init.override`), so `Step.initStore`
  never sees `f()` in `int a[1] = { [0] = f(), [0] = 0 };`; C17 permits
  but does not require skipping that evaluation (6.7.9p19 and its
  footnote). <a id="c17-38"></a>*More defined than C17 (6.7.9p19): forbids* evaluating an overridden initialiser whose effects would be observable (the elaborated program never runs it), and inferring from an overridden initialiser that its evaluation is defined, or discarding the execution on that basis (`int a[1] = { [0] = 1 / n, [0] = 42 };` gives 42 with `n` zero, and `n != 0` may not be assumed). <a id="c17-39"></a>*More defined than C17 (6.7.9p23): forbids* a schedule of the initialisers that changes an observation relative to evaluating each immediately before its own store, in the frontend's step order (evaluating `f()` and `g()` of `{f(), g()}` before either store stays allowed when nothing can observe the array; evaluating `a[0]` of `{1, a[0]}` before the store of 1 does not, for a value the frontend leaves in place; the frontend's own hoisting of such a value is less defined, kept out by `Slice.checkHoisted`) (the steps are in list order since lean-c-frontend 63fa194: the explicit writes follow 6.7.9p19's list order, and `{ [1] = f(), [0] = g() }` runs `f()` first, one of the evaluation orders 6.7.9p23 leaves unspecified; a value that names the object, in a store after the first elaborated step (which may be an implicit zero), the frontend evaluates before every store, `hoistSelfReads`, which the intake refuses unless it is an address that cannot be undefined, `Slice.checkHoisted`, `Slice.Expr.hoistSafe`). An initialiser whose value cannot be stored is
  undefined (`Step.initUB`).
* **Selection and iteration** (6.8.4, 6.8.5): the controlling expression
  is a full expression compared with 0 (`truth`); branching on an
  indeterminate value or a dead pointer is undefined (`Step.condUB`). An
  omitted `for` condition is true (6.8.5.3p2). An iteration statement
  that does not terminate diverges, also one 6.8.5p6 lets an
  implementation assume terminates. <a id="c17-40"></a>*More defined than C17 (6.8.5p6): forbids* deleting such a loop, or hoisting code past it on the assumption that it terminates (the profile's `loops`, *The profile and its costs*). `break` leaves
  the innermost loop or `switch`, and `continue` goes to the innermost
  loop's continuation (a `for`'s step, if present, first, 6.8.5.3p1;
  6.8.6.2, 6.8.6.3; below).
* **`return`** (6.8.6.4): the value (already converted by the frontend)
  is returned after the activation's objects are freed. Reaching the `}`
  of a function returns no value (`.void`, `Step.nullStop`), also from a
  non-`void` function: 6.9.1p12 makes only the caller's use of the value
  undefined, and every use of `.void` other than discarding it (an
  expression statement, a `(void)` cast, the left operand of `,`) has no
  rule, so it is undefined where used (`fallthrough_unused_ok`): it
  cannot be converted, stored (`Mem.encode` has no case for it, so
  assignment and `Step.initUB`), tested, passed, or returned again by
  `return f();` (`Step.retMissingUB`). Returned to the environment, it is
  bits of the return type's width that mean nothing, any of them
  (`ToAbiRet.missing`): whether the caller uses them is the environment's
  concern. `main` gets an explicit `return 0` from the frontend
  (5.1.2.2.3).

## `switch`, labels and `goto` (`Step.lean`, milestone 4)

Clause numbers here are C17's (unchanged from C11 for these clauses).
The frontend gives `switch (e) body` with `e` already promoted (6.8.4.2p5)
and every `case` value already converted to the promoted type of `e`
(6.8.4.2p5), as `case lo hi s` (`lo = hi` but for the GNU range
`case lo ... hi`), `default s`, `label l s` and `goto l`. It checks the
constraints (`LeanCFrontend.Check`): the controlling expression has integer
type (6.8.4.2p1), no two `case` values of one `switch` are equal after
conversion and there is at most one `default` (6.8.4.2p3), `case` and
`default` only inside a `switch` (6.8.1p2), labels unique in the function
(6.8.1p3) and every `goto`'s label defined in it (6.8.6.1p1). The one
constraint the compiler's slice does not need is the jump into the
scope of an identifier of variably modified type, typedef names
included (6.8.4.2p2, 6.8.6.1p1): the compiler's intake refuses VLAs. The
source semantics models them (*Variable length arrays and `alloca`*),
and its `gotoS` and `switchV` do not check the constraint: they follow
any path the tree gives, and rely on the frontend, which rejects such a
jump except over a typedef that sets no bound (lean-c-frontend#150).

The rules are the same for every integer type. After the promotions
(6.3.1.1p2) the controlling type is `int`, `unsigned int`, `long` or
`unsigned long` (or the `long long` types). The frontend's typing asks
every `case` value to be representable in it (`WellTyped`'s `switch` and
`case`: `switchKindOf`, `Representable`), so the controlling value and the
`case` values are integers in the same range and are compared as
integers.

* **Jump targets** (`JumpTo`, `seek`). A jump goes to a statement of the
  function body (`goto l`: the statement labelled `l`; labels have
  function scope, 6.2.1p3, so `seek` looks inside nested blocks, loops,
  `if` arms and nested `switch`es) or of the `switch` body (the `case`
  label whose range holds the value, 6.8.4.2p4, else the `default` label,
  6.8.4.2p5; the labels of a nested `switch` are its own, 6.8.4.2p3, so
  `seek` does not look inside one). `seek` returns the target and the
  frames of its continuation (`PathFrame`, outermost first): the rest of
  each compound statement after it, each block on the way (by its
  objects' names), the end of each loop body (so that the loop runs on
  after the jump, as if the body had been entered in order), the end of
  a nested `switch`. Labels do not alter the flow of control (6.8.1p4):
  a labelled statement, and a `case` or `default` label reached in order
  (fall-through), runs its statement (`labelS`, `caseS`, `defaultS`).
* **`switch`** (6.8.4.2). The controlling expression is a full
  expression (`switchS`, `ExprCont.switchCond`). Its value `n`, an
  integer, selects the target (`selectCase`: a `case` whose range holds
  `n`, else `default`); control enters the body there, with the end of
  the `switch` (`Cont.endSwitch`) under the body's frames (`switchV`).
  Without a match or a `default`, none of the body runs (`switchSkip`,
  6.8.4.2p5). A `switch` on an indeterminate value is undefined
  (`switchUB`), as branching on one is (*Uninitialised reads*), and so is
  one on the missing value of a call that reached the `}` of a
  non-`void` function (`.void`, 6.9.1p12), or on a pointer, which is
  ill-typed (6.8.4.2p1): `switchUB` covers every value that is not an
  integer.
* **`break` and `continue`** (6.8.6.3, 6.8.6.2). `break` leaves the
  innermost loop or `switch` (`Cont.breakOut` stops at `endSwitch`);
  `continue` passes over a `switch` to the innermost loop
  (`Cont.continueAt`), freeing the blocks left on the way, as for loops.
  The end of a `switch` body continues after it (`nullSwitch`).
* **Blocks entered and left by a jump.** The lifetime of a block's
  objects extends from entry into the block until its execution ends in
  any way (6.2.4p6). A jump into a block is an entry: the objects get new
  instances with indeterminate values (6.2.4p6, 6.7.9p10), and the
  declarations jumped over do not initialise them (6.8p3); reading one
  before it is assigned is then governed by the uninitialised-read rule
  (*Bytes and the uninitialised-read rule*). A jump out of a block ends
  it, like `break`. A jump within the blocks that enclose both it and its
  target leaves their objects alone, with their values: `{ int x = 1;
  L: x++; if (x < 5) goto L; }` keeps `x`. `Enter` enters the blocks of a
  path, allocating their objects as entering a block does
  (`AllocLocals`); `switchV` enters every block of its path (the `switch`
  is outside its body, so it is in none of them). For `goto`, the blocks
  that enclose both the `goto` and its target are those of the path
  whose objects' current instances are among the scopes of the `goto`'s
  continuation (`keptOf`; the frontend names every object of a function
  uniquely, so its objects identify a block, and a dead instance of an
  earlier entry is not among the scopes); `keptPart` follows the path
  from the end of the function body (`Cont.base`) through those blocks
  to the first block the jump enters.
* **`goto`** (6.8.6.1) runs in two silent steps, in the order C gives
  the lifetimes: first, if it leaves blocks, it ends their objects,
  innermost first, and continues from the part of the path it keeps
  (`gotoLeave`); then, leaving nothing, it enters the rest of the path
  and continues at the labelled statement (`gotoS`). Splitting the jump
  changes no behaviour (both steps are silent, and the second only
  allocates), and lets the compiled code free and then allocate in two
  instructions. Entering blocks: see `gotoUB`, `gotoInUB` and
  `switchEnterUB` (*Restrictions*, 1).
* **A declaration reached again** (6.8p3). Each time a declaration is
  reached in the order of execution, its initialiser runs again, and the
  value of an object declared without one becomes indeterminate. Only a
  backward `goto` inside the object's block reaches its declaration again
  without leaving the block, so the object keeps its instance
  (`goto_back_keeps`). With an initialiser, the frontend's `init`
  statement runs again and stores again. Without one, the frontend emits
  an `init` with no steps at the declaration (lean-c-frontend
  `docs/AST.md`, `Stmt.init`), and reaching it makes every byte of the
  object indeterminate (`Step.initIndet`, `init_indet`): `{ int i = 0;
  L: ; int x; if (i) return x; x = 7; i = 1; goto L; }` returns an
  indeterminate value, which `return` makes undefined (*Restrictions*,
  2). Keeping the bytes is one of the values an indeterminate object may
  hold, so `Step.initS` may also run the `init` as no store, and for a
  structure or union (or an array of them) `Step.initAgg` zeroes it, as
  it does for every aggregate declaration (zero is one of those values
  too): the semantics allows each, and an execution of either that is undefined
  makes the program undefined. Storing `2` through an `unsigned char *`
  into an uninitialised `_Bool x`, jumping back across `x`'s
  declaration, then running `_Bool y = x;` is therefore undefined here
  (the kept byte is a non-value representation of `_Bool`, 6.2.6.1p5,
  and C17 does not promise that reading an indeterminate `_Bool` is
  defined, 3.19.2), while with `x` reset it copies an indeterminate
  value (*Bytes and the uninitialised-read rule*). The first slice
  (`Slice.checkGotos`) refuses such a jump all the same (the lowering
  has not been checked against `initIndet`). The rule is coarse: it does
  not use where the declaration is. A `goto` whose label is at or before
  it in source order is refused (`slice.goto-back`) if a block enclosing
  both has an object without an `init` statement with steps. Only
  such a `goto` reaches a declaration again while its block stays live:
  a `switch` and a loop enter their blocks anew. The slice also refuses
  a `goto` that jumps into the scope of an object past its initialiser
  (`slice.jump-init`; 6.8.6.1 allows it, and the object would be
  indeterminate where the program may read it). And it refuses a
  backward `goto` over the initialisation of a structure, union or array
  whose block it stays in (`slice.goto-reinit`, PR 76's first review):
  the initialiser runs again on the same object, and may read it. The
  difference in the structure example comes from `initAgg`'s
  pre-zeroing, not from an order of evaluation: `initAgg` zeroes an
  object of a structure type before the initialiser's steps, so on the
  second pass the initialiser reads the zeroed member, where gcc reads
  the value from before the jump. `{ L: ; struct S s = { again ?
  s.x + 1 : 41 }; ... goto L; }` returns 42 under gcc and would return 1
  here (`tests/intake/reject/goto-reinit.c`; issue #78). For an array,
  separately, two things differ. What C fixes: 6.7.9p23 makes the
  evaluations of the initialiser list's expressions indeterminately
  sequenced, and says nothing about when the members with no
  initialiser are zeroed (6.7.9p21, p10). The semantics fixes one of
  those orders: every step, a store, a zero step (`Step.initZero`,
  `Step.initZeroVol`) or a string step, is taken when it is the first
  pending one, in the frontend's (layout) order, so zero steps run among
  the stores in member order and the volatile writes, explicit and
  implicit, happen in that order (issue #113). What the compilers do: the
  order lean-cc runs is its lowering's, the same, while gcc may zero
  those members at another point,
  so an initialiser that reads the array could see either value under
  the two (issue #87).
  A scalar's initialiser is one store of a value computed first, so it
  reads the old value as gcc does (`tests/intake/accept/goto-reinit-scalar.c`,
  which returns 42 under both).

## Variable length arrays and `alloca` (`Vla.lean`, `Step.lean`, milestone 9)

The semantics covers variably modified types as lean-c-frontend gives
them (its `docs/AST.md`, *Variably modified types*), and GCC's
`__builtin_alloca`. PLAN.md places VLAs and `alloca` in milestone 9
(*Further language slices*); this is their semantics, landing ahead of
the compiler's support. The intake still refuses both: the source
profile refuses VLA syntax before elaboration (`profile.vla`), which also
catches what elaboration erases (a parameter `int a[static n]` is
adjusted to `int *`, with no VLA node left), and the AST slice check
refuses the VLA constructs the elaborated program keeps
(`Frontend/Slice`: `slice.vla`, and `slice.builtin` for an embedder
builtin; `vla_nodes_rejected`), so no
proof covers them yet: the rules below are the specification a later
slice is proved against. Tests: `VerifiedCC/C/SemTestsVla.lean`, and
`SemTestsVlaFrontend.lean` on C source through the pinned frontend.

**What the frontend gives.** For a declarator `T a[e]` the frontend
saves each size expression in a hidden block-scope object
`__vla_bound.N` of type `size_t`, set by a statement `vlaBound bnd e`
where the declarator is reached; array types refer to the bound by name
(`ArrayLen.variable bnd`). A variable length array object is then
`vlaAlloc a size al`, where `size` is the frontend's canonical
expression of `sizeof(T[e])` (of type `size_t`, reading the saved
bounds) and `al` the declared object's alignment: the element's, or a
stronger explicit one (`_Alignas(32) int a[n]` gives 32). The semantics
places the array at `vlaAlign al`, `al` raised to the ABI's minimum of
16 for a variable length array and never lowered, so an explicit
alignment above 16 is kept. The block that declares it ends
with `vlaFree names`, and every jump out of the arrays' scope (`goto`,
`break`, `continue`, `return`) is wrapped as `vlaExit names j`, a
`goto` in a statement expression in an `asm` operand included
(`frontend_asm_goto_vla_exit`). The
other declarations of variably modified type (a pointer to a VLA, a
block-scope `static` one) are `vmDecl x` and `vmStatic g T`,
which do nothing at run time. A VLA type name inside an expression
(`sizeof(int[n])`, a cast to `int (*)[n]`, a `va_arg` type) is
`vlaBoundExpr bnd size rest`, which saves the bound and then evaluates
`rest`. `sizeof` of a VLA is `vlaSizeof T size`,
and arithmetic on a pointer to a VLA is `vmPtrAdd p i elemSize sub` and
`vmPtrDiff p q elemSize`, with the element size an expression too; its
updates are `vmPtrCompoundAssign p i elemSize sub` (`p += i`, `p -= i`)
and `vmPtrIncDec pre inc p elemSize` (`++p`, `p--`, ...)
(C17 6.5.6p10's example, `p += 1; (*p)[2] = 99; n = p - a;`: its steps
in one memory, the advance, the store's address from `p`'s new value
through `*p` and the row's decay, the store, the subtraction and the
read, `vla_std_example` and `vla_std_example_row`; the store of `p`'s
new value in `p` and its reload before the subtraction,
`vla_std_example_writeback`; the frontend's
nodes for it, `frontend_std_example`, whose advance is a
`vmPtrCompoundAssign`, and that node's rule, `vm_ptr_add`; not one run
of the elaborated function, as no test here runs a parsed program). The
bounds' blocks are listed by the blocks that declare them, as for any
object. The arrays' blocks are listed by none: they begin at `vlaAlloc`.
C17 forbids a jump into the scope of an identifier of variably
modified type (6.8.6.1p1, 6.8.4.2p2: a constraint on every such
identifier, typedef names included). The semantics relies on the
frontend's validation and does not enforce it: `gotoS` and `switchV`
check no variably modified scope, and would follow a path into one as
into any block. The frontend rejects such jumps
(`stmt.jump-into-vm-scope`, `frontend_jump_into_vla`), except over a
typedef that sets no bound (*Excluded* below).

* **Bounds** (`Step.vlaBoundS`, `vlaBoundV`, `vlaBoundUB`). The size
  expression is evaluated where the declarator is reached (6.7.6.2p5,
  6.8p3), as its own statement, settled before the next bound. This is a
  frontend and model choice: an expression in a declarator is not a full
  expression (6.8p4), and C17 has a sequence point only at the end of
  the full declarator (6.7.6p3; *Known imprecisions*). <a id="c17-117"></a>*More defined than C17 (6.7.6p3, 6.8p4): forbids* treating as undefined, or interleaving, unsequenced side effects on one object in the size expressions of one full declarator (`int a[i++][i++]`). A positive value
  that `size_t` can hold is stored in the bound (`vla_bound_stores`). A
  larger one (only a 128-bit size expression has one) is undefined
  (`vla_bound_too_large_ub`), as the frontend's documentation and its
  interpreter say. A value that is 0 or
  negative is undefined (6.7.6.2p5: "each time it is evaluated it shall
  have a value greater than zero"; `vla_bound_zero_ub`,
  `vla_bound_neg_ub`), as is an indeterminate one (*Uninitialised
  reads*; `vla_bound_indet_ub`).
* **Allocation** (`Step.vlaAllocS`, `vlaAllocV`). The size is evaluated
  as a full expression, and a new block of that many bytes is
  allocated and given to the array in the activation (6.2.4p7: the
  lifetime begins at the declaration, not at the block's entry). Its
  contents are indeterminate (6.7.9p10), it is read-only if the element
  type is `const` at any depth (`vlaKind`, `vlaConst`, 6.7.3p9;
  `vla_alloc_const_readonly`, `vla_alloc_const_2d`), the bytes of its
  volatile-qualified elements are volatile (`volRanges`, of the exact
  size, as for any automatic object, *Volatile accesses*;
  `vla_alloc_volatile_ranges`; the extra byte of an array of no bytes,
  `vlaBytes`, is no element's and is not volatile,
  `vla_alloc_empty_volatile_none`), and its
  alignment is `vlaAlign al = max al 16`. **Model choice:** the System V
  AMD64 psABI (§3.1.2) makes every C99 variable length array at least
  16-byte aligned. GCC follows it, and code compiled by GCC may rely on
  it (`vla_alloc_block`). The continuation does not change: the
  array's block is freed by `vlaFree` or `vlaExit`, not by the end of
  the enclosing block's objects, so a `goto` that stays inside the
  array's scope keeps it (`vla_alloc_keeps_cont`). A `goto` back to a
  label before the declaration leaves the scope (6.2.4p7), and the
  frontend wraps it in `vlaExit` (`frontend_vla_goto_back`), so it frees
  the array, and reaching the declaration again allocates a new instance
  of the size computed again (`vla_goto_back_fresh`).
* **Exact sizes** (`VlaSizeOk`, `VlaSizeKnown`, `vlaExact`, `boundVal`).
  The size expression is computed in `size_t`, modulo 2^64, so a product
  of bounds can wrap. An allocation whose computed size is not the exact
  size (the product in ℕ of the saved bounds, the constant lengths and
  the innermost element's size in the frontend's layout, `sizeOfTy`,
  which sizes `long double` too, `vla_alloc_long_double_wrapped_ub`) or
  exceeds `PTRDIFF_MAX` is undefined (`Step.vlaAllocUB`;
  `vla_alloc_wrapped_ub` for `char a[2^32][2^32]`,
  `vla_alloc_too_large_ub`). These are two different limits. A size
  that `size_t` cannot represent is C17's: `sizeof` of such an array
  would have to be its true byte count (6.5.3.4p2, p4), so the size
  computation is undefined (6.5p5). `PTRDIFF_MAX` is an implementation
  limit on objects, the frontend's and the model's (GCC's too, which
  rejects larger static objects): C17 does not make the declaration of
  a larger array undefined, only an evaluated pointer subtraction whose
  result does not fit in `ptrdiff_t` (6.5.6p9). **Model choice:** an
  allocation above it is undefined, as the frontend's documentation
  says and its interpreter checks, so the two agree. `sizeof` of a VLA type
  with no object (a typedef name whose declaration saved the bounds,
  `sizeof(Row)`, or an inline type name such as `sizeof(int[n])`, whose
  bound its `vlaBoundExpr` saves first, below) is the computed `size_t`
  value, which wraps: C17 would make it undefined (6.5p5), and the
  interpreter computes it the same way, so this is a model choice, more
  defined than C. <a id="c17-118"></a>*More defined than C17 (6.5p5): forbids* assuming that the size of a VLA type is representable in `size_t` (folding a comparison of `sizeof(Row)` on that assumption). C17 6.7.6.2p5 leaves unspecified whether a size
  expression that does not affect the result is evaluated, and the
  frontend makes two different choices. **Model choice 1:** when the
  `sizeof` operand's type is a variable length array type, every size
  expression in it is evaluated, also one that does not change the result:
  for `sizeof(int (*[n])[m++])`, whose size is `n` pointers, the frontend
  emits a `vlaBound` for both dimensions, so `m` is incremented and
  `m == 0` is undefined. **Model choice 2:** when the operand's type has
  a fixed size (`sizeof(int (*)[m++])`, a pointer), the frontend gives a
  constant and evaluates no size expression, so `m` is unchanged and
  `m == 0` is not undefined. Each choice is one of the alternatives that
  C allows, and the semantics admits fewer behaviours than C (choice 1
  drops the execution that leaves `m` unchanged, choice 2 the one that
  evaluates it), so the compiler is held to the frontend's choice in
  each case. <a id="c17-119"></a>*More defined than C17 (6.7.6.2p5): forbids* skipping the evaluation of a size expression that does not change a `sizeof` result of VLA type, or evaluating one under a `sizeof` of fixed size. The exact size reads the saved bounds without an
  access (`boundVal`). An allocation whose exact size nothing computes
  (an element type the frontend does not size) has no step: it is
  stuck, outside the slice (`vla_alloc_unknown_stuck`).
  Pointer arithmetic on a pointer to a VLA type scales by the computed
  `size_t` element size, which can wrap too (`typedef int Row[n];` with
  `n = 2^62` has a stride of 0, so `p + 1 == p`). **Model choice:** no
  exact-stride check, as in GCC and in the frontend's interpreter, which
  both use the wrapped value: C17 makes the size of such a type
  unrepresentable (6.5.3.4p2, 6.5p5) and the arithmetic undefined, so
  this is more defined than C. A pointer difference divides by the same
  wrapped stride (`vmPtrDiff`). <a id="c17-120"></a>*More defined than C17 (6.5.3.4p2, 6.5p5): forbids* assuming that the element size of pointer arithmetic on a pointer to a VLA type is representable (deducing `p + 1 != p`).
* **Too large**: see `Step.vlaAllocUB` (*Restrictions*, 1;
  `vla_alloc_unplaceable_ub`). Nothing else bounds the stack on the C
  side. A target that runs out of stack faults, which the refinement
  theorem allows as a machine-side behaviour after a prefix of a source
  trace (PLAN.md, *Finite stack*). A size of 0 bytes (an array of
  zero-sized elements, a GNU extension) is a block of one byte (`vlaBytes`,
  `vla_alloc_empty_ok`; see `alloca(0)` below for why).
* **Deallocation** (`Step.vlaFreeS`, `vlaExitS`). The end of the block
  frees its arrays (6.2.4p7, `vla_free_ends`). A jump out of their scope
  pushes their blocks on the continuation as a block being left
  (`.endBlock bs k`, `vla_exit_cont`). The jump rules then free them as
  they free a block's objects: `break` and `continue` at once
  (`breakOut`, `continueAt`; `vla_exit_break_frees`), `goto` when it
  leaves (`gotoLeave`), and `return` after its value is computed and
  checked (`retInternal`, `retOut`; `vla_exit_return_scopes`), so that
  `return a[0];` reads a live array. `vlaExitS` requires the blocks to
  be live objects. In a well-formed program they always are, since the
  jump is inside their scope. The premise records this so that every
  block on the continuation stays an object.
* **`sizeof`** (`Red.vlaSizeof`, `vmUnfold`, `vmKids`). `sizeof` of a VLA
  type evaluates its operand's size expression (6.5.3.4p2: the result is
  not a constant, and the operand is evaluated). Its value is the size
  computed from the saved bounds, which are the values at the
  declaration even if the variables in the bound expressions have
  changed since (6.7.6.2p5: the size of a VLA type does not change
  during its lifetime; `vla_sizeof_value`, and `vla_sizeof_saved_bound`,
  where the bound holds 3 and `n` now 1). An operand that is evaluated
  is a `(void)` comma before the node, which settles the operand's side
  effects before the size is used. `sizeof` has no sequence point, so
  `i = sizeof a[i++]` is undefined in C17 (6.5p2, 6.5.16p3) and defined
  here: a model choice, more defined than C (*Known imprecisions*). <a id="c17-121"></a>*More defined than C17 (6.5p2): forbids* treating as undefined, or reordering, a side effect in an evaluated `sizeof` operand of VLA type that is unsequenced with another access to the same object in the full expression.
* **Pointer arithmetic** (`Red.vmPtrAdd`, `vmPtrDiff`). This is
  `ptrAdd` and `ptrDiff` with the element size computed at run time
  (6.5.6p8, p9): bounded by the object, defined one past its end
  (`vm_ptr_add_one_past`; only a decay or an access there is undefined),
  undefined beyond (`vm_ptr_add_oob_ub`) and for a difference that is not a whole
  number of elements (`vm_ptr_diff_inexact_ub`). The two operands
  are unsequenced, so conflicting accesses in them are undefined
  (`vm_ptr_add_conflict_ub`). The element size, the frontend's size
  expression over the pointee type's saved bounds, is evaluated after
  both (`Red.vmStride`, `vmStride`; `vm_ptr_add_unfolds`,
  `vm_ptr_diff_unfolds`): an operand may save a bound it reads, as
  `((int (*)[n])a)[1]` does, whose cast's type name saves a fresh bound
  inside the pointer operand (`frontend_vm_stride_reads_operand_bound`),
  and the size is a property of the operands' types rather than an
  operand of its own (6.5.6p8). So its reads do not conflict with the
  operands' accesses, neither in the node's rule
  (`vm_ptr_add_stride_after_operand`) nor in the check every step makes
  (`ExprConflict` leaves the stride out, `unseqKids`;
  `vm_ptr_add_stride_no_conflict`, `vm_ptr_add_stride_step`). With their operands evaluated, the three
  nodes are redexes of the slice (`NodeInSlice`), so one with no step is
  undefined, not stuck (`vm_nodes_inSlice`).
* **Pointer updates** (`Red.vmPtrCompound`, `Red.vmPtrIncDec`,
  `Red.vmCompoundStride`, `Red.vmIncDecStride`). `p += i`, `p -= i`,
  `++p`, `--p`, `p++` and `p--` on a pointer to a VLA are each one
  read-modify-write of `p`, as `ptrCompound` and `ptrIncDec` are for a
  pointer of fixed stride (6.5.16.2p3, 6.5.2.4p2, 6.5.3.1p2), scaled by
  the element size computed at run time, as `vmPtrAdd` scales
  (`vm_ptr_add`, `vm_ptr_inc`): the same bounds on the result
  (6.5.6p8), and the same conflict checks, the index's accesses against
  the read of `p` (`CompoundNoConflict`) and the operands' against the
  write (`WriteClash`). The update is one evaluation, so a call
  (`Step.call`) in the full expression runs before or after it, not
  between its read and its write (6.5.2.2p10); a builtin can
  ([#319](https://github.com/kim-em/lean-verified-c-compiler/issues/319)). As for `vmPtrAdd`, the element size is evaluated
  after the operands (`vm_rmw_stride`): the lvalue may save a bound
  that the size reads (`*(int (**)[n])q += 1`). As for `ptrCompound`,
  `p += i` may read `p` early, while `i` is being evaluated
  (`Red.compoundRead`, `compoundLhs`): the read is held, the element size
  is started after it (`Red.vmCompoundStrideHeld`), and the update is
  that of the held bytes (`Red.vmCompoundHeld`; `vm_rmw_held_stride`,
  `vm_ptr_sub_held`, `vm_rmw_held_open`); a call ready in the size gives
  the held read up (`Red.vmCompoundDrop`, `vm_rmw_held_drop`). The two
  orders differ when `i` stores to a union member of another size that
  overlaps `p`, which is no conflict (*Structures and unions*), as for
  any compound assignment. The early read has the limits of every
  compound assignment's (c17-94): it is made only of a pointer's bytes
  (`heldBytes`), not of a pointer stored as an integer's representation
  through another member, and only while no builtin is left in `i`, an
  untaken arm of `?:` included (`RExpr.earlyOk`). Main's desugared
  `p = p + i` had neither limit, so these early-read executions, defined
  there, are lost; they are behind `slice.vla` and block lifting it
  ([#320](https://github.com/kim-em/lean-verified-c-compiler/issues/320);
  *Lifting `slice.vla`* below). A `volatile` pointer's
  update is a volatile read-modify-write, its two events consecutive
  (`VolRMW.vmPtrCompound`, `VolRMW.vmPtrIncDec`;
  `vol_vm_ptr_postinc_events`, `vol_vm_ptr_add_events`,
  `vol_vm_rmw_redex`; *Volatile read-modify-write*). With its operands
  evaluated each node of a non-volatile pointer is a redex of the slice
  (`NodeInSlice`), so one with no step is undefined (`Step.exprUB`); one
  of a volatile pointer is a volatile read-modify-write redex
  (`VolRMWRedex`): with no step its read event is made when the read and
  its ABI conversion succeed (`VolRMWReadEvs`; none for an indeterminate
  pointer), and then it is undefined (`Step.volRMWUB`).
* **Bounds in type names** (`Red.vlaBoundL`, `vlaBoundR`). `vlaBoundExpr bnd size rest` evaluates `size` as an
  ordinary operand, unsequenced with its siblings (6.5p2: `sizeof(int[i++])
  + i` is undefined, `vla_bound_expr_unseq_ub`; the sizes of one type
  name, `sizeof(int[n++][n++])`, are sequenced with each other, nested
  nodes, more defined than C17, *Known imprecisions*), stores a positive value
  that `size_t` holds in the bound, as `Step.vlaBoundV` does at a
  declarator (`vla_bound_expr_stores`), and evaluates `rest` after it
  (the model's order, a model choice). A value that is 0
  or negative has no step, undefined by 6.7.6.2p5, which asks a positive
  value; one too large for the hidden `size_t` bound (`InRange`) or
  indeterminate has no step either, a restriction of the model (C17 asks
  `size_t` to hold the result of `sizeof`, 6.5.3.4p4, not the bound).
  The node is a redex of the slice, so each is undefined
  (`vla_bound_expr_zero_no_step`, `vla_bound_expr_bad_ub`). The node's value is `rest`'s, an
  rvalue, with the size's accesses kept in its footprint
  (`vla_bound_expr_value`). For a type name the frontend emits the node
  exactly when the type name has a bound of its own to evaluate: for a
  `sizeof` operand, the type names that C17 6.5.3.4p2 evaluates, with
  the model's choices for a size expression that cannot affect the
  result, which 6.7.6.2p5 leaves optional (*Exact sizes* above: every
  size expression of an operand of VLA type, model choice 1, so
  `sizeof(int (*[n++])[m++])` increments both; none of an operand of
  fixed size, model choice 2), and also, outside `sizeof`, a cast to a variably modified type such as
  `(int (*)[n++])p` (an expression operand of VLA type, `sizeof *p++` for a
  pointer `p` to a VLA, is the evaluated operand of *`sizeof`* above,
  with no new bound): `sizeof(int[n++])` and
  `sizeof(int[3][n++])` are `vlaBoundExpr`s whose size has the
  increment, and `sizeof(n++)` and `sizeof(int[3])`, of types that are
  not VLA types, are constants (`frontend_sizeof_vla_evaluates`; for a
  size expression in a type of fixed size, `sizeof(int (*)[n++])`, see
  *Exact sizes* above, model choice 2).
* **Parameters.** In the function's type a variably modified parameter
  has an unspecified length `[*]` (`ArrayLen.unspecified`), and in the
  body a variable one, whose bound the body's leading `vlaBound`
  statements set from the parameters (`frontend_vm_param`). The outermost
  dimension is adjusted away (6.7.6.3p7: `int a[n][m]` is
  `int (*)[m]`). Its size expression is still evaluated on entry
  (6.9.1p10): the pinned frontend keeps it (`Param.outerBound`) and
  saves it in a hidden bound by a leading `vlaBound` statement
  (`frontend_vm_param_outer`), which the *Bounds* rules run, so it is
  checked positive: `int f(int n, int a[n++])` called with `n == 0` is
  undefined (`Step.vlaBoundUB`, 6.7.6.2p5). <a id="c17-122"></a>*No longer more defined than C17 (6.7.6.2p5):* the frontend before lean-c-frontend 9e5af26 evaluated the bound only for its side effects and never checked it; since then it is evaluated and checked, and the item is withdrawn. Type
  compatibility (`tyCompat`, `tyCompatIn`) treats a variable or
  unspecified length as compatible with any length (6.7.6.2p6). So a call
  through the prototype and a definition with `int a[n][n]` match
  (`vla_len_compat`), while two different constant lengths still do not
  (`fixed_len_incompat`). Evaluated lengths are never compared: a comparison, subtraction,
  assignment or conditional of variably modified pointers whose lengths
  evaluate unequal is defined here (a subtraction scales by its own
  stride, `vmPtrDiff`), where C17 asks the types compatible and makes such
  a use undefined (6.7.6.2p6; 6.5.6p3, 6.5.8p2, 6.5.9p2, 6.5.16.1p1); a
  fixed-stride subtraction of `Row **` pointers is refused for it
  (`vmPtrDiffFixed`, *Intake refusals for VLAs*). <a id="c17-123"></a>*More defined than C17 (6.7.6.2p6): forbids* assuming that variably modified operands whose types must be compatible have equal evaluated lengths (folding a comparison, or a difference's scaling, on that assumption).
* **`__builtin_alloca`** (`Step.alloca`, `allocaUB`, `Red.allocaUnfold`,
  `IsAlloca`). The frontend knows no `alloca` and rejects the call
  (`unsupported.builtin`). An embedder that declares it
  (`Options.builtins`, with the declaration `allocaDecl`:
  `void *__builtin_alloca(unsigned long)`) gets an embedder builtin
  node, `.builtin .embedder args "__builtin_alloca"`, with its operand
  converted to `unsigned long` (`frontend_alloca`). **Model choice:**
  the semantics gives that node, in a unit whose `builtins` contain
  `allocaDecl` (`Program.builtins`), the meaning of GCC's builtin
  (GCC manual, *Other Builtins*). Every other embedder builtin stays
  stuck (`alloca_needs_decl`). The operand is evaluated
  (`alloca_unfolds`). The call allocates a new block of `n` bytes,
  indeterminate, with no declared type and so no volatile bytes (an
  access through a `volatile` lvalue of it is volatile by its type),
  aligned to `allocaAlign = 16`, which is
  `__BIGGEST_ALIGNMENT__` on the baseline target without AVX (GCC
  aligns `alloca` to it). The value is a pointer to the block's first
  byte (`alloca_allocates`). The block's lifetime ends when the function
  returns, even if the call is in a nested block or a loop (GCC manual).
  `Cont.addBase` adds the block to the activation's outermost block,
  so `break`, `continue`, `goto` and the ends of inner blocks keep it
  (`alloca_survives_break`) and the return frees it with the
  function's other objects (`alloca_freed_on_return`). **Model
  choice, as in the target profile** (`docs/PROFILE.md`, *`alloca`*):
  storage allocated by `alloca` after a VLA's declaration also survives
  leaving that VLA's scope. As a call, the builtin is a sequence point
  (6.5.2.2p10): the result carries the operand's accesses, settled
  (`alloca_settles`).
* **`alloca(0)`** gives a block of its own of one byte (`vlaBytes`,
  `alloca_zero_unique`). **Model choice:** the pointer is unique, not null,
  with its own provenance and an address no other live object of positive
  size has (`Mem.Consistent` lets a block of no bytes, a GNU `char z[0]`,
  sit at the start of any object, this one included). The guarantee is
  a distinct base, not a unique provenance for an integer round trip:
  an object that ends exactly at the new block's address makes that
  address also its one-past address, and `Mem.IntToPtr` may resolve the
  two ambiguously, as for any two adjacent objects. Blocks of no bytes
  would also let several `alloca(0)` results share one address, which
  makes more than the two candidates `Mem.IntToPtr` resolves. GCC returns equal pointers for two
  `alloca(0)` calls in a row; lean-cc reserves the byte. The byte is
  indeterminate, and an access to it is defined, more than GCC
  promises.
* **Too large**: see `Step.allocaUB` (*Restrictions*, 1;
  `alloca_huge_ub`, `alloca_indet_ub`); for the target's stack fault,
  see `Open.Step.guard`.
* **The stack-bound certificate is compiler side.** PLAN.md (*Finite
  stack*) asks for a certificate bounding the stack of programs without
  unbounded recursion whose VLAs and `alloca` sizes are bounded. The
  certificate discharges the exhaustion case of the refinement for
  them. It is a statement about the compiled code's frames and belongs
  to the compiler and the target, not to the C semantics. The semantics
  deliberately has no stack size, so it is not part of this section.

A variable length array type name inside an expression that introduces
bounds (`sizeof(int[n])`, a cast to `int (*)[n]`; not a typedef name
such as `sizeof(Row)` for `typedef int Row[n];`, whose bound the
typedef's declaration saved, which is a plain `vlaSizeof`) is a
`vlaBoundExpr` (*Bounds in type names* above; `frontend_vla_typename`).
So is a compound literal of a variably modified type (`(int (*)[n]){ 0
}`; one whose type is itself a VLA violates a constraint, C17
6.5.2.5p1, and the frontend rejects it, `frontend_vla_compound_literal`):
its `rest` is the literal's address, and the literal, of a pointer type
of fixed size, is `*` of the node, an object as any compound literal is
(*Compound literals and statement expressions*; `frontend_vla_lit_shape`). `++*q`, `*q += 1` and the like on an lvalue of
pointer-to-VLA type that is not a plain variable are the update nodes
above with that lvalue (`frontend_vm_ptr_incdec`).

Not covered, stuck:

* a `goto`, `break` or `continue` out of a statement expression in the
  value of a `return` inside a VLA's scope, that stays in the scope
  (`int a[n]; a[0] = 42; return ({ goto out; 0; }); out: return a[0];`,
  or `return ({ break; 0; });` in a loop inside the scope): the frontend wraps the
  `return` in `vlaExit`, whose rule (`Step.vlaExitS`) puts the arrays on
  a block frame before the value is evaluated, so the jump, leaving
  that frame (`gotoLeave`, `breakOut`, `continueAt`), frees them though
  it stays in their scope: a later access to them is then undefined
  here (`.wrong`, a read of a dead object), and the next `vlaExit` has
  no step (its arrays are dead). GCC returns 42. This is spurious
  undefined behaviour of the source semantics. Keeping the pending
  return's cleanup apart from the scopes jumps leave needs a frame of
  its own, a queued follow-up (a dedicated `Cont` frame for a
  `return`'s VLA cleanup). The intake refuses these programs for
  themselves (*Intake refusals for VLAs*), so no program it accepts
  reaches it;
* `__builtin_alloca_with_align`, like any embedder builtin other than
  `__builtin_alloca`;

Excluded, wrong until the frontend is fixed:

* the `sizeof` operands of VLA type that read a pointer and that the
  frontend does not evaluate (`trivialSizeofOperand`, a syntactic
  check): `*p`, `p[0]` and chains of them where `p` is a named pointer
  variable read by lvalue conversion (`sizeof *p`, `sizeof p[0][0]`).
  (A bare VLA name, `sizeof a`, is also not evaluated, which is right:
  designating `a` reads nothing, and its size is the saved bounds'.) For
  these the frontend gives only the size computation, although 6.5.3.4p2
  evaluates the operand. So the semantics makes no read of `p`: no volatile event if `p` is `volatile` (an
observable difference, 5.1.2.3p6), and no undefined behaviour if `p` is
null, dangling or indeterminate (6.5.3.2p4). Any other operand, such as
`*(0, p)`, is evaluated, volatile reads included;
* a `register` VLA: `register int a[n]; a[0] = 1;` decays `a`, which
  6.3.2.1p3 makes undefined. The frontend rejects an explicit `&a` but
  keeps no `register` mark in `LocalVar`, so the decay is an ordinary
  one here (as for a fixed `register` array);
* a jump into the scope of a typedef name of variably modified type that
  sets no bound (`typedef int Row[n]; goto l; typedef Row Alias; l:
  ...`). C17 forbids it (6.8.6.1p1, 6.8.4.2p2: the constraint is on
  every identifier of variably modified type), and the semantics relies
  on the frontend's rejection. The frontend rejects jumps over the
  declarations it marks in the AST: those that set bounds or allocate,
  and the declarations of other variably modified objects (`vmDecl`,
  `vmStatic`: `typedef int Row[n]; goto l; Row *p; l: ...` is rejected).
  A typedef that sets no bound has no marker, so a jump over it is
  accepted and runs as an ordinary jump (lean-c-frontend issue
  [#150](https://github.com/kim-em/lean-c-frontend/issues/150)).

Frontend issues are filed; until they are fixed, the intake must keep
refusing such programs, as it refuses all VLAs.

### Intake refusals for VLAs

Each case below is one where the semantics, or the frontend's form of the
program, is more undefined than C17 or admits an outcome C17 excludes (or, for the fixed-stride
subtraction, does not check what C17 asks), and each has an intake
refusal of its own, so that lifting the blanket `slice.vla` refusal
cannot expose it. Each dedicated refusal has a test and a mutant
(docs/design/MUTATIONS.md). The last entry, the flexible member, is
inherited from a rule independent of `slice.vla`, with its own test
`comp_ok` and the mutant `m4s-compok-fam`.

**Lifting `slice.vla`.** The PR that admits VLAs into the slice must
keep every refusal in this list, or fix its cause and drop the refusal
with its entry here. The dedicated refusals are `vlaExitRetStmtExpr`
and `ExprNode.vmPtrDiffFixed` (`Frontend/Slice.lean`), and the packed
and flexible-member refusals of `Slice.compShallowOk`. Five VLA cases
have no dedicated refusal; lifting `slice.vla` requires a fix or a new
refusal for each, and cases 4 and 5 are **blockers**: they are acceptable
only behind `slice.vla`, and the refusal cannot be lifted until
[#320](https://github.com/kim-em/lean-verified-c-compiler/issues/320)
restores main's early read:
1. the builtin between a pointer update's read and its deferred store,
   below ([#319](https://github.com/kim-em/lean-verified-c-compiler/issues/319);
   test `SemTestsVla.vm_rmw_builtin_steps`), kept out by `slice.vla`
   only;
2. the volatile VLA pointer's `p += e`, which reads last only and so
   loses the defined early-read execution (*Known imprecisions*,
   [c17-93](#c17-93);
   [#320](https://github.com/kim-em/lean-verified-c-compiler/issues/320)),
   kept out by `slice.vla` and, independently, by `slice.type`, which
   refuses a volatile pointer to a VLA (tests/lean/IntakeTests.lean, the
   `int (*volatile p)[n]` guard);
3. the non-volatile `sizeof *p` elision below, kept out by `slice.vla`
   only (lean-c-frontend #219);
4. **blocker:** the non-volatile VLA pointer's `p += e` early read of a
   pointer held as an integer's representation, which `heldBytes`
   refuses (*Pointer updates* above; with `u.bits = (unsigned
   long)&a[0]` in a union with `p` and `unsigned w[2]`, `*(int
   (**)[n])&u.p += (u.w[0] = 0, u.w[1] = 0, 1)` only reads late, the
   null pointer, and is undefined, where main could read first),
   kept out by `slice.vla` (#320);
5. **blocker:** the same early read barred by a builtin in `e`, an
   untaken `?:` arm included (`RExpr.earlyOk`; `flag ? __builtin_popcount(n)
   : 1` with `flag` zero), kept out by `slice.vla` (#320).

A model restriction is behind `slice.vla` as well: a type name's bound
too large for `size_t` has no step (`Red.vlaBoundL`, *Bounds in type
names* above), where C17 asks only a positive value (6.7.6.2p5), so a
positive extended-integer bound above `SIZE_MAX` in a cast to a
pointer to a VLA is undefined in the semantics. Lifting `slice.vla`
requires a refusal of such a bound or a wider hidden bound. A
parameter's adjusted-away outer bound, which main dropped, is now
evaluated (`Param.outerBound`), with every restriction of the model's
expressions: a bound above `SIZE_MAX` is undefined (`Step.vlaBoundUB`),
and a read of an enumerated object ([#416](https://github.com/kim-em/lean-verified-c-compiler/issues/416)), an x87 value or an
operation on an indeterminate value has no step or is undefined.
(The pointer-update refusals `ExprNode.vmRmwUnsafe`, `Stmt.vmRmwCall`
and `ExprNode.vmAtomicPtrAdd`, and the entries for the `asm` jump, the
`void` statement expression and the `volatile` pointer update, went with
the frontend fixes that made them unneeded: lean-c-frontend #142, #186,
#173 and #197; *Pointer updates* above. A builtin in the full
expression of such an update, which `Stmt.vmRmwCall` also refused, is
now the known imprecision *Callee-like builtins and deferred
read-modify-write stores*, shared with `i++`: lifting `slice.vla`
requires its fix or a refusal that counts the VLA updates.) The `sizeof`
case has no AST trace and so no refusal of its own. The pinned frontend
keeps the read of a `volatile` pointer in `sizeof *p` of VLA type (its
`trivialSizeofPointer` skips a named pointer's read only through a
non-volatile lvalue), so the volatile read event is there. What remains
is that elision: for a non-volatile named pointer `p`, `sizeof *p` reads
no `p`, so a null, dangling or indeterminate `p`, whose read or
dereference C17 makes undefined (6.5.3.4p2, 6.5.3.2p4), is defined in
the semantics. Lifting `slice.vla` requires the frontend to evaluate the
operand or the intake to refuse it (lean-c-frontend
[#219](https://github.com/kim-em/lean-c-frontend/issues/219)).
`Frontend/Slice.lean`'s `slice.vla` rule points here.

* **A `return` with a statement expression in a VLA's scope**
  (`vlaExitRetStmtExpr`; tests/lean/IntakeTests.lean
  `vla_ret_stmt_expr_rejected`, mutant `vla-ret-stmtexpr-refused`):
  `int a[n]; a[0] = 42; return ({ goto out; 0; }); out: return a[0];`
  frees the arrays at the jump (*Not covered, stuck* above), where GCC
  returns 42. Every `vlaExit` around a `return` whose value has a
  statement expression is refused, jump or not, also inside a compound
  literal's initialiser (`return (int){ ({ goto out; 0; }) };`;
  `Expr.anyNode`, mutant `vla-anynode-complit`).
* **A fixed-stride pointer subtraction with a variably modified pointee**
  (`ExprNode.vmPtrDiffFixed`; `vm_ptr_diff_fixed_rejected`, mutants
  `vla-ptrdiff-fixed-refused`, `vla-vmtype-pointer`): `p - q` for `Row
  **p, **q` (`typedef int Row[n]`) is the ordinary `ptrDiff`, which does
  not compare the rows' lengths (C17 6.5.6p3, 6.7.6.2p6; *Known
  imprecisions*). Refused as `slice.vla` (any pointer subtraction is
  refused too, as `slice.expr`).
* **Packed and under-aligned members** (mutant
  `vla-decay-packed-refused`). A decay asks the
  designator type's natural alignment whatever the structure's layout,
  so a designator that a packed or under-aligned member places below it
  is not modelled: its decay is undefined here where GCC reads it. In
  `struct __attribute__((packed)) P { char c; int a[1]; R r[1]; }` for
  `typedef char R[32] __attribute__((aligned(32)))`, GCC places `a` at
  offset 1 and `r` at 5, but `s.a` asks `int`'s 4, and `s.r` and its row
  `s.r[0]` ask `R`'s kept 32 (`packed_member_decay_natural`). This is a
  fail-closed refusal, not a model of packed layouts: the semantics
  promises less than GCC gives, never more. Modelling these layouts
  (the least member alignment along the access path, through
  subscripts, pointer additions, comma expressions and addresses) is the
  follow-up [#263](https://github.com/kim-em/lean-verified-c-compiler/issues/263).
  The intake refuses packed structures, also combined with VLAs
  (tests/lean/StructsTests.lean: `struct __attribute__((packed)) s {
  char c; int a; } g;` is `slice.type`, and so are a VLA pointer into a
  packed member and a packed row's decay), as
  well as VLAs.
* **An empty flexible array member's decay through a pointer or a
  conditional** (`Slice.compShallowOk`: every structure with a flexible array
  member is `slice.type`; tests/lean/StructsTests `comp_ok`, mutant
  `m4s-compok-fam`). The member itself asks nothing (`decayExtent`:
  a member of incomplete array type; `flex_member_decay_extent`,
  `frontend_flex_and_incomplete_rows`), so for `struct S { long n; int
  r[]; } s;` (size 8, `r` at 8) or `struct S { long n; char c; int
  rows[][3]; } s;` (size 16, `rows` at 12), `s.r` and `s.rows` decay,
  as C17 6.7.2.1p18 allows (the member behaves as an array of one
  element whose pointer may be formed; only its access, and a pointer
  past it, are undefined). But `*p` for `int (*p)[] = &s.r` is a `deref`
  of incomplete array type, which the decay cannot tell from `*p` for
  `int (*p)[] = &a + 1`, one past an object (which designates no array,
  6.5.6p8), so it asks one element (`arrayExtent`) and has no step when
  the member is empty. (`*(&s.data)`, a `deref` of the member's
  address in the frontend, is the member, C17 6.5.3.2p3, and asks
  nothing, `derefAddr`; `flex_member_decay_deref_addr`,
  `frontend_flex_and_incomplete_rows`. A pointer to the member held in
  an object is not.) *Less defined than C17 (6.7.2.1p18): kept out by* `slice.type` for the pointer to the member held in an object, whose `*q` decay is the spurious case (a pointer to an array type; tests/lean/StructsTests, the `int (*p)[] = &s.data` guard), and for an object of such a structure; and by `slice.member` for any selection of the member through a pointer (`Slice.checkMember`; tests/intake/reject/flexarray-member.c, the direct `p->r`, which is no spurious case itself but checks that refusal). The intake refuses every
  structure with a flexible array member (`Slice.compShallowOk`;
  tests/lean/StructsTests: `struct s { int n; int a[]; } g;`, `struct S
  { long n; char c; int rows[][3]; } s;`, and the pointer decay itself,
  `struct S { int tag; int data[]; } s; int f(void) { int (*p)[] =
  &s.data; return *p != 0; }`, are `slice.type`, as is `int *q =
  *(&s.data);`), so the spurious
  undefined behaviour is unreachable from accepted programs. The fix
  needs a pointer value to remember that it points to a flexible array
  member (its provenance), which no pointer value has; it is queued.
  Likewise `*(flag ? &s.data : &s.data)`: `addrTarget` follows `&` and
  commas, not conditionals, so it asks one element where C17 6.7.2.1p18
  allows forming the pointer.

`alloca` through the libc name (a macro for `__builtin_alloca` in
glibc's `<alloca.h>`) is the builtin once the embedder declares it.
`IsAlloca` checks the declaration the frontend used, the first of the
unit's embedder builtins named `__builtin_alloca`, so a unit elaborated
with another declaration of that name first (one taking an `int`, say)
does not get this rule.

## Compound literals and statement expressions (`Expr.lean`, `Step.lean`)

The semantics gives rules to compound literals (C17 6.5.2.5) and to GNU
statement expressions (GCC's manual, *Statement Exprs*) ahead of the
compiler. The intake still refuses every `compoundLit` and `stmtExpr`
node (`Slice`, `slice.expr`), so no proof uses these rules yet, and no
program the intake accepts reaches the states they leave stuck. A
file-scope literal has no such node: the frontend lowers it to a static
object and an address initialiser, which the intake checks as globals
and the existing startup semantics initialises (*Storage*, below). That
makes such a literal representable in the semantics, not accepted by the
compiler: the static object is named `__compound_literal.N`, and
`Frontend.Names.nameOk` rejects a symbol containing a dot, so the
intake's `names.symbol` check refuses the unit (`frontend_lit_file_scope`).
The exception is GNU C's same-type initialiser, `int x = (int){42};`. At
either scope the frontend takes a literal of the declared object's own
type as the braced list itself (its `compoundAsList?`). That leaves no
literal object and no dotted symbol, so it is an ordinary initialiser to
the intake and the semantics. Strict C17 rejects it at file scope
(6.7.9p4; `frontend_lit_same_type_init`). The tests are
`VerifiedCC/C/SemTestsCompLit.lean` (definitions only) and `SemTestsCompLitFrontend.lean` (the frontend's representation).

### Compound literals (`Red.litStart` to `Red.litDone`)

* **Storage** (6.5.2.5p5). At block scope the frontend makes the
  literal's unnamed object a local `__compound_literal.N` of the
  innermost enclosing block, and a loop body a block of its own. So the
  object is allocated on entry to that block, like the block's other
  objects (`AllocLocals`, 6.2.4p6), and freed on leaving it. Each
  iteration of a loop gets a new instance of a literal in its body
  (6.5.2.5p16; `frontend_lit_in_loop_block`): the end of the body ends
  it, and the next entry allocates a new block (`lit_loop_new_object`),
  where the literal then starts as on a first evaluation
  (`lit_loop_next_object`).
  A literal in a loop's controlling expression, or in a `for` loop's
  increment, belongs to a block around the loop
  (`frontend_lit_loop_header_block`), so every evaluation in one run of
  the loop designates the same object, as after a backward `goto`. A backward `goto` that stays in the
  block keeps the instance, so evaluating the literal again designates
  the same object (6.5.2.5p15; `frontend_lit_goto_same_block`,
  `lit_goto_same_object`). The example of p15 as written parses to that
  shape (`frontend_lit_p15_example`), and `lit_p15_struct` runs its
  literal twice. The whole program is not run, because the semantics has
  no executable stepper. That is a known gap, to be closed by a test of
  the full example, through its final `return`, in the pull request that
  adds the stepper. At file
  scope the frontend makes the literal a global with no linkage and a
  static initialiser (`frontend_lit_file_scope`). The startup memory
  initialises it like any other object of static storage duration
  (`InitMem`, *The startup state*), so no rule is needed for it.
* **Evaluation** (6.5.2.5p5: "the value of the compound literal is that
  of an unnamed object initialized by the initializer list", with the
  rules of 6.7.9, p6). Evaluating the literal initialises its object
  with the frontend's steps, then designates it (`.loc`, an lvalue, p4;
  `lit_int_runs`). An rvalue use is the lvalue conversion the
  frontend puts around it, and `&(T){...}` is its address. The runtime
  form is `.op (.compoundLit x pending) ty (k :: hs)`, with one slot in
  `hs` per pending step: `litOpen x ty` while the value of a store is
  not held (and for a zero or string step), `.val v []` once it is. Here
  `k` is `.val .void fp` when no evaluation is in progress (`fp` holds
  the initialisation's accesses so far), `.seqd (.compoundLit x [st]) ty
  fp e` while the value of the store `st` is evaluated, and `.op
  (.compoundLit x [st]) ty [.val v fp]` once it is evaluated
  (`Red.litEval`), before it is held (`Red.litHold`).
* **Order.** The initialisation is made in list order (6.7.9p19), and
  the initialisers' evaluations are indeterminately sequenced (p23). So
  the evaluations and the writes are split. Any pending store whose
  value is not held may be evaluated at any time before its write
  (`Red.litPick`, `Red.litPickBF`; `lit_any_order`, `lit_both_picks`),
  one at a time, and its value is then held in its slot. The writes are
  made one at a time, the first pending step's first, each once its
  value is held (`Red.litStore`, `Red.litZero`, `Red.litZeroAgg`,
  `Red.litString`, `Red.litStoreBF`, `Red.litBFIndet`, `Red.litZeroBF`;
  `lit_write_waits`, `lit_write_first`). So `int i = 0;
  ((int[2]){i++, i++})[0]` is 0 or 1, as p23 allows. The effects of the
  steps taken are settled before each evaluation (they are sequenced
  before it), so with `int i = 0, j, a[2];`, `*((int *[2]){&a[i++], i ?
  &i : &j}[1]) = 5` is defined in either order. If `i++` comes first,
  the conditional sees 1 and picks `&i`, and `i++`'s write is already
  settled. If the conditional comes first, it picks `&j`. The order of
  the writes can be seen when the literal is evaluated again in its
  object's lifetime (a backward `goto`, 6.5.2.5p15, or a loop header,
  above), through a pointer to the earlier instance, by an initialiser
  (`(struct S){.y = p->x, .x = n++}`, where `p->x` reads the earlier
  instance's `x` if it is evaluated before the write of `x`, and the new
  one after), or by a call in a sibling operand that runs between two
  steps (6.5.2.2p10). Such a literal starts like any other (no
  freshness is asked: `lit_reeval_multi_starts`,
  `lit_reeval_keeps_later`, `lit_reeval_string_runs`,
  `lit_reeval_zero_runs`, `lit_reeval_one_store`), and the earlier
  instance's values are seen until each write. The frontend's steps are
  in initialiser-list order (lean-c-frontend 63fa194,
  kim-em/lean-c-frontend#166), and the writes follow them (*Known
  imprecisions*). A GNU range designator whose value has no side
  effects is a store per element, each with the same value expression
  (`frontend_lit_range_shared`). GCC evaluates the value once, so the
  value evaluated for one of them is held for all (`litHold`;
  `lit_range_once`): a sibling initialiser with a side effect cannot
  fall between two reads (`(int[3]){[0 ... 1] = i, [2] = ++i}` has
  `p[0] == p[1]`). Two expressions written separately differ in their
  source positions (`Expr.loc`: its byte offset in the preprocessed
  text tells apart two expansions of one macro), so only a range's
  stores share a value. The shared expression is compared as a term
  (the frontend's `BEq` on expressions is opaque to the logic). A GNU
  range designator with side effects (`[0 ... 1] = ++i`), whose first
  store assigns a temporary that the later ones read, could have a later
  store evaluated before the temporary is assigned, so the intake
  refuses that temporary, as for a declared object (`slice.range`;
  `frontend_lit_range_temp`), and the semantics refuses a literal with a
  store that assigns it (`RangeTemp`; `lit_range_temp_stuck`): stuck,
  not undefined.
* **String steps** (6.5.2.5p6, 6.7.9p14). A character or wide array
  initialised by a string literal, `((char[4]){"ab"})[1]`, is the
  frontend's `.string` step. As `Step.initString` does for a declared
  array, it writes the units copied and then zeros in one step
  (`Red.litString`, `strInitBytes`), with its writes in the footprint,
  byte by byte (`lit_string_runs`, `frontend_lit_single_steps`).
* **Bit-fields** (6.7.2.1p10, 6.7.9p9, p10, p21). A step at a path that
  ends at a named bit-field (`bfSubobject`: through elements and members,
  as `subobject` for other members, which gives none for a bit-field) is
  taken as `Step.initStoreBF` to `Step.initZeroBF` take a declared
  object's (*Bit-fields*). For a structure the frontend gives a step for
  every named member, a bit-field's among them, none for an unnamed
  bit-field (`frontend_lit_bf_steps`); for a union, steps for the member
  initialised only (6.7.9p17, p10): one, or, when that member is a
  structure or an array, the steps of its members or elements, as for a
  declared object of its type (`frontend_lit_bf_union_array`). A store at a bit-field is picked as any
  store, from any place among the pending ones, the steps taken settled
  (`Red.litPickBF`; `lit_bf_any_order`). Its value, already converted to
  the field's declared type, is written in the field's width
  (`Red.litStoreBF`, `Mem.BFWrite`, reduced modulo `2 ^ width` as for
  assignment; `lit_bf_store_runs`, `lit_bf_int_wraps`), also into a
  `const` literal, as a store is. A zero step makes the field zero
  (`Red.litZeroBF`; `lit_bf_zero_runs`), the first pending step, as
  `Red.litZero` takes it. A zero step of a structure holding bit-fields
  zeroes them with it, in one step (`Red.litZeroAgg`;
  `lit_bf_nested_zero`, through `struct Outer`'s `inner` at offset 8;
  `lit_bf_nested_store` stores through it). A bit-field is written byte
  by byte, keeping the other bits of its bytes, so no access or
  alignment is asked. A byte that the field holds only some bits of is
  zeroed by the literal's start (`Red.litStartAgg`) when no other step
  covers it (`stepsCover`), as `Step.initAgg` does for a declared object,
  or by the zero step of a structure holding the field
  (`Red.litZeroAgg`). A byte every bit of which is the field's is
  covered by the field's step, which writes all of it (`stepsCover`,
  `bfByteMask`; `lit_bf_cover`), so the start leaves it alone. The writes are in the
  footprint as a bit-field store's (`bfFoot`: the field's bits;
  `bfInitFoot`), settled as `Red.litStore`'s write is. A character read
  of a byte holding the field, unsequenced with a literal evaluated
  again (through a pointer to the earlier instance), does not conflict
  with them, the model choice for character accesses
  (`lit_bf_full_byte_char_defined`, `lit_bf_mixed_bytes`; *Known
  imprecisions*, *Character accesses to a bit-field's bytes*); a read of
  the field does (`lit_bf_reeval_alias_ub`). So
  `++((struct S){.a = 1}).a` is defined, and an unsequenced read of the
  field through a pointer to an earlier instance conflicts
  (`lit_bf_settled`). An indeterminate value, which the frontend gives
  without a conversion when it has the field's declared type, is copied,
  the field taking an arbitrary value of its width (`Red.litBFIndet`;
  `lit_bf_indet_copied`): the model choice of `Step.initBFIndet`, more
  defined than C (*Known imprecisions*). <a id="c17-41"></a>*More defined than C17 (6.2.4p6, 6.7.9p10): forbids* giving the field different values at different uses: the model fixes its bits at the copy, where C17 leaves it indeterminate (an unspecified value at each use, or undefined to use where 6.3.2.1p2 applies); PR 4's per-bit determinacy keeps the choice, and retiring it is a later PR of its own (docs/design/C17-PROFILE.md, section 9). Undefined, a held value with no
  write (`RedUB.litStoreBFUB`), as `Step.initBFUB`: the missing value of a call
  (6.9.1p12; `lit_bf_void_ub`), a floating initialiser whose value does
  not fit the field (6.3.1.4p1, `bfFromFloat`; `lit_bf_float_ub`), and a
  unit beyond the object (`BFInit`), which the frontend's layouts never
  give. A zero step whose unit is beyond the object is stuck, as
  `Step.initZeroBF` is. A literal with a bit-field step may be evaluated
  again in its object's lifetime like any other (*Order*): `while
  (((struct F){.a = ++n}).a < 2)`, with `struct F { unsigned a : 32; }`,
  starts again, the start keeping the earlier instance's bytes, and
  stores the new value (`lit_bf_reeval_full`, 6.5.2.5p15); the start
  keeps every determinate byte, so a narrow field's byte is not zeroed
  before its initialiser is evaluated. A volatile bit-field, or
  one in a volatile structure, gives no `bfSubobject` (its store would be
  a volatile access, *Volatile accesses*), and a literal with one has no
  start (`VolPart`): stuck (`lit_bf_volatile_stuck`). A bit-field of an
  enumerated type is no bit-field to `bfSubobject` either, so its step
  is stuck, as enumerated objects are outside the semantics. No accepted
  program reaches these rules: the intake refuses every compound
  literal, this one included (`tests/intake/reject/complit-bitfield.c`,
  `slice.expr`). A bit-field access inside a statement expression is not
  affected: the bit-field rules are expression rules, whatever the
  continuation.
* **Stores and zeroing.** A store converts nothing, because the frontend
  has already converted the value. It writes the value into its
  subobject as an initialisation (`Mem.Initialise`). A value that cannot
  be stored (`.void`, for instance) is undefined, as `Step.initUB` is
  (`RedUB.litStoreUB`; `lit_void_store_ub`). A zero
  step over a scalar, or an array of them, zeroes its subobject
  (6.7.9p10, p21; `Red.litZero`, `lit_zero_step`). Its writes are
  recorded byte by byte (`byteWrites`), so that they meet an access to
  any scalar they cover. `lit_zero_conflicts_alias` and
  `lit_zero_array_alias` start from the footprint after a zero step and
  check that it conflicts with an unsequenced read of a covered member or
  element. The second is reachable in GNU C (and C23; strict C17
  requires a non-empty initializer list, 6.5.2.5p1, 6.7.9p1):
  `(int[2]){}` is the single covering
  zero step `.zero #[]`, which starts again, so a backward
  `goto` to `p = (int[2]){} + (p ? p[1] : 0)`, with `p` still pointing to
  the first instance, starts and zeroes it with those writes
  (`lit_reeval_zero_runs`), and the read of `p[1]` conflicts, as for
  `lit_zero_conflicts_alias`'s shape on a re-evaluation. A zero step over a subobject that holds a
  structure or union sets all its bytes to zero in one step, its members
  (recursively, a union's first named member and the bytes beyond it)
  and its padding (6.7.9p10, p21), with the writes in the footprint byte
  by byte, so that every scalar or bit-field it covers is written there
  (`Red.litZeroAgg`; `lit_zero_split`). No initialiser is evaluated
  between those writes, so on a re-evaluation one reaching the earlier
  instance through a pointer sees neither a member zeroed and then zeroed
  again after it writes it, nor a union member zeroed in part
  (`lit_zero_split_keeps`, `lit_bf_nested_zero`). The schedule is one of the
  orders C17 allows: fewer behaviours (a literal with a misaligned
  part, which could make a later access to a zeroed member undefined,
  is refused at its start). The footprint is not: it holds the padding
  and the bytes beyond a union's first named member, which no scalar
  of the literal occupies, so an unsequenced read of them through a
  pointer to the earlier instance conflicts with the zeroing, where C17
  does not make it undefined (*Known imprecisions*). *Less defined than C17 (6.5p2): kept out by* `slice.expr`, which refuses compound literals (tests/intake/reject/complit-bitfield.c). <a id="c17-42"></a>*More defined than C17 (6.7.9p23): forbids* evaluating another initialiser between the writes of a zero step over a structure or union, or over an array of scalars (`Red.litZero` zeroes an omitted `int a[2]` member in one step, so an initialiser reaching the earlier instance never sees one element zeroed and the other still holding its old value), and splitting a string initialiser's character writes from its zero-filled tail so that a sibling initialiser runs between them (`Red.litString` writes both in one `Mem.setBytes`: on a re-evaluation of a literal whose `char a[4]` member is initialised by `"x"`, a sibling never sees the new `a[0]` with the old `a[3]`, though 6.7.9p14 and p21 do not tie the explicit characters to the implicit zeros; `Step.initString` does the same for a declared array, *Arrays initialised from a literal*), and moving a zero step relative to the explicit stores: `Red.litZero` takes only the first pending step, so on a re-evaluation of a literal with steps for `.a`, an omitted `.b` and `.c`, a sibling reading the earlier instance never sees the new `c` with the old `b`, though 6.7.9p19 does not place the implicit zero relative to the explicit stores. A literal of structure or union type, or
  an array of them, first zeroes the indeterminate bytes that no step
  initialises (`Red.litStartAgg`, `stepsCover`): its padding and the
  bytes of a union's other members, which take unspecified values
  (6.2.6.1p6, p7); zero is the model's choice, as for `Step.initAgg`. <a id="c17-43"></a>*More defined than C17 (6.2.6.1p6, p7): forbids* leaving out the zero stores to a compound literal's padding and to a union's bytes beyond its initialised member, when a later byte read can observe them, and, for an omitted nested union member, leaving another member's bytes beyond the first named member unchanged (`Red.litZeroAgg` zeroes the whole union, so a previously nonzero `a[1]` of `union { unsigned char c; unsigned char a[2]; }` reads 0 after a re-evaluation, where 6.7.9p10 and p21 initialise only the first named member and padding), and, on a re-evaluation, changing the value of those bytes once they are determinate, for the bytes no step covers (a store of a different value, a fresh zero over a nonzero byte included; writing back the value a byte already holds changes nothing a read sees). Padding inside an omitted nested aggregate is covered by that member's zero step (`stepsCover`, `Red.litZeroAgg`), which zeroes it afresh, so the cost does not reach it. On
  a re-evaluation those bytes are determinate and keep their values: a
  character store that set a padding byte to a nonzero value before a
  backward jump re-evaluates the literal is read back after it, where
  C17 6.2.6.1p6 leaves the padding unspecified. These
  bytes are no scalar's, so they are not in the footprint. The start also
  zeroes the indeterminate bytes a bit-field holds only some bits of
  (*Bit-fields*, above), whose field bits the field's step then writes:
  the start zeroes those bytes and no others of the field (a field of 12
  bits from bit 0, on a first evaluation, keeps its first byte, which it
  fills, and has its second zeroed), unless a zero step of a structure
  holding the field covers them, which zeroes them later
  (`Red.litZeroAgg`). <a id="c17-44"></a>*More defined than C17 (6.7.9p10, p23): forbids* leaving out the start's zero write to the field bits of such a byte when an initialiser can observe it (through a pointer to an earlier instance, after a byte copy made the byte indeterminate). A determinate byte keeps its other
  bits through the field's step, padding bits taking unspecified values
  (6.2.6.1p6). The other members,
  and the bytes a bit-field fills, are not touched before their own steps
  (`lit_agg_zeroes`, `lit_agg_keeps_members`, `lit_bf_cover`).
* **Sequencing with the enclosing expression.** A literal's initialisers
  are not full expressions (6.8p4 lists the initialisers that are, and a
  compound literal's are not among them). So their accesses, and the
  writes of the initialisation, are in the footprint of the literal's
  node, and that node is unsequenced with its siblings (6.5p2).
  `(int){i++} + i` is undefined (`lit_init_conflict_ub`). The
  initialisation's own writes are sequenced before the literal's value
  computation (the value is that of the initialised object, p5), so they
  are settled in that footprint: they still conflict with an unsequenced
  sibling (`Conflict` counts settled accesses), but not with an update
  of the literal itself, so `++(int){1}` is defined, 2
  (`lit_incr_defined`). Among
  themselves, the initialisers are indeterminately sequenced, not
  unsequenced: the footprint of the steps already taken sits in the
  `.seqd` node, which `KidsConflict` does not compare with the store in
  progress. So `(int[2]){i++, i++}` is defined (`lit_inits_no_conflict`).
* **`const`.** A `const` literal's block is read-only (`localKind`). Its
  initialisation is no modification. A later store through a pointer to
  it is undefined (6.7.3p6; `lit_const_init`). *Model choice:* 6.5.2.5p7
  allows const literals with equal values to share storage. Here every
  literal is a distinct object, so the addresses of two such literals
  never compare equal. That is one of the outcomes C allows. <a id="c17-45"></a>*More defined than C17 (6.5.2.5p7): forbids* sharing storage between `const` compound literals with equal values or overlapping representations (the tail of `(const int[]){1, 2}` holding `(const int[]){2}`), and between a `const` compound literal and a string literal (6.5.2.5's EXAMPLE 6: `(const char []){"abc"} == "abc"`, which may yield 1, yields 0 here, as the two are distinct blocks); decision 49:d's mergeable storage lifts it for file-scope ones only, and whether it covers tail sharing is strings PR-A's (*Known imprecisions*).
* **The frontend's literals.** For `++*q`, where `q` points to a pointer
  to a VLA, the frontend before lean-c-frontend 2ea5ed2 made the literal
  `(T **){&*q}`; it now gives the dedicated node `vmPtrIncDec`
  (kim-em/lean-c-frontend#142; `frontend_vm_ptr_incdec`), whose rule is
  `Red.vmPtrIncDec` (*Variable length arrays and `alloca`*, *Pointer
  updates*) and which the intake refuses (`slice.vla`). `lit_ptr_runs` still runs a hand-built
  literal of that shape through these rules.
* **Refused (stuck, outside the domain):**
  * A literal with a volatile part at any depth (`VolPart`, which also
    looks into members): it has no start (`lit_volatile_member_stuck`),
    and a volatile subobject's store is never picked
    (`lit_volatile_stuck`). Its writes would be volatile accesses with
    events (*Volatile accesses*), which these rules do not make. The
    refusal is to be lifted once blocks carry a per-byte volatile mask.
  * A store to a subobject with no access (`accessOf`: a structure
    value, an `_Atomic` member whose type has no atomic access, such as
    an atomic structure or, on the baseline target, `_Atomic long
    double`; `lit_no_access_stuck`; an `_Atomic int` member has an
    access, so its store is an ordinary initialisation, *Atomics*), or not aligned
    for its access in every placement (a member of a packed structure
    off its alignment; `lit_packed_stuck`): it is never picked, since
    `Mem.Initialise` could not make it, and these are outside the
    domain.
  * A literal of a structure or union type with a member, at any depth,
    that may be misplaced for its type's alignment (`MisalignedPart`: a
    packed structure or union, or a member with its own `packed`
    attribute). It has no start (`Red.litStartAgg`;
    `lit_packed_union_stuck`). For `union __attribute__((packed)) U {
    char c; int i; }`, `((union U){.c = 1}).i` is defined in GNU C, but
    the later `int` load cannot be aligned in every placement. The
    per-step checks below then hold for any literal that starts; they are
    kept as a second line.
  * A zero step or a string step to such a misaligned member
    (`Red.litZero` and `Red.litString` require the subobject aligned for
    its type, `objAlign`; `lit_packed_zero_stuck`, and
    `lit_packed_wstring_stuck` for `(struct P){.y = L"a"}` with `y` an
    `int[2]` at offset 1). For GNU C's `struct
    __attribute__((packed)) P { char x; int y; }`, `((struct P){.x =
    1}).y` is 0 under gcc. Here it is stuck: packed accesses are outside
    the domain, and refusing the zero step keeps a member left out of the
    list from turning the refusal into undefined behaviour at the later
    load.
  * A literal of a type holding a structure with a flexible array member
    (`FlexPart`; `lit_flex_stuck`). C17 6.7.2.1p18 lets
    `((struct S){1}).a` form a pointer to the member although no element
    fits, but the semantics' array decay needs room for an element, so
    the literal is stuck rather than undefined at the decay.
  * A literal with a store that assigns a range designator's temporary
    (`RangeTemp`;
    `lit_range_temp_stuck`), which a later store reads.
  * A literal of a structure or union type, not `const` itself, with a
    `const` member at any depth (`ConstPart`; `lit_const_member_stuck`).
    Writability is tracked per block (`localKind`), so a store to that
    member through a cast pointer would not be undefined, as 6.7.3p6
    makes it.

### Statement expressions (`Step.stmtExprS` to `Step.gotoInUB`)

* **Entry.** A statement expression `({ ... })` at an evaluable
  position starts as `Step.stmtExprS` gives. For
  its objects, see `AllocLocals` and `Step.stmtExprUB` (restriction 1;
  `stmt_expr_alloc_ub`). Its statements run in the same activation, and
  the enclosing full expression waits in the continuation
  `Cont.stmtExpr bs value body e c k` with a hole for the value, as it
  waits for a call (`stmt_expr_enters`). An object of the statement
  expression gets a new block, bound in the activation its body runs in,
  and that block ends when the value fills the hole (`stmt_expr_local`).
* **Sequencing.** *Model choice*, from GCC's documentation ("as with a
  function call, the evaluation of a statement expression is not
  interleaved with the evaluation of other parts of the containing
  expression"): a statement expression is indeterminately sequenced with
  the rest of the enclosing expression. Its statements and its value are
  full expressions of their own (6.8p4), with sequence points between
  them. None of its accesses are in the enclosing expression's
  footprint: the value fills the hole with an empty footprint. So
  `i++ + ({ +i; })` is defined (`stmt_expr_no_leak`), as `i++ + f()` is
  when `f` reads `i` (6.5.2.2p10). An lvalue result is different:
  `({ i; })` designates `i` (below), and the enclosing expression's
  lvalue conversion reads it, in its own footprint, so `i++ + ({ i; })`
  is undefined as `i++ + i` is.
* **The value.** After the statements, the last expression statement
  is evaluated (`Step.stmtExprEnd`, a full expression, with the objects
  still alive). Then the objects end, and the value fills the hole
  (`Step.stmtExprVal`; `stmt_expr_value`). The value stays in the
  continuation while it is evaluated, so that a `goto` from a statement
  expression inside it back to a label in the statements runs them and
  then the value again (`stmt_expr_goto_back_from_value`). An lvalue result, a body
  that is only an lvalue expression, designates its object
  (`Step.stmtExprLoc`; `frontend_stmt_expr_lvalue`, `stmt_expr_lvalue`).
  The object is the pointer's as earlier accesses have resolved it
  (`Mem.norm`; `stmt_expr_lvalue_resolved`).
  *Refused:* a volatile lvalue result, `({ v; })` with `v` a `volatile
  int`. The pinned frontend keeps it an lvalue, but GCC does not
  (GCC 11 rejects `({ v; }) = 42`), so it is outside the domain
  (`stmt_expr_volatile_lvalue_stuck`).
  *Refused:* an lvalue result that designates one of the statement
  expression's own objects, as in `({ (int){42}; })`, whose literal is
  one of them (`frontend_stmt_expr_own_literal`). The object ends with
  the statement expression, before the enclosing lvalue conversion could
  read it. GCC reads the value inside, which this semantics does not
  model, so the result is stuck, not undefined
  (`stmt_expr_own_lvalue_stuck`).
  The frontend gives a statement expression a value only when its last
  statement is an expression statement. When there is none (the AST's
  value is `none`), the semantics gives `.void` (`Step.stmtExprVoid`).
  GCC also takes the value of a last expression statement under a label
  (`({ goto L; L: 42; })` is 42), and so does the frontend since
  lean-c-frontend 9a423d8
  ([lean-c-frontend#155](https://github.com/kim-em/lean-c-frontend/issues/155),
  fixed): the labels of the final expression statement label a null
  statement at the end of the body, and the expression is the value, so
  `sizeof(({ goto L; L: 42; }))` folds to 4, as in GCC
  (`frontend_stmt_expr_labelled_sizeof`; the frontend before it typed the
  statement expression `void` and folded the `sizeof` to 1). The rules
  give that statement expression 42: the `goto L` finds `L` in the
  statement expression's statements (`Cont.seekIn`, `seekList`), the
  body ends at the labelled null statement, and `Step.stmtExprEnd`
  evaluates the value.
  Only a use that takes a `void` operand accepts that value: a cast to
  `void`, an expression statement, or the left operand of a comma; or a
  use that passes it on (`Red.valR`): the right operand of a comma,
  whose value is the comma's (6.5.17p2: `(0, ({ ; }))` is a `void`
  expression), and the arms of a conditional when both are `void`
  (6.5.15p3). An example is a comma `(({ s; }), rest)` with a `void`
  statement expression on the left: `stmt_expr_void_comma` runs that
  comma for any statements. (The frontend before lean-c-frontend 2ea5ed2
  gave a VLA type name in an expression that shape, `(({ __vla_bound.0
  = n; }), rest)`; it now gives the node `vlaBoundExpr`,
  kim-em/lean-c-frontend#161, `frontend_vla_bound_expr`, whose rules are
  `Red.vlaBoundL` and `Red.vlaBoundR`, *Bounds in type names*, and
  which the intake refuses, `slice.vla`.)
* **Jumping out** (GCC: permitted). `return`, `break`, `continue` and a
  `goto` to a label outside leave the statement expression. Its objects
  end with the blocks the jump leaves (`Cont.scopes`, `Cont.breakOut`,
  `Cont.continueAt`, `keptPart`), and the enclosing expression is
  abandoned: its accesses so far have happened, and its later operands
  are never evaluated (`stmt_expr_goto_out`, `stmt_expr_return_frees`).
  A `break` or `continue` in a statement expression in a loop's
  controlling expression or `for` step belongs to the enclosing loop or
  `switch`, not to that loop (GCC; `stmt_expr_break_outer`,
  `stmt_expr_continue_outer`). The `cleanup` attribute is outside this
  semantics. A VLA allocated inside a statement expression follows the
  VLA rules: the frontend lowers `({ int a[n]; a[0] = 42; a[0]; })` to
  statements that allocate `a` (`vlaAlloc`), save the result in a
  temporary and free `a` (`vlaFree`) before the value is the temporary's
  (*Variable length arrays and `alloca`*), except for the pending-return
  corner and a `void` value (`(void)(r = a[0])` last), both documented
  there (*Not covered, stuck*); the compiler's intake
  refuses both.
  Issue #299 (a jump out of a statement expression inside a `return`,
  freeing its VLAs while still in their scope, 6.2.4p7 with GNU
  statement expressions) is that pending-return corner: the driver's
  frontend profile refuses every VLA during elaboration, before the
  slice check (`profile.vla`; tests/intake/reject/stmt-expr-vla-return.c).
* **Jumps inside.** A `goto` to a label in the statements of an
  enclosing statement expression finds it with `Cont.seekIn` and enters
  the path to it, as `goto` does in a function body
  (`Step.gotoInLeave`, `Step.gotoInS`, `Step.gotoInUB`;
  `stmt_expr_goto_inside`, `stmt_expr_goto_inside_leave`; entering a
  nested block allocates its objects, `stmt_expr_goto_into_block`). The function
  body's `seek` does not look into expressions, and the frontend gives
  every label a unique name (6.8.1p3), so a label is found by one of
  the two only (`frontend_stmt_expr_label_inside`). A backward `goto`
  inside a statement expression over the initialisation of an object in
  a block it stays in reruns that initialisation on the same object, as
  in a function body (*`switch`, labels and `goto`*, issue #78:
  `slice.goto-reinit`). A structure or union (or an array of them) is
  zeroed first by `Step.initAgg`. A scalar or an array of scalars takes
  `Step.initS` and keeps its old bytes until the steps write them, so an
  initialiser that reads an element not yet written sees the earlier
  value, not zero. So
  when the intake accepts statement expressions, `slice.goto-reinit` must
  cover jumps inside them (`Step.gotoInS`) too.
* **Jumping in** (GCC: not permitted), by `goto` or by a `switch`'s
  `case` or `default` label, is refused by the frontend
  (`stmt.jump-into-stmt-expr`; `frontend_stmt_expr_jump_into`). So no
  rule has to enter an expression.

## Calls (`CallStep`)

A call node whose operands are all evaluated is either:

* **internal**: the callee pointer is a live function block defined by
  one of the units. The call's function type must be compatible with the
  definition's (6.5.2.2p9; `Linked.CompatTy`, see *Type compatibility*),
  and the arguments must agree with the parameters as the definition
  receives them (`ArgsOK`, 6.5.2.2p6: as many, of compatible types; for a
  call without a prototype to a K&R definition, also the two exceptions of
  6.5.2.2p6). Every argument must be passable (`Passable`: not
  indeterminate, not a dangling pointer; restriction) and no missing
  value of a call (6.9.1p12): no parameter is bound to one (`Mem.encode`
  has no bytes for it), and as a variadic argument it has no layout
  (`vaLayout`), so `f(1, missing())` for a variadic `f` is undefined
  (`Step.callUB`, `call_missing_variadic_ub`). Parameters are
  allocated and assigned the argument values (6.9.1p10, 6.5.2.2p4),
  converted as if by assignment from the type the caller passes to the
  declared type (`entryVal`; for a K&R `float` parameter, whose
  argument is a `double`, the relational `BindParams.consFlt`): the two
  differ for a K&R definition, whose arguments are promoted, so `int
  f(b) _Bool b;` called with 2 holds 1 (`knr_bool_entry`). The caller's expression waits with a `hole`. No
  event.
* **external**: the callee is a function block of the environment. The
  call is checked against the type `t` of the function's definition
  (`ExtCallOK`): the type its contract gives (`Contract.type`), if any,
  and otherwise some type, the environment's choice; and whether the
  definition is old-style (`Contract.knr`, or the environment's choice):
  a call without a prototype to an old-style definition keeps the
  exceptions of 6.5.2.2p6, as for a K&R definition of the units, so
  `f(1u)` through `int f();` to `int f(x) int x; { ... }` is defined
  (`ext_knr_arg_exception`). `t` has a prototype
  (a definition has a definite parameter list; for a K&R definition, the
  prototype of its promoted parameter types, which is what 6.7.6.3p15
  compares declarations with); every declaration of the function in the
  units must be compatible with `t` (6.2.7p2); the call's function type
  must be compatible with `t` and the arguments must agree with its
  parameters (`ExtTypeOK`, 6.5.2.2p6, p9). Compatibility is not
  transitive, so the call is not checked against the declarations:
  `int f(int (*)[]) { ... }` declared as `int f(int (*)[2]);` may be
  called through `int (*)(int (*)[3])` (`ext_call_def_type_ok`).
  Since every declaration is checked against `t` with or without a
  contract, a call whose lowered signature differs from a prototyped
  declaration's (an indirect call through a pointer type of other
  widths, say) is undefined (`Step.callUB`): compatible prototyped types
  lower to one signature (`Proof.Common.sigOf?_compat`), which the
  intermediate languages check as `Lc.ExtSigOK`
  (`Proof.Common.extSigOK_of_extCallOK`; lane E6, no new rule). Without
  a contract type, the first call is defined if some definition type
  would make it so, which is more defined than C, and so only restricts
  the compiler; the definition it found (type and old-style status) is
  then fixed for the rest of the execution (`Mem.extDefs`, recorded by
  the call, `Mem.bindExt`; `ExtDefAgrees`), since the environment defines
  the function once: with only `int f();` declared, `f()` and then
  `f(1)` cannot both be defined (`ext_def_fixed`, `ext_call_binds`). <a id="c17-46"></a>*More defined than C17 (6.5.2.2p6, p9): forbids* treating an external call without a contract type as undefined when the environment's actual definition is incompatible with it (`int f();` called as `f(1)` with a foreign `int f(double)`, undefined under 6.5.2.2p6), since the model may choose a compatible definition (`int f(int)`) and take the call step; the call must keep the ABI of such a definition.
  The environment's definition belongs to no unit, so `t`, whose
  structure, union and enumerated types are indices into a unit's
  tables, is read in the tables of a unit `h` of the linked program,
  the definition's home (`ExtDefOK`: `h < L.units.length`). The first
  call chooses it with `t` (a model choice; a contract that gives `t`
  gives its home too, `Contract.type`, so a call cannot read a known
  type in another table: `ext_contract_home`), and `Mem.extDefs`
  records it with `t`, so later calls read `t` in the same tables
  (`ext_call_records`). A structure, union or enumerated type that `t`
  returns or takes by value is complete in the home's tables
  (`byValComplete`; C17 6.9.1p3, 6.7.6.3p4; a `void` result and
  pointers to incomplete types are allowed): with a home that only
  declares `struct fwd`, neither `int f(struct fwd)` nor `struct fwd
  f(void)` is a definition (`ext_def_incomplete_param`,
  `ext_def_incomplete_ret`), nor, with a home that only declares `enum
  e` (a GNU forward declaration), `enum e f(void)`
  (`ext_def_incomplete_enum`), nor `int f(_Atomic(struct fwd))` or
  `_Atomic(struct fwd) f(void)`: the atomic version of an incomplete type
  is incomplete (6.2.5p27; `ext_def_incomplete_atomic`). A call from a unit other than the home
  is ready (`CallReady`) as from the home (`ext_cross_unit_ready`). Each declaration is compared
  with `t` across its unit's tables and the home's
  (`Linked.CompatTy d.1 h`), as the declarations of two units are
  (6.2.7p1), and the call is checked against `t` across the caller's
  and the home's (`ExtTypeOK L u h`). So two units that declare `void
  send(struct pt);` with `struct pt` at different table indices can both
  call it (`ext_def_struct_two_units`; with an enumerated type,
  `ext_def_enum_two_units`), where a type read in each unit's own tables
  matches neither both declarations
  (`ext_def_struct_own_tables`, `ext_def_enum_own_tables`). And with
  only `int f();` declared in two units whose composite 0 are `struct
  pt` and `union u`, `f(s)` with unit 0's `struct pt s` and then `f(v)`
  with unit 1's `union u v` cannot both be defined, though each would be
  alone: the first call fixes home 0 (`ext_bind_first`), and the second's
  argument, a union, is not compatible with unit 0's `struct pt`
  (`ext_bind_second_ub`, `ext_bind_second_own_table`; 6.5.2.2p6). Tests
  in `VerifiedCC/C/SemTestsExtDef.lean`.
  The contract's precondition, given the trace so far and the memory as
  the environment sees it (`Mem.envView`), must hold. The arguments become ABI values
  (`ToAbi`; pointers become addresses, exposing their blocks; a dangling
  pointer has none; a structure or union, its bytes, `ToAbi.agg`),
  everything reachable from them is shared
  (`ExposeClosure`), and the event `extCall f args` hands control to the
  environment.

For when a call is undefined, see `CallStep`, `Step.callUB` and
`VaCallOut` (C17 6.5.2.2p1, p6, p9, 6.3.2.3p8; the library's clause for
a contract's precondition; *Restrictions*, 1).

Returning into a caller of the units fills its hole (`retInternal`).
Returning to the environment converts the value to an ABI value while
the activation's objects are alive, then frees them, then takes the
sharing closure (`retOut`, as the spike's `retTop`/`retOut`): returning
the address of a local is defined in this model, the return expression
`&x` being evaluated while `x` is alive (C17 6.8.6.4p3), and the ABI
payload the environment receives is the address `x` had; as a C
pointer value it is indeterminate once `x`'s lifetime has ended
(6.2.4p2). The return's event carries a snapshot of the memory
after that closure (`Mem.SnapOK`: the bytes of the live shared objects;
#36's snapshot part). So returning `&x` for an `x` of static storage
duration, alive throughout the execution, brings `x`'s bytes
(`SemTestsSnap`, `return_addr_step`; `return_addr_snapshot` checks, for
every return from that fixture, the low byte at 16); an automatic `x` in a scope this return
exits is dead by then, and the dead block constrains nothing at its old
address (`return_after_free`); returning `&x` for such an `x`
converts it to `x`'s address before `x` dies (`return_local_addr`). An
automatic object of a suspended activation (a caller below a callback)
whose lifetime is still active when the caller is suspended, its block
not yet exited, stays alive across the callback (6.2.4p6 for an object
of fixed size, its lifetime the block's; 6.2.4p7 for a variable length
array, alive until execution leaves its declaration's scope), and its
shared bytes are in the snapshot (`callback_return_after_free`).

For returns, see the `ret` constructors of `Step` (for a local's
lifetime, C17 6.2.4p2).

## Variadic functions (`Varargs.lean`, `CallStep.internalVa`, `Red.vaStart` ... `Red.vaArgOvf`)

A variadic definition (6.9.1, `...`) is called with an argument for each
named parameter and any number of others, none included (6.5.2.2p7:
`f(1)` for `int f(int n, ...)`); the callee reads them with the macros of
`<stdarg.h>` (7.16), which lean-c-frontend elaborates to its builtins:
`va_start(ap, parmN)` to `Builtin.vaStart` with the one operand `ap`
(`parmN` is dropped), `va_end(ap)` and `va_copy(dest, src)` to `vaEnd`
and `vaCopy`, `va_arg(ap, T)` to the node `vaArg ap` of type `T`; `ap`
decayed to a pointer to the structure (`SemTestsVarargsFrontend.frontend_va_nodes`).
Their operands are evaluated as a call's (`builtinKids`, `kidsOf`).

**Two views of the arguments.** The semantics keeps the abstract model
apart from its representation:

* the abstract model is the list of the call's variadic arguments, each
  with the unit of the call, its type after the default argument
  promotions (6.5.2.2p7; the frontend applies them,
  `ConvKind.defaultArgPromotion`, `frontend_va_promotions`) and its value
  (`VaArg`, `vaArgsOf`);
* the representation is the System V AMD64 psABI's (§3.2.3, *Parameter
  Passing*; §3.5.7, *Variable Argument Lists*): a register save area of
  176 bytes (the six general-purpose argument registers, then the eight
  vector ones) and an overflow area (the stack arguments), with the
  `va_list` structure `struct __va_list_tag { unsigned gp_offset;
  unsigned fp_offset; void *overflow_arg_area; void *reg_save_area; }`
  (24 bytes, aligned to 8) pointing into them. `vaLayout` places each
  argument as the psABI passes it: in the next general-purpose register
  (8 bytes, or two for a 16-byte `__int128`) while they last, and
  otherwise in the overflow area, at the next multiple of its alignment
  (8, or 16 for `__int128`); an argument that does not fit in the
  registers left goes to memory and does not use them up, so a later
  one-eightbyte argument still takes the last register (§3.2.3:
  "If there are no registers available for any eightbyte of an argument,
  the whole argument is passed on the stack"; `layout_int128_then_long`).
  `gp_offset` starts past the registers the named parameters take, and
  `overflow_arg_area` past the stack bytes they take (`vaFixed`): the
  overflow area stands for the call's stack arguments from the 16-byte
  aligned start of their area, so its offsets, and the rounding of a
  `__int128` in it, are the stack's. `fp_offset` starts at 48 (no vector
  register is used yet). Each argument's slot records the `va_list`
  cursor (`gp_offset`, and `overflow_arg_area` as the overflow area and
  an offset in it) at which it is the next argument (`VaSlot`).

**The target.** The representation is System V's, so the macros' rules
(`Red.vaStart` ... `Red.vaArgOvf`, each with the premise) and `CallStep.internalVa` apply only
on a target whose `va_list` is the psABI's (`Target.vaList =
.sysvX86_64`: `x86_64_linux` and `x86_64_linux_ldbl64`). On one whose
`va_list` is AAPCS64's 32-byte structure (`aarch64_linux`), which the
semantics does not lay out, the macros are outside the slice (no rule,
not undefined: `NodeInSlice`, `va_out_of_slice_aapcs64`) and a call to
a variadic definition of the units is outside the domain (`VaCallOut`,
`call_va_aapcs64_out`), rather than given System V steps whose bytes an
AAPCS64 `vprintf` would misread (model choice). Calls of the
environment's variadic functions are by the abstract arguments
(the trace event), on any target.

Only the representation is observable to the program and to the
environment's operations (`EnvOp`), and only through memory: the
program may pass `ap` to an external function such as `vprintf`
(7.21.6.8), which reads the structure and the areas as the psABI lays
them out, or read the structure's bytes itself. So the representation is
in ordinary memory, with exactly that layout: the structure is the
program's own object (the frontend's composite entry 0, whose layout
`frontend_va_list_layout` checks against `vaListSize` and the offsets
used here), and the areas are blocks of the activation. **Crossing the
environment boundary** therefore needs no rule of its own: passing `ap`
to `vprintf` passes a pointer to the structure, and the sharing closure
of the call (`ExposeClosure`) shares the structure and, through the
whole pointers it holds (`Mem.Reachable`), both areas, so the
environment reads them as bytes, as the psABI says. The integer
arguments' bytes are their values', little-endian (`Mem.encode`); the
upper half of a register holding a 4-byte argument is indeterminate
(§3.2.3 leaves it undefined). The ABI's `%al` (an upper bound, 0 to 8,
on the number of vector registers a call uses) is not part of the trace: the event of an
external variadic call has the promoted arguments as ABI values
(`ToAbi`), which is what the callee may rely on. (A contract's
precondition, unlike an `EnvOp`, sees the semantics' record of the slots,
`Mem.vaSlots`, through `Mem.envView`; see *Refused or limited*.)

**Entry** (`CallStep.internalVa`). A call to a variadic definition of
the units is as `internal` (`CallStep.internal` and `internalVol` ask a
non-variadic one, `call_va_frame`): the call's function type must be
compatible with the definition's, and a type that differs in being
variadic is not (`funCompatIn`; 6.5.2.2p9, `call_variadic_mismatch`); the
named parameters are bound to the first arguments; the rest are laid
out in two new blocks of the activation, `R` (176 bytes) and `O` (the
overflow area's size, but at least one byte: an empty block's start
would also be its end, and so a third candidate, with no object, for an
address where one exposed object ends and another begins,
`Mem.IntToPtr`), aligned to 16, which end when it returns, and each
argument's slot records its unit, its promoted type and its cursor
(`Mem.vaSlots`, `Mem.vaInstall`, `install_slots`; `call_va_enters`
enters `f(1, 5)`). Each variadic argument must be
passable, as a named one (`Passable`, restriction), and the areas must
have a placement (restriction, as for the parameters). The activation
records `R`, `O` and the initial offsets (`Act.va`); every other
activation has none.

**The macros.**

* `va_start(ap, parmN)` (7.16.1.4; `Red.vaStart`) writes the
  structure as the psABI's prologue does (`vaListBytes`): the initial
  offsets, `overflow_arg_area` in `O` just past the named parameters'
  stack bytes (the start of `O` unless the named parameters take more
  than the six registers: with seven named `long`s, `O + 8`,
  `vaListBytes_frame`), `reg_save_area` at `R`. The structure must be a live writable object, in bounds and
  aligned (as for a store). Outside a variadic function, there is no
  step (undefined, `va_start_nonvariadic_no_step`: there is no rightmost
  parameter before the `, ...`, 7.16.1.4p4); the frontend rejects it
  (`expr.va-start`, `frontend_va_start_nonvariadic`). The frontend drops
  `parmN`, so `va_start` does not depend on it, as GCC's does not.
* `va_arg(ap, T)` (7.16.1.1; `Red.vaArgReg`, `Red.vaArgOvf`; the
  frontend gives the node `T` unqualified and without `_Atomic`,
  `unqualNonAtomic`, so the check below sees `int` for
  `va_arg(ap, const int)` and `va_arg(ap, _Atomic int)`, and such a read
  of an `int` argument, which C17 makes undefined (a qualified type is
  not compatible with the unqualified one, 6.7.3p10), is defined: a
  deviation the frontend induces; and it accepts any type name, such as
  the inline declarator `va_arg(ap, int (*)(void))`, though 7.16.1.1p2
  asks one to which appending `*` gives the pointer type, as a typedef
  name does: an extension the frontend induces, read as the typedef
  spelling would be).
  reads the
  structure (`VaListGet`: `gp_offset`, and the two pointers, either of
  which may be left unwritten by a `va_list` that an external variadic
  function started, the psABI letting one whose named parameters take
  the registers omit the register save area; an unwritten one reads as
  the null address, `VaPtrField`, `va_arg_env_no_reg`) and does what GCC's expansion does (§3.5.7,
  *The va_arg Macro*): with `gp_offset` at most `48 - 8 w` for a `T` of
  `w` eightbytes, it reads at `reg_save_area + gp_offset` and adds `8 w`
  to `gp_offset`; otherwise it reads at `overflow_arg_area`, rounded up
  to 16 for a 16-byte `T`, and moves `overflow_arg_area` past it. The
  value is a load at `T` (`va_arg_first`, `va_arg_overflow`,
  `va_arg_overflow_int128`). <a id="c17-47"></a>*More defined than C17 (7.16.1.1p2, 6.7.3p10): forbids* treating `va_arg` at a qualified or atomic type of an unqualified argument as unreachable, or one whose type name is an inline declarator to which appending `*` gives no type (`int (*)(void)`), which is read as the typedef spelling. It is undefined (no step) if:
  * the slot read holds no argument: reading past the last argument
    (7.16.1.1p2, "if there is no actual next argument";
    `va_arg_past_last_no_step`, `va_arg_ovf_past_last_no_step`);
  * the slot read holds an argument that is not the next one: its cursor
    is not the `va_list`'s. A one-eightbyte `T` read from the registers
    while the next argument, a `__int128`, is in the overflow area would
    read a later argument (`va_arg_out_of_order_no_step`; GCC returns
    that argument); in order, both are read (`va_arg_in_order`). The
    cursor's `overflow_arg_area` is read as a pointer (`VaCursor`); one
    the environment wrote as an address may be ambiguous, one past the
    end of the overflow area and the start of an object after it alike
    (`Mem.IntToPtr`), and is then taken as the one the slot names: after
    a helper took the last overflow argument through a `va_list *`, the
    caller still reads a register argument
    (`va_arg_after_ambiguous_ovf`), and a read from the overflow area
    reads at the later object's start, as an access does (`Mem.Resolve`);
  * `T` does not agree with the argument's promoted type `t`
    (`VaArgOK`, 7.16.1.1p2): `T` must be compatible with `t` (across the
    units, `Linked.CompatTy`; `int` and `long` are not,
    `va_arg_int_as_long_no_step`), or one is a signed integer type and
    the other the corresponding unsigned type with the value read
    representable in both (`va_arg_int_as_uint`; `-1` read as `unsigned`
    reads 4294967295, which `int` cannot represent,
    `va_arg_neg_as_uint_no_step`), or one is a pointer to `void` and the
    other a pointer to a character type (`va_arg_char_as_void`). C17 says
    "pointer to void" and "pointer to a character type", so both are
    unqualified: `const char *` read as `void *` is undefined
    (`not_ok_cchar_void`; C23 allows qualified versions); an aligned
    typedef's alignment is no qualifier, so `AC *` for `typedef char AC
    __attribute__((aligned(8)))` and `void *` agree
    (`ok_aligned_char_void`). `unsigned
    __int128` corresponds to `__int128` (GCC's extended integer types).
    Compatibility is 6.2.7p1's (*Type compatibility*): `enum E *` read
    as `unsigned *` for an `E` whose compatible type is `unsigned int`
    (6.7.2.2p4), `AI *` as `int *` for an aligned typedef `AI`, a
    `struct S *` whose `S` has an `enum E` member as one whose `S` has
    an `unsigned` member, and a structure ending in `char data[]` as one
    ending in `char data[1]` of the same layout agree (`ok_enum_ptr`,
    `ok_aligned_ptr`, `ok_struct_enum_ptr`,
    `ok_struct_aligned_member_ptr`, `ok_flexible_ptr`,
    `ok_atomic_flexible_ptr`), as do unions with their members in
    another order, atomic and complex types and arrays of variable
    length (`ok_union_ptr`, `ok_atomic_ptr`, `ok_complex_ptr`,
    `ok_vla_fn_ptr`); incompatible ones do not (`not_ok_union_ptr`,
    `not_ok_atomic_int_long`, `not_ok_complex_ptr`,
    `not_ok_vla_fn_ptr`, and `enum E *` read as `int *`). Compatible
    types whose layouts the frontend gives differently are not
    compatible here (the layout `CompMatch` asks, a requirement of the
    model; *Known imprecisions*, the atomic structure of two
    alignments).
    A variable length array's pointer is compatible by its type with any
    length (`arrayLenCompat`): `int (*)[n]` read as `int (*)[2]` agrees
    (`ok_vla_ptr`), `int (*)[n]` read as `char (*)[2]` does not
    (`not_ok_vla_elem`). The lengths are compared by value where both
    are known at the `va_arg`: a length of `T` from its saved bound in
    the callee against a constant length of the argument's recorded type
    (`VaShape`, a premise of `Red.vaArgReg` and `Red.vaArgOvf`), so
    `va_arg(ap, P)` for `typedef int (*P)[n]` with `n = 2` of `&row` for
    `int row[3]` is undefined (7.16.1.1p2, 6.7.6.2p6; `va_shape_vla`,
    `va_arg_vla_reg_mismatch_no_step`). The call records a variable
    length of the argument's type evaluated in the caller (`snapLens`,
    `CallStep.internalVa`; `vla_snap_lens`), so `&a` for `int a[m]` with
    `m == 3` read as `int (*)[n]` with `n == 2` is undefined too. The
    lengths are compared only where both are known: a length unknown on
    either side (`[*]`, a bound the caller or the callee does not have,
    or one in a function parameter type, which neither `snapLens` nor
    `VaShape` enters) agrees with any length on the other, known or
    not, so a recorded `int (*)[3]` read as `int (*)[*]`, or a recorded
    unknown length read as `int (*)[2]`, is defined;
  * `ap` holds no `va_list`: never set by `va_start` or `va_copy`
    (indeterminate, `va_arg_without_start_no_step`; or, as a `static
    va_list` is, zero, both pointers null: `Red.vaArgReg` adds to
    `reg_save_area`, which needs provenance (`Mem.PtrAdd`), and
    `Red.vaArgOvf` asks an `overflow_arg_area` that names a block,
    `VaCursor`; `va_end_null_no_step`), or ended by `va_end`. A valid
    list may still lack the area its arguments do not use: one an
    external variadic function started, or a copy of one, may leave that
    pointer unwritten, which reads as null (`VaPtrField`), and `va_arg`
    reads through the other (`va_arg_env_no_reg`); `va_start` in the
    units always sets both.
  `va_arg` at an integer type or a pointer type (the INTEGER class, but
  for enumerated types) is of the slice, so one with no step is
  undefined; at another type it is stuck (`va_inSlice`). That includes
  an enumerated type, though it is of the INTEGER class: `va_arg(ap,
  enum E)` of an `int` argument, defined when `int` is `enum E`'s
  compatible type (6.7.2.2p4, 7.16.1.1p2), is stuck (outside the slice,
  not undefined) even if its result is discarded, as enumerated objects
  have no rules yet (*Small constructs*).
  A pointer type with a runtime bound comes in two forms, which evaluate
  the bound at different points (`frontend_va_arg_bounds`). Through a
  typedef (`typedef int (*P)[n]; va_arg(ap, P)`, as C17's `va_arg` asks
  a type name to which `*` appends to give a pointer type, 7.16.1.1p2),
  the bound is evaluated and saved when the typedef's declaration is
  reached (6.7.8p3, a `vlaBound` statement there), and the `va_arg`
  evaluates nothing: its type reads the saved bound, so a later `n = 7;`
  does not change it, and a side effect in the bound happens once, at
  the typedef. Inline, in the frontend's `__builtin_va_arg(ap, int
  (*)[n])`, the frontend elaborates the type name's evaluation of `n`
  into a fresh bound, set by a `vlaBoundExpr` whose `rest` is the
  `va_arg`; the source semantics sets it (*Variable length arrays and
  `alloca`*, *Bounds in type names*) before `va_arg`'s rules apply.
  Either way `VaShape` compares the saved length with the argument's.
  The compiler's intake refuses VLAs. A
  `[*]` bound in a prototype (`int (*)(int, int (*)[*])`, the
  compatibility example below) evaluates nothing and is covered.
* `va_end(ap)` (7.16.1.3; `Red.vaEnd`) needs a structure that a
  `va_start` or `va_copy` initialised and no `va_end` ended since
  (`Mem.vaLive`, the semantics' record of that abstract state), whatever
  its bytes now hold: after `ap` is passed to a function that applies
  `va_arg` to it, C makes it indeterminate and has the caller pass it to
  `va_end` (7.16p3), and an external one may have written anything there
  (`va_end_live`). A structure whose bytes read as a `va_list` with a
  pointer that has provenance (`VaStarted`: a copy of one's bytes, the
  refinement below) will do too. Otherwise, as for one
  never initialised, indeterminate or zero, there is no step
  (7.16.1.3p2, `va_end_null_no_step`). It makes the
  structure's bytes indeterminate, the choice 7.16.1.3p2 allows ("may
  modify ap so that it is no longer usable"); a later `va_arg` or
  `va_end` on it, without a new `va_start` or `va_copy`, has no step
  (`va_arg_after_end_no_step`). GCC's `va_end` does nothing. After `va_end` the model deliberately poisons `ap`'s bytes: a copy of them (`Red.memcpy`, 7.24.2.1p2) carries the poisoned bytes as they are; a character load of one gives an indeterminate value (`Decode.indet`, 6.2.6.1p4–5), which can be discarded or copied on; and a use that needs the value (a branch on it, arithmetic) is then undefined as a use of an indeterminate value. C17 lets `va_end` modify `ap` so that it is no longer usable as a `va_list` (7.16.1.3p2), but its bytes stay readable as characters (6.2.6.1p4–5), and a no-op `va_end`, as GCC's, leaves them as they were (#267, round 18). *Less defined than C17 (7.16.1.3p2, 6.2.6.1p4): kept out by* `slice.function` (no variadic definition, so no `va_start`: tests/intake/reject/va-end-bytes.c, the definition with no caller; variadic.c, a call) and `slice.expr` (`va_end` and the other varargs builtins are refused; tests/intake/reject/va-end-builtin.c).
* `va_copy(dest, src)` (7.16.1.2; `Red.vaCopy`) needs bytes in `src`
  that read as a `va_list` (`VaListGet`: an integer `gp_offset`; an
  indeterminate one has no step) and copies its 24 bytes into `dest`: the structure holds no
  pointer to itself, so a copy of its bytes is a copy of its state
  (`va_copy_same`, `va_copy_reads`), and advancing the copy leaves the
  source as it was (`va_copy_independent`).

The macros' accesses to the structure are not in the footprints (C does
not say how they are sequenced; leaving them out makes no unsequenced use
of them undefined). <a id="c17-48"></a>*More defined than C17 (7.16.1.1p2, 6.5p2): forbids* discarding an expression with two `va_arg` on the same `ap` that an implementation's unsequenced cursor updates would make undefined (`va_arg(ap, int) + va_arg(ap, int)` takes both steps: `Red.vaArgReg` updates the cursor and returns the operand's footprint unchanged).

**Model choices** (refinements: each makes defined what C leaves
undefined or indeterminate, as GCC does on x86-64). Each forbids treating
the case as unreachable, and some forbid more, as said:

* returning without `va_end` (undefined, 7.16.1.3p2, 7.16.1p1) is defined. <a id="c17-49"></a>*More defined than C17 (7.16.1.3p2): forbids* treating a return without `va_end` as unreachable;
* a `va_end` in another function than the `va_start` or `va_copy` it
  matches (7.16.1p1 asks the same function; undefined otherwise) is
  defined: the record of initialised lists (`Mem.vaLive`) is by the
  structure's location, not by activation, so a helper given `ap` may
  end it, as with GCC, whose `va_end` does nothing. <a id="c17-50"></a>*More defined than C17 (7.16.1p1): forbids* treating a `va_end` in another function as unreachable;
* a second `va_start` on `ap` without a `va_end` in between (undefined,
  7.16.1.4p3), and reinitialising `dest` with `va_copy` without one
  (7.16.1.2p2), are defined: the structure is set again. <a id="c17-51"></a>*More defined than C17 (7.16.1.4p3, 7.16.1.2p2): forbids* treating a repeated `va_start` or `va_copy` as unreachable;
* `va_start` does not depend on `parmN` (the frontend drops it): a
  `parmN` that is not the rightmost named parameter, or one declared
  `register`, with an array or function type, or with a type not
  compatible with its type after the default argument promotions
  (`short`), is undefined (7.16.1.4p4) and defined here, as with GCC.
  (A `float` `parmN` would be too, but a call to a function with a
  floating parameter is outside the domain, `VaCallOut`, so it never
  reaches `va_start`). <a id="c17-52"></a>*More defined than C17 (7.16.1.4p4): forbids* treating a `va_start` whose `parmN` is not the last named parameter, or is `register`, an array, a function or of a type that promotes, as unreachable;
* a copy of a `va_list`'s bytes by other means (`memcpy`, or assigning
  the structure, `*d = *s` with `d` and `s` of type `__va_list_tag *`,
  which `Red.assignAgg` copies byte for byte, its pointers' provenance
  included; the compiler's intake refuses structure assignment) is
  a `va_list`, with the state copied, as `va_copy`'s
  is and as on x86-64 with GCC (7.16.1.1p2 asks `ap` initialised by
  `va_start` or `va_copy`): the semantics checks what the structure
  holds (`VaListGet`), not how it got there. A copy does not carry the
  record that a structure was initialised (`Mem.vaLive`, which only
  `va_start` and `va_copy` set), so a list whose bytes do not show it
  (neither pointer with provenance) is one for `va_copy`, which asks no
  provenance, but not for `va_end` once copied so. <a id="c17-53"></a>*More defined than C17 (7.16.1.1p2, 7.16.1.3p2): forbids* treating `va_arg` on a byte copy as unreachable, or `va_end` on one that `VaListGet` and `VaStarted` recognise though no `va_start` or `va_copy` initialised it (`Red.vaEnd`), and keeping a `va_list`'s state anywhere but its bytes (registers, say) when they can be copied so;
* after `ap` is passed to a function that applies `va_arg` to it, C
  makes the caller's `ap` indeterminate (7.16p3), to be passed only to
  `va_end`. On x86-64 `va_list` is an array type
  (`struct __va_list_tag [1]`), so the callee receives a pointer to the
  caller's structure, and GCC's caller sees the structure as the callee
  left it: the semantics does the same (the callee's `va_arg`s are
  writes to the caller's object), and the caller's later `va_arg`
  continues where the callee stopped. <a id="c17-54"></a>*More defined than C17 (7.16p3): forbids* keeping the caller's cursor in registers across a call that is given `ap` (the caller's next `va_arg` must see the callee's advance), and treating that `va_arg` as unreachable;
* `va_arg` from an area of the environment's (`VaEnvArea`: the register
  save area or overflow area of a `va_list` that an external variadic
  function started and passed, by a callback, to a function of the
  units, 7.16p3) reads the slot's bytes without the order and type
  checks: the semantics has no record of the environment's arguments,
  whose writes are bytes only (`va_arg_env_area`). A read from the
  register save area then does not need `overflow_arg_area` to name a
  block (`VaCursor`), which a list whose arguments all fit in registers
  may leave at any address or unwritten (`va_arg_env_no_cursor`); the
  member is still decoded (`VaListGet`, as every read of the structure
  is), which may reveal or expose blocks as any pointer read does. <a id="c17-55"></a>*More defined than C17 (7.16.1.1p2): forbids* treating a `va_arg` from the environment's list as unreachable when its type does not match the argument, or when it reads past the last actual argument (bytes left in the save area are read).
* `va_copy` asks no provenance of `src`'s pointers: an external variadic
  function with no variadic argument may leave both unwritten
  (`va_copy_env_empty`, `va_copy_env_twice`), or leave the null pointers
  of a `static va_list` it started (`va_copy_env_zero_twice`), in its
  storage or the units' (`va_copy_unit_empty`: C11 7.16.1.2 does not
  ask who owns `src`), and the semantics has no record of the
  environment's `va_start` (`Mem.vaLive` is the units'). Its bytes do
  not tell such a list from a zero `va_list` never started, so that one
  is copied too (`va_copy_null_copies`), though C makes it undefined
  (`src` not initialised): a refinement, as GCC's `va_copy` copies the
  bytes. A `va_arg` from the copy still has no step (no area to read
  through). <a id="c17-56"></a>*More defined than C17 (7.16.1.2p2): forbids* treating a `va_copy` of a list that was not started as unreachable.

**Refused or limited** for now:

* `va_end` by the units of a `va_list` in their storage that an
  external variadic function started (through a pointer, `va_start(*pap,
  n)`) with neither of its pointers written, or both null: no environment step records
  it as initialised (`Mem.vaLive` is the semantics'), and neither
  pointer has provenance, so it has no step. C asks that `va_end` be in
  the function of the `va_start` (7.16.1p1), the environment's here, so
  the semantics only declines a refinement it grants elsewhere. GCC's
  `va_start` writes both pointers, so a list from it has provenance in
  at least one (`VaStarted`);

* `va_arg` at a structure, union, enumerated or floating type, and
  variadic arguments of those types (`vaWords`, `vaLayout`): the SSE
  class (`double`) needs the vector registers' half of the register save
  area and `fp_offset`, a follow-up now that floating values have ABI
  values (external calls pass them), and would not bring in `long
  double`, of the X87 class on the default target (passed in memory,
  psABI §3.2.3) and of the SSE class on `x86_64_linux_ldbl64`, which the
  slice's policy excludes on every target (`FltCallOut`); the structures wait for their
  arguments. A call to a variadic definition of
  the units with a floating argument, named or variadic, is outside the
  domain, not undefined (`VaCallOut`, excluded from `Step.callUB` as
  `FltCallOut` is; `call_va_double_out`): the callee may never read it.
  So is one with any other variadic argument that has no layout, such
  as a C23 `nullptr_t` one (`f(1, nullptr)`, `call_va_nullptr_out`:
  `vaWords` has no case for it), which waits for its own layout (one
  eightbyte, a null pointer's).
  An argument that is the missing value of a function that ran off its
  end (6.9.1p12) keeps the call undefined, whatever its type
  (`call_va_missing_not_out`), and so do named parameters that cannot
  be placed (`vaCallOut_binds`);
* a variadic definition that returns a structure or union: the psABI
  returns one of the MEMORY class through a hidden pointer in the first
  register, `%rdi`, which moves every argument along, and the layout
  does not model it; `CallStep.internalVa` asks another result type, and
  a call to one is outside the domain (`VaCallOut`,
  `call_va_struct_ret_out`);
* a 16-byte `va_arg` from an `overflow_arg_area` that points into a
  block neither aligned to 16 nor placed (written into the structure by
  other means): the rounding is of the address (`vaOvfOff`), which the
  semantics knows for a placed block, as one the environment allocated
  is (`va_arg_env_ovf_rounds`), and up to the block's address for one
  aligned to 16, as the units' overflow areas are;
* a call from the environment (`Step.callIn`) to a variadic definition:
  `CallInTarget` asks a non-variadic one, so it is the environment's
  violation. The event (`Event.callIn`) has the arguments as ABI values,
  without their C types; the layout of INTEGER arguments would follow
  from their widths, but `va_arg`'s type check (`VaArgOK`) needs their
  promoted types, which tell apart arguments of the same width (`long`
  and `long long`);
* the record of the slots (`Mem.vaSlots`) is the semantics', not
  memory's: the environment's view (`Mem.envView`) keeps it, and the
  environment's writes to an area do not change it. No `EnvOp` reads it,
  but a contract's precondition (`Contract.pre`) is given the view, so
  a contract could tell apart two `va_list`s with the same bytes by the
  promoted types or units recorded. That is what a contract for a
  function taking a `va_list` (`vprintf`, none yet) needs for its C
  precondition, which is about the arguments' types: `%ld` asks a `long`
  (7.21.6.1p9), and a `long` and a `long long` have the same bytes. The
  environment's own reads of the list and the areas, the ABI's, are of
  the bytes only.

**The compiler** does not cover variadic functions yet: the intake
refuses variadic definitions (`Slice.checkFunType`, `slice.function`;
`intake_refuses_variadic`), and `Typed.funTypeOk` asks a non-variadic
function type, so the progress proofs dismiss `internalVa`
(`Progress.def_noVariadic`). The compiler's varargs work removes that
conjunct.

## Volatile accesses (`Step.lean`, `VolStep`, milestone 4)

An access to a volatile object is observable behaviour (C17 5.1.2.3p6),
so each one is an event, `Event.vol write addr v` (PLAN.md, *Behaviours*:
volatile accesses, each with its address, width and value): whether it
is a write, the address accessed, and the value read or written as an ABI
value (`AbiVal`, whose width is the access's). What constitutes an access
is implementation-defined (6.7.3p7); the profile's choice
(docs/PROFILE.md, *Volatile*) is one access of the object's full width
per lvalue conversion of a volatile-qualified lvalue and per simple
assignment to one, as GCC does for scalars. The frontend gives a
discarded volatile lvalue (`v;`, `(void)v;`, the first operand of a
comma) an lvalue conversion, so it is read
(`SemTestsVolatileFrontend.frontend_discarded_volatile_read`).

`VolRedex` is such an access with its operands evaluated, and `VolStep`
its step; `Step.vol` takes it at any evaluable position, with the event,
which is also recorded in the history of the innermost pending frame
(an external call or an `asm` block), past the frames of internal calls
above it (an access in a
callback, or in a function a callback calls, happens during the
external call: `recordEv`, `vol_step_event`, `vol_step_event_internal`;
only the nearest pending call records it, `vol_step_event_nearest`).
`Red` has no rule for them (`Red.load` and `Red.assign` ask a
non-volatile lvalue), so no access is silent (`vol_read_not_silent`,
`vol_store_not_silent`).

* **Reads** (`VolStep.load`). The read is `Red.load`'s (`Mem.Load`):
  the value stored, decoded as an ordinary load decodes it, so a pointer
  keeps its provenance (`vol_read_stored_value`, `vol_read_only_stored`;
  `int *volatile p = &x; *p` with `x` never exposed,
  `vol_read_ptr_provenance`), and the bytes do not change. The block's
  address is revealed (`Mem.Reveal`: it is in the trace), but the block
  is not exposed or shared: the event lets no one else reach the object.
  The event's value is the value read as an ABI value (`VolAbi`): an
  integer's bits as `ToAbi` has them; a floating value's bit pattern; a
  pointer's address, revealed but
  not exposed (`Mem.RevealPtr`). The address is in the trace, but no
  pointer is converted to an integer, and under TS 6010's PNVI-ae-udi
  (PLAN.md) only such a conversion exposes, so the pointee stays private:
  after `int *volatile p = &x;`, a store `p = &x` or a read of `p`, `x`
  is still unexposed and unshared, and a later `ext()` with no argument
  pointing to it cannot write it (`vol_ptr_init_private`,
  `vol_ptr_store_private`, `vol_ptr_load_private`,
  `private_ext_no_write`). The access joins the footprint as a read, for
  the unsequenced-access checks. A read sees the object's bytes in the
  modelled memory: the last value stored by the units or by the
  environment's modelled writes (`EnvOp.write` to a shared object, in
  its responses during an external call or in the operations of the
  event that ends its turn at the top level: a call in, `callIn fa args
  ops`, `exit` or `abort`). Changes outside the modelled steps (6.7.3p7: a
  device register updated asynchronously, another thread, a signal
  handler) are outside the model for now (docs/PROFILE.md, *Volatile*;
  docs/TRUST.md): a program that relies on them has no guarantee about
  the values it reads.
* **Writes** (`VolStep.store`). The store is `Red.assign`'s, with the
  same checks (`NoConflict`, `WriteClash`: `vol_store_clash_ub`); then
  the block's address is revealed and the stored value becomes the
  event's (`VolAbi`: a pointer becomes its address, revealed, not
  exposed). The value of the assignment
  is the stored value (`vol_store_event`, `vol_store_value_is_event`).
  `v = (v = 1)` is undefined: the inner store is not sequenced before
  the outer one (6.5.16p3, `vol_store_clash_ub`); `v = (v = 1, 2)` is
  defined, the comma's sequence point settling the inner store, and
  writes 1, then 2 (`vol_comma_order`).
* **Initialisation** (`Step.initVol`, `Step.initZeroVol`,
  `Step.initZeroSplit`). Initialising a volatile scalar is a volatile
  write, with its event: the store is `Step.initV`'s, then the address is
  revealed and the value becomes an ABI value, as for a store
  (`vol_init_event`, `vol_ptr_init_event`; it is not silent,
  `vol_init_not_silent`). For zero initialisation of an element of
  a volatile array, see `Step.initZeroVol` and `initZeroVolUB`
  (`vol_zero_event`, `vol_zero_not_silent`). A zero step over an array with volatile parts
  (`hasVolatile`; `volatile int a[2] = {};`, an empty list, a GNU
  extension in C17 (C23's, 6.7.10) that strict C17 rejects
  (`frontend_strict_partial`), is one zero step over the whole array,
  `frontend_zero_all`) is split, silently, into the zero
  steps of its elements, in their place (`initZeroSplit`,
  `vol_zero_all_split`), each then its own volatile write
  (`vol_zero_all_events`). The initialisation occurs in initialiser list
  order (6.7.9p19), and the writes of volatile subobjects are
  observable, so they are made in that order: every initialisation rule
  (`initStore`, `initZeroVol`, ...) takes only the first pending step
  (a structure store with a volatile part has no rule itself, so the
  steps after it wait, `init_vol_inner_waits`;
  `volatile int a[2] = {1, 2};` writes `a[0]`, then `a[1]`,
  `vol_init_list_order`, `frontend_init_list`; `vol_zero_all_in_order`;
  in strict C17, `volatile int a[2] = {1};` stores `a[0]`, then zeroes
  `a[1]`, `frontend_strict_partial`; with explicit and implicit writes
  mixed, `volatile int a[3] = { [0] = 1, [2] = 2 };` stores `a[0]`, zeroes
  `a[1]` and stores `a[2]`, `vol_mixed_first`, `vol_mixed_zero_first`,
  `frontend_mixed_designators`). The explicit stores are in list order:
  C17 does not say when the implicit zeroing of a subobject with no
  initialiser is made (6.7.9p19 says only that it is initialised
  implicitly, as an object with static storage duration would be), so
  its place among the stores, right after the explicit step that
  precedes it in layout (first if none does; `a[1]` after `a[0]` here),
  is the frontend's choice, which the semantics follows and C17 allows
  (issue #132). <a id="c17-57"></a>*More defined than C17 (6.7.9p19): forbids* moving the implicit zeroing of a subobject away from its place among the stores (right after the explicit step that precedes it in layout), for volatile objects (where it is an event) and ordinary ones alike: in `int a[2] = { (a[1] = 9, 1) };` the zero of `a[1]` comes after the store of `a[0]`, whose value writes 9 to `a[1]`, so `a[1]` ends as 0, and moved first it would end as 9 (the intake refuses this list, `Slice.checkInitOrder`).
  The order the semantics takes is that of
  the frontend's step list, which is the initialiser list's since
  lean-c-frontend 63fa194 (kim-em/lean-c-frontend#166), also for a
  designated initialiser: for `{ [2] = 3, [0] = 1 }` the semantics writes
  `a[2]`, then `a[0]`, then `a[1]` (zero), as C17 6.7.9p19 orders the
  explicit writes (`frontend_mixed_designators`; for two elements,
  `frontend_designators_list_order`; the frontend before 63fa194 gave
  layout order, `a[0]` first). GCC 11 at `-O0` can change the order,
  width and number of the writes compared with the semantics' steps:
  `volatile int a[2] = {[1] = 2, [0] = 1}` is one 8-byte store;
  `volatile int a[4] = {[0] = 1}` is two 8-byte zero stores, at offsets
  0 and 8, and then a 4-byte store of 1 back at offset 0; `volatile long
  a[2] = {[1] = 2, [0] = 1}` is two separate stores. So its volatile
  accesses can differ from the semantics' scalar writes in number, width
  and order (what a volatile
  access is, is implementation-defined, 6.7.3p7). Decision 43 follows GCC
  where C17 leaves the choice open, so `lean-cc` refuses a designator in such an
  initialiser (*Restrictions of the supported domain*,
  `Driver/VolInit.lean`, issues #79 and #123), and the refusal stays
  needed (`slice.volatile-designator`, tests/intake/reject/volatile-designator.c, `vol_designators`).
  The semantics evaluates each initialiser just before its store, so
  this also evaluates the initialisers in list order: a refinement of
  6.7.9p23, which leaves the order of the evaluations unspecified (list
  order is one of the orders it allows; *Known imprecisions*). <a id="c17-58"></a>*More defined than C17 (6.7.9p23): forbids* a schedule of the initialisers that changes an observation relative to evaluating each immediately before its own store, in the frontend's step order (evaluating `f()` and `g()` of `{f(), g()}` before either store stays allowed when nothing can observe the array; evaluating `a[0]` of `{1, a[0]}` before the store of 1 does not, for a value the frontend leaves in place; the frontend's own hoisting of such a value is less defined, kept out by `Slice.checkHoisted`), for volatile and other objects alike (with each initialiser in place, `int a[2] = {1, a[0]};` reads `a[0]` after its store; the frontend evaluates that value, which names the object, before every store, `hoistSelfReads`, so it reads `a[0]` indeterminate, and the intake refuses it, `Slice.checkHoisted`). A zero step over
  a structure or union with volatile parts has no rule (the slice has no
  volatile member), and the zeroing of a whole structure or union by
  `Step.initAgg` makes no event: the events of a volatile structure or
  union object are not modelled yet.
  An initialiser with no ABI value is undefined (`Step.initVolUB`,
  restriction 2). The initialisation of a static volatile object is
  outside the trace: its bytes are in the startup memory
  (`InitBlock.objUnit`), before the first event.
* **Parameters** (`CallStep.internalVol`, `Step.callInVol`). Binding a
  parameter initialises it, so a function with volatile parameters
  first runs `volEntry`: for each volatile parameter in order, an
  initialisation with the value its binding stored (read through a
  non-volatile lvalue, `paramRead`, no event), a volatile write each;
  then its body (`vol_param_entry`, `call_vol_param_entry`,
  `callIn_vol_param_entry`). For `void f(int a, volatile int b)` called
  as `f(3, 7)`, the parameters' fresh blocks are bound, then entry makes
  exactly one event, the write of 7 to `b` with its 32 bits, at `b`'s
  address (revealed then), and none for `a` or for the read of the bound
  value, before the body (`vol_param_entry_trace`). With two volatile
  parameters the writes follow the parameter list, where C17 asks only
  that both bindings precede the body (6.5.2.2p4, 6.9.1p10). <a id="c17-59"></a>*More defined than C17 (6.5.2.2p4, 6.9.1p10): forbids* emitting the volatile parameter writes in another order than the parameter list's, an order the trace observes.
* **Undefined behaviour.** A volatile access with no step is undefined
  (`Step.volUB`): a dead, out-of-bounds or misaligned access, or one with
  empty provenance (`vol_misaligned_ub`, `vol_misaligned_step_ub`), the clauses of an ordinary
  access; a store of an indeterminate value or of a pointer to a dead
  object, which has no ABI value (restriction 2,
  `vol_store_indet_ub`), and so the read of one (and, by
  `Step.atomicVolUB`, a volatile byte exchange's of one:
  `__atomic_test_and_set`, `__atomic_exchange_n`,
  `__sync_lock_test_and_set`, a loss against main, #387, *Atomics*); a
  conflict. A `_Bool`
  read holds 0 or 1, as an ordinary load asks (`Mem.Decode.bool`). As
  for an ordinary access (`RedUB.placed`), an access is also undefined if
  it has no step once more addresses are revealed (`Mem.RevealMore`):
  the placement is the implementation's, not angelic, so a volatile
  `_Bool` read of a pointer's low byte, 0 or 1 for some placements of
  the pointee and 2 for others, is undefined (`vol_bool_some_placement`,
  `vol_bool_no_step`, `vol_bool_placement_ub`).

Accessing an object defined with a volatile-qualified type through a
non-volatile lvalue is undefined (6.7.3p6), and so it is in the
semantics (`RedUB.volObj`). The access is a read or write through a
lvalue whose type is not volatile (`Red.load`, `Red.assign`, the
compound assignments, GNU `i += p` (`Red.intPtrAdd`, `intPtrAdd_vol_ub`),
`++`/`--`, the read and write of a `nullptr_t` object, at a pointer's
size (`Red.loadNullptr`, `Red.assignNullptr`, `volAccessOf`,
`nullptr_vol_read_ub`), and the store of an overflow-checking
builtin, whose object is named when its pointer operand is `&e`,
`addrObj`, so `__builtin_add_overflow(a, b, &u.i)` stores to `u.i`,
`ovf_member_not_volObj`; `accessed`; a compare-exchange's `*expected`,
*Atomics*, `AtomicUBSome.volExpected`; a bit-field access, at the bytes
of the field's bits, `RedUB.volBitField`, `bfAccessed`, judged, when
the structure or union is named, by the field itself (`BFTouch`: its
object or the member declared `volatile`, so `s.f` sharing a byte with
a volatile `s.v` touches nothing), `bf_vol_read_ub`,
`bf_member_not_touch`, `bf_shared_byte`; a whole read or assignment
of a structure or union through an lvalue of a type without a volatile
part (`Red.loadAgg`, `Red.assignAgg`), judged at the bytes
`aggCopyRanges` gives (the volatility check's ranges: `Mem.LoadAgg` and
`Mem.StoreAgg` copy all `sizeof` bytes, a flexible array member's
within them too, 6.7.2.1p25), which leave out a flexible array
member's bytes, whose elements the assignment need not copy, also in a
structure that is a union's member (6.7.2.1p18, `aggCopyRanges`,
`agg_vol_flex_not_ub`); for a union, a member that is an unnamed
bit-field gives no bytes (6.7.2.1p12, `aggCopy_unnamed_bitfield`), and a
named one only the bytes its bits are in (`aggCopy_named_bitfield`),
while a structure, a union's member or not, gives its whole extent up to
any flexible array member, bit-fields' unused bits and unnamed
bit-fields included (the bytes are judged by `VolHit` when the lvalue
names no object), judged, when the lvalue names an object
that holds the copy, by that object alone (`VolTouchAgg`: whether it
or one it is in is defined `volatile`; a member's volatile part is a
volatile part of the copy's type, which the rule excludes, so `v = u`
for a `union { struct { char a, b; volatile unsigned char tail[]; } s;
unsigned i; } u` is defined, though `i`'s bytes meet `s.tail`'s,
`agg_vol_union_member_not_ub`), otherwise by the bytes, and for an assignment only of a
type with a known layout (`LaidOut`, as `AggNodeIn`; another stays a
refusal, `agg_vol_unlaid_not_ub`), `RedUB.volAgg`, `agg_vol_ub`; the `va_list` structure that
`va_start`, `va_end`, `va_copy` and `va_arg` read and write as a
non-volatile `va_list` object, `RedUB.volVa`, `vaAccessed`, `va_vol_ub`),
and it is undefined, whether or not it is otherwise defined, when it
touches an object defined `volatile` (`VolTouch`). For an `asm`
statement's register output, see `AsmArgs`, `Step.asmVolUB` and
`Step.asmRetVolUB` (a memory operand is accessed by the block itself). Only an access the semantics covers is so judged, each
rule by its own check: an ordinary access (`RedUB.volObj`) when its node
is of `RedInSlice` or it is a `nullptr_t` access; a `va_list` access
(`volVa`) when its node is of `RedInSlice`; a bit-field access
(`volBitField`) when it is a `BFRedex`; a whole structure or union copy
(`volAgg`), which no scalar chunk makes a `RedInSlice` node, when its
type has no volatile part and, for an assignment, a known layout
(`LaidOut`); a `memcpy` (`volCopy`) of more than no bytes; a
compare-exchange's `*expected` (`AtomicUBSome.volExpected`) when the
node is of `AtomicNodeIn`; and an `asm` register output (see
`Step.asmVolUB` and `asmRetVolUB`). So GNU `v += &g` with `g` a
function, `va_arg` of a `double` and `(*p).f += 1.0L` stay refusals
(`vol_fnptr_add_not_ub`, `va_vol_double_not_ub`, `bf_vol_ld_not_ub`);
for `asm` operands without a meaning or with overlapping register
outputs, see `asm_vol_mixed_not_ub` and `asm_vol_overlap_not_ub`. When the lvalue names its object, a variable or a member
of one (`s.a.b`; `(&s)->a`, since `*&s` designates `s`; `a[k].b`,
`(*a).b` and `a->b` for a declared array `a`, which designate an element
of `a`, for `a[k]` element `k` when `k` is an index whose value its
form fixes (`constVal`: an integer constant expression, `1 - 1`, `1 / 2`,
`1 == 0`, `!0`, `1 ? 0 : 2`, `(int)1.5`, `(_Bool)0.25`; and an index
that short-circuiting fixes though it is not one, 6.6p6, `0 && k` for a
variable `k`, which is 0) and otherwise the
element the access's offset falls in, so that `a[1].i` is element 1's
`i`; the indices added through `&p[j]` and `p + j`, so that
`(&(&a[0])[0])[1].i` is `a[1].i`, and through a conversion between
pointers to the same type, qualifiers aside (`samePointee`:
`*(int *)&u.i` and `*(const int *)&u.i` are `u.i`), or to the
corresponding signed or unsigned type (`signPointee`, 6.5p7:
`*(unsigned int *)&u.i` is `u.i`, `sign_cast_designation`), a round trip
through `void *`, also through qualified versions of it in between
(`*(int *)(void *)&u.i`, `*(const int *)(const void *)(void *)&u.i`,
`qual_void_trip_designation`; to the corresponding signed or unsigned
type too, `*(unsigned int *)(void *)&u.i`, `sign_cast_designation`) and a conversion to a
character pointer (`*(unsigned char *)&u.i`, `u.i`'s first byte,
6.3.2.3p7; `char_and_void_trip_designation`) (not
`*(int *)(union U *)&u.i`, which may be another member, 6.7.2.1p16,
`identity_cast_designation`); `(&u)[0].i`, which is `(&u)->i`,
6.5.6p7; `namedObj`, `ptrObj`), its type, as the unit declares it, has
a layout (`hasLayout`: an enumerated type complete in the unit has
its compatible type's size, `nameSize`, so `*(unsigned char *)&u.e` for
`union { enum E e; volatile long v; } u` is a byte of `u.e`,
`enum_member_designation`; not `extern struct S s;` with `S` incomplete
there, whose bytes another unit's definition may make volatile, so that
an access through it is judged by the bytes, `memcpy_incomplete_global`,
a test of the predicate on a block it is given: `Linked.WF.objTypes`
refuses a unit that uses such a declaration, `DeclTypeOK`, so no linked
program starts with one),
and the access lies in the
bytes of the instance of that object it falls in,
that is decided by designation: the object,
an object it is a member of, or one of its own subobjects is declared
`volatile` (from the declarations and the composite table; a subobject's
bytes count where the block's are volatile too, `VolHitIn`, since the
block's mask comes from the defining unit, and a compatible declaration
elsewhere may lay out a flexible array member differently: `tail[1]`
against `tail[]`, `named_block_mask`). So for
`union { volatile int v; int i; } u;`, `u.i = 1` touches nothing, as
6.5.2.3p3 has `u.i` designate `i` (`union_member_not_touch`,
`union_member_write_not_volObj`; `arrow_member_not_touch`,
`subscript_member_not_touch`, and `global_member_designation` for a
global), and neither does `n.s.a` for a
structure `s` with a volatile member in a union `n`
(`nested_member_not_touch`). Otherwise the lvalue is through a pointer
(`*p`, `p[i]`, `p->f`), and the memory keeps no more of what the pointer
designates than its block and offset, or the access leaves the named
object's bytes (`s.a[1]` for `struct { int a[1]; volatile int v; } s`
reaches `v`, `subscript_out_of_array_touch`), so it is decided by the
bytes:
each block records the byte ranges of its volatile-qualified subobjects
(`Block.volatile`, from `volRanges`, `VerifiedCCSpec/C/Volatile.lean`:
all of an object of volatile type, each element's ranges in an array,
arrays of arrays included, each member's at its offset in a structure or
union, nested ones included, a member of a floating, complex or atomic
type sized by its storage whether or not its values are modelled
(`volRanges_long_double`, `volRanges_complex_enum`), a volatile member of
an enumerated type, whose size the table at hand does not give, taking
the bytes up to the next member, its padding included; a flexible array
member having the whole elements that fit, 6.7.2.1p18,
`volRanges_flexible`, and an array of volatile enumerated elements, whose
size the table at hand does not give, all its bytes (a flexible one,
every byte to the structure's end, `volRanges_flexible_enum`); ranges that meet are joined, across array elements
too, `volRanges_adjacent`, `volRanges_elements_join`; the ranges of a union's members are merged,
and those of the structures and unions the object holds are computed
once each, from the type asked for, `volTable`, `compMemo`), and an access of one or more bytes that intersects
one (`VolHit`) is undefined: `*(int *)&v` for `volatile int v`, or
`*(char *)&v`, read or written (`cast_read_vol_wrong`, from the
expression, with `cast_read_plain_steps` for a plain `int v`;
`vol_obj_nonvol_read_ub`,
`vol_obj_nonvol_write_ub`); for `struct { int a; volatile int v; } x;`,
`*(int *)&x.v` (`vol_member_nonvol_read_ub`), but not `x.a`
(`other_member_read_not_volObj`); an access straddling into `v`
(`straddle_hit`); `*(int *)&u.v` and `*(int *)&n.s.v`
(`union_vol_ptr_ub`, `nested_vol_ptr_ub`). This is stricter than C17 in
five cases: a non-volatile access through a pointer to bytes that a
union's non-volatile member shares with a volatile member, as in
`int *p = &u.i; *p = 1;`, is undefined here, where C makes it defined
(`union_ptr_residual_ub`), and so is a whole copy through a pointer of a
union whose ordinary member shares bytes with another member's volatile
flexible array member, `v = *p` with `p = &u`, which leaves that member
out (6.7.2.1p18; `union_ptr_copy_flex_bytes`; reject test
`tests/intake/reject/union-flex-volatile-copy.c`); so is a `memcpy`
or overflow-builtin operand converted from `&u`, which names the whole
union, `addrObjP` having no composite table to pick a member
(`__builtin_memcpy((int *)&u, &j, 4)`, `memcpy_union_cast_whole`; reject test `memcpy-union-whole.c`), or
converted from `&m` of a member to a pointer to the structure or union it
is in, which names nothing, `addrObjP` not knowing the member's offset
(`(struct fs *)&u.s.x`, `first_member_deref_back`), or from a pointer to
a structure or union to a pointer to another one, which may be the
enclosing or an inner object (`(union fsu *)&u.s`), and an
access through a conversion to a pointer to an enumerated type's
compatible type, which `sameObjTy` keeps apart (`*(unsigned int *)&u.e`,
6.7.2.2p4, 6.5p7, `enum_compat_cast_bytes`; the slice keeps enumerated
members out, `tests/intake/reject/union-enum-compat-cast.c`); the designation follows a pointer only
through conversions, `&*`, `+ 0` at a `void *` or character pointer,
the right operand of a comma expression (`comma_designation`) and a
conversion of `&s`, for a structure or union `s`, to a pointer to the
type of its initial member, or its initial member's, and so on (6.7.2.1p15,
`firstMemberObj`; `first_member_designation`, also through a volatile
initial member, `first_member_volatile`, through `&*&s`, a qualification
conversion in between and of an array of structures decayed, also plus a
constant, `first_member_deref_back`, `first_member_decay_zero_width`,
and through `+ 0`, `first_member_add0_back`,
a zero-width bit-field skipped, p12), or for a union to the type of
the one member, or member of a member, that has it (p16; with two, as
`(int *)&u` for `union { struct { int x; } s; volatile int v; } u`, by
the bytes, `union_cast_ambiguous_bytes`), and a conversion of `&m`, for a
member `m` at the start of its structure or union, to a pointer to the
type of that structure or union, or of one it is the initial member of
(`parentObj`; `((union fsu *)&u.s)->s.x` is `u.s.x`, `first_member_deref_back`),
so `*(int *)((unsigned char *)&u.i + 1 - 1)` is judged by the bytes too
(`char_trip_arith_bytes`; reject test
`tests/intake/reject/union-volatile-char-arith.c`); so is such an access through a subscript
with an index that is not a constant inside an element picked by
another (`s[i].a[j].i`), which the bytes of the access do not
determine: `s[1].a[0]` and `s[0].a[2]` may share them, and the second
is out of `s[0].a` (`nested_subscript_bytes`); and a character access through a pointer to
the padding after a volatile member of an enumerated type, or after the
last whole element of a flexible array of them, is too, and in a union
through one to any byte past such a member, which takes the union's
every byte (`union { volatile enum e x; unsigned char b[16]; }`,
`volRanges_union_enum`; reject test
`tests/intake/reject/union-volatile-enum-member.c`); so is a
bit-field access through a pointer, `p->f` for `struct { unsigned f : 3;
volatile unsigned v : 3; }`, whose byte `v` shares (`BFTouch`: the bytes
do not tell bits apart; `s.f`, named, is judged by the field); and so is
an `asm` statement's register output stored after the block
(`Step.asmRetVolUB`, by the bytes: the destinations keep no lvalue), `u.i`
of a union with a volatile member; and so is a character access through
a cast of a union's own address, `*(unsigned char *)&u` for `union {
unsigned char c; volatile int v; }`, which 6.7.2.1p16 lets read `u.c`:
`convAcc` takes the character cast before `ptrObj` can pick the member,
so the access is judged by the union's bytes (reject test
`tests/intake/reject/union-char-cast-member.c`). No program the intake accepts reaches
any of the six: each needs a volatile member of
a structure or union, which `Slice.memberOk` refuses wherever the
structure or union is used (an object of it, `Slice.checkCompObj`; a
member access, `Slice.checkMember`; pointer arithmetic on a pointer to
it). Foreign storage is the only other way to hold one: an object of
the environment with a linked symbol has the volatile bytes its
declarations in our units give (`InitBlock.objEnv`), and those name it
with a type the intake has checked; untracked foreign storage (a
foreign unit's private static, `EnvStatic`, and a block announced by
`EnvOp.alloc`) has none (tests `tests/intake/reject/union-volatile-member.c`,
`union-volatile-member-ptr.c`, `union-volatile-char-arith.c`, `nested-union-volatile.c`,
`struct-volatile-enum-member.c`, `union-volatile-enum-member.c`, `flexarray-volatile-enum.c`,
`union-flex-volatile-copy.c`,
`struct-volatile-bitfield-ptr.c`; the intake refuses every `asm`
statement too, `asm-volatile-union-output.c`). A slice
that admits volatile members must remove them first. *Less defined than C17 (6.7.3p6, 6.7.2.1p15, p16, p18, 6.5p7): kept out by* `slice.type` and `slice.member` (`Slice.memberOk`; tests/intake/reject/union-volatile-member.c, union-volatile-member-ptr.c, union-volatile-char-arith.c, nested-union-volatile.c, struct-volatile-enum-member.c, union-volatile-enum-member.c, flexarray-volatile-enum.c, union-flex-volatile-copy.c, memcpy-union-whole.c, union-enum-compat-cast.c, union-char-cast-member.c, struct-volatile-bitfield-ptr.c) and `slice.asm` (tests/intake/reject/asm-volatile-union-output.c). The
slice keeps enumerated types out of structures and unions
(`Slice.memberOk`). A volatile bit-field has the bytes its bits are in,
from the frontend's layout of its storage unit, so a character access to
one of them is undefined, also where the byte holds another bit-field's
bits (`volRanges_bitfield`); an unnamed bit-field is padding, not a
member (6.7.2.1p12), and has no volatile bytes, whatever its type
(`volRanges_unnamed_bitfield`). The intake refuses volatile members (`Slice.memberOk`), so no
compiled program reaches these cases. The ranges are set at each allocation from the declared
type, with no default: `AllocLocals` and `BindParams` (`volRanges` of
the object's or parameter's type); the startup blocks
(`InitBlock.objUnit`, of the definition's type; `objEnv`, those of
each declaration's, since compatible declarations have the same
qualifiers, 6.7.3p10; a function's block and a string literal's,
`StrBlock`, have none); a thread's instances of the thread-local objects
(`Linked.tlsBlockOf`, of the definition's type, as `InitBlock.objUnit`;
`TlsInstance`, a copy of the startup block's, also for the environment's
objects); the environment's
own static storage (`EnvStatic`) and its allocations (`EnvOp.alloc`),
which have no declared type in the units, have none; so has an
`EnvOp.alloc` that announces a foreign static (*Foreign static storage
exposed through a call*), even one defined `volatile`, whose access
through a non-volatile lvalue is then not undefined here, as 6.7.3p6
makes it. Of the objects
of static storage, the bytes are recorded for those with a startup
block of ours: a linked symbol (`Linked.syms`: those our units define,
or declare and use by name; the bytes are those the declarations' types
give; a program whose unit uses a declaration `extern struct S s;`
with `S` incomplete there, `&s` included, does not link,
`Linked.WF.objTypes`, `DeclTypeOK`, so no such access runs; the storage
that does run without the volatile bytes it may have is the
environment's, below), or a string literal of our units
(`Linked.strs`, `StrBlock`, with an empty mask: a string literal is
not `volatile`); every other static object is the
environment's storage, whatever type it is defined or declared with
(automatic objects, locals and parameters, are ours and have their
ranges, above). So if a foreign unit defines `static volatile int v` and
passes `(int *)&v` to ours, a read through that pointer is not undefined
here, as 6.7.3p6 makes it, and neither is one when a unit declares
`extern volatile int v;` but reaches `v` only through a pointer foreign
code passes it, so that `v` has no symbol in the link: the semantics
sees no block of ours for the object, and this case is outside its
volatile check. <a id="c17-60"></a>*More defined than C17 (6.7.3p6): forbids* treating a non-volatile access to a volatile object in storage the semantics records no range for (foreign static storage, `EnvOp.alloc` blocks) as unreachable. A volatile access
to an object whose type is not volatile (`*(volatile int *)&x` for a
plain `int x`, 6.3.2.3p2) is defined, and is a volatile access with its
event. The semantics' own
reads and writes are not affected: the read of a volatile parameter's
bound value at entry (`paramRead`; `EntryRead`: that parameter by name
through its type without `volatile`, which the program cannot write,
since it names a parameter only with its declared type; nothing else is
exempt, `entry_read_narrow`), its binding (`Mem.Initialise`), the
initialisation steps, and the environment's operations
(`entry_read_not_volObj`; `vol_param_entry_trace` still holds).
A compound assignment's early read (`Red.compoundRead`, *Evaluation
order*), made while its right operand is still being evaluated, is judged
the same way at that point (`RedUB.earlyVolObj`, with `RedUB.earlyRead`'s
guard against calls left in the operand): `*(char *)q += (g.i = 2, 1)`
with `q` pointing into a volatile `g` is undefined before the right
operand's events (`SemTestsEvalOrder.early_read_vol_ub`). It is judged
only where `Red.compoundRead` makes the read early, a load that leaves
the memory as it is: a read into an integer of bytes holding a fragment
of a pointer to an unexposed object exposes it, so that read is made
only when the compound steps (*Exposures of an early read*), and is
judged by `RedUB.volObj` then, after the right operand's events
(`early_read_vol_expose_not_ub`); so is a read of bytes the early read
cannot hold (`heldBytes`: an indeterminate pointer's, read by
`Mem.Decode.ptrIndet` without changing the memory,
`early_read_vol_indet_ptr_not_ub`). The judgement has `RedUB.earlyRead`'s
guard against calls: a call anywhere in the right operand, in an arm a
conditional may skip too, defers it until the call is gone, so for
`*(int *)&v += (w ? 1 : f())` with `w` nonzero the undefined behaviour
is found after the read of `w`, when the conditional has dropped the
arm with the call (`early_read_vol_cond_call_late`: no judgement while
the arm with the call remains; `early_read_vol_after_arm_ub`: the
judgement once only the call-free arm's value is left). C17 also has the
order with the read of `v` first (6.5.16p3). The report is later, so the
compiler must produce the read of `w` first, a stricter obligation,
never a weaker one. <a id="c17-124"></a>*More defined than C17 (6.7.3p6, 6.5.16p3): forbids* cutting the execution off before the events of the right operand's evaluation up to the point where no call is left in it (the volatile read of `w` in `*(int *)&v += (w ? 1 : f())`) on the strength of the early read through a non-volatile lvalue of a volatile object.
Compound assignment and `++`/`--` of a volatile lvalue are a read and a
write, so two events in one step (*Multi-event steps*, *Volatile
read-modify-write* below). Accesses to volatile bit-fields have no
rules yet: they are stuck, outside the semantics, as constructs outside
the slice are (*Bit-fields*, with GCC's access widths for the change
that adds them). The target's events for
these accesses are volatile part (b) (docs/TARGET-SEMANTICS.md,
*Volatile accesses*: `Open.Step.vol` for an instruction of the link's
table of volatile accesses). The intake does not accept volatile yet,
and the compiler lists no access: the intake and the lowering come with
part (c).

## Multi-event steps (`Step.lean`, `State.emit`)

Some single steps of C make more than one observable event: a volatile
compound assignment or `++`/`--` reads and writes its object (*Volatile
read-modify-write*), and later slices add others (a volatile bit-field
store reads and writes its storage unit; a volatile atomic
read-modify-write, exchange or compare-and-exchange; an overflow builtin
storing through a volatile pointer; the zeroing of a structure or union
with volatile parts). `Step` keeps at most one event per step
(`Option Event`, as every LTS of `VerifiedCCSpec/Sem/Behaviour.lean`
has), and such a step is made in two parts:

* **The step.** A silent step (label `none`) makes the step's whole
  effect on memory and reaches `.emit evs s`: the events `evs`, in the
  order C makes the accesses, are pending, before the state `s` the step
  reached. Its events are recorded in `s`'s frames at once, in the same
  order (`evs.foldl recordEv stk`, as `Step.vol` records one), for the
  contract of a pending external call.
* **The drain.** `Step.emitCons` makes the next pending event, one per
  step, and `Step.emitNil` resumes `s` once none is left
  (`emit_drain`). These are the only steps of a state with pending
  events (`emit_cons_only`, `emit_nil_only`): **a drain never
  interleaves with anything** (no other redex, no call, no return, no
  environment step), so the events of one step are consecutive in the
  trace, and a state with pending events is neither final nor undefined
  (`emit_not_final`).

**The trace order is the C access order.** The open semantics appends
each step's event to the trace (`openLTS`), and the drain makes the
pending events first to last, with nothing between them, so the trace
has them in the order the step lists them, which is the order of the
accesses (the read, then the write). Their recording in the frames is
made at the step, but no step looks at the frames of `s` before the
drain ends (the drain's are the only steps of `.emit evs s`), and by
then the trace has every event. The events are recorded in the
innermost pending external call's frame (`recordEv`), the history its
contract sees, in the same order as the trace has them
(`vol_add_step_trace`). That history is not the global trace: it has
only the events made during that call, while the trace also has every
earlier one, those of enclosing calls included.

**Undefined behaviour after some events.** A step that is undefined
after some of its accesses reaches `.emit evs .wrong`, with the events
of the accesses made before the undefined part, so the execution is
undefined after the trace that has them: a target may deviate only
after that prefix (PLAN.md, *The correctness theorems*). `v += INT_MAX`
with `v` holding 7 reads `v` and then overflows, so its trace is the
read, then undefined behaviour (`vol_add_overflow_step`,
`vol_add_overflow_trace`), and it has no execution that is undefined
before the read (`vol_add_overflow_has_read`). Undefined behaviour can
depend on the placement, which the implementation chooses: `c +=
INT_MAX` on a `volatile signed char` holding a pointer's low byte has a
step when the pointer's block is placed at 256 (`sadd_step`), and is
undefined after the read when it is placed at 25 (`sadd_placed_ub`,
`Step.volRMWUB` with `Mem.RevealMore`).

**Why a pending-events state, and not a list of events per step.** A
step labelled with a list would break the matching of the refinement
proofs: a backward simulation (`BSim.step`) matches each target step
with a source execution with exactly that step's trace, and the target
makes one event per instruction, so a target load matched against a
source step with the read and the write has no source execution whose
trace is the read alone. With the pending events, a target load matches
the silent step and the read's `emitCons`, and the target store the
write's `emitCons` and `emitNil`. The memory effect of the whole step is
made at the silent step, before the events, which the relation of such a
proof accounts for (the target's memory catches up at its store). The
proof invariants treat `.emit evs s` as `s` (`SInv`, `JInv`, `TInv`,
`ActsOK`, `StateObjs`, `Lower.memOf`).

**Concurrency (future work).** With threads (milestone 10; the
proposed concurrency design, PR #149, not yet merged, section *Steps
with several events*), other threads may step between the events
of a thread's drain: the memory effect, and what records it, are made at
the silent step, so a conflicting access by another thread in between
is a race either way, and an access to other memory commutes with the
remaining events. That is a volatile non-atomic read-modify-write, which
the target makes as two instructions with an event each; a locked atomic
read-modify-write makes its events in one target step, the interleaving
with nothing between them.

### Volatile read-modify-write (`VolRMW.lean`, `Step.volRMW`, `Step.volRMWUB`)

`l op= r` evaluates `l` once (C11 6.5.16.2p3), and `++l`, `--l`, `l++`,
`l--` are compound assignments of 1 (6.5.3.1p2, 6.5.2.4p2), so for a
volatile `l` the step is one read of the object and one write of it, two
accesses of its full width, each an event (5.1.2.3p6; docs/PROFILE.md,
*Volatile*: GCC loads, computes in a register and stores, for `v += x`,
`v++`, `p += 2`, `p++` and `c += 200` on `volatile unsigned char c`).
`VolRMW` is `Red.compound`, `Red.ptrCompound`, `Red.incDec` and
`Red.ptrIncDec` with the read made as `VolStep.load` makes it (the load,
the block's address revealed, the value as an ABI value, `VolAbi`) and
the write as `VolStep.store` makes it (the store, its value as an ABI
value), both at the object's address and of its width; the events are
the read's, then the write's (`vol_add_events`, `vol_add_only`,
`vol_postinc_events`, `vol_predec_events`, `vol_ptr_postinc_events`,
`vol_ptr_add_events`; `c += 200` on a `volatile unsigned char` holding
100 is an 8-bit read of 100 and an 8-bit write of 44, its value 44,
`vol_uchar_add_events`). A pointer's events reveal the pointee's address
but do not expose or share it (`vol_ptr_rmw_private`).
`Step.volRMW` takes it at any evaluable position, as `Step.vol` does, and
reaches the pending events (*Multi-event steps*). No `Red` rule has a
step for it (the ordinary rules ask a non-volatile lvalue), so it is
never silent (`vol_add_not_silent`).

* **The value** of a compound assignment, and of a prefix `++`/`--`, is
  the stored value (6.5.16p3),
  not read again: the value of the left operand after the assignment is
  the value the write stored, and GCC does not read the object again
  (`int h(void) { return c += 200; }` returns the register it stored).
  This is a model choice for a volatile object, whose value after the
  write C does not otherwise pin down. <a id="c17-61"></a>*More defined than C17 (6.5.16p3): forbids* re-reading the volatile object for the value of a compound or a simple assignment (`VolStep.store` makes the same choice: `return (v = 1);` makes one write and returns the stored value), an extra observable read that C17's footnote permits (GCC does not make it either). A postfix operator's value is the
  value read (6.5.2.4p2).
* **The footprint** has the read and the write, as for the ordinary
  forms, so the unsequenced-access checks are theirs: `WriteClash` for
  every form, and for compound assignment also `CompoundNoConflict` with
  the read, so `v += f(v = 7)` is defined, as its ordinary form is
  (`vol_add_after_call_ok`, `vol_ptr_add_after_call_ok`; *Unsequenced
  accesses*).
* **The order of the read and the right operand** (a model choice). The
  read of `l` and the evaluation of `r` in `l op= r` are unsequenced
  (6.5p2; 6.5.16.2p3: it is `l = l op (r)` with `l` evaluated once), so
  C17 allows a volatile `w` in `v += w` to be read before or after `v`
  is. The semantics evaluates `r` first, as `VolRMW` asks its value, and
  the read and write of `l` follow with nothing between them: the trace
  of `v += w` is the read of `w`, then the read and the write of `v`
  (`vol_add_volatile_rhs_trace`). This is the order GCC makes, at `-O0`
  and `-O2` (`movl w, %edx; movl v, %eax; addl; movl %eax, v`), and one
  of those C17 allows; a semantics allowing the other would need the
  read's value kept in the expression until `r` is evaluated, which the
  runtime expressions have no form for. A call in `r` is not a choice:
  the compound assignment is a single evaluation with respect to an
  indeterminately sequenced call (6.5.16.2p3), and its value is needed,
  so in `v += f()` the call is made before the read, and a write of `v`
  by `f` is seen by it, as the rule's order gives.
* **The frontend** gives these expressions the nodes `VolRMW` covers,
  with the left operand not converted, so the rule's read is the only
  one (`SemTestsVolRMWFrontend.frontend_rmw_forms`,
  `frontend_rmw_no_extra_read`).
* **Undefined behaviour** (`Step.volRMWUB`). A volatile read-modify-write
  (`VolRMWRedex`: the integer forms at the types `Red.compound` and
  `Red.incDec` cover, and the pointer forms) with no step, also once
  more addresses are revealed (`Mem.RevealMore`, as `Step.volUB`), is
  undefined: an access that is dead, out of bounds or misaligned, a read
  of an indeterminate value or a dangling pointer (restriction 2), an
  overflow (6.5p5), pointer arithmetic outside the object (6.5.6p8), a
  conflict among its operands, an indeterminate right operand
  (`vol_add_indet_ub`, as `Step.exprUB` makes the ordinary form). It is
  undefined after the read's event if the read can be made
  (`VolRMWReadEvs`: `vol_add_overflow_step`), and with no event if it
  cannot (`vol_add_misaligned_ub`); so its undefined executions all have
  the read's event when the read can be made: there is none with the
  empty trace for `v += INT_MAX` (`vol_add_overflow_not_ub_before_read`).
  As for the other redexes, not once a conflict is there
  (`exprConflictUB` takes it).
* **A read that conflicts** with an unsequenced access of another
  operand (6.5p2: `(v = 4) + v++`, once the assignment is made) is
  undefined as soon as it is made, as any access is once it conflicts
  (*Unsequenced accesses*: nothing else happens once a conflict is
  there): `Step.volRMWReadConflictUB` makes the read's event and then
  undefined behaviour, without the write, and `Step.volRMW` asks the
  expression after the read alone (`rmwAfterRead`), at the position it
  steps (`Plug2`), to have no conflict (`vol_rmw_read_conflict_ub`,
  `vol_rmw_read_conflict_no_write`; with one node at two positions, in
  `(v = 4, v++) + v++`, the check is at the one stepped,
  `vol_rmw_conflict_at_position`). A write that conflicts, after a read
  that does not (`v++ + v` once the right operand has read `v`), is made
  with both events, then `exprConflictUB` takes the conflict, as for a
  volatile store (`Step.vol`): the trace has the read and the write
  (`vol_rmw_write_conflict_events`, `vol_rmw_write_conflict_ub`).
* **Unsequenced sibling accesses between the read and the write** (a
  model choice, pending the project's decision 26). In `v++ + w`, C17
  sequences the read of `v` before its update but leaves the read of `w`
  unsequenced with both (5.1.2.3p3, 6.5p2, 6.5.2.4p2), so it may come
  between them. The drain makes the read and the write of `v`
  consecutive (*Multi-event steps*), so the semantics has the traces in
  which `w` is read before or after both, not between; GCC makes the
  read-modify-write as one load, computation and store. This, and the
  order of the right operand above, depart from PLAN.md's rule that
  unspecified evaluation order is nondeterministic: the semantics has a
  subset of C17's traces, those of GCC's orders, so it constrains the
  compiler more, not less. A volatile pointer to a VLA's `p++` and `p += e` (`VolRMW.vmPtrIncDec`, `vmPtrCompound`) are made so too, where main's desugared `p = p + 1` let a sibling's access come between. <a id="c17-62"></a>*More defined than C17 (6.5p2, 5.1.2.3p3; decision 26): forbids* reordering the right operand's volatile accesses after the read, or a sibling's between the read and the write. Allowing the others would need a runtime
  expression holding the value read until the write.
* **The left operand is evaluated once** (6.5.16.2p3): it is an operand
  (`kidsOf`), evaluated once to a location that `VolRMW` reads and
  writes, so `a[i++] += 3` increments `i` once, and both events are at
  one address (`frontend_rmw_lhs_once`, `vol_add_only`; in the step
  semantics, `*p++ += 3` increments `p` once and reads and writes the
  object `p` designated before, `vol_rmw_lvalue_once`).
* **Outside the semantics.** A compound assignment with a floating
  computation type, also to an integer object (`volatile int v;
  v *= 1.5;`, computed in `double`), or a floating `++`/`--`, of a
  volatile object (`volatile double d; d += 1.0;`) is no `VolRMWRedex`
  and has no rule: `Red.fcompound` and `Red.fincDec` take only a
  non-volatile lvalue, and their volatile forms, which would make
  events, are not modelled (*Floating compound assignment and
  `++`/`--`*; `frontend_rmw_float_outside` checks `VolRMWRedex` on the
  frontend's nodes);
  the GNU `int += pointer` form (`intPtrAddAssign`) has a rule for a
  non-volatile integer object only (`Red.intPtrAdd`, *Small constructs*):
  its volatile form, which would make events, has none. The intake refuses every volatile object, so the compiler and
  its proofs are unchanged (`GR.not_volRMW`).

## Atomics (`Atomic.lean`, `AtomicStep`, milestone 9)


The semantics has one thread. Atomics are given their sequential meaning
here; the C11 memory model (5.1.2.4, 7.17.3) is milestone 10 (PLAN.md),
which refines these rules without rewriting them.

**The nodes.** The frontend gives every atomic operation as an explicit
node with its memory order (lean-c-frontend `docs/AST.md`, *Atomic
operations*): the lvalue conversion of an `_Atomic` object is a
`seq_cst` `atomicLoad` (6.3.2.1p2, 7.17.7.2), simple assignment an
`atomicStore` (6.5.16.1, 7.17.7.1), compound assignment and `++`/`--` an
`atomicRMW` (6.5.16.2p3, 6.5.2.4p2), and the `<stdatomic.h>` generic
functions (7.17), GCC's `__atomic_*` and `__sync_*` builtins and Clang's
`__c11_atomic_*` builtins the nodes of its table (`atomicExchange`,
`atomicCompareExchange`, `atomicFence`, `atomicSignalFence`; some of
GCC's `<stdatomic.h>` macros and `__sync_*_compare_and_swap` wrap the
node in a compound literal or a statement expression, *Outside, and
why*). The
frontend computes GCC's fetch builtins on a signed type in the
corresponding unsigned type, so they wrap (GCC manual, *__atomic
Builtins*; 7.17.7.5p3 makes the generic functions wrap too), while `x += 1`
on an `_Atomic int` computes in `int`, so a signed overflow there is
undefined (6.5p5, as for the non-atomic operator)
(`SemTestsAtomicsFrontend.frontend_operators`, `frontend_builtins`;
`SemTestsAtomics.rmw_signed_overflow_ub`, `rmw_fetch_wraps`). Operands
are `kidsOf`'s: the object (and a compare-exchange's `expected`) as
lvalues, the values as rvalues (`kids_atomic`).

**Buffer and write-back forms.** Since lean-c-frontend 1c6036c and
88eb88a the nodes have two more forms. A *buffer form* (`buffer = true`
on `atomicLoad`, `atomicStore`, `atomicExchange` and
`atomicCompareExchange`) is GCC's generic `__atomic_load`,
`__atomic_store`, `__atomic_exchange` or `__atomic_compare_exchange`
on a lock-free object with a non-volatile buffer of its type and a
constant order: its operand is
the buffer `*v`, whose bytes GCC copies (kim-em/lean-c-frontend#154;
`SemTestsAtomicsFrontend.frontend_buffer_forms`). GCC's `<stdatomic.h>`
defines C17's generic functions (`atomic_load` and the others) through
these builtins, so they reach the buffer forms too. The *write-back
form* (`writeBack = true` on `atomicCompareExchange`) is
`__sync_val_compare_and_swap`, which yields the object's old value
(part of kim-em/lean-c-frontend#163; `frontend_sync_cas_literal`). It
has rules: on success `AtomicStep.casOkWB` copies the object's bytes
into `*expected` before storing `desired` (`Mem.CasWriteBack`, as on
failure, undefined if `*expected` is not writable,
`AtomicUBSome.casOkWBBack`), and on failure `casFail` applies with or
without write-back, so `*expected` holds the object's old value with its
own provenance either way (`cas_writeback_success`,
`cas_writeback_failure`). The buffer forms have no rule yet: `kidsOf`
gives no operands for them and every `AtomicStep` rule, `AtomicNodeIn`
and `AtomicUBSome` ask `buffer = false`, so a program that reaches one
is stuck.
With the frontend before 1c6036c the same-typed generic builtins on a
lock-free object, with a constant order and a non-volatile buffer, were
value-form nodes, and
those of them that main's rules stepped are what the C semantics now
covers less: a load or store that `atomicAccessOf` admits (a volatile
one through `AtomicVolStep`), and an exchange or compare-exchange that
`atomicAccessNV` admits.
A volatile object's exchange or compare-exchange, and a lock-free
structure or union (no `accessOf`), had no step on main either; the theorems cover the same ones, as the intake refuses every
atomic node (`slice.atomic`). Rules for the buffer forms are to be
added, leaving those of the value forms as they are. A coverage
restriction (a stuck program is outside decision 72), against C17
7.17.7.1 to 7.17.7.4 (and 7.17.2.2 for GCC's `atomic_init`, a buffer
store), refused by `slice.atomic` (and, in the driver,
`profile.atomics`): a buffer-form load, store, exchange or
compare-exchange (GCC's `atomic_load` and the others on a lock-free
object with a constant order and a matching non-volatile buffer, the
cases that elaborate to `buffer = true`) is stuck where C17 defines it;
of these main stepped only those named above (IntakeTests `__atomic_load(&x,
&out, 0)` refused as `slice.atomic`).

**Types.** `_Atomic T` is `CType.atomic T size align`, with the
frontend's (GCC's) size and alignment: the size of `T`, and alignment the
size for sizes 1, 2, 4, 8 and 16, else `T`'s (`_Atomic __int128` aligned
to 16, `_Atomic struct { char c[3]; }` to 1; docs/PROFILE.md, *Atomics
and TLS*). The semantics accesses an atomic integer, pointer, `float` or
`double` object with its base's chunk (`atomicScalarOk`, `scalarSize`,
`scalarAlign`, `chunkOf`), and only when the frontend's size is the
base's (C11 6.2.5p27 lets them differ; on this target they do not). Atomic
types are compatible when their bases are (6.2.7p1) and their sizes
agree (`tyCompat`; the size condition is a model requirement, as for
`CompMatch`'s layout, *Type compatibility*). The frontend gives an atomic structure or union that is
incomplete in its unit the size 0, so one of size 0 matches its
completion in another unit (`struct S; _Atomic(struct S) *p;` against
the unit that completes `S`; `tyCompatIn`, `atomic_compat`). Initialising an atomic object is an ordinary store of its
chunk (6.7.9; initialisation is not an atomic operation: a concurrent
access to the object being initialised is a data race, 7.17.2.1p3, as
for `atomic_init`, 7.17.2.2p3). For a `volatile _Atomic` object with
automatic storage duration it is `Step.initVol`'s volatile write, with
the value as an ABI value of the unqualified type (`CType.nonAtomic`;
`atomic_vol_init`). A static one, such as `volatile _Atomic int g = 1;`,
has its initial bytes before the program starts (`InitBlock.objUnit`)
and makes no event, as for any static volatile object (*Volatile*). A parameter of atomic type is bound as an argument
of the unqualified type (6.5.2.2p7: the argument is converted "to the
unqualified version" of the parameter's type; 6.7.3p5 counts `_Atomic`
as a qualifier), so `ArgsOK`, `EnvViolation.callIn`, `CallInShape` and
`OfAbiList` take `incoming.ty.nonAtomic`, and `ExtTypeOK` the unqualified parameter types
of the environment's function, and a call of `int g(_Atomic int x)` with
an `int` is defined, as is a callback into it, also with a `volatile
_Atomic int` parameter (`call_atomic_param`, `ext_atomic_param`,
`callInVol_atomic_param`;
`SemTestsAtomicsFrontend.frontend_atomic_param`). A variadic definition's
named atomic parameters are matched (`ArgsOK`) and laid out before the
variadic arguments (`vaFixed`, psABI §3.5.7) as their unqualified types
too, in `CallStep.internalVa` and `VaCallOut`: `f(1, 5)` for `int
f(_Atomic int n, ...)` is entered with `gp_offset` 8, as for `int n`
(`call_va_atomic_param`, `call_va_atomic_double_out`,
`call_va_atomic_not_out`). A result of atomic
type is passed as its base too (`ToAbiRet` and `OfAbiRet` take
`ret.ty.nonAtomic`; `ext_atomic_ret`, `retOut_atomic`). So an
`_Atomic double` argument or result is an SSE value, as a `double` is
(`atomic_flt_ty`). An atomic floating type is floating for `isFltTy`, as
for `noAbiTy`. *Model
choice:* for the compatibility of function types the atomic parameter
type is kept (`paramsCompat` drops only the other qualifiers, 6.7.6.3p15),
as GCC does: it rejects `int g(_Atomic int); int g(int);` as conflicting
types. Against a function type without a prototype, an atomic parameter
promotes as its base does (`promoChanges`, 6.7.6.3p15): `int g();` is
compatible with `int g(_Atomic int)` but not with `int g(_Atomic
short)`, as GCC has it (`atomic_promo`). *Not modelled:* `__c11_atomic_init`, Clang's `atomic_init`, is a
`relaxed` atomic store to the frontend (`frontend_init_and_loops`), so
its label is an atomic access, although the initialisation is not an
atomic operation (7.17.2.2p3); with one thread the two cannot be told
apart, and milestone 10 has to treat that store as an initialisation.
The frontend promotes an atomic parameter of a K&R definition through
its base: for `int g(x) _Atomic short x; { ... }` it records `_Atomic
int` as the type the caller passes (6.5.2.2p6, 6.9.1p10; its judgement's
`knrPromote`), so a call `g(7)` has its `ArgsOK` (kim-em/lean-c-frontend#143,
fixed in lean-c-frontend 1c6036c; `frontend_knr_atomic_param`; the
pinned frontend before it recorded `_Atomic short`). With the promoted
type recorded, the parameter is converted on entry as its
non-atomic type is (6.9.1p10, 6.5.16.1p2: assignment converts to the
type of the left operand after lvalue conversion, which drops
`_Atomic`): `entryVal` converts an `int` argument to an `_Atomic _Bool`
parameter, so `f(2)` for `int f(b) _Atomic _Bool b;` holds 1
(`knr_atomic_bool_bind`), and `BindParams.consFlt` rounds a `double`
argument for an `_Atomic float` one (`knr_atomic_float_bind`).
*Model choice:* the atomic versions of structures, unions and complex
types have no chunk, so their accesses are stuck, outside the
semantics. So has `_Atomic long double` on the baseline target, whose
`long double` is the 16-byte x87 format. On `x86_64_linux_ldbl64`, where
`long double` has the format of a `double`, an 8-byte `_Atomic long
double` has a binary64 access, as the non-atomic type does there
(`atomic_ldbl64`). Its compound assignment and `++`/`--` are
binary64 read-modify-writes: the frontend gives them the `double`
arithmetic kind with the `long double` computation type, which has the
binary64 format there (`AtomicRMWOpIn`, `atomic_ldbl64_rmw`). Like
`long double`, it has no ABI value
(`noAbiTy` sees through `_Atomic`), so a call or return passing one
across the environment boundary is outside the domain (`atomic_types`,
`stuck_outside`, `SemTestsAtomicsFrontend.frontend_outside`); a call
between the units passes no ABI value, so `int h(_Atomic long double
x)` called as `h(0.0L)` binds `x` to the binary64 value
(`CallStep.internal`, `call_atomic_ldbl64_param`), and a return
between the units (`Step.retInternal`) is the same. So are atomic enumerations
(`_Atomic enum E`, an integer type by 6.2.5p17): `atomicScalarOk` takes
`int`, pointer and floating bases only, as the slice has no enumeration
accesses.

**Lock-freedom.** An atomic node is made only for an object that is
lock-free on the target (`Target.isLockFreeObj`: 1, 2, 4 or 8 bytes,
aligned to its size; 16 bytes is not lock-free on the baseline target,
docs/PROFILE.md); the others, and a load, store, exchange or
compare-exchange whose order is not a constant, are calls of
`libatomic`'s entry points (`__atomic_load`, `__atomic_store`,
`__atomic_exchange`, `__atomic_compare_exchange`, with the size and the
order as arguments; `frontend_invalid_order`), a policy of the pinned
frontend (GCC inlines a lock-free operation with a runtime order as
`seq_cst`). The calls of a runtime-order load and of the generic,
buffer-taking builtins (`__atomic_load`, `__atomic_store`,
`__atomic_exchange`, `__atomic_compare_exchange`) have evaluable
arguments: the semantics sees them as external calls, constrained only
by the contract the environment specification gives them (by default
`Contract.any`: any behaviour the environment may have), not by
`libatomic`'s documented behaviour, which no contract states yet. So
is a lock-free query the frontend does not fold, a call of
`__atomic_is_lock_free` (as `atomic_is_lock_free((A *)0)` lowers for a
three-byte atomic structure type `A`): under `Contract.any` two such
queries on one object may return different answers in one execution,
though 7.17.5.1p3 makes the answer whether that object's operations are
lock-free, a contract gap of the same kind. Those
of the value-taking forms (`__atomic_store_n`, `__atomic_exchange_n`,
`__atomic_compare_exchange_n`) pass a value through a compound literal,
which the semantics evaluates before the call (*Compound literals and
statement expressions*; `frontend_init_and_loops`). The generic builtins are atomic nodes only
when the buffers have the object's type (and are not volatile): with an
`int` object and an `unsigned int` buffer, `__atomic_load(&x, &out, 5)`
is a `libatomic` call although the object is lock-free and the order a
constant, so its behaviour is the external contract's, not
`AtomicStep`'s (a policy of the pinned frontend; `frontend_init_and_loops`). A non-constant order on a fetch of a lock-free
object, a flag operation (`__atomic_test_and_set`, `__atomic_clear`) or
a fence is `seq_cst` instead, an atomic node, as GCC does. An order
expression with side effects, or a volatile one, is still evaluated, and
so is a plain one (a read of a variable), its value discarded: before
a fence, which has no other operand (`seqBefore`), and otherwise
unsequenced with the other operands (`bindUnseq`, `unseqCas`): the read of `p` in `__c11_atomic_fetch_add(&y,
++p, p)` (a Clang builtin) is there, so the semantics sees the unsequenced
read and write, undefined by 6.5p2 (kim-em/lean-c-frontend#152,
fixed in lean-c-frontend 83f9764; `frontend_runtime_order_evaluated`).
The same holds of a non-constant `weak` argument (an operand of the GNU
builtins, not of C17's functions) of a sized compare-exchange
(`__atomic_compare_exchange_n`, and the generic `__atomic_compare_exchange`
on a size of 1, 2, 4, 8 or 16 bytes, `__int128` included, which is not
lock-free on the baseline target: GCC 11 evaluates `w++` and then calls
`__atomic_compare_exchange_16`): the frontend makes the operation strong (which C
allows, 7.17.7.4p5) and evaluates the argument, so in
`__atomic_compare_exchange_n(&x, &e, w++, w, 5, 5)` the read of `w` is there and the call's undefined behaviour
(6.5p2) is seen (kim-em/lean-c-frontend#158, fixed in 83f9764;
`frontend_cas_weak_evaluated`). <a id="c17-63"></a>*No longer more
defined than C17 (6.5p2, 6.5.5p5):* the pinned frontend before 83f9764
dropped a side-effect-free order expression and a plain order read, so
that their undefined behaviour was not seen; since #152 and #158 they are
evaluated, and the item is withdrawn. One case remains as GCC has it:
the generic `__atomic_compare_exchange` on another size (a three-byte
structure) is an unsized `libatomic` call that takes no `weak`, and
the frontend drops that argument, `w++` included, as GCC 11 does
(`Elab.Body`; no update of `w`). On a fetch of
an object that is not lock-free it makes a compare-exchange loop of
`libatomic` calls in a statement expression, which the semantics
evaluates as any other (`frontend_init_and_loops`). The rules check the same
lock-freedom condition (`atomicAccessOf`). The lock-freedom
macros come from the profile through the frontend's predefined macros:
every `__GCC_ATOMIC_*_LOCK_FREE` macro the frontend defines, as GCC
does (`BOOL`, `CHAR`, `CHAR16_T`, `CHAR32_T`, `WCHAR_T`, `SHORT`, `INT`,
`LONG`, `LLONG` and `POINTER`; there is none for `__int128`, whose
16-byte atomics are not lock-free on the baseline target), is 2, and
`__GCC_ATOMIC_TEST_AND_SET_TRUEVAL` 1 (from which `<stdatomic.h>`'s
`ATOMIC_*_LOCK_FREE` come, 7.17.1p3), and `__atomic_always_lock_free(16,
0)` is 0 (`SemTestsAtomicsFrontend.frontend_lock_free_macros`,
`frontend_layout`). The semantics defines no rule for these macros: they
are constants of the source.

**One step per operation.** With one thread an atomic operation is a
single access, and a read-modify-write, an exchange or a successful
compare-exchange is a read and a write in one step with nothing between
them, so it is indivisible (7.17.7.5p2, 7.17.7.3p2, 7.17.7.4p3,
6.5.16.2p3). Each rule reaches the bytes through `Mem.ALoad`,
`Mem.AStore`, `Mem.ARmw` and `Mem.ACasFail`, which carry the order and
are the ordinary `Mem.Load` and `Mem.Store` here (so the value read is
decoded from the memory the step is given, with the same rules for
dead, out-of-bounds, misaligned, read-only and indeterminate cases as
any access: `load_dead_ub`, `store_readonly_ub`). Each `AtomicStep` is
labelled (`AtomicAcc`) with the order (`consume` labelled `acquire`, as
GCC implements it, for the fences too, which 7.17.4.1p2 makes the same;
`labelOrder`), the object's bytes and the values read and written, and
for a compare-exchange the bytes of `*expected` it reads (`casOk`) or
writes (`casFail`), the ordinary accesses that are part of the
operation; `Step.atomic` drops the label. The concurrency milestone is
to refine `Step.atomic` into an interaction with the memory model, and
the wrappers into the memory model's operations, from this label.

**Memory orders.** An order has no effect with one thread: it only
constrains what other threads may observe (5.1.2.4, 7.17.3). An order
that the operation does not allow is undefined (7.17.7.1p2: a store may
not be `consume`, `acquire` or `acq_rel`; 7.17.7.2p2: a load may not be
`release` or `acq_rel`; 7.17.7.4p2: a compare-exchange's failure order
may not be `release` or `acq_rel`, nor stronger than its success order),
a "shall" outside a constraint (4p2), so those rules have an order
premise and there is no step (`load_order_ub`, `store_order_ub`,
`cas_order_ub`). "Stronger" is GCC's rank (`MemOrder.rank`: `relaxed` <
`consume` < `acquire` < `release` < `acq_rel` < `seq_cst`; `casOrdersOk`),
as GCC checks it. *Model choice:* C17 does not say whether `acquire` is
stronger than `release`; under the rank it is not, so `release` success
with `acquire` failure is allowed, as GCC allows it. For a constant
order the frontend rejects these programs at compile time
(`atomic.invalid-order`, `frontend_invalid_order`); a non-constant order
makes a `libatomic` call (or, for the fetches, flag operations and
fences, GCC's `seq_cst`), so the rules' premise is reached only through the AST
directly. A forbidden runtime order therefore bypasses the check: with
a non-constant `order` that evaluates to `memory_order_release`,
`atomic_load_explicit(&x, order)` is undefined (7.17.7.2p2), but the
frontend's ordinary `__atomic_load` call (`frontend_invalid_order`)
returns under `Contract.any` without `AtomicStep`'s order premise. <a id="c17-64"></a>*More defined than C17 (7.17.7.1p2, 7.17.7.2p2, 7.17.7.4p2, 7.17.8.2p2): forbids* treating an atomic operation as unreachable because its runtime order argument is one the operation does not allow, as the frontend's helper call reaches no order check, and likewise for `atomic_flag_clear_explicit(p, order)` with a runtime `memory_order_acquire` on an environment's `atomic_flag`, whose `__atomic_clear` the frontend's `memOrderOf` turns into a `seq_cst` store that `AtomicStep.store` accepts. Exchange and read-modify-write allow every order (7.17.7.3,
7.17.7.5). The fences `atomic_thread_fence` and `atomic_signal_fence`
(7.17.4) are no-ops with every order: there is no other thread and no
signal handler (`fences_noop`); each has its own rule with its order
(`consume` labelled `acquire`), for milestone 10.

**Read-modify-write** (`AtomicRMWNew`): integer operations as compound
assignment computes them (the old value converted to the computation
type, the operation, `intArith`, undefined in its cases, the conversion
back), GCC's nand (`~(old & operand)`, `rmw_nand`), `+ - * /` on `float`
and `double` (`FltArith`, never undefined, F.3; `rmw_double_add`; not
under `#pragma STDC FENV_ACCESS`, which the semantics does not support),
also when the object is an integer and the operand floating (`x += 0.5`
on an `_Atomic int` or `_Atomic _Bool` computes in `double`), the
result converted back as by assignment (6.5.16.2p3: to `_Bool` by
comparison with 0, 6.3.1.2, `fltBack`, as for the non-atomic operator; to another integer by
truncation, undefined out of range, 6.3.1.4p1; `rmw_bool_double`,
`rmw_float_in`). The floating case covers only conversions of the slice
both ways (`AtomicRMWOpIn` requires `FltCompoundInSlice`, as the
non-atomic operator does): a node with a conversion the slice has not is
stuck, outside the semantics, not undefined. `x += 1.0` on an `_Atomic
__int128`, lock-free on a target with 16-byte atomics, is covered, as
the 128-bit integer types convert to and from the floating types
(`IsWideInt`, *Small constructs*; `rmw_float_in`). The operations also include
pointer arithmetic for `p += n` and `p++` on an `_Atomic(T *)`, scaled by
the element size and undefined out of the object as for the non-atomic
operator (6.5.6p8; `rmw_ptr_scaled`, `rmw_ptr_oob_ub`), and the fetch
builtins on a pointer, which compute on the address,
`(T *)((uintptr_t)old ± (uintptr_t)n * size)` (GCC's do not scale, size
1; Clang's do; GCC's `<stdatomic.h>` defines C17's `atomic_fetch_add`
and `atomic_fetch_sub` as GCC's builtins, so on an `_Atomic(T *)` they
move the address by bytes, not elements: *model choice*, following GCC,
where C17 7.17.7.5p3 with 6.5.6 has the element size,
`frontend_pointers`), never undefined from the arithmetic (7.17.7.5p3:
"no undefined results"), with the ordinary conversions: the old pointer's
address is exposed, and the result designates an object only as an
integer-to-pointer conversion of it does (TS 6010; `rmw_ptr_address`).
An indeterminate old value has no conversion, so no step (`rmw_indet_ub`).
A floating read-modify-write of the slice through a nonvolatile lvalue
(a volatile-qualified one is stuck, *Volatile*) has an undefined branch, beside any
normal step, if a result the floating operation permits for the loaded
value (`FltArith`; several for a NaN operand, F.3) has no conversion
back to an integer object other than a `_Bool` (a truncated value out of
range, 6.3.1.4p1; a NaN or an infinity, 4p2); the premises are
`AtomicUBSome.farithBack`'s and `Step.atomicUBSome`'s (`rmw_snan_ub`), as
`RedUB.fcompoundBack` has it for the non-atomic operator; the result of
the operation is not angelic.
The value is the old value for the fetch-then-operate forms and postfix
`++`/`--`, else the new. GCC's `x += p` on an atomic integer
(`intPtrAdd`, as the non-atomic `intPtrAddAssign`) is outside.

**Compare-exchange** (7.17.7.4). It compares the object's value with
`*expected` as `memcmp` would (7.17.7.4p3, and NOTE 1, p4): integers by value,
which on this target is their representation; `float` and `double` by
bit pattern (`-0.0` is not `+0.0`, a NaN is equal to itself when its
bits are; `cas_float_bits`); pointers as `==` compares them
(`Mem.PtrEq`, with its placement constraint). *Model choice:* comparing
pointers by `==`, not by their bytes, does not expose either pointer; an
indeterminate value (or a pointer to a dead object) is not compared, so
the operation is undefined, as any other use of such a value is
(`cas_indet_ub`; *Bytes and the uninitialised-read rule*). A `_Bool`
object and `*expected` are compared and copied as `unsigned char`
(`casChunk`). The comparison is of representations, and a `_Bool` byte
other than 0 or 1 (written through a character pointer) has no `_Bool`
value but is still compared: it differs from 0 and 1, and the failed
exchange overwrites it (`cas_bool_bytes`). No other integer type of this
target has padding bits. A successful
compare-exchange (`casOk`) reads `*expected` (an ordinary read), then
stores `desired` in one atomic access with the success order, and
yields 1 (`cas_success`); its label (`AtomicAcc.casOk`) has both, with
the value read from each: two pointers with the same address and
different provenance (one past the end of an array and the start of the
object after it) compare the same, so the exchange succeeds and the label
keeps both pointers (`cas_ptr_provenance`). *Model choice:* a successful
compare-exchange does not require `*expected` to be modifiable, as GCC's
`__atomic_compare_exchange` writes it only on failure; C17 makes passing
a pointer to non-modifiable storage to the generic function's
non-`const` parameter undefined (7.1.4p1) even on success, but the
frontend's node does not tell the generic function from GCC's builtin,
and the semantics takes the more defined of the two. <a id="c17-65"></a>*More defined than C17 (7.1.4p1): forbids* treating an otherwise valid compare-exchange with a read-only `*expected` that cannot fail as unreachable (a weak one whose spurious failure would write `*expected` stays undefined, `AtomicUBSome.casFailBack`). When an exchange
may also fail (a weak one, 7.17.7.4p5, or a pointer comparison that may
go either way), that failure writes `*expected`. If that write is
undefined, the operation is undefined although its success has a step
(`AtomicUBSome.casFailBack`, `cas_weak_readonly_ub`). A failing one (`casFail`) is
one step too: the atomic read with the failure order, the ordinary,
non-atomic copy of the object's bytes into `*expected`, and the value 0
(`cas_failure`). The copy is of abstract bytes (`Mem.CasWriteBack`; 7.17.7.4p3:
"updates the contents of the memory pointed to by `expected` with that
pointed to by `object`", contents and not a value, and the `memcpy` of
NOTE p4), not the value read re-encoded. An object holding an address as
integer bytes therefore leaves those bytes in `*expected`, and they keep
the provenance that a later read of them can find
(`cas_ptr_writeback_bytes`). A failed exchange does not store `desired`,
but it uses it: the missing value of a call that reached the `}` of a
non-`void` function is undefined on either outcome (6.9.1p12;
`cas_void_desired_ub`; on success `Mem.encode` has no bytes for it, as
for a store or an exchange). *Model choice:* the operands are not
otherwise checked as a call's arguments would be (`Step.Passable`: an
indeterminate value, a dangling pointer). The value forms of the nodes
are those of `=` on an `_Atomic` object, which copies an indeterminate
value as any assignment does, of GCC's `__atomic_*_n` and Clang's
`__c11_atomic_*` builtins, and so of C17's by-value functions where a
header maps them to those builtins (C17 makes such an argument
undefined); the semantics takes the more defined reading for all of them
(`cas_indet_desired`). GCC's buffer forms (`__atomic_store(&x, &v, o)`,
`__atomic_exchange`, `__atomic_compare_exchange`, whose operand is the
buffer `*v`, which GCC copies), which GCC's `<stdatomic.h>` maps C17's
generic functions to, are nodes of their own since lean-c-frontend
1c6036c (`buffer`, kim-em/lean-c-frontend#154; `frontend_buffer_forms`)
and have no rule yet (*Buffer and write-back forms*). <a id="c17-66"></a>*More defined than C17 (7.1.4p1, 6.3.2.1p2): forbids* treating a value operand of C17's by-value atomic functions (the value stored or exchanged, a compare-exchange's `desired`) whose evaluation or passing is undefined (an indeterminate value where 6.3.2.1p2 applies, a dangling pointer) as unreachable (an unspecified value, such as a byte read through `unsigned char *` from uninitialised allocated storage, is a valid operand and not this case); the pointers to `object` and `expected` must still resolve to live storage (`Mem.AStore`). The label (`AtomicAcc.casFail`) carries the three
accesses, in the order the rule makes them: the atomic read of the
object, the plain read of `*expected` with its value, and the plain
write of `*expected` (`AtomicAcc.casOk`, the label of an ordinary
success, has the plain read between the atomic read and write; C17
does not order the two reads, nor can one thread observe it; a success
with write-back, `casOkWB`, has `casOk`'s label too, so its write of
`*expected` is not in the label, [#348](https://github.com/kim-em/lean-verified-c-compiler/issues/348)), so
milestone 10 can treat the write as the separate, non-atomic access it
is. *Model choice:* the write-back is in the same step as the read, so
no other evaluation in the full expression comes between them; the
operation is a function call in C (7.17.1), whose body is not
interleaved with the caller's evaluations (6.5.2.2p10, 5.1.2.3p3). A strong compare-exchange
fails only if the values differ (`cas_strong_no_spurious`); a weak one
may fail whatever the comparison gives (7.17.7.4p5, `cas_weak_spurious`).
A compare-exchange on an object defined `const` is undefined even when it
would fail (`Mem.WritableAt`, `cas_readonly_ub`): the operation is a
read-modify-write of the object (7.17.7.4p3, 6.7.3p6), and on x86-64 a
`lock cmpxchg` writes its destination whatever the comparison gives.
The failure's write-back into `*expected` checks the writability of the
block, as every store does (*Writability*). So do the atomic store, the
exchange, the read-modify-writes and a successful compare-exchange on
the object: a `const` member of a non-`const` structure reached through
a cast (`__c11_atomic_store((_Atomic int *)&s.x, 1, 5)` for `struct S {
const _Atomic int x; } s;`, undefined by 6.7.3p6) is not detected, as
it is not for an ordinary store, and such structures are outside the
intake (`Slice.memberOk`) until the semantics tracks `const` per
member. <a id="c17-67"></a>*More defined than C17 (6.7.3p6): forbids* assuming that a `const` atomic member keeps its value across an atomic operation through a pointer to it, as for an ordinary `const` member (*Writability*).

**Sequencing.** *Model choice:* an atomic operation is sequenced like a
call. Its operands are unsequenced with each other (`NoConflict`, as a
call's arguments, 6.5.2.2p10; `store_conflict_ub`), their accesses are
settled as a call's when the operation yields its value
(`Footprint.settleCall`), so the implicit read of a compound assignment
whose right operand it is does not conflict with them
(`CompoundNoConflict`; `atomic_call_compound_ok`). Its value fills its
place as a call's return does (`PlugRet` in `Step.atomic` and
`Step.atomicVol`, as `Step.retInternal`), so the first operand of a
sequenced operator around it is settled by it too: `i += (i = 1,
atomic_load(&x))` is defined (`atomic_comma_before_call_ok`,
`atomicVol_comma_before_call`), with the atomic node written directly
(`__c11_atomic_load`, `__atomic_load_n`). Through GCC 11's
`<stdatomic.h>`, whose `atomic_load` is a statement expression around
the node (*Outside, and why*), it is not: around a value-form node
(`({ __atomic_load_n(&x, 5); })`), the statement expression's value
fills its place by `Plug` (`Step.stmtExprVal`), not `PlugRet`, so the
write to `i` is not settled as by a call and `CompoundNoConflict` makes
the update undefined (*Known imprecisions*); the header's own
`atomic_load(&x)` on a lock-free object with a constant order now
elaborates to the buffer form (`atomicLoad ... true`), which has no
rule, so through the header the program is stuck before that point
(*Buffer and write-back forms*). As for a call, no
atomic operation runs while a read-modify-write is in progress
(`RExpr.rmwOpen`; *Deferred stores and early reads*). The operation's own
accesses are not in the value's footprint, so they never conflict with
the rest of the full expression. For the generic functions this is
6.5.2.2p10 (they are generic functions, 7.17.1). For the operators on
`_Atomic` objects, which the frontend's nodes do not distinguish from the
functions, it is more defined than C17, where `x = x++` on an `_Atomic
int` is as unsequenced as on an `int` (6.5p2); the semantics gives it a
meaning, which the compiler must then implement (it is a restriction on
the compiler only). <a id="c17-68"></a>*More defined than C17 (6.5p2): forbids* treating an unsequenced update of an `_Atomic` object by an operator, with another access to it, as undefined (`x = x++`). This describes the atomic node, not always the whole
source builtin. With a constant order and a buffer of the object's type,
the pinned frontend lowers a generic builtin such as
`__atomic_load(&x, (x = 1, &out), 0)` to `*(x = 1, &out) = load(x)`, one
assignment whose operands are unsequenced, with the load a buffer form
(`buffer`; `frontend_buffer_sequencing`). The buffer forms have no rule
yet (*Buffer and write-back forms*), so the semantics gives this program
no meaning; GCC's builtins are not C17 functions, and GCC 11 reads 0
here. A rule for them has to choose whether the load may read `x` after
`x = 1`, as the value forms' footprint rule would allow.

**Undefined behaviour.** `Step.atomicUB` makes an `AtomicRedex` with no
`AtomicStep` undefined: an order the operation does not allow, an access
that is undefined, an arithmetic result that is (`step_atomicUB`).
`Step.atomicUBSome` makes one undefined also when it has a step, if one
of its permitted results is undefined (`AtomicUBSome`: a floating
read-modify-write whose result may not convert back, `rmw_snan_ub`; a
compare-exchange whose possible failure's write-back is undefined,
`cas_weak_readonly_ub`), as `Step.exprUBSome` does for `RedUB`. A
floating update whose permitted results all convert back is not one
(`rmw_one_no_ubsome`). As
for `RedUB.placed` and `Step.volUB`, this holds also once more addresses
are revealed (`Mem.RevealMore`): the placement is the implementation's,
so an `_Atomic _Bool` read of a pointer's low byte, 0 or 1 for some
placements and 2 for others, is undefined (`atomic_placement_ub`). An
atomic node the semantics does not cover (`AtomicNodeIn` false) is not
an `AtomicRedex`, so it is stuck, outside the semantics, not undefined.

**Volatile.** A volatile atomic load or store is one access that is both
atomic and volatile: `Step.atomicVol` makes it, with the atomic access
(`AtomicStep`) and `Step.vol`'s event (`AtomicVolStep`: the address,
revealed, and the value as an ABI value), recorded as `Step.vol` records
its events (`atomic_vol_load`, `step_atomicVol`), and `Step.atomic`
excludes it, so it has no step without the event
(`atomic_vol_not_silent`, `atomic_vol_store_not_silent`); with no step it is
undefined (`Step.atomicVolUB`, `step_atomicVolUB`). A volatile atomic
exchange is one step too, with one event that carries the value read and
the value written (`Event.volRMW`, `AtomicVolStep.exchange`): the
operation is one indivisible access (7.17.7.3), which GCC emits as one
locked `xchg`, so no other event can come between its read and its
write. This is the form the pinned frontend gives
`__atomic_test_and_set` through a `void *` (`tas_void_steps`; through
`&x` on a non-volatile object it is the plain exchange,
`tas_plain_steps`, with the same value and store). An indeterminate old
byte has no ABI value (`VolAbi`), so the volatile exchange of one is
undefined, where main's silent exchange stored 1: a deliberate loss
against main, kept out by `slice.atomic` and a blocker on lifting it
(#387, with #281's N1). The target relation
(`Target.Abi.AccsMatch`) has no case for `Event.volRMW` yet: the intake
refuses every atomic operation (`slice.atomic`). *Model choice:* the
volatile atomic operations with a step are the load, the store and the
exchange. Every other read-modify-write of a volatile object is outside
(stuck), and so is a compare-exchange whose object or `*expected` is
volatile (`atomicAccessNV`). For a
compare-exchange the volatile accesses depend on the outcome. If the
object is volatile, success reads and writes it and failure only reads
it. If `*expected` is volatile, success reads it once and failure reads
it and writes it. *Multi-event steps* (`State.emit`) now give such a
step its events in order; using them for these operations is a
follow-up. A compare-exchange's read of `*expected` through a
non-volatile lvalue of an object defined `volatile` is undefined
(6.7.3p6), as an ordinary access is (`RedUB.volObj`, *Volatile
accesses*): `expected` is a `C *` (7.17.7.4p1), and
`AtomicUBSome.volExpected` judges its bytes by `VolTouch`
(`atomic_vol_expected_ub`, with `atomic_plain_expected_not_touch` for the
same object operand and a plain `expected`). *Model choice:* the object
operand is not judged so. The generic functions take it as a `volatile A
*` (7.17.7), so `atomic_load((_Atomic int *)(void *)&v)` for `volatile
_Atomic int v` accesses `v` through a volatile lvalue, which is defined,
and the nodes do not tell them from the operators on an `_Atomic`
lvalue, `*(_Atomic int *)(void *)&v`, which C17 makes undefined. A store
could be told apart (an assignment's `atomicStore` has the value's type,
`__c11_atomic_store`'s `void`), but a load and the read-modify-writes
cannot, and the object operand is left unjudged for all of them alike,
by choice, rather than for the stores alone. The
semantics gives both the step of a non-volatile atomic access, with no
volatile event: more defined than C17 for the operator, and without the
volatile access the function makes. No program the intake accepts
reaches either: the frontend's profile rejects atomic types and
operations (reject tests `tests/intake/reject/atomic-cast-away-volatile.c`, the operator, and `atomic-call-cast-away-volatile.c`, the generic function). <a id="c17-8"></a>*More defined than C17 (6.7.3p6): forbids* treating an atomic access through a non-volatile `_Atomic` lvalue of a volatile object as unreachable (the semantics gives it a non-volatile atomic step). *Less defined than C17 (7.17.7, 6.7.3p6): kept out by* `profile.atomics` (the frontend's profile; tests/intake/reject/atomic-call-cast-away-volatile.c): the generic function's volatile access of its object, `atomic_load((_Atomic int *)(void *)&v)`, has no volatile event.

**Outside, and why.** Atomic structures, unions, enumerations and
complex types, and `long double` on the baseline target (no chunk); objects that are not lock-free and
the loads, stores, exchanges and compare-exchanges with a non-constant
order (`libatomic` calls: those with evaluable arguments reach the
environment under its contract, `Contract.any` by default, as no
contract states `libatomic`'s behaviour; the others pass a value
through a compound literal first, *Lock-freedom*); `intPtrAdd`;
floating read-modify-writes under `FENV_ACCESS`; the volatile operations
above. Two source forms reach the atomic rules only through another
construct, which the frontend wraps the operation in
(`SemTestsAtomicsFrontend.frontend_wrapped`):
`__sync_bool_compare_and_swap` and `__sync_val_compare_and_swap` pass
the expected value as a compound literal (`compoundLit`), and GCC's
`<stdatomic.h>` defines the generic functions with a pointer argument
(`atomic_load`, `atomic_store`, `atomic_exchange`,
`atomic_compare_exchange_strong` and `_weak`, and their `_explicit`
forms, and `atomic_init`, which GCC 11's header defines through
`atomic_store_explicit` with `memory_order_relaxed`; Clang's
`__c11_atomic_init`, written directly, is the relaxed store of *Types*)
as statement expressions (`stmtExpr`) around the generic
builtins. So is `kill_dependency` (7.17.3.1), which GCC 11's header
defines as a statement expression that evaluates its operand into a
temporary and yields it, evaluating `i++` once (`frontend_wrapped`).
The semantics has rules for both constructs (*Compound literals and
statement expressions*), so these forms are evaluated through them;
the intake refuses both, as it does atomics. In
`__sync_val_compare_and_swap(&x, 0, 1)` the compound literal is the
node's `expected` lvalue itself and the result a read of its object
after the node, and the node is the write-back form (`writeBack`,
lean-c-frontend 88eb88a; `frontend_sync_cas_literal`), which writes the
old value back on success too, as GCC's builtin returns the old value
(the frontend before it gave the value form, which on success yields the
`expected` operand: a pointer of other provenance that compares equal,
`cas_ptr_provenance`, would have been yielded in place of the object's).
The write-back form has rules (`AtomicStep.casOkWB`, *Buffer and
write-back forms*); `__sync_bool_compare_and_swap` is the value form. No test
runs that whole sequence of steps; it is that of the two sets of rules,
each tested on its own. The generic `__atomic_load`
and friends are the buffer forms (on those conditions; otherwise
`libatomic` calls). `__atomic_test_and_set` and
`__atomic_clear` access their object through an `unsigned char` lvalue
that keeps the object's `volatile` qualifier, and is volatile also on an
`atomic_flag` or through a `void *` (kim-em/lean-c-frontend#144 and
#177, fixed in lean-c-frontend 83f9764 and 88eb88a; `frontend_flags`):
`__atomic_clear` on a volatile flag is a volatile atomic store with its
event, and `__atomic_test_and_set` a volatile exchange with its one
read-modify-write event (*Volatile*). Three more gaps of the frontend before 83f9764 are fixed
there and pinned by tests: GCC's fetch builtins on a pointer convert
their operand to `size_t` directly, where they went through `(long)(T
*)n`, undefined for a negative `n` (6.3.2.3p6;
kim-em/lean-c-frontend#146, `frontend_pointers`); a folded
`__atomic_is_lock_free` (and so `atomic_is_lock_free`) evaluates a
pointer argument with side effects where GCC does, as `((void)p, 1)`
(kim-em/lean-c-frontend#147, `frontend_lock_free_eval`); and
`__atomic_clear` on an `atomic_flag` takes the order `consume`, which
C17 allows for `atomic_flag_clear_explicit` (7.17.8.2p2), as a `seq_cst`
store with a warning, as GCC does (kim-em/lean-c-frontend#149,
`frontend_flags`). A plain,
non-constant order selected as `seq_cst` is evaluated
(kim-em/lean-c-frontend#152, `frontend_runtime_order_evaluated`;
*Lock-freedom*). GCC's
`atomic_flag` is an atomic structure (`_Atomic struct { _Bool __val; }`
on this target, where `__GCC_ATOMIC_TEST_AND_SET_TRUEVAL` is 1), so an `atomic_flag` object has no size (`objSize`) and is
outside (7.17.8), although the flag builtins on a `_Bool` or `unsigned
char` reach the rules. So is an `atomic_flag` the environment defines
(`extern atomic_flag g;`): `__atomic_test_and_set(&g, o)` and
`__atomic_clear(&g, o)` are lowered to a `volatile unsigned char`
exchange and store (kim-em/lean-c-frontend#177; `frontend_flags`), but using `g` asks its declared type to have a size
(`Linked.WF.objTypes`, `DeclTypeOK`), so the program does not link
(`atomic_flag_decl_not_ok`).
None of this is reachable from the compiler yet, by two checks. The
driver's frontend profile has no atomics (`frontendProfile`:
`__STDC_NO_ATOMICS__`, and every use of `_Atomic` or an atomic builtin is
refused during elaboration, before the slice check). The AST intake (`Slice.check`) refuses
`_Atomic` types and every atomic node (`slice.atomic`), but not a
builtin the frontend has folded away: in the frontend's default profile,
`__atomic_is_lock_free(4, (++side, &x))` on a plain `int x` becomes
`((void)(++side, &x), 1)`, which evaluates `++side` (#147, fixed in
lean-c-frontend 83f9764), and `check` accepts the result
(`tests/lean/IntakeTests.lean`). The fold still drops an argument
without side effects, and one GCC does not evaluate (`p++`, a call,
`lockFreeEvaluated`), so it also drops undefined behaviour:
`atomic_is_lock_free((1 / n, &x))` on a lock-free atomic `x` returns
true for `n == 0`, where evaluating the argument is undefined
(6.5.5p5). <a id="c17-69"></a>*More defined than C17 (6.5.5p5, 7.1.4p1): forbids* treating a folded lock-free query as undefined on the basis of its dropped argument's evaluation (the AST semantics never sees it), apart from the wrong result when a dropped argument, one GCC does not evaluate either, has defined side effects. *Less defined than C17 for the library form `atomic_is_lock_free` (6.5.2.2p4, 7.17.5.1; 7.1.4p1 evaluates the argument exactly once), where the fold drops an argument GCC does not evaluate either (a call: `__atomic_is_lock_free(4, f())` folds to true without calling `f`, in GCC 11.5 and in the frontend): kept out by* `profile.atomics` (tests/intake/reject/atomic-lock-free.c: the error is recorded during elaboration, before the fold, and the driver rejects the elaboration's result), for the compiler's programs. A client of the AST intake alone does
not get that refusal.

## Thread-local storage (`Tls.lean`, `Linked.WF`, `EnvOp.threadStart`)

An object declared with `_Thread_local` (or `thread_local`, in C17 a
macro for `_Thread_local` from `<threads.h>` (7.26.1p3) and a keyword
only from C23; GNU `__thread`, which GCC treats alike in C) has **thread storage duration**
(C11 6.2.4p4): "Its lifetime is the entire execution of the thread for
which it is created, and its stored value is initialized when the thread
is started. There is a distinct object per thread, and use of the
declared name in an expression refers to the object associated with the
thread evaluating the expression." The frontend records it on the object
(`GlobalVar.threadLocal`), at file scope and for a block-scope `static`
or `extern` declaration (6.7.1p3; a block-scope `static _Thread_local`
object is lifted to a global of no linkage, its unit's own, as any
block-scope `static`, `tls_block_static_distinct`), and diagnoses the
constraints within one unit: declarations that disagree
(`decl.thread-local-mismatch`), a block-scope one without `static` or
`extern` (`decl.thread-local-block`), and the address of a thread-local
object in a static initialiser (`frontend_tls_constraints`).
A thread-local object cannot have a variable length array type
(6.7.6.2p2), but it may have another variably modified type: a
block-scope `static _Thread_local int (*p)[n];` is valid C17, and the
frontend accepts it, emitting a `vlaBound` for `n` and a `vmStatic` for
`p`. Both step (`Step.vlaBoundS` saves the bound in the activation's
hidden bound object, `Step.vmStaticS` does nothing at run time; *Variable
length arrays and `alloca`*), and `p` is the evaluating thread's
instance, as for any thread-local object, so the source semantics
models the declaration. The compiler's intake refuses it, as it refuses
every variably modified type (`frontend_tls_vm_static`).

**One thread, for now.** The semantics is single-threaded until the
concurrency milestone: every step is the main thread's, the thread that
runs `main` and every call into the units. Thread storage is specified so
that a multi-threaded semantics extends it without changing it (a model
choice; `Tls.lean`):

* **Instances.** Each thread has its own instance of every thread-local
  object, a block (`TlsMap`: for the startup block of a thread-local
  symbol, the block of the thread's instance).
* **The main thread's instances** are the symbols' startup blocks
  (`Linked.mainTls`). The main thread starts at program startup, so its
  instances are initialised as the static objects are, before any code
  runs (5.1.2p1, 6.7.9p10; the frontend gives a thread-local object a
  `GlobalInit` exactly as a static one): `InitMem` gives each its block holding its initialiser
  (`InitBlock`), and each is an instance for the thread started at time 0
  (`main_instances`, `main_instance_init`). A file-scope
  `_Thread_local int x;` without an initialiser is a definition by
  GCC's convention, not by C17's rule: 6.9.2p2 makes a tentative
  definition only of a declaration with no storage-class specifier or
  with `static`, and `_Thread_local` is one (GCC places `x` in `.tbss`,
  and the pinned frontend gives it no `GlobalInit`, as for a tentative
  definition). Its value zero is then C17's: 6.7.9p10 initialises an
  object of thread storage duration with no initialiser to zero. <a id="c17-70"></a>*More defined than C17 (6.9.2p2, 6.9p5): forbids* treating a use of a bare file-scope `_Thread_local` object with no other definition as unreachable for lack of an external definition (the intake refuses thread-local objects today, `intake_refuses_tls`, so no compiled program pays it). So
  the startup state (*The startup state*) includes the main thread's
  instances, and nothing else in it changes.
* **Fresh instances.** A thread started later, at logical time `t`, gets
  new blocks (`TlsInstance L m₀ b t blk`): each a copy of the object's
  block `b` in the startup memory `m₀` as it was at startup, so of the
  object's one definition (6.9p5), whoever defines it: its size,
  alignment, writability and owner, and its initial bytes (the image of
  `.tdata`/`.tbss`, not the current value of another thread's instance,
  6.2.4p4 "initialized when the thread is started"); alive from `t`
  (`fresh_instance_init`). For an object the environment defines, that
  fixes the bytes its definition gives and the size it chose once for an
  array declared without a length (`extern _Thread_local int a[];`), so
  every thread's instance has the same layout and initial value as the
  main thread's. `Mem.allocTls` is the function that allocates one, for
  a thread-local object a unit defines (`none` for any other symbol,
  `allocTls_not_tls`): the next block, born now (`m.clock`, never a
  later time), with the contents `Linked.tlsBlockOf` gives (the same
  `InitBlock` as the startup block); the next block advances, so
  successive allocations are distinct blocks and keep the earlier ones,
  and the clock does not (`allocTls_instance`, `allocTls_fresh`,
  `allocTls_twice`). `Mem.threadStart` is a thread's start, the function
  a multi-threaded semantics calls: at time `t = m.clock` it allocates an
  instance of every thread-local object the units define, all born at
  `t`, then advances the clock once, and gives the thread's start time
  and its instance map (`threadStart_LV`, `threadStart_after_change`:
  the instances hold the initial bytes even after the main thread's
  instance changed). `ThreadStart L m m' t τ` is the relational form a
  semantics steps by: see `ThreadStart` (`threadStart_placed`,
  `threadStart_huge_none`, `threadStart_room_beyond`,
  `threadStart_tick_used`, `threadStart_cursor_used`). The new instances are unshared
  and unrevealed, also those of objects with external linkage
  (`threadStart_exported_unshared`), although foreign code on the new
  thread may name such an object by its symbol: the environment reaches
  only shared blocks (`Mem.EnvOps`), so before the concurrency milestone
  lets the environment start a thread it must share a new thread's
  instances of the exported objects at its start, as `InitMem` shares
  the main thread's (`ExportReach.sym`). An instance of an object the environment defines holds
  the environment's bytes, as at startup, and is the environment's to
  allocate.
* **Designation.** A name designates the instance of the thread
  evaluating it (`Linked.resolveIn L inst u name`: the thread's instance
  for a thread-local symbol, the symbol's block for any other;
  `resolveIn_other_thread`). For the main thread that is the symbol's
  block (`Linked.resolveIn_main`), which `Red.globalVar` gives
  (`Linked.resolve`), so the existing rule already designates the main
  thread's instance (`tls_var_main_instance`,
  `tls_var_only_main_instance`, `tls_read_main_instance`), and `&x` is a
  pointer to it (`Red.addrOf`, 6.5.3.2p3). **Deferred to the
  concurrency PR (milestone 10), by the coordinator's decision on this
  slice (the concurrency design asks that a thread-local name resolve
  through a per-thread instance map, not the global symbol-to-block
  table; doing it now would change `Red.globalVar` and the compiler's
  proofs that use it, with only one thread to test it on):** that PR adds the evaluating thread's
  instance map to `Act` and replaces `L.resolve` in `Red.globalVar` by
  `L.resolveIn` with that map, so that a thread-local name no longer goes
  through the global symbol-to-block table; until then the two agree on
  the main thread by `Linked.resolveIn_main`, which pins the
  single-threaded meaning the swap must keep. A pointer to an instance is an ordinary
  pointer, and an access through it an ordinary access while the
  instance lives, from any thread: accessing another thread's instance
  is implementation-defined (6.2.4p4), and with GCC and glibc it is an
  ordinary memory access (each thread's TLS block is ordinary memory in
  the process's address space). Nothing in the semantics refuses it
  (blocks carry no thread), so the concurrent semantics needs no change
  for it.
* **Lifetime.** An instance lives as long as its thread (`TlsExit L t`:
  the end of the thread started at time `t > 0` ends exactly its
  instances' lifetimes, the units' blocks born at `t` after startup, so
  the static objects, the environment's blocks and other threads'
  instances live on; all at the one moment the thread ends, whatever the
  order they are listed in, `TlsKill`; and the clock then advances once,
  past the thread's end, so a later access through a pointer to one is
  undefined, 6.2.4p2; `tls_exit_dead`, `tls_exit_det`,
  `tls_exit_keeps_static`, `tls_exit_not_main`, `tls_exit_needs_alive`,
  and from `Mem.threadStart` to the end, `mV2_exitBlock`,
  `threadStart_exit`). `TlsExit` is a memory helper, not a thread rule:
  the memory does not record which times were thread starts, so the
  multi-threaded semantics, which records each thread, must apply it
  only to a live thread that `ThreadStart` started at `t` (at any
  other time it would kill what the units allocated then, and a thread
  with no instances could end repeatedly). Both helpers cover the units'
  own thread-local objects: for one the environment defines,
  `Mem.threadStart` allocates nothing and maps nothing
  (`threadStart_foreign`), its instances being the environment's, so the
  concurrency milestone must put their instance map and their lifetime
  in the environment's contract before the environment may start a
  thread. The main thread ends only with the process (`exit`,
  or returning from `main`, which is calling `exit`, 5.1.2.2.3), so its
  instances, like the static objects, never die: returning from `main`
  frees only `main`'s blocks (`main_return_keeps_tls`; and with an
  automatic object of `main` alive, it dies and `x` still reads its
  value, `main_return_frees_local_keeps_tls`), and they stay alive while
  the `atexit` handlers run (glibc never frees the main thread's static
  TLS block): a registered `void` handler called by `exit` reads what
  `main` stored (`atexit_reads_main_tls`, closed, step by step: the
store, the return calling `exit`, the callback and the read are each
shown, and the registration enters as the trace; a run composed from
`closedInit` is left to the executable stepper). `TlsExit` is not used by the single-threaded semantics.
  The one way C17 has to end the main thread before the process,
  `thrd_exit` (or `pthread_exit`) called on the only thread, is not
  modelled: the process then terminates as if by `exit` only after the
  last thread has terminated (7.26.5.5p5), so the `atexit` handlers run
  with the main thread's instances already dead (6.2.4p4). The semantics
  refuses it as it refuses a thread start: the environment ending the
  main thread is an operation, `EnvOp.threadExit`, in the response to
  that call, and a contract violation (`Mem.EnvBadOps.threadExit`,
  `thread_exit_envWrong`; *Restrictions*, 16).

Nothing about thread storage is undefined in the single-threaded
semantics that is not undefined for a static object: the undefined
behaviour of 6.2.4p2 for another thread's instance after that thread
ended needs a second thread. Thread-local objects are read-only when
`const`, aligned, sized, initialised and accessed exactly as static ones.
GCC's `tls_model` attribute (`GlobalVar.tlsModel`) is a code-generation
choice with no meaning in the semantics, which ignores it.

**Linking** (`Linked.WF`). Two conditions, both translation failures,
so a set of units violating either has no semantics:

* `tlsAgree`: every declaration of an object agrees on whether it is
  thread-local. C11 6.7.1p3 is a constraint ("If `_Thread_local` appears
  in any declaration of an object, it shall be present in every
  declaration of that object"), and the declarations of an object with
  external linkage in different units declare one object (6.2.2p2). ELF
  agrees: a symbol is `STT_TLS` or not, and GNU `ld` refuses a TLS
  definition against a non-TLS reference, a non-TLS definition against
  a TLS reference, and two references that disagree ("TLS reference in
  g.o mismatches non-TLS reference in h.o"; GCC 11.5 and binutils run as
  black boxes, also against a shared library's definition;
  `tls_mismatch_unlinkable`, `tls_refs_mismatch_unlinkable`,
  `tls_agree_ok`). The check covers every declaration of a symbol of the
  program, used or not, as 6.7.1p3 does; `ld` sees only the declarations
  the units use, so the semantics refuses slightly more (an unused
  declaration of `int x` in one unit against a thread-local `x` in
  another), which no conforming program has. A symbol that no unit
  defines or uses is not a symbol of the program (*Linking*, *Unused
  declarations*), and its declarations are not compared, as they are not
  compared for type compatibility either (6.2.7p2): two units that only
  declare `x`, one thread-local and one not, and never use it link,
  although 6.7.1p3 is violated. The violation has no effect on any
  execution (no block, no reference, nothing `ld` sees), so accepting it
  only accepts more programs, as with unused incompatible declarations.
* `tlsNoAddr`: no static initialiser takes the address of a thread-local
  object. An address constant designates an object of static storage
  duration (6.6p9), and every initialiser of an object of static or
  thread storage duration consists of constant expressions or string
  literals (6.7.9p4, a constraint: "All the expressions in an
  initializer for an object that has static or thread storage duration
  shall be constant expressions or string literals"), so `int *p = &t;` and `_Thread_local int *q =
  &t;` are not C17 constant expressions (6.6p10 lets an implementation
  accept more, and the modelled toolchain cannot: GCC reports
  "initializer element is not constant", and no ELF relocation gives the
  address of a thread's instance), while
  `_Thread_local int *q = &g;` for a static `g` is an address constant
  and links (`tls_addr_const_unlinkable`, with the relocation in the
  flattened form only and refused by that condition alone,
  `LP_wf_but_noAddr`; `tls_init_static_addr_ok`).
* `tlsNoRef`: nor does the typed form of a static initialiser name a
  thread-local object anywhere (`staticInitRefs`), by the unit's own
  declaration of the name: neither an arithmetic constant expression
  nor an address constant may designate one (6.6p7, p9; the operand of
  a `sizeof` whose type is not a variable length array type, or of
  `_Alignof`, is not evaluated (6.5.3.4p2), and the frontend folds it;
  a thread-local object never has a variable length array type,
  6.7.6.2p2, and a `sizeof` of such a type, which is evaluated, is no
  constant expression:
  `int n = sizeof t;` links and does not make `t` a symbol,
  `frontend_sizeof_tls_links`). The walk covers arrays, structures and
  unions (`tls_nested_ref_unlinkable`, each correctly sized and refused
  by that condition alone: `lArr_wf_but_noRef`, `lStr_wf_but_noRef`,
  `lUni_wf_but_noRef`). The condition is on the
  frontend's folded initialiser, not on every name the source writes:
  `int *p = 1 ? &g : &t;` for a static `g` is the address constant `&g`
  (6.6p7; the unselected arm is not evaluated, 6.5.15p4), which GCC and
  Clang accept in strict C17, and the frontend drops the arm `&t`, so it
  links (`frontend_unselected_tls_links`).
  The flattened form alone cannot tell: a `Linked` program may give
  `_Bool b = (_Bool)&t;` an integer as its flattened form, with no
  relocation for `tlsNoAddr` to see, and with nothing else using `t` it
  is not even a symbol of the program (`tls_typed_ref_unlinkable`, with
  `t` only declared; every other condition holds of that program,
  `LB_wf_but_noRef`). Neither `&t` nor `(_Bool)&t` is a C17 constant
  expression, though 6.6p10 lets an implementation accept more forms.
  The modelled toolchain cannot accept `int *p = &t;` (ELF has no static
  relocation that gives a thread's instance's address). It does accept
  `(_Bool)&t`: GCC 11 and Clang take it as an extension and fold it to
  `1`. Refusing that one is a subset choice, made by the pinned frontend
  and by `Linked.WF`.

An object the units declare `extern _Thread_local` and no unit defines
belongs to the environment, as any external object (`InitBlock.objEnv`).
The environment's definition of it is thread-local too, since `ld`
refuses anything else; the semantics has no foreign declarations to
compare, and assumes (a model choice) the link that produced the program
succeeded. The driver's link check (`Driver.CLinkCheck.wfCore`) is
stricter than `Linked.WF`: it refuses every thread-local object the
program uses (a symbol of it), as the compiler's intake does
(`slice.global`, `intake_refuses_tls`), until the compiler slice; an
unused thread-local declaration links (`unused_tls_decl_links`). It
checks `tlsNoRef` as stated, unit by unit (`Driver.CLinkCheck.noTlsRef`,
which collects the unit's thread-local names once and skips the
initialisers when there are none), so `_Bool b = (_Bool)&t;` is refused
even though `t` is not a symbol (`typed_tls_ref_refused`), with a
diagnosis naming the initialised object and `t`
(`Driver.CLinkCheck.problem`, `tlsRefOf`).

**The environment boundary.** Foreign code accesses a thread-local
object of the units through its exported symbol (with `__tls_get_addr`,
or `%fs`-relative code in the initial-exec and local-exec models) or
through a pointer it was given. On the main thread, the only one, that
is the main thread's instance: an exported thread-local object is
shared, exposed and revealed at startup as any exported object
(`ExportReach.sym`; `exported_tls_shared`), and the environment reads and
writes it with its ordinary operations (`EnvOp.read`, `EnvOp.write`),
during a call as before. The instance's address is the main thread's: in
the loaded image it is inside the static TLS block that the loader places
next to the thread control block, not at a link-time address. The
semantics chooses it at run time and asserts nothing more about it:
an exported instance's address is revealed at startup (`InitMem`), as
any shared object's; an instance not shared at startup is revealed
lazily, when its address is first observed. Neither is a link-time
symbol value.
So the instances must not be pinned to link-time addresses: the bridge's
pinned placements (`Main.pin`, `Main.pins`, *Restrictions*, 9) are for
static objects, and when the compiler slice comes a thread-local
symbol's block is left out of them (its symbol's value is an offset in
the TLS segment, not an address), its address revealed lazily as any
unrevealed block's, or taken from the thread pointer. A foreign object's
startup bytes never hold a pointer to a thread-local object (`EnvBytes`,
`env_startup_no_tls_ptr`, and for a thread-local object the environment
defines, `env_startup_no_env_tls_ptr`): no static initialiser, foreign or ours, can
produce one (an address constant designates an object of static storage
duration, 6.6p9, 6.7.9p4, and no relocation gives an instance's
address), and the bytes of a pointer to the ordinary exported `g` are
admitted as before. The condition is on the symbols: a block of the
environment's own storage that no symbol names (`EnvStatic`) is not
classified by storage duration, so a startup pointer to one is admitted
whatever it is in the foreign component (a foreign thread-local object
no unit names is outside what the semantics distinguishes; as above, no
static initialiser can produce such a pointer either). It is also on the pointer, with its
provenance, that a relocation gives: integer bytes stay admitted
whatever their value, and if a foreign object's startup bytes happen to
equal the run-time address of an exported instance (exposed at startup),
an integer-to-pointer conversion of them may designate it
(`Mem.IntToPtr`), as for any exposed object (`env_startup_tls_addr_int`). Such bytes can come from a
static initialiser: 6.6p9 allows an integer constant cast to a pointer
type in an address constant, and GCC and Clang accept `int *p = (int
*)0x1000;` in strict C17. What no static initialiser gives is the
symbolic relocation to an instance (the pointer with its provenance),
and that is what `EnvBytes` excludes; a numeric address that happens to
match an instance is a guess about the layout, admitted as any other
integer. A foreign constructor function run before `main`
could store one, but the real constructor execution is not covered: the
closed boot has no environment operations before `main`, and
constructors are trusted to change no byte the units can see
(docs/TRUST.md, *Initializers and finalizers*). This constrains the
startup state only: during the execution, foreign code accesses an
exported instance as any exported object (*The environment boundary*,
below).

**Threads of the environment are refused.** The environment can start a
thread: the units call `thrd_create` or `pthread_create`, or a foreign
component starts one of its own. Such a thread would have its own
instances of the units' thread-local objects, could call into the units
and see those instances, and would run concurrently with them; the
single-threaded semantics can model none of this. So a thread start is an
operation of the environment, `EnvOp.threadStart`, among the operations
of the response in which it happens (the `extRet` of `pthread_create`,
an `envStep`, or the operations before a `callIn`, `exit` or `abort`;
or the `asmStep` or `asmRet` of an `asm` block),
and it is never permitted: `Mem.EnvBadOps.threadStart` makes the
response a contract violation, which `Step.envBad` takes to `envWrong`,
and so does `Mem.AsmBadOps.threadStart` during a block, through
`Step.asmBad`, whatever the block's clobbers (`asm_thread_envWrong`;
the same for an end of the main thread, `Mem.AsmBadOps.threadExit`),
behaviour `Beh.envBad` after the trace so far, in the open semantics
(the closed semantics has no step to `envWrong`, `CStep.step`: no
closed execution takes such a response, and none ends in `Beh.envBad`) (`thread_start_bad`,
`thread_start_after_ops_bad`, `thread_start_not_permitted`,
`thread_start_envWrong`, `thread_start_callIn_envWrong`). That
classifies the announced response, not the program: the execution ends
there in a contract violation, not in undefined behaviour of the units,
so the source semantics does not call a program unsafe for starting a
thread, but nor does it say the program is safe. An unannounced success
(under `EnvSpec.any`) is an ordinary return, after which the caller's
success branch runs, single-threaded, and may itself be undefined. Either
way the real, multi-threaded execution is not covered by the main theorems from the thread start on, and the
`envBad` behaviour is no help there: refinement excuses a target only
once its trace contains the violating response, and no target trace
contains a thread start (below). Such executions are outside the target
model, and so outside the guarantee (*Restrictions*, 16). The refusal
rests on the announcement: a callback from another thread cannot be told
apart from one on the main thread in the trace, which carries no thread
identity, and a successful `pthread_create` response with no
announcement is, by itself, an ordinary return. So the specification of
the environment must say which responses start a thread: the contract
of a function that creates one (`thrd_create`, `pthread_create`)
requires the announcement in every response that reports success, and
then an unannounced success is a violation of that contract
(`thread_create_unannounced_envWrong`). The most general specification,
`EnvSpec.any`, has no such contract and permits the unannounced success
(`thread_create_unannounced_any`); with it, the refusal rests on every
execution's responses being labelled faithfully, with every thread
start announced (and every end of the main thread, `EnvOp.threadExit`), which is the caller's obligation (*Restrictions*,
16). That obligation holds under every specification, not only
`EnvSpec.any`: a thread start must be announced in the first response
it can affect, which may be a call into the units from the new thread
before the creating call returns, or one made while it never returns. A
contract that checks only the success return, as
`thread_create_unannounced_envWrong`'s does, is a backstop for that
return, not a substitute for the announcement. The one exception is the
one *Restrictions*, 16 makes: a thread the environment starts without
the units' knowledge whose activity the model cannot observe (no memory
the units can observe, no call into them, no input, output or volatile
access) need not be announced, and its start appears in no response; a
helper thread with any such effect, direct or through the foreign
component's private state deciding a response the units see or the
termination of the process, is a thread start like any other, and must
be announced in the first response it can affect. The target lifting has no such operation (`Open.Ops` has no rule
for it): the target model is single-threaded too, so no target trace
contains a thread start or the end of the main thread.

## The environment (open semantics)

The units are open from the start (PLAN.md, *Open semantics*). While the
environment has control (`State.wait`), it may:

* return from the innermost pending external call (`extRet v ops`);
* call any function shared with it (`callIn fa args ops`), by its
  address `fa`, as the ABI does: an exported function (external
  linkage), or one whose address has escaped, at the top level or as a
  callback during an external call (`CallInTarget`: the shared live
  function block revealed at `fa`; two units' `static` functions of one
  name are two addresses, `callIn_by_address`; for the memory it is
  judged in, see `EnvViolation`, `EnvRespOK` and `Step.callIn`, issue
  #487). The definition
  must not be variadic; a K&R definition may be called, its arguments
  read with the types it receives (the promoted ones, `Param.incoming`),
  which is how a caller with a matching prototype passes them (a foreign
  `int f(void);` calling `int f() { ... }`, `callIn_knr_ok`). See
  `Step.callInUB`, `Step.envPlaceUB`, `EnvViolation` and
  `Event.callInUncovered` (restriction 1; PLAN.md, *The correctness
  theorems*; `callIn_ub_has_event`);
* terminate the process (`exit status ops`, `abort ops`), after its
  operations `ops`;
* compute silently during an external call, for a while or for ever
  (`envIdle`), so that a call that never returns is a divergence,
  whatever the call's contract says (`exit_idle_stays`). Computing for
  a while before responding breaks no contract; computing for ever where
  the contract forbids it (`Contract.diverge`) is the environment's
  breach, but only of the infinite execution, so it is not a step to
  `envWrong` (a finite violation would excuse any continuation of the
  trace, a return the environment then makes included: PR 21's second
  review). Its behaviour is the silent divergence `Beh.diverge tr`,
  which permits only a target that diverges silently after the same
  trace (`forbidden_idle_immediate_return`, `exit_contract_no_idle`);
* make operations during an external call and keep control
  (`envStep ops`, an event; the call stays pending), as the call's
  contract allows: a function that writes a byte and then computes for
  ever has the byte in its trace before it diverges
  (`output_then_diverge`; an `envStep` the contract forbids is a
  violation, `envStep_contract_checked`).

The semantics' state includes the trace so far (`openLTS` is over
`State × List Event`, `CState.run s log`; `Step L E log`): it is the
environment's state across calls, which the contracts see
(`Contract.allowed`, `Contract.diverge`), so a completed call (an
`atexit` registration) constrains later ones (the `exit` that runs the
handler; `exit_sees_atexit`, `open_step_logs`, `closed_step_logs`).

Its memory operations (`EnvOp`) are part of its responses, in order, so
what it observes and changes is in the trace: reads and writes of live
shared objects (writes to writable ones only), allocations of objects of
its own (shared and exposed from the start; the units reach them only
through the addresses they are given), and frees of objects it allocated
(`Mem.EnvOps`), and its observable input and output (`EnvOp.output fd v`,
`EnvOp.input fd v`: a byte written to or read from a file, 5.1.2.3p6),
which do not touch the units' memory. See also `Mem.ReadOK`,
`Mem.EnvBadOps`, `EnvViolation` and `Step.envPlaceUB`. An
allocation at an address that overlaps a live block already placed
there, an object of the units revealed at its address among them, is not
permitted (`Mem.ValidAddr`), so it is a contract violation
(`env_alloc_over_unit_bad`); see also `EnvBadOps.allocBad` (issue #309).
Neither is an allocation that meets the
image's area (`EnvSpec.imageArea`, `env_alloc_area_violation`): the
addresses the program occupies once linked and loaded, its stack and the
static storage and code of the image (the units' objects and functions,
and those of the environment they declare), fixed at link time and given
with the environment's contracts. The main theorems assume an
environment that keeps its allocations out of our image: `E.imageArea`
covers the loaded image's footprint (`Open.footprint`, a premise of
`RefinesStatement`, `NoStuckStatement` and `SafeStatement`). The environment chooses its
allocations knowing where the program is (C11 7.22.3p1: an allocation is
disjoint from every other object; Linux: absent `MAP_FIXED`, which may
replace an existing mapping, `mmap` never returns a range already
mapped, and `brk` only moves the program break, which starts after the
executable's data segment; that keeps allocations off mapped segments,
but the footprint may include unmapped bytes, as the 16 below
`stackLo`, so the area is an explicit premise),
but the semantics reveals addresses lazily and knows no stack: without
the area, an allocation over a block of the units not revealed yet
would only constrain that block's placement (`env_alloc_over_unrevealed_any`,
`Mem.Consistent`: some
placement must keep the two disjoint), and one over the stack would be
accepted, although the compiled program has that block, or its frames,
there. The area makes both a violation, whether or not the block is
revealed (`env_alloc_over_unrevealed_bad`, `env_alloc_over_stack_bad`),
and restricts nothing else: an allocation outside it is as before
(`env_alloc_outside_area_ok`), the units' blocks are placed as before,
and `EnvSpec.any` sets nothing aside. Choosing the area is not
observable by the program: the C library never allocates in it, so for
the real area it removes no behaviour of a correct environment (an area
larger than the image only ends the guarantee earlier, at more of the
environment's allocations), with one exception, a known restriction: an
object the environment places on its own part of the stack and shares
(*Restrictions*, 6). The alternatives were weaker or not
faithful: excluding every placement some consistent placement could
give an unrevealed block would make almost every allocation a violation
(the placement is the implementation's, so the environment's choice
would have to avoid all of them), and revealing every block at each
allocation would fix addresses the program never observes (the
compiler's freedom to keep objects out of memory). An
impossible response is no contract violation either, whatever else is
wrong with it (`EnvViolation`: every other violation, of the contract,
of the stack or of the ABI, needs the operations to be permitted), so a
target that observes a byte the source memory does not hold never
matches an `envBad` prefix (`impossible_read_not_envbad`).

What the environment can reach is the spike's sharing rule (ledger
decision 7a, MEMORY-SPIKE.md, *What reaches the environment*): every
exposed live block, the blocks of pointers crossing the boundary, and the
blocks of pointers stored whole in shared memory, transitively, taken at
every transfer of control and after every environment read. Function
blocks are reachable like objects, which is what makes callbacks through
escaped function pointers possible.

ABI values (`AbiVal`) carry exactly the bits of the argument's type (32
for `int`, 64 for a pointer), so an event never depends on unspecified
upper register bits. Values from the environment are read with the
parameter's type (`OfAbi`); a pointer to an object type gets the
provenance of an integer-to-pointer conversion (only exposed objects are
found); a pointer to a function type designates the function exposed at
exactly that address (`Mem.IntToFunPtr`), so a function pointer passed to
the environment and given back is the same pointer and can be called
(`abi_fun_ptr_roundtrip`); an enumerated one is read as its compatible
integer type (*Enumerated types at the boundary*); a `_Bool` other than
0 or 1 is a contract violation. A value of the wrong width or class is no
violation: such a response is impossible (*The ABI relation's C side*).

A contract violation of the environment leads to `envWrong`, behaviour
`Beh.envBad`: permitted like undefined behaviour in refinement, but not
counted against safety (`Sem.Safe`), as in the spike.

### The ABI relation's C side (decision 50, `CallInShape`, `RetShape`, `callInUncovered`)

From PR C2 of decision 50, the theorems compare the source's events with
the machine's through one relation, `Abi.AbiMatch`
(docs/design/ABI-MATCH.md); until then `RefinesAt` compares them by
equality, and the target reads a call's arguments with its signature.
`AbiMatch` reads the shapes of a call's values (their count, class and
width) from the C event, and the machine state will have no signatures. So the C side must make the event
unique given the machine event, and give a matchable event for every
machine call. Four rules do it (ABI-MATCH.md, section 4).

* **The shape rule** (`CallInShape`, `RetShape`, with `AbiShape`,
  `AbiVal.shape` and `tyShape` in `C/AbiDomain.lean`). A response whose
  values do not have the shapes the callee's parameters or the pending
  call's result give is impossible, not a violation. Otherwise the source could pick a response
  that says nothing about the machine's values, an `extRet none` for an
  `int` call or a `callIn fa []` for a one-parameter function, and excuse
  everything after it as the environment's violation. The shape of a
  type is the one `OfAbi` reads (an integer type's width, `_Bool`'s 8
  bits, a pointer's 64, a `float`'s or `double`'s SSE width, a structure
  or union's size, a complete enumerated type's compatible type), of the
  non-atomic type, with the callee's or the calling unit's tables. A `void`
  call returns `none`. For a return with no pending call, see `RetShape`,
  `EnvViolation` and `EnvRespOK`.
  At an address where no function may be called (`CallInTarget` fails:
  the middle of a function, a static function's address the environment
  never saw) there is no signature, so a call in with any arguments is
  the environment's violation (a call in at a non-exported entry,
  removed by C2 via `AbiMatch`). A value of the right shape that is no value of its
  type, a `_Bool` of 2, is still the environment's violation
  (`callIn_no_target`, `callIn_arity_impossible`, `callIn_dbl_readable`,
  `extRet_missing_impossible`, `extRet_void_violation`,
  `extRet_no_pending_violation`, `extRet_atomic_result`,
  `extRet_agg_violation`, `extRet_incomplete_enum`, `extRet_packed_enum`,
  `ext_enum_ret_bad_width`, `extRet_enum_unit_table`).
* **The domain of a call in** (`DefCovered`). A call in to a definition
  the relation does not cover (an aggregate or `long double` parameter
  or result, a parameter of enumerated type, a `va_list` parameter, a
  K&R parameter recorded with an atomic type the promotions change) has
  its own event (see `Event.callInUncovered`, `EnvViolation` and
  `envRespOps`). A definition `CallInTarget`
  refuses (a variadic one, or a static one the environment never saw)
  takes no `callInUncovered`: a `callIn` there with any arguments is the
  no-target violation above. A `callIn` at an uncovered definition is impossible,
  and the call-in steps (`Step.callIn`, `Step.callInVol`,
  `Step.callInUB`) need a covered definition. The theorems give such a
  call no guarantee, and no covered call can take an ill-shaped event
  (`callIn_agg_uncovered`, `callIn_agg_reachable`, `callIn_flt_uncovered`,
  `callIn_enum_param_uncovered`, `callInUncovered_covered`,
  `callInUncovered_no_target`, `callInUncovered_impossible_ops`,
  `callIn_uncovered_no_step`). Because the definition is covered,
  `Step.callInUB` no longer needs to set aside parameters no rule binds
  (`AggsLaidOut`, `VolAggParams`, `EnumParams`).
* **An argument the environment did not pass** (`AbiVal.unread sse w`).
  A covered callback whose stack argument lies at an unmapped slot, or in
  our suspended caller's frame, must still be matchable. The C side then
  has an argument of the slot's class and width and no value, so its
  shape is the parameter's (`callIn_ptr_unread`, `callIn_float_unread`).
  `OfAbi` reads no value from it, so the call is the environment's
  violation, never undefined behaviour. No C step makes one: no
  conversion to an ABI value does (`ToAbi`, `VolAbi`), and
  `Proof/CStep/AbiEvents.lean` proves that no event carries one but in a
  call in's arguments (`Step.abiEvents`, `openLTS_abiEvents`). The
  results `AbiMatch` covers come in registers, which are always readable;
  the C semantics also models results it does not cover (an aggregate
  `extRet`, which SysV may return through memory the caller provides),
  but `unread` is reserved for a call in's arguments by construction, so
  a return or an `asm` block's end with an `unread` value is
  impossible (`RetShape`, `AsmViolation`; `extRet_unread_impossible`,
  `asmRet_unread_impossible`).
* **A forbidden access** (`Event.forbidden`). A machine access matched by
  no source event that touches a static volatile object must chop into a
  block of source events that ends there, keeping the prefix of matched
  accesses before it. No C step makes this event, so no execution of the
  source has it (`openLTS_abiEvents`). It only ends a block.

`openLTS_abiEvents` states the last three for every finite execution from
an initial state: no event is `forbidden`, no value in an event but a
call in's arguments (a call out's arguments, a result returned to or
from the environment, a volatile access's value, what an `asm` block
receives or outputs) is `unread`, and a
`callInUncovered` event is the last one, in `envWrong`.

### Enumerated types at the boundary (`ToAbi.enum`, `OfAbi.enum`, `ToAbiRet.missingEnum`)

An enumerated type is compatible with an integer type the implementation
chooses, and "shall be capable of representing the values of all the
members of the enumeration" (C17 6.7.2.2p4); it has that type's size,
alignment and representation, and the psABI classifies it as that type
(INTEGER, §3.2.3), so an enumerated argument or result crosses the
boundary as a value of that type. The type is the frontend's choice,
recorded in the unit's enum table (`EnumInfo.compatible`, `Linked.enums`;
lean-c-frontend `docs/AST.md`), never recomputed here; it is GCC's:
`unsigned int` when no constant is negative, else `int`, or the first
wider type that holds the constants; for an enumeration with GCC's
`packed` attribute the smallest character or `short` type that does
(unsigned ones when no constant is negative, signed ones otherwise),
falling back to the candidates without `packed` when none does
(`unsigned int` and wider, or `int` and wider: a packed enumeration with
the constant 65536 is `unsigned int`, one with -32769 is `int`); and for a C23 fixed underlying type that type
(`frontend_enum_compatible`).
So the ABI relations take the unit's enum table beside its composite
table (`ToAbi T cs es`, `OfAbi T cs es`, `OfAbiRet L cs es`,
`ToAbiRet L cs es`, `AsmArgs`, and the shapes, `tyShape`), and their
callers pass the table of the unit the type belongs to (`L.enums a.unit`,
or `u` for a callback):

* `OfAbi.enum`: a result of an external function, or an argument of a
  callback, of the enumerated type of entry `e` is read as a value of
  `es[e]`'s compatible type: of its width and signedness, so all ones of
  32 bits are 4294967295 for an `unsigned int` enumeration and -1 for an
  `int` one (`ofAbi_enum_compatible`). A value that no enumeration
  constant names is no violation: the model takes GCC's
  representation, in which the enumerated type has every value of its
  compatible type (6.7.2.2p4 asks only that the constants be among them;
  GCC neither narrows nor checks a value). Another width, an SSE
  value, an entry the table lacks, or an incomplete entry (a GNU forward
  declaration `enum P;`, whose compatible type is only the frontend's
  placeholder; for `ToAbi.enum` and `ToAbiRet.missingEnum` too) is none
  (`ofAbi_enum_width`, `callIn_enum_readable`). Another width does not
  have the type's shape, so such a return is impossible, not even a
  violation (`RetShape`, `ext_enum_ret_bad_width`). The call returns the
  value (`ext_enum_ret_step`). A callback into a definition with a
  parameter of enumerated type is outside the domain, as no rule binds
  one (`EnumParams`): the definition is not `DefCovered`
  (`callIn_enum_param_uncovered`);
* `ToAbi.enum`: an enumerated argument to the environment, or a result
  returned to it, is passed as the compatible type's bits; an
  indeterminate one has none, as for an integer (undefined to pass,
  *Restrictions*; `toAbi_enum_compatible`);
* `ToAbiRet.missingEnum`: the missing value of a function of enumerated
  type that reached its `}` is any bits of the compatible type's width
  (6.9.1p12, as `ToAbiRet.missing`; `toAbiRet_missing_enum`).

Enumerated *objects* still have no rules (*Small constructs*): no
access, so no parameter of enumerated type is bound (`BindParams`). A
call into a definition with one, by the units or by the environment, is
therefore outside the domain, not undefined (*(choice)*: the
restriction of *Small constructs*, made explicit now that an enumerated
value can reach such a call): `EnumParams`, `IntEnumCall` in
`CallUBGuard` for `Step.callUB` (`int_enum_param_not_ub`); a call in to
such a definition is not covered (`DefCovered`) and is the environment's
violation `callInUncovered` (`callIn_enum_param_uncovered`,
`callIn_enum_param_no_ub`). The units' case
covers every such call that could be valid, not only one otherwise
ready (`CallReady`): a call through a function type whose parameter is
the compatible integer type, `((void (*)(unsigned))cb)(1u)` for `void
cb(enum u)`, is compatible (6.7.2.2p4, 6.7.6.3p15), so it too is
outside the domain rather than undefined. `IntEnumCall` asks what
`CallReady` asks of a call into the units (a live callee, operands
that do not conflict, every argument passable and not the missing value
of a call, compatible types, agreeing arguments in number and type),
with the same compatibility, `Linked.CompatTy`, under which a complete
enumerated type is compatible with its compatible integer type at every
position (*Type compatibility*, `Linked.enumRel`; an incomplete one, a
GNU forward declaration `enum P;` whose recorded compatible type is the
frontend's placeholder, is not, so `enum P *` and `unsigned *` stay
incompatible; `enum_compat_ty`, `enum_fun_compat`,
`enum_compat_array_atomic`). So `((void (*)(unsigned, unsigned
*))cb2)(1u, 0)` for `void cb2(enum u, enum u *)` is outside the domain
too (6.7.6.1p2), a call through `void (*)()` into `void cb(enum u)` is
when `unsigned int`, the compatible type, is unchanged by the default
argument promotions (6.7.6.3p15), and an old-style definition with an
`enum u` parameter (whose incoming type is its promoted type) is compared
as `CallReady` compares it, and is exempt too, since its parameter is
declared `enum u` (`EnumParams` asks the declared type; `cbk_knr_not_ub`:
`((void (*)(unsigned))cbk)(1u)` for `void cbk(x) enum u x; {}`). An
`_Atomic enum u` parameter is one no rule binds as well (`EnumParams`
asks the declared type's non-atomic type), and the arguments are
compared with the parameters' non-atomic types, as `CallReady` compares
them, so `cba(get(), 1)` for `void cba(_Atomic enum u x, _Atomic int y)`
is outside the domain (`cba_atomic_not_ub`). In an unprototyped call into
an old-style definition, the argument for an atomic parameter is not
compared with it (*(choice)*): the pinned frontend leaves such a
parameter's incoming type unpromoted, so the promoted argument cannot be
compared with it, and `((void (*)())cbka)(1)` for `void cbka(x) _Atomic enum c x;
{}` (`enum c` packed, of compatible type `unsigned char`) is outside the
domain too (`cbka_knr_atomic_not_ub`); the number of arguments, and
those for the other parameters, are still checked
(`cbka_knr_atomic_arity_ub`: `((void (*)())cbka)()` is undefined;
`cbkm_knr_mixed_ub`: `((void (*)())cbkm)(1, 1.0)` for `void cbkm(x, y)
_Atomic enum c x; int y; {}` is too). The exceptions of 6.5.2.2p6 apply
as `CallReady` applies them: `((void (*)())cbk)(1)` is outside the
domain, `((void (*)())cbk)(-1)` undefined (`cbk_noproto_signed`). The alignment reaches array
elements and atomic bases (`enum u (*)[2]` and `unsigned (*)[2]`,
`_Atomic enum u` and `_Atomic unsigned`: `enum_compat_array_atomic`). Two distinct enumerated types with one
compatible integer type are not compatible (`enum u *` and `enum x *`,
`enum_compat_ty`), nor are they in C (6.7.2.2p4 relates each only to
its compatible type). A call that could not be valid stays undefined: through an
incompatible type, `((void (*)(double))cb)(1.0)` (6.5.2.2p9;
`int_enum_incompat_ub`), with the wrong number of arguments,
`((void (*)())cb)()` (6.5.2.2p6; `int_enum_arity_ub`), with an
argument of another type through a compatible function type,
`((void (*)())cb)(1.0)` (6.5.2.2p6; `cb_noproto_double_ub`), or passing the
missing value of a call, an indeterminate value or a dangling pointer
(6.9.1p12, *Restrictions*; `int_enum_param_missing_ub`,
`int_enum_param_unpassable_ub`). A call to the
environment's function with an enumerated parameter is checked as any
other (`ExtCallOK`; `take_ext_call_ok`, `take_enum_step`: the call
`take(get())` for `void take(enum u)` and `enum u get(void)`: the call of
`get` makes `extCall "get" []`, its return of 7 fills `take`'s operand,
and the call of `take` makes the event `extCall "take" [.mk 32 7]`;
`get_call_step`, `take_get_trace`; the pinned frontend gives `take` the
call of `get` itself as its argument, of type `enum u`, with no
conversion between: `SemTestsEnumAbiFrontend.frontend_take_get`).
The value flows through without an enumerated object: `get`'s 32 bits
are read as their value and passed on as the same 32 bits
(`get_take_roundtrip`); `take(x)` for an enumerated object `x` is stuck
at `x`'s `lvalue` conversion, which has no rule. Calls valid by
6.7.2.2p4 through an unprototyped type are exempt too, from their
operands (`cb_noproto_not_ub`: `((void (*)())cb)(1u)`). An enumerated result can be
discarded (`get();`, `(void)get()`), converted to `_Bool`
(`Conv.toBool` compares the value with 0 whatever its type, 6.3.1.2:
`_Bool f(void) { return get(); }`), and cast to a pointer type (the
frontend's `intToPointer` conversion: `Conv.intToPtr` and
`Conv.intToFunPtr` do not ask an integer source type, so `(void
*)get()` converts as an integer would, 6.3.2.3p5), and converted to a
floating type, as its compatible integer type is (`Red.convEnumFlt`,
*Enumerated types and the floating types*: `double d = get();`); its
promotion or other conversion to an integer type (`Conv.int` asks an
integer source type), and its store, are stuck, as before.

An `_Atomic` enumerated result is read as its non-atomic type
(`CType.nonAtomic`), which this case then covers
(`SemTestsAtomics.atomic_enum_ret_read`). The intake refuses every
enumerated value and signature a program uses (`Slice.CType.slice?` has
no case for enumerated types: a call of enumerated type is refused at
`Slice.checkExpr`, and an enumerated parameter or result of a function
the program defines or calls at `Slice.checkFunType`;
`tests/intake/reject/enum-return.c`, `enum-param.c`), and the frontend's
profile refuses `_Atomic`, so no compiled program meets these rules yet.
It keeps what involves no such value: the enumeration constants of an
enumeration without a fixed underlying type whose constants all fit in
`int`, which have type `int` (C17 6.7.2.2p2–p3; `enum E { A }; int
f(void) { return A; }`). The pinned frontend gives the constants of
other enumerations the enumerated type, so a use of one as a value that
reaches the slice is refused (one the frontend folds into a constant
first, as in the static initializer of `enum E : int { A = 7 }; struct
S { int x; }; struct S s = {A};`, is kept, as the integer it folds to): those of a C23 enumeration with a fixed underlying type (`enum
E : int { A }; int f(void) { return A; }`) and, in GNU mode, those of an
enumeration with a constant outside `int` (even `A` of `enum E { A = 1,
WIDE = 4294967296UL };`). It also keeps a
declaration of a function with an enumerated signature that the program
never calls (`enum E get(void);`, not checked by `Slice.checkFunType`). The target's foreign-function
signatures (`Target.Open.abiSlot`) still give an enumerated type no slot.

## External contracts (`Env.lean`, `Contract`)

Each external function is specified by a `Contract`:

* `type : Option (Nat × FunType)`, the function's type as the
  environment defines it, if known, with the unit in whose tables its
  structure, union and enumerated types are read (its home, *Calls*): a
  call through an incompatible type is undefined (6.5.2.2p9), and so is
  a declaration in the units incompatible with it (6.2.7p2;
  `ExtCallOK`). It has a prototype; for a K&R definition, give the
  prototype of its promoted parameter types. A type without a prototype
  makes every call undefined.

* `pre : Std → List Event → List Val → Mem → Prop`, the units'
  obligation, at the calling unit's edition (*Edition-indexed library
  clauses*, below), on the trace of the execution before the call (as
  for `allowed`), the
  arguments with their provenance and the memory at the call. A call
  violating it is undefined behaviour of the units; each contract cites
  the library clause that makes it so (for example 7.22.3.3p2 for `free`
  of a pointer not from an allocation function, and 7.22.4.4p2 for a
  second call of `exit`, from an `atexit` handler during the first, which
  only the trace tells from the first: `second_call_pre_ub`). The call of
  `exit` that returning from `main` is is checked too
  (`CStep.mainRet`, `CStep.mainRetUB`: `main_ret_pre_checked`,
  `main_ret_pre_ub`).

  The memory `pre` receives is the environment's view of it,
  `Mem.envView`: the memory with `Mem.extDefs` erased. `extDefs` records
  which definition of each external function the execution's calls
  found (`ExtDefAgrees`); it is the semantics' bookkeeping of a fact
  about the environment, not state of the program. Nothing the units do
  reads it, no `EnvOp` observes it, and the environment cannot observe
  it either: the definitions are its own, fixed before the execution, so
  a contract that wanted to depend on them can state them in `type` and
  `knr`. Letting `pre` read it would also let a contract tell two C
  executions apart by bookkeeping the program does not observe. With the
  view, a precondition that reads `extDefs` sees none bound, at every
  call (`env_view_ignores_extDefs`, `ext_pre_blind`,
  `main_ret_pre_blind`). The compiled IRs (`Lc`, `Cfg`) check no library
  clause of a contract: they do not know the units' editions, and where
  C's check fails, C is undefined or its environment has broken its
  contract, which every behaviour of theirs that extends C's trace to
  that point refines (`Beh.Improves`: the source's trace up to the
  undefined step, or up to and including the offending response for an
  environment violation, is a prefix of the target's).
* `knr : Bool`, with `type`: the definition is old-style, and `type` is
  the prototype of its promoted parameter types (the exceptions of
  6.5.2.2p6 apply to a call without a prototype, `ExtTypeOK`).
* `allowed : Std → List Event → List AbiVal → List Event → Event → Prop`,
  the environment's obligation, at the edition of the unit that made the
  pending call: which response (`extRet`, `callIn`, `exit`,
  `abort`, `envStep`) it may give, given the trace of the whole
  execution so far (`log`: the earlier calls and their responses, so
  the environment's state: the handlers `atexit` registered, and in
  which order), the arguments and the call's history (`hist`: the
  ordered events recorded for that pending frame, not everything that
  happens during the call: its earlier `envStep` responses, and, while
  it is the innermost pending frame, its callbacks' calls in and
  returns, the volatile accesses the units make in them and the
  functions they call, and the start and end of an `asm` block they
  run, the start recorded before the block's frame is pushed and a
  successful end after it is popped, as for *Inline assembly* below;
  each event is recorded for
  the innermost pending frame only, an external call or an `asm` block
  (`recordEv`, `vol_step_event_nearest`, `asm_record`; the start's
  recording below the block, `asm_rw_enter`; the end's, after the pop,
  `Step.asmRet`), so `hist` omits
  what happens while a call or block nested in a callback is pending,
  and is not in general a suffix of `log`). A
  response that is not allowed is a contract violation.
* `diverge : Std → List Event → List AbiVal → List Event → Prop`, whether, at the pending call's edition and after `log` and `hist`, the
  environment may compute silently for ever instead of responding: the
  environment's obligation (a contract can so tell a function that never
  returns but computes for ever from one that must respond, as `exit`,
  which terminates). It is part of the contract format shared with the
  frontend interpreter's libc model (PLAN.md, *External functions*), and
  the semantics does not check it: `Step.envIdle` needs no permission,
  and the theorems' guarantee does not depend on `diverge`. Divergence is
  not an event, and a forbidden one is the environment's breach only of
  an infinite execution: it shows as the source's silent divergence
  `Beh.diverge tr`, which `Beh.Improves` matches only with a target that
  diverges silently after the same trace (the environment never
  returning), never with one that returns and goes on. A finite step to
  `envWrong` (the former `Step.envIdleBad`) would have excused every
  continuation after the call, even one in which the environment returns
  at once (PR 21's second review; `forbidden_idle_immediate_return`).
  During the `exit` that returning from `main` is, the environment's only
  silent step keeps the call pending (`exit_contract_no_idle`).

**Edition-indexed library clauses** (decision 70(b)). The library
clauses, `pre`, `allowed` and `diverge`, take the edition (`C.Std`) of
the unit the call is made from, `(L.profile u).std`. The rules that
consult `pre` and `allowed` (among them `CallStep.external`,
`FltCallOut`, `CallReady`, `ContractOK` and through it `EnvViolation`,
`Step.extRet`, `Step.extRetNoreturnUB`, `Step.envStep`,
`CStep.mainRet` and `CStep.mainRetUB`) select the clause the environment supplies for that
edition; `diverge` is consulted by no rule (`Step.envIdle` is
unconditional, as above) and states whether silent divergence at the
pending call is permitted at its edition (`Contract.any`'s permits it). A supplied
contract can so state each edition's clause 7 where they differ
(ISO/IEC 9899:1999 with its corrigenda, cited from N1256, for `.c99`;
N1570 with C17's corrections, N2176, for `.c17`), and a C99 unit and a
C11/17 unit calling the same function are each held to their own. The
contracts are the environment's (`EnvSpec.contract`, `Contract.any` by
default): no function has its ISO contract unless the environment
supplies it. A
response to a pending call (`ContractOK`), and its obligation not to
diverge, are judged at the edition its call was judged at: the edition
of the unit of the call's activation, which the pending frame keeps. The
definition is not edition-indexed: `type`, `knr` and the binding they
make (`Mem.extDefs`, `ExtDefOK`) are the environment's one definition of
the symbol, shared by every unit whatever its edition. The call of
`exit` that returning from `main` is is judged at `main`'s unit's
edition (`CStep.mainRet`). Tests: `SemTestsEdition`. The driver's intake
refuses a C99 unit for which the built-in preprocessor reads the
contents of the system header `<threads.h>`, C11's thread support
library (C11 7.26), which C99 lacks (any read of its contents counts: by `#include`, C17 6.10.2, or by
the preprocessor's extensions and options, such as `-include`,
`#include_next`, `#import`, and in a GNU dialect `#embed` and
`__has_embed`, a read that returns the contents; not the initial load
of the unit's primary input, though a later read of the same file
counts), and every C99 unit under the host preprocessor,
of whose reads the intake has no record (docs/DRIVER.md,
*`<threads.h>` in a C99 unit*). A call in a C99 unit to a function it
declares itself under one of the library's names (`thrd_yield`) has no
treatment particular to the name: it follows the ordinary intake,
linkage and call rules, and a call that goes to the environment is
judged by the contract, if any, that the environment supplies for the
caller's edition (C99 has no ISO contract of it).

This covers what PLAN.md asks a contract to state: memory effects,
including on exported objects the function was never given a pointer to
(the response's `EnvOp`s on any shared memory); callbacks (`callIn`
responses); allocation and deallocation (`EnvOp.alloc`, `EnvOp.free`);
observable I/O (the response's `EnvOp.output` and `EnvOp.input`
operations, which are in the trace: a `putchar('A')` whose response
writes another byte to `fd` 1 breaks a contract that requires
`extRet 'A' [output 1 'A']`, `putchar_output_checked`; the output of the
exit processing is in the operations of the `exit` event); non-return (a
contract allowing no `extRet`, `exit`/`abort`, and whether silent
divergence is allowed, `diverge`). A function with no specific contract
has `Contract.any`, which allows any response and divergence.

**The top-level caller's contract** (`EnvSpec.topLevel`, PR 21's third
review). While no external call is pending, the environment's responses
(its calls into the units, `exit`, `abort`) are checked against
`EnvSpec.topLevel log ev` (`ContractOK`'s case of the empty stack), as
the responses during a call are against the call's `allowed`: a response
it forbids is the environment's contract violation (`Step.envBad`, to
`envWrong`, so `Beh.envBad`), never undefined behaviour of the units and
never a stuck state. The default allows everything, so `EnvSpec.any` is
unchanged. So an exported `int f(int x) { return 1 / x; }` is safe in an
environment whose top-level caller never passes `0`
(`SemTestsR5.toplevel_zero_envBad`: the call `f(0)` steps only to
`envWrong`; `toplevel_zero_any`: in `EnvSpec.any` it enters the body,
whose division is undefined), as PLAN.md (*The correctness theorems*,
*Safety*) asks: safety *in an environment*, the top-level caller
included. `Lc` and `Cfg` check their top-level responses the same way
(`Lc.ContractOK`, `Cfg.ContractOK`).

**Foreign static storage exposed through a call** (PR 21's third
review). A foreign function that hands the units the address of storage
of its own that the units do not declare (GCC's `int *get(void) {
static int x = 7; return &x; }`) exposes an object the source has no
block for: the startup memory has only the symbols' blocks
(`Main.ImageMem`), and the private static is no symbol of the link
model (a local symbol), so not in the image's area either. The contract
describes it as an *announcement*: the response that first hands out
the address allocates the object (`EnvOp.alloc a n`) and writes its
current bytes (`EnvOp.write`), in its operations. `Step.extRet` applies
the operations before it decodes the result (`OfAbiRet` in the memory
after them), so the returned address designates the new block, shared,
exposed and writable, holding the bytes written, and `*get()` is
defined. At the target the same operations are listed operations of the
environment over the mapped, writable bytes of `x`, which they leave as
they were (`Open.Ops`), recording the allocation: the real execution,
read with these operations in its trace, is a target behaviour. A
contract for `get` should require the announcement in its first return
and none in later ones (the object is live, and a second allocation over
it has no valid address, `Mem.ValidAddr`); under such a contract a
return without it is the environment's violation, not undefined
behaviour of the units, so the safe-program corollary can apply.
`Target/ForeignStaticTests.lean`: `announce_source`, `announce_step`,
`unannounced_no_provenance`, `announce_allowed`, `unannounced_envBad`,
`announce_target`. Under `Contract.any` (or any contract allowing the
return without the announcement) the pointer has empty provenance, its
dereference is undefined, and the guarantee ends after that return. What
an announcement cannot describe is restriction 8.

**The checking functions** (`__memcpy_chk` and the others) have the
contract shape `Contract.chk` (`Builtins.lean`), built from the contract
of the unchecked function: *Object sizes, overflow predicates and the
checking functions*.

TODO (cross-repository): PLAN.md asks that the contract format be shared
with the frontend interpreter's libc model, which does not exist at the
pinned frontend commit. This format is the proposal to offer.

## Inline assembly (`Asm.lean`, `Step.lean`, `Env.lean`)

GNU extended `asm` (GCC manual, *Basic Asm*, *Extended Asm*; the edition
is recorded in `docs/SOURCES.md`) is outside
C17: J.5.10 lists `asm` as a common extension whose meaning the standard
leaves to the implementation. The semantics follows GCC. GCC passes the
template to the assembler without reading it, and knows only the block's
operands, clobbers and qualifiers. The semantics does the same, so a
block is foreign code that runs inside a function of the units. Each
block is an interaction with the environment, like an external call
(*The environment*, *External contracts*): its start is an event
(`Event.asm`), its end is an event (`Event.asmRet`), and so are the
memory operations it makes while it runs (`Event.asmStep`). What it may
do is fixed in two places. The semantics fixes what follows from the
operands and clobbers (`Mem.AsmOps`, `AsmStores`). A trusted contract,
`EnvSpec.asm info : AsmContract`, narrows the rest. It has the same
format as an external function's `Contract`: `pre` is the units'
obligation, and `allowed`, `diverge` and `trap` are the environment's.
A contract is given per block (`AsmInfo`, whose source position, file,
line, column and offset in the preprocessed unit, is part of it), so two
blocks with the same text may have different contracts. The identity is
the block's source, not its unit: a block in a header that two units
include, at the same position in both (a `static inline` helper), is one
block with one contract, and its events in the two units are alike. It
is the same code, so one contract describes both; a contract that needs
to tell them apart can look at the trace (`log`) or the operands.
*Restriction* (precision, not soundness): the same text at the same
position need not assemble to the same code in two units. A header
block whose template names an assembler symbol that each unit's
file-scope `asm` defines differently (`.set K, 1` in one, `.set K, 2` in
the other, with `movl $K, %0`) is two blocks to the assembler and one to
the semantics. Its contract is a premise about both (*Admissibility*),
so it must allow what either does (here, both results), and when their
traces and operands agree, as here, it cannot give each unit only its
own. A program whose correctness needs the units' results told apart is
not covered by the guarantee: an execution is covered, but only with
what that one contract allows. Keying the contract by unit as well
would fix this, but a unit's index in `Linked` changes when units are
linked (`Linked.link`), so the key would need a link-stable identity
for a unit, which the frontend's `Program` does not have. TODO: a unit
identity for contracts, if a program needs it.
`AsmContract.any`, the default, allows every response within the
block's permissions.

The pinned frontend gives `Stmt.asm info outputs inputs`. An output's
expression is its lvalue. An input's is an lvalue when the operand is
the object itself: its constraint allows only memory (`"m"`), or it
allows memory and the operand is an lvalue (not an array, a function or
a bit-field) of a type no register holds, that is, not a scalar of at
most 8 bytes: an aggregate (`"rm"` on a 24-byte structure), or a scalar
too wide, `"rm"` on an `__int128`. Such an operand gives the block its
object's address and a read-only region, not a value. It is an rvalue
otherwise (`"r"`, `"i"`, `"rm"` on an `int`: its value;
`frontend_rm_aggregate`, which covers all three). Operands are
numbered outputs first, then inputs (`SemTestsAsmFrontend`:
`frontend_rw_reg`, `frontend_mem_out`, `frontend_mem_in`). The frontend
refuses `asm goto` (`unsupported.asm-goto`,
`frontend_asm_goto_refused`) and constraints outside its subset. It
keeps a file-scope `asm` in `Program.fileAsms`
(`frontend_file_asm`). The compiler's intake still refuses every `asm`
(`slice.asm`, `Frontend/Slice.lean`), together with explicit register
variables and file-scope `asm`. This section is the semantics
of that future feature (semantics first). No proof covers it yet: the
invariants of the existing proofs exclude `asm` states, because the
units they hold of are in the slice.

**Evaluating the operands** (`Step.asmS`, `Step.asmNext`,
`Step.asmConflictUB`, `Step.asmVolRMWConflictUB`). The operands are unsequenced with respect to each
other (lean-c-frontend `docs/AST.md`, *Sequencing*). The semantics
evaluates them one at a time, each one whole, in any order it chooses
(`asm_start_any`, `asm_next`). No sequence point separates them, so
their footprints are kept, and an access that conflicts with an earlier
operand's is undefined, as under 6.5p2 (`asm_conflict_ub`): no later
operand starts after it (`asmNext` asks for no conflict). The operand
being evaluated may still take steps after the conflict, inside its own
expression; they extend a trace prefix that is already undefined, so
they add no behaviour that refinement or safety sees (`Beh.Improves`
permits every continuation of an undefined prefix). A volatile
read-modify-write in an operand (`v++`) whose read conflicts with an
earlier operand's access (`"r"(v = 4), "r"(v++)`) is undefined once the
read is made, after the read's event and without the write
(`Step.asmVolRMWConflictUB`, `asm_vol_rmw_read_conflict_ub`), as
`Step.volRMWReadConflictUB` is within one expression: the earlier
operands are in the continuation, not in the expression, so that rule
cannot see them. *Model
choice:* operands are not interleaved with one another. Operands
interleaved without a conflict can differ only in the order of calls,
which are indeterminately sequenced anyway (6.5.2.2p10), and of
volatile accesses. So the semantics drops some orders of volatile
accesses in two different operands of one block. It also drops values:
with inputs `"r"(bump())` (which increments `x`) and `"r"((t = x, x -
t))`, both whole-operand orders pass 0 as the second input, while an
interleaving that runs `bump`'s body between the two reads of `x`
(6.5.2.2p10: the body is indeterminately sequenced with the caller's
other evaluations, so no conflict) passes 1. That is a refinement of
GCC's latitude, not an addition to it: the semantics allows fewer
executions than the standard's rules would, and a compiler that
evaluates each operand whole (as GCC gimplifies them, one at a time)
has only those. *Restriction* (it narrows what the safety judgement
means): dropping interleavings can also drop undefined behaviour. With
inputs `"r"((bump(), i++))` and `"r"((t = x, x != t ? i : 0))`, neither
whole-operand order reads `i` in the second input, but the
interleaving that runs `bump`'s body between the two reads of `x` reads
`i` unsequenced with `i++` (6.5p2, as applied to the operands above).
The semantics calls such a block defined. Refinement is unaffected:
the compiled code evaluates each operand whole, so its executions are
the semantics' ones. But a program that is safe by this semantics may
be undefined under the standard's rules for unsequenced operands, in an
execution that no whole-operand compiler makes. The guarantee holds for
the whole-operand executions only.

**Starting the block** (`Step.asmEnter`, `AsmArgs`; `asmS0` for a block
without operands). The assembly is sequenced after the operands'
evaluation. The block receives, per operand, in GCC's numbering
(`Event.asm info ins`, `asm_rw_enter`, `asm_mem_in_enter`,
`asm_s0_event`). The slots of `ins` are the written operands, outputs
then inputs, one each. GCC also numbers an implicit input after the
written operands for each `+` output (`asm("movl %1, %0" : "+r"(x))`
has a valid `%1`), but that operand has no slot of its own: its value is
in the output's slot. A contract indexes `ins` by written operand, not
by template operand number.

* for a *register output* (`AsmItem.regOut`: a constraint that allows a
  register, and a scalar type), which the semantics stores after the
  block:
  * a write-only (`=`) one receives nothing (`none`). Its lvalue must
    designate a live object, aligned for its type. Whether the object
    may be modified is the store's to check, after the block
    (`AsmStores`, `Mem.Store`, `Step.asmStoreUB`): 6.7.3p6 makes the
    modification of a `const` object undefined, not its designation, so
    a register output of a `const` object (through a cast) is undefined
    when the block returns, and a block that traps or ends the process
    modifies nothing (`asm_readonly_reg_output_late`). This holds for a
    read-write (`+`) one too. An
    ambiguous pointer (TS 6010) is resolved as the store after the block
    resolves it (`Mem.commit`), when the block starts, so the operands
    after it see the same object;
  * a read-write (`+`) one receives its current value: the object is
    read as by an lvalue conversion (6.3.2.1p2, `Mem.Load`), and the
    read is part of the operand's footprint. The read is made when the
    block starts, after every operand is evaluated, as GCC makes it: in
    `asm("" : "+r"(*pick()) : "r"(set()))` with `pick` returning `&x`
    and `set` storing to `x`, GCC calls `pick`, then `set`, and passes
    the value `set` stored, at `-O0` and `-O2` (GCC 11.5 and 14, observed).
    *Model choice:* the frontend places the read in the output's
    evaluation, and `set`'s body is indeterminately sequenced with it
    (6.5.2.2p10), so an order that reads `x` before calling `set` would
    be defined too, and would pass `x`'s old value. The semantics keeps
    only GCC's order (`asm_rw_enter` reads at the start). This refines
    the frontend's latitude, as the whole-operand order does above: fewer
    executions, each one GCC's;
* for a register or immediate *input* (an rvalue), its value, as an ABI value
  (`ToAbi`: an integer's bits, a `float`'s or `double`'s bit pattern as
  an SSE value, or a pointer's address, which exposes its block as at an
  external call, TS 6010);
* for a *memory operand* (a memory output, which includes an output of
  aggregate type, or a memory input), the address of its object, of the
  size and alignment its type has in the block's unit (`Linked.comps`
  for a structure or union, `asm_struct_mem_in`). The
  object must be live and aligned, and writable for an output.
  Writability is the block's, as for every store (`Mem.Store`): a
  `const` member of a writable structure (`"=m"(*(int *)&s.k)`) is not
  told apart, and the intake refuses `const` members (*Out of this
  step*), so no accepted program has one. The
  address escapes to foreign code, so it exposes the object (TS 6010,
  `Mem.Expose`, `asm_mem_in_enter`): a block that returns it as a
  pointer output (`lea`) gives back a pointer to the object, as an
  integer-to-pointer conversion finds it. The object is not shared:
  without `"memory"` the block may access no other memory. An ambiguous
  pointer (TS 6010, one past one object and at the next) is resolved as
  an access resolves it (`Mem.commit`, as `Mem.Load` does), so later C
  code cannot choose the other object through it. A write-only (`=`)
  memory output's previous value is dead: GCC drops a store to the
  object before such a block (observed at `-O2`, where `"+m"` keeps the
  initialiser and `"=m"` does not). So its bytes are indeterminate when
  the block starts (`asmKill`, after every operand is prepared,
  `asm_mem_out_dead`): a read before the block writes them may see
  anything, and a byte the block leaves unwritten stays indeterminate
  after it. A byte that a memory input or a read-write (`"+m"`) memory
  output of the block also covers keeps its value (a second write-only
  `"=m"` output over it does not: its bytes are dead for both, also in
  the memory the precondition sees): with `"=m"(x)` and `"m"(x)`, GCC keeps `x`'s
  initialiser for the input (`asm_kill_spares_inputs`). The bytes are
  killed only after every operand is prepared, so a later `"+r"` or
  `"r"` operand of the same object reads its value too, and before what
  the block's values reach is shared (`AsmShare`, with `"memory"`), so
  the environment never sees the dead value.

An output whose constraint allows a register or memory (`"=rm"`) is a
register output when its type is scalar, and the frontend makes an
`"rm"` input an rvalue when its type is a scalar a register holds (of at
most 8 bytes; a wider one, `__int128`, stays an lvalue and is a memory
operand, above): for these the block receives and returns values, and
does not access the objects. GCC may place either in memory instead
(a stack slot, or the object itself). A block that then reads or writes
that memory makes an access the semantics does not permit (without
`"memory"`, the object is no memory operand of the block). So placing such an
`"rm"` operand (a register output, or an input the frontend made an
rvalue) in a register, or in a temporary that only the
compiler's own code reads and writes around the block, is an
obligation of the compiler when it lowers `asm`, like admissibility
below. Constraints carry no other C meaning: register classes, matching
constraints (`"0"`), early clobbers (`&`) and register clobbers say
where the operands go, and `"cc"` is about the flags. None of these are
C state.

Undefined behaviour at the start, `Step.asmUB`:

* an output's lvalue designates no live object, or one that is not
  aligned (6.3.2.1p1, 6.2.4p2; `asm_dead_output_ub`), or a memory
  output's designates one that is not writable (6.7.3p6, restriction 14;
  `asm_readonly_output_ub`);
* a memory input designates no live, aligned object of its type
  (6.5.3.2p4). It need not be writable (a `const` object is a valid
  `"m"` input), and its value is not read at the start: indeterminate
  bytes are the block's to read (`Mem.AsmOps.read`);
* a register or immediate input (an rvalue), or a read-write register
  output's value, is indeterminate or a dangling pointer (restriction 2: the block receives it as an ABI value,
  `asm_indet_input_ub`);
* the read of a read-write register output (`"+r"`), which the block's
  entry makes and adds to that operand's footprint (`AsmArgs.outRW`),
  conflicts with another operand's access (restriction 14;
  `asm_rw_read_conflict_ub`). A read-write memory output (`"+m"`) has no
  such read: its object is read, if at all, by the block itself, after
  the operands (`AsmArgs.outMem` adds nothing to the footprint), so
  `asm("incl %0" : "+m"(x) : "r"(x = 1))` has no conflict at entry;
* the contract's precondition fails (`AsmContract.pre`, the units'
  obligation, `asm_pre_ub`, `asm_s0_pre_ub`): a block that divides
  needs a nonzero divisor.

**Operand refusals** (see `AsmItemsOK`, `AsmDisjoint`, `Step.asmEnter`,
`Step.asmUB` and `Step.asmPlaceUB`):

* a register output of a volatile type: its store after the block would
  be a volatile access that the block's events do not describe
  (`asm_volatile_out_stuck`: neither started nor undefined);
* a register operand (a register output, or an rvalue input) of a type
  that `asmAbiType` and `asmOutType` do not accept: they accept the
  frontend's `.int` types, pointers, `float` and `double`, and not its
  `.enum` types (which C17 6.2.5p17 counts among the integer types),
  complex or atomic types. This is a limitation of the model, not a C
  distinction: a complex or atomic value has no ABI value in the
  semantics yet (`ToAbi`, `OfAbi`); an enumerated one has
  (`ToAbi.enum`, `OfAbi.enum`), but an enumerated output has no object
  to be stored to (*Small constructs*), and `asmAbiType` refuses
  enumerated inputs alike. A `float` or `double` operand crosses as its
  bit pattern, an SSE value (`AbiVal.sse`, as for an external call's
  argument; `asm_float_out_ok`, `asm_float_in_ok`); a `long double` one
  has no ABI format (`abiFmt`) and is refused. The value's tag in the
  events is chosen by its C type, not by the register the constraint
  picks: a `float` under `"r"` (which GCC accepts, placing the bits in a
  general-purpose register) is `.sse 32` too, and an `int` under `"x"`
  (in an XMM register) is `.mk 32` (`asm_float_gpr_tag`). The tag is a
  normalisation of the semantics: a contract reads the bits with the
  operand's type, whatever register holds them. A register output of one of GCC's
  exact-width `bits` types (the type of a wide bit-field's value,
  `__typeof__((0, s.a))` for a 40-bit field `a`) is refused too
  (`asmOutType`, `asm_bits_out_refused`): `OfAbi` reads no `bits` type,
  so every end of the block would be a violation;
* an operand that is a bit-field as a register output (`"=r"(p->a)`
  or `"+r"(p->a)` for `unsigned a : 3`), which GCC accepts (it refuses a
  bit-field memory operand): the frontend gives a `.bitField` lvalue
  (`SemTestsAsmFrontend.frontend_bitfield_operand`), whose designator
  only the bit-field rules of its parent consume (*Bit-fields*), and an
  operand is no such parent, so the block is stuck before its operands
  are prepared (`asm_bitfield_output_stuck`). A register input
  (`"r"(p->a)`) is the lvalue conversion of the field, which reads it
  (`Red.bfLoad`) as any other read does;
* a memory operand of a type without a layout in the semantics
  (`objSize`, `objAlign`): an incomplete type (`"m"(*p)` for
  `int (*p)[]`, `asm_mem_layout_refused`), which has no extent the block
  may access, and also, on the default target, `long double` (the x87
  format, which `fltFmt` does not cover), which the frontend accepts
  (TODO with that type). An array of arrays has a layout and is an
  accepted memory operand (`"m"(*p)` for `int (*p)[2][2]`, 16 bytes,
  `asm_mem_2d_ok`). On `x86_64_linux_ldbl64` (`-mlong-double-64`)
  a `long double` has the format and layout of a `double`, so it is an
  accepted memory operand there; as a register operand it is refused on
  both targets (`abiFmt` gives it no ABI format). And one of size 0 (a GNU zero-length array):
  `Mem.Resolve` accepts no bytes at the end of a block, so such an
  operand would be one past an object as readily as an object
  (`"m"(*(char (*)[0])(&x + 1))`, `asm_mem_zero_refused`; TODO when
  zero-size objects are modelled);
* two register outputs whose objects share a byte, whatever their widths
  (an `int` and a `short` member of one union, `asm_disjoint_widths`):
  their stores after the block would conflict, and GCC leaves their
  order open. See `asmEnter`, `asmUB` (`AsmOutsDisjoint`) and
  `asmPlaceUB` (`AsmOutsApart`; `asm_overlap_stuck`, for every `EnvSpec`;
  `asm_overlap_indet_not_ub`: with an indeterminate input as well). For
  a conflict between operands' evaluations, see `asmConflictUB` (6.5p2,
  as for any operator's operands).

For the start and these undefined cases, see `asmEnter`, `asmS0`,
`asmUB`, `asmS0UB`, `asmPlaceUB` and `asmS0PlaceUB` (`asm_unplaced_not_ub`,
`asm_pre_placement`, `asm_pre_placement_enter`).

**While the block runs** the environment has control (`State.wait` with
a `Frame.asm`), and its responses are checked against the block's
contract (`ContractOK`'s `asm` case, `asm_contract_exit`). It may:

* end the block (`Step.asmRet`) after operations `ops`, with the values
  `outs` of the register outputs. The values are read with the outputs'
  types (`OfAbiList`: a `_Bool` other than 0 or 1 is a contract
  violation, `asm_bool_out_bad`; a pointer gets the provenance of an
  integer-to-pointer conversion). They are then stored as a simple
  assignment stores them (6.5.16.1p2, `AsmStores`, `asm_ret_stores`),
  and execution falls through to the next statement. If an output's
  object died during the block (a `"memory"` block freed it), the store
  is undefined (6.2.4p2) after the block's end (`Step.asmStoreUB`,
  `asm_store_ub`; `asm_free_output_ub` frees a live heap output during
  the block); so is a store to bytes of an object defined `volatile`
  through the output's non-volatile lvalue (6.7.3p6, `Step.asmRetVolUB`,
  by the bytes, `asm_vol_out_ub`);
* make operations and keep control (`Step.asmStep`, `asm_step_ops`);
* compute silently, for a while or for ever (`Step.asmIdle`,
  `asm_idle`). As with `Contract.diverge`, `AsmContract.diverge` is not
  checked;
* trap (`asm volatile ("ud2")`, `Step.asmTrap`, `asm_trap`): the process
  ends abnormally, as at `__builtin_trap()`, which `Beh.trap` observes
  and the target's invalid-opcode trap matches. `AsmContract.trap` says
  whether the block may; a trap it rules out is no behaviour of the
  source (`asm_trap_forbidden`). It is not a contract violation: no
  event marks a trap before it happens, so a silent violation would be
  one the environment could take at any point of a block that never
  traps, and would excuse the rest of the execution (`Beh.Improves`).
  That the assembled block traps only as its contract allows is part of
  the premise that it behaves as its contract says (*Admissibility*);
* call into the units (a callback), or terminate the process (`exit`,
  `abort`), as at the top level, within the block's permissions
  (`asmRespOK`, part of `ContractOK`). A callback is allowed only from a
  block that may access memory beyond its operands (`"memory"`, or a
  basic `asm` with a non-empty template): the function called may read
  and write any shared memory, which a block without `"memory"` says it
  does not touch. A
  callback, `exit` or `abort` from a block carries no memory operations,
  only input and output: the block makes its memory operations in its
  own responses (`asmStep`), where they are checked against its
  permissions. *Model choice:* this costs nothing, as a block may make
  its operations in an `asmStep` and then call or exit; and it keeps a
  forbidden operation from being both a violation and a permitted
  response (`asm_nomem_callIn_bad`, `asm_callIn_mem_ops_bad`,
  `asm_memory_callIn_ok`). The callee runs above the pending block, and
  its return gives control back to the environment with the block still
  pending (`asm_callback_frames`, `asm_callback_return`;
  `asm_callback_linked` calls a function of a linked unit by its
  address). Volatile accesses and the units' returns
  from callbacks are recorded in the block's history, for its contract
  (`recordEv`, `asm_record`). A block that runs during an external call
  (in a callback) is recorded in that call's history. Only the nearest
  pending frame records an event: if an external call's callback starts
  block A, and A's callback starts block B, then A's history gets B's
  start (`Event.asm`) and its end (`Event.asmRet`), with the callback's
  `callIn` and `retOut` and the volatile accesses made outside B, but
  not B's operations (`Event.asmStep`, in B's own history only), and the
  external call's history gets none of them. An external call made in a
  callback is not recorded in the block's history either: neither its
  start (`Event.extCall`, `CallStep.external`) nor its return
  (`Event.extRet`, `Step.extRet`) is, as for an external call made
  during another external call's callback. A contract that needs the
  events hidden by a nearer pending frame, or those external calls,
  finds them in the global trace (`log`).

**Memory permissions** (`Mem.AsmAccess`, `Mem.AsmOps`,
`Mem.AsmBadOps`, `asmMemory`). Without a `"memory"` clobber, a block may access only
the objects of its memory operands. It may read inputs and outputs and
write outputs (`asm_mem_out_write_ok`, `asm_mem_in_read_ok`;
`asm_mem_in_write_bad`). GCC requires a block that accesses other memory
to say so (*Clobbers and Scratch Registers*), so any other read, write,
allocation or free is the environment's contract violation (`asmBad`,
to `envWrong`: `asm_nomem_write_shared_bad`, `asm_nomem_alloc_bad`).
With `"memory"` the block may in addition do what an external call may:
access every live shared object (writing only writable ones), and
allocate and free as the environment does (`EnvOps`). A read through a
pointer fragment exposes the block it points to, as the environment's
reads do, but only a `"memory"` block shares what is then reachable
(`AsmShare` in `Mem.AsmOps.read`): without the clobber, reads share
nothing (`asm_frag_read_exposes`; with it, `asm_frag_read_shares`). What its values
reach is shared first, as an external call's arguments are (`AsmShare`,
`asm_memory_write_shared_ok`, `asm_s0_memory`, `asm_memory_shares_input`:
a pointer to a private object passed in a register makes the object
shared only with `"memory"`). A basic `asm` (no operands, no clobbers)
with a non-empty template has the permissions of a `"memory"` block:
GCC's manual (*Basic Asm*) lets a basic `asm` "with non-empty assembler
string" read and write globally accessible objects
(`asm_basic_memory`). An empty basic `asm ("")` has the permissions of
a block without `"memory"`, and so none beyond its (absent) operands
(`asm_basic_empty_no_memory`, `SemTestsAsmFrontend.frontend_basic_empty`): GCC 11.5 and 14 at `-O2` keep a global's
value in a register across `asm ("")`, but reload it across `asm (" ")`
and `asm ("nop")`, so only the exactly empty template is excluded.
The clobber must be written `"memory"`: GCC accepts `"%memory"` (the
frontend keeps the `%` in `AsmInfo.percentClobbers`) but does not treat
it as a memory clobber (GCC 11.5 and 14 at `-O2` keep a stored global in
a register across it, and reload it across `"memory"`, observed), so
`asmMemory` ignores it (`asm_percent_memory_not_memory`,
`SemTestsAsmFrontend.frontend_percent_memory`). Observable input and
output (`EnvOp.output`, `EnvOp.input`) touch no memory of the units and
are always permitted (`asm_output_io_ok`). A read that disagrees with
memory makes the response impossible, not a violation, even when a
forbidden operation follows it (`asm_read_mismatch_no_step`). *Model choice:* the memory a `"memory"` block
may reach is the memory the environment may reach, not every object. A
block cannot name a local object whose address never escaped. As for the
environment, a read that disagrees with memory makes the response
impossible, not a violation.

**Every block is an event**, volatile or not. GCC may delete a
non-volatile `asm` whose outputs are unused, and may move one. Its
manual also lets it duplicate a block's code (when it copies the code
around it, as in loop unrolling) or remove duplicates of it. Duplicated
code still runs the block once per execution of the statement, which
the semantics allows. Merging two blocks with the same text from
different statements does not fit the trace: each event carries its
block's `AsmInfo`, source position included, so that two blocks may have
different contracts. *Model choice:* a compiler that preserves traces
does not merge blocks from different statements. For a
`volatile` block, and one without outputs (implicitly volatile, GCC
manual, *Volatile*; the frontend sets `AsmInfo.volatile`), the manual
promises less than "never deleted": GCC may not discard it because its
outputs are unused, or reuse a previous result instead of running it,
but it may still merge it with an identical one (GCC 11.5 and 14 at `-O2`,
observed, emit one `nop` for `asm volatile ("nop")` in both arms of an `if`),
which keeps the number of executions but not the statement each
belongs to. GCC's manual promises little about its order: it may still be
moved relative to other code, even across jumps, and only "volatile"
operations keep their order with it. In the semantics every block's
start and end are in the trace, so a compiler that preserves traces
never deletes a block and keeps it in order with every other event (the
external calls and their responses, volatile accesses, other blocks).
That a volatile or output-less block is not discarded for unused
outputs, and runs each time its statement does, is GCC's guarantee,
stated as a property of the compiler. The rest is a *model choice*,
stronger than GCC (each executed statement keeps its own event): a non-volatile block may not be deleted
either, and no block moves across an external call or another event.
Code that produces no event (ordinary computation, non-volatile memory)
may still move across a block, as far as the block's permissions allow
and as long as the block's precondition is unchanged: `AsmContract.pre`
sees the whole memory (`Mem.envView`, private blocks included), so
moving even a store to a private object across a block without
`"memory"` must keep the precondition's truth, as well as what the block
may read and write. And a `"memory"` block may call back into the units
(`Step.callIn`), whose functions read and write under the ordinary C
rules, not the block's permissions: a store to a private `static` that
an exported function reads cannot move across such a block either. Code
motion must keep everything a callback can observe.
The cost is optimisations the verified compiler does not make.

**Admissibility** belongs to the compiler, not to the semantics. GCC
rejects a block whose constraints cannot all be satisfied at once, and
the assembler rejects a template that does not assemble once its
operands are substituted. Neither is C behaviour. When the compiler
lowers `asm`, the check that a block is admissible will be a decidable
source predicate of the totality theorem (with `Frontend.Names` and
`Frontend.Bounds`, *Implementation limits of totality*). A block the
compiler cannot place is refused at compile time, so the correctness
theorem needs no premise about it. What the correctness theorem will
need is that the assembled code behaves as the block's contract says,
on the target side of the trace. That is a premise about the environment
of the same kind as the external functions' contracts, not about C.

**File-scope `asm`** is assembler text emitted at file scope. It is
foreign code in the link, part of the environment. The semantics has no
rule for it. The symbols it defines are the environment's on the same
conditions as any foreign definition. A function it defines with
external linkage, declared in C and used there, is an environment
function, specified by its contract (`EnvSpec.contract`). An object it
defines with external linkage, declared `extern` in C without a C
definition and used by the C code, is an object of the environment
(`InitBlock.objEnv`), whose initial bytes are constrained by the startup
memory (`InitMem.envBytes`). A declaration the C code does not use is
no symbol of the link (`unitSyms` keeps only used declarations), so, when no unit uses or defines the symbol, its declarations are compared neither for compatibility nor for thread-local agreement: `extern int x;` in one unit and `extern float x;` in another, never used or defined by any unit, link and run (once one unit uses or defines `x`, `Linked.objDecls` supplies every declaration to `Linked.WF.sameObjType`, and the link is refused), where 6.2.7p2 makes them undefined (and 6.7.1p3, a constraint, is violated when only one is `_Thread_local`). <a id="c17-71"></a>*More defined than C17 (6.2.7p2, 6.7.1p3): forbids* treating an execution as undefined only because the declarations of a symbol that no unit uses or defines disagree, a disagreement no execution can observe. A
symbol with internal linkage must have its definition in C
(`Linked.WF.localDef`, C11 6.9p3): a `static` function declared in C,
called, and defined only in file-scope `asm`, which GCC links, does not
link here (a refusal).

**Symbols named in a template.** A block can name an object in its
template rather than through an operand. Two cases:

* an object with external linkage that the link has a block for: one a
  linked unit defines (`unitSyms` keeps definitions, used or
  not), or one declared `extern` that the C code of a unit uses. It is
  shared like any external symbol (`ExportReach.sym`), and a
  `"memory"` block may access it. An object declared `extern` that no
  linked unit defines and that only templates name is not: a unit's
  declarations are its symbols only when its C code uses them
  (`usedSyms`), so the link has no block for it. Its accesses are then
  outside every object of the units, but not necessarily outside every
  object of the semantics: the startup memory may hold an object of the
  environment at that address (`InitMem.envStatic`, owned by the
  environment and shared, `ExportReach.env`), and a `"memory"` block
  may access it (`Mem.AsmAccess` checks the address, not the symbol).
  Otherwise the access is the environment's violation. Which of the two
  holds is the startup memory's, not the C code's, so the C code should
  use the object (an operand naming it, or any other use) to make it a
  symbol of the link;
* a file-scope `static` object named by its assembler name. Whether
  GCC emits it depends on the optimisation level: at `-O0` it emits one
  that only the template names, and at `-O2` it may fold the C code's
  reads of a `static const` one and emit nothing, leaving the template's
  reference undefined at link time. `used`, or an operand naming the
  object, makes GCC keep it. An object with an attribute is unlinkable
  here (`Linked.WF.noObjAttrs`), so the way to keep it is an operand,
  and then the block should access it through that operand. One that
  is kept without one need not have an escaped address: a `"memory"`
  block that accesses it while it is private breaks its permissions,
  the environment's contract violation, which no contract can permit.
  A block that only produces its address (`leaq s(%rip), %0` with an
  `"=r"(p)` output, which gives `s`'s address with GCC 11.5 at `-O0`, observed) accesses
  nothing, but the address it gives back has no provenance in the
  semantics: `OfAbi` reads a pointer output through `Mem.IntToPtr`,
  which finds only exposed objects, so `p` designates no object, and
  dereferencing it is undefined in the semantics, although it is `s` in
  the compiled program. Such a program is not covered past that use
  (restriction 15).

A function named in a template is treated in the same way. A
`"memory"` block that calls a `static` function of its unit directly
(`call helper` in the template) makes a callback (`Event.callIn`), and
a callback must go to a shared function block (`CallInTarget`). Naming
the function in the template does not share it, so if its address
never escaped, the call is the environment's contract violation
(`envWrong`) in this model, even though the assembled call is valid.
Passing the function's address as an operand (`"r"(helper)`) shares it
with `"memory"` (`AsmShare`) and makes the call a permitted callback.

Restriction 15 lists these cases. TODO: the symbols the units' templates name,
as symbols of the link and roots of the memory a block may reach.

**Explicit register variables** (`register long r asm("r10")`, the
frontend's `LocalVar.asmRegister`) only choose where an operand is
placed. In the semantics they are ordinary objects. The intake refuses
them.

TODO (`asm goto`): `Event.asmRet` carries the label the block continues
at. Every block has `none` today, and `some i` is a contract violation
(`asm_label_bad`). When the frontend accepts `asm goto`, a rule for
`some i` goes to the `i`-th label as `goto` does (*`switch`, labels and
`goto`*). GCC accepts outputs in an `asm goto` since GCC 11, so that
rule stores the register outputs before the jump, as `asmRet` does.

## String literals (`Strings.lean`, `Red.stringLit`, `Step.initString`)

A string literal is an array object of static storage duration, of
`char` (a character string literal and, in C17, a `u8` one), `wchar_t`
(`L`, `int` on x86-64), `char16_t` (`u`, `unsigned short`) or `char32_t`
(`U`, `unsigned int`), holding the literal's code units and a
terminating null (C17 6.4.5p6). The frontend gives each unit's literals
as `StringData` (a symbol `.str.N` of the unit, the element type and the
code units, null included; adjacent literals already concatenated,
6.4.5p5), and an occurrence of a literal as `stringLit` of its symbol.

**The objects** (`Linked.strs`, `InitMem.strs`, `StrBlock`). Each
`StringData` of each unit has one block of the startup memory, live
from time 0 to the end (6.2.4p3, 5.1.2p1). The literals are not symbols:
they have no linkage, the units never declare them and the linking
checks (`Linked.WF`) say nothing of them. Their blocks follow the
symbols': block `L.syms.length + i` is the `i`-th literal of
`Linked.strs` (the units' literals in unit order, each unit's in the
frontend's), and the environment's own static storage (`EnvStatic`)
follows them. A literal's block has the size of its units
(`units.size * sizeof(element)`), the element type's alignment, the
units' little-endian bytes (`unitBytes`, every byte an integer byte),
is owned by the units (`Owner.unit`) and is read-only
(`.object false`), like a `const` object (`str_startup_block`,
`wide_block`, `char16_block`). It is shared with the environment,
exposed and revealed exactly when the environment can reach it
(`ExportReach`, as for any block): `const char *p = "hi";` with `p`
external shares the literal (`str_exported_shared`,
`str_exported_witness`), and a literal that no exported pointer reaches
stays private (`str_startup_witness`). `InitMem` fixes no particular
address. The statements' initial states (`Main.ImageMem`) are unchanged.
They count only the symbols' blocks (`m.next = syms.length`), which is
exact for every unit the intake accepts, since such a unit has no
retained literal objects (see `InSlice.strings` and `strs_nil_of_lower`). For a
unit with retained literal objects see `Main.RefinesAt`, `Main.ImageStart`
and `strs_nil_of_lower`. Placing literals in the image (at their units' labels
`tag..str.N`, `Open.localLabel`) belongs to the PR that lets them into
the intake, together with the compiler's emission of them.

**Evaluation** (`Red.stringLit`). A literal designates its array, an
lvalue (6.5.1p4) with no access, which the frontend's `arrayDecay` then
converts to a pointer to the first element (6.3.2.1p3;
`str_lit_designates`, `str_read`). In a static initialiser,
`const char *s = "hi";` gives the flattened item `addr ".str.0" 0`:
`Linked.resolve` falls back from the unit's globals and functions to its
literals, so the address resolves to the literal's block
(`str_resolves`, `str_ptr_init`) and the program links (`str_links`).

**Modifying a literal is undefined** (6.4.5p7): the block is read-only,
so a store into it through any lvalue has no `Mem.Store`. Through a
non-volatile lvalue (`"hi"[0] = 'x'`, or a `char *` pointing into it)
the store is a redex of the slice without a rule, so `RedWrong`
(`str_modify_ub`). Through a volatile one (`volatile char *p = "hi";
*p = 'x';`), the assignment is no node of `RedWrong`'s slice: it is a
volatile access, and a volatile store with no `Mem.Store` is undefined by
`Step.volUB` (*Volatile accesses*). Reading the literal is defined. The
semantics also counts the pointer arithmetic of a static initialiser on a
literal: `static const char *p = ("hi" + 4) - 4;` is undefined from
startup, although its flattened relocation is within the literal
(`str_static_arith_ub`, as `static_init_ops_ub` for a named array).

**Model choice: distinct storage.** Whether two literals with the same
elements are distinct arrays is unspecified (6.4.5p7). The semantics
fixes the choice: every `StringData` is its own object, so `"x" == "x"`
is 0 (two live blocks of positive size are at different addresses in
every placement, `Mem.PtrEq.unknownNe`; `distinct_blocks`), and literals
of different units are never merged by linking. The reasons:

* the frontend already gives every occurrence its own `StringData` (two
  `"x"` in one function are `.str.0` and `.str.1`), so the AST has no
  sharing to model;
* a nondeterministic choice would let one block stand for several
  `StringData` (or, for a literal that is a suffix of another, a block
  inside another's), which the memory model has no notion of: blocks are
  disjoint objects, and pointer comparison, provenance and the
  placements (`Mem.Consistent`) all rely on it;
* the fixed choice is a behaviour C allows, so a program correct for
  every choice is correct for this one. It restricts the compiler, not
  the programs: it must give every literal its own storage (no
  `SHF_MERGE` string sections, no tail merging), which costs only bytes.
  GCC makes the other choice where it can (identical literals of a
  unit share one array, and `-fmerge-constants`, its default when
  optimising, merges them across units: GCC manual, *Optimize
  Options*), so `"x" == "x"` is 1 under GCC and 0 here; both are C17
  behaviours, and a program whose output depends on the choice depends on
  unspecified behaviour. <a id="c17-72"></a>*More defined than C17 (6.4.5p7): forbids* merging identical string literals and tail merging (`-fmerge-constants`, GCC's default when optimising); decision 49:d's mergeable storage lifts it.

**Arrays initialised from a literal** (`Step.initString`, 6.7.9p14 for
an array of character type and a character or UTF-8 literal, 6.7.9p15
for an array of `wchar_t`, `char16_t` or `char32_t` and a wide literal of
the corresponding prefix; the frontend checks that the element type and
the literal agree).
The frontend gives `char s[N] = "..."` (and `char s[] = "..."`, whose `N`
it completes from the literal, 6.7.9p22) with automatic storage duration
as
`InitStep.string path units count`, with no `StringData`. C17 6.4.5p6
still gives the literal its own static array, but here it is only the
initialiser's source of values: no expression designates it, so its
identity cannot be observed, and the elaborated program leaves it out
(an omission of the representation, not a difference in meaning). The rule writes the
`N` elements of the (sub)object at `path` in one step, as `initZero`
does: the first `count` units, then zeros to the end (6.7.9p21, the
elements left over are initialised as for static storage, 6.7.9p10).
Like `Step.initStore`, the step is taken when it is the first pending
step of the declaration's list (*Statements*), so before a later
store's initialiser is evaluated (`init_string_before_store`): in
`{ (x.s[0] = 'X', 1), "ab" }` the store comes first and the string then
overwrites the write, as list order (6.7.9p19) has it. A string step
carries no position, so where the designators could put it out of list
order relative to a value with a side effect that names the object, the
intake refuses the initialiser (`Slice.checkInitOrder`; *Known
imprecisions*).
`count` is `min N units.size`: all the units, null included
(`init_string_full`, `char s[4] = "abc"`), or exactly `N` when the
literal without its null fills the array, in which case the null is
dropped, "if there is room" (`init_string_drop_null`, `char s[3] =
"abc"`; no byte beyond the array is written). A shorter literal is
zero-filled (`init_string_zero_fill`, `char s[5] = "ab"`). Each unit
takes the width of the element type (`init_string_wide`, `wchar_t w[2]
= L"ab"`). A literal longer than the array by more than its null
violates 6.7.9p2 (no initialiser may provide a value for an object
outside the entity). By default the frontend rejects it
(`init.string-too-long`, `frontend_too_long`). The rule has no case for
such a step (`init_string_too_long_stuck`), which the frontend never
emits. With `-fpermissive` the frontend instead warns and keeps the first
`N` units, as GCC does (lean-c-frontend #45), and emits the truncated
step (`units.size = N`). The rule runs that step: the semantics is then
that of the program GCC's extension makes of the constraint violation,
not of C17, which gives it none. For an array with static storage
duration (at file scope, or `static` at block scope) the frontend
flattens the same initialiser to bytes (`StaticInit.string`), and the
startup memory holds them like any other static initialiser.

**Refusals.**

* An automatic array's string step (`InitStep.string`; for its premises
  see `C.Step.initString`) into an array with a volatile part, or inside
  a volatile object (see `C.volAbove`; the member `s` of `volatile
  struct { char s[3]; } x = { "ab" };`, 6.5.2.3p3, 6.7.3p9), initialised from
  a literal (`volatile char s[3] = "ab"`, or the wide `volatile unsigned
  short s[3] = u"ab"`, 6.7.9p15) has no rule
  (`init_string_volatile_stuck`, `init_string_volatile_member_stuck`).
  The steps are taken in order, so a volatile store after it among the
  frontend's steps cannot be made before it: in `struct { volatile char
  s[3]; volatile int n; } x = { "ab", 1 };` the write of `n` never
  happens (`vol_string_step_pending`). The order is that of the elaborated steps, which are in layout
  order, not the source list's order (6.7.9p19): with designators
  (`{ .s = "ab", .n = 1 }` for `n` laid out first) the write of `n` comes
  first. This is the existing designator limitation of *Volatile
  accesses* (issues #79, #123), which `lean-cc` refuses.
  The refusal is because the elements' writes are volatile accesses
  (5.1.2.3p6), events of the trace in order, which one bulk write does
  not make, and `VolStep` has no case for a string step. Stuck, not
  undefined. The steps are taken first pending step first, so a later
  store of the same list is not made, nor its initialiser evaluated,
  before the stuck string step (`{ "ab", external() }` gets stuck before
  calling `external`); a store laid out before the string step is made
  first, including one to a member that is volatile only through its
  enclosing object (`volatile struct { int n; char s[3]; } x = { 1, "ab"
  };`: `Step.initStore` sees `n`'s declared type, as everywhere in the
  semantics, where the events of a volatile structure object are not
  modelled yet, *Volatile accesses*), and its initialiser's events are
  made, as for any refused construct reached after an effect.
  <a id="c17-138"></a>*Less defined than C17 (6.7.9p14, p15, 6.5.2.3p3), for automatic
  initialisation: kept out by* `slice.init`
  (see `Slice.strArrOk`; tests/intake/reject/string-init-volatile.c, and the member of a
  volatile structure in tests/lean/IntakeTests.lean), besides
  `slice.type` for the volatile object itself. A static one (`static
  volatile char a[3] = "ab";`, or a file-scope volatile structure with
  such a member) takes no string step: its bytes are flattened startup
  data, with no `slice.init` (tests/lean/IntakeTests.lean); for which
  checks refuse it see `Slice.checkGlobal`, `Slice.checkCompObj` and
  `Bounds.checkGlobal`. For an
  automatic volatile object with a designated initialiser (`volatile
  struct S x = { .s = "ab" };`, tests/intake/reject/string-init-volatile-designator.c,
  `slice.volatile-designator`) see `Driver.frontendSlice` and
  `Driver.VolInit.volDesignators`.
* An array of an enumerated type initialised from a wide literal (C17
  6.7.9p15 allows one whose element type is compatible with `char32_t`,
  say): for an automatic one (an `InitStep.string`) see
  `C.Step.initString`; for a standalone static one see
  `C.Linked.WF.defTypes` and `C.objSize`. <a id="c17-139"></a>*Less defined than C17
  (6.7.9p15, 6.7.2.2p4), for these two: kept out by* `slice.type` (the
  array of enumerations, at file scope or automatic) and, for an
  automatic one, `slice.init` (tests/lean/IntakeTests.lean, `enum E a[]
  = U"ab"`). A member of a static structure has startup bytes in the
  semantics (see `C.initBytes`); the intake refuses its type, an intake
  restriction (see `Slice.checkCompObj`).
* For the units the intake refuses see `Slice.prune` and
  `InSlice.strings` (`slice.string`), and for the uses `Slice.checkExpr` and
  `Slice.ExprNode.forbidden?`: the compiler emits no literal objects yet. An array
  initialised from a literal is in the intake (docs/design/SLICES.md,
  *Arrays initialised from string literals*), by two paths (a later
  designator overriding an element, `{ .a = "ab", .a[2] = 'x' }`,
  6.7.9p19, makes the frontend expand the literal into scalar
  initialisers instead, as for any other array). An automatic
  one is an `InitStep.string` of code units, referencing no
  `StringData`: see `Slice.compInitStep` and `Slice.strArrOk`
  (`slice.init`), and for the rule `C.Step.initString`. A static one is
  a typed `StaticInit.string` of code units: see `Slice.checkStaticInit`
  and `Slice.checkGlobal`; its startup bytes are the frontend's
  flattened `GlobalInit.flat`, as for every static initialiser. `slice.string` refuses the
  `Program.strings` entries that survive `prune`. The automatic
  initialisation of the rows of an array of arrays from literals stays
  refused (`Slice.rowsOnPath`, also through a structure member); the definition
  of a file-scope static structure with such a member is accepted, each row a typed
  `StaticInit.string` and its startup bytes the enclosing initialiser's
  flattened `GlobalInit.flat` (`C.initBytes`), though indexing the rows is outside
  the slice. The check is
  on the unit's `strings`, after `prune` has removed the literals that no
  definition it keeps designates (`Slice.funStrs`, `Slice.globalStrs`):
  those of the unused header definitions it removes, and those the
  frontend records but folds away (`sizeof "abc"`); for such units'
  verdicts see `Slice.prune` and `Slice.intake` (`unused_helper_string_pruned` in tests/lean/IntakeTests for
  the header definitions; the `intake?` guard on `sizeof "abc"` there
  for the folded operand). The compiler's proofs therefore see units with no
  retained literal objects (`Linked.strs = []`, `Proof.Lower.strs_nil_of_lower`); the
  semantics, which is larger than the intake, has the rules above.
* `__func__` (6.4.2.2) is a `StringData` like any other literal, of the
  frontend's making; the semantics treats it the same.

## Linking (`Program.lean`, `Closed.lean`)

The semantics is defined for a list of translation units (`Linked`); one
unit is the list of length one. Every symbol (`Sym`) with external
linkage is one entity in the whole program (6.2.2p2) and has one block;
one with internal or no linkage is its unit's own (6.2.2p3, p6), so two
units' `static int s` are two blocks (`resolve_static_distinct`). Block
`i` of the startup memory is symbol `i` of `Linked.syms`; the string
literals' blocks follow (*String literals*): each unit's literals are its
own objects, which linking concatenates and never merges.

**Names sharing a symbol (design note).** Since lean-c-frontend 521a0a90
(decision 39e, kim-em/lean-c-frontend#153) a reference to a file-scope
object or function is `VarRef.global symbol name`: `symbol` is the
symbol's spelling (`symOf` makes the linked `Sym` from it and the
entry's linkage) and `name : Option String` the C name it is made through,
`none` for the name of the symbol's own entry, `some n` for another C name
that an `__asm__` label makes share the symbol (`extern int g __asm__("f");`
after `int f;`, an entry of `Program.sharedGlobals` or
`Program.sharedFunctions`). The design: the identity of the referenced
entity is the symbol, and its linkage comes from the symbol's entry
(`declLinkage P s`), never from the name the reference goes through.
Declaration information specific to the other name (`_Noreturn` on its
declaration, for example) is left to the follow-up that admits `some n`. The
runtime expression and direct-callee rules take `name = none` only
(`Red.globalVar`; the callee resolution and the renaming of symbol
resolution in `LinkAttrs.lean`, `directCallee`, `mapExpr`), and the
intake refuses a reference through another name in the definitions and
initialisers it checks (with `slice.asm-shared` where its node's check
reaches it, `ExprNode.forbidden?`, `checkCallee`, `checkStaticInit`; a
kept other name's own body, `sharedFunctions`, is not checked, a call
through that name being refused). A typed static
initialiser through another name is not resolved by the rules; lifting
the refusal needs [#407](https://github.com/kim-em/lean-verified-c-compiler/issues/407).

**The profile of each unit** (`Profile.lean`, `Linked.profile`; decision
51; the design is docs/design/C17-PROFILE.md, PR #228). Each unit has a profile: the choices
C17 leaves to the implementation that GCC makes selectable by flags,
one field each for effective types (6.5p7, `Aliasing.unchecked`: not
enforced, *Effective types*), `restrict` (6.7.3.1, `Restrict.ignored`),
the contraction of floating expressions (6.5p8, `FpContract.off`), the
termination of iteration statements (6.8.5p6, `LoopProgress.preserved`:
a loop that does not terminate diverges) and signed overflow (6.5p5,
`SignedOverflow.undefined`). Each of these choice fields has one value,
the one the rest of this document describes, so no rule reads them yet;
a second value comes with the rules that read it. The profile also
records the unit's edition of C (`Profile.std`, `.c99` or `.c17`;
decision 70(b)), which the library clauses of the contracts read
(*External contracts*, *Edition-indexed library clauses*); every other
rule is the same at both editions (*The profile and its costs*, *The
edition and the C99 citations*). The profile is per unit,
as GCC's flags are; `Linked.link` keeps each unit's. The main theorems
take each unit's profile from its options (`Opts.profile`, `Main.srcOf`),
which the driver sets from the flags and the edition from `-std=`
(docs/DRIVER.md, *The profile*, *Dialect*).

**How calls become internal.** A call through a pointer to a function
block that one of the units defines runs that definition
(`CallStep.internal`), with no event and nothing shared. Linking two sets
of units (`Linked.link`) therefore turns each `extCall` of a function the
other set defines into an internal call, and each `callIn` that the other
set would have made into an internal call too: the events disappear from
the trace exactly for the functions that become defined
(`call_add_silent`).

**Unused declarations.** Only the symbols a unit defines, and those its
definitions refer to (`usedSyms`: in function bodies and in the address
items of static initialisers), are symbols of the linked program
(`unitSyms`). This is the intake's policy (`VerifiedCCSpec/Frontend/Slice.lean`:
a declaration is checked only when used), so `extern double unused;`
from a header neither needs a type of the slice nor a startup block
(`unused_decl_ignored`). Every declaration of a symbol that is in the
program, used or not, takes part in the compatibility check below.

**Symbol compatibility** (`Linked.WF`): at most one definition of each
symbol in the program (6.9p5); a symbol is an object or a function, not
both; all declarations of a symbol have compatible types (6.2.7p2), with
identical qualifiers for objects (6.7.3p10); objects are declared with a
type of the slice, or as an array of scalars of unknown length (6.7.6.2p4,
completed by another declaration), except a declaration its unit does
not use (`Linked.DeclUsed`), which may have any type, `struct s;
extern struct s g;` included (6.7.2.3p8), as long as it is compatible
with the others and its alignment divides the definition's (C17
6.7.5p8 also asks that `_Alignas` specifiers be equivalent, which
neither this nor the driver's link check sees: the elaborated units
keep only the effective alignment; docs/TRUST.md, issue #91); the units
were elaborated for the
same target; an old-style definition (a K&R one, or `int f() { ... }`,
which the frontend gives no prototype and `knr = false`) agrees with
every declaration of it that has a prototype: no ellipsis, as many
parameters, each compatible with the promoted type of the definition's
parameter (6.7.6.3p15, 6.2.7p2; `Linked.WF.knrProto`,
`knr_proto_unlinkable`, `empty_oldstyle_proto_unlinkable`: `int f(int);`
does not link with `int f() { return 0; }`), whether or not any call
is made through the prototype; all declarations of an object agree on
whether it is thread-local, and no static initialiser takes the address of, or names,
a thread-local object (`tlsAgree`, `tlsNoAddr`, `tlsNoRef`: *Thread-local
storage*); and a symbol with internal linkage that
the program uses is defined in its own unit (6.9p3: the environment
cannot define it, so `static int f(void);` called but never defined does
not link; `Linked.WF.localDef`, `static_fn_undefined_unlinkable`). The
open semantics, like the closed one, starts only from units that link
(`openInit`, `openInit_requires_WF`).

### Type compatibility (`tyCompat`, `qtCompat`, `funCompat`, `Linked.CompatTy`)

Types are compared by their meaning, as C compares them: the typedef name
a type was written with (`QualType.written`, spelling metadata) never
counts, and qualifiers do. The frontend's own `QualType.same` is
`partial`, so the semantics has its own total, structural relation, and
the one C asks for between declarations (6.2.7p2) and between a call and
the function called (6.5.2.2p9) is compatibility (6.2.7p1):
the same integer (6.7.2p5), floating or complex kind,
pointers to compatible types with identical qualifiers (6.7.6.1p2),
arrays of compatible element types whose lengths agree when both are
integer constant expressions: an incomplete, variable (`[n]`) or
unspecified (`[*]`) length is compatible with any (6.7.6.2p6,
`arrayLenCompat`; the compatibility is of the types, statically: when
both lengths are evaluated and differ, 6.7.6.2p6 also makes undefined
the evaluation that needs them compatible, which the slice does not
reach, as it has no variable length arrays; the source semantics
checks it only in `vmPtrDiff` (`SameVmSize`) and `va_arg` (`VaShape`),
*Variable length arrays and `alloca`*), the atomic versions of compatible types (6.2.5p27,
6.7.3p11: an atomic type is compatible with no non-atomic one; its
recorded alignment does not take part, and its recorded size must agree,
a model requirement: 6.2.7p1 can make structures of different sizes
compatible across units, `char data[]` with `char data[8]` as last
members, 6.7.6.2p6, which `CompMatch` excludes too; the frontend's size
0 for an atomic structure or union incomplete in its unit matches any,
*Atomics*), and functions with
compatible returns and, if both have prototypes, the same number of
parameters, compatible unqualified parameter types and the same
ellipsis; if only one has a prototype and the other is a declarator
with an empty identifier list that is not part of a definition, the
prototype has no ellipsis and no parameter type that the default
argument promotions change (6.7.6.3p15; `compat_semantic`). The other
rule of 6.7.6.3p15, for a prototype against an old-style definition
(the same number of parameters, each compatible with the promoted type
of the definition's, so `int f(int);` does not agree with `int f() {
return 0; }`), is not in `tyCompatIn`, whose function types do not
record whether they come from a definition: `Linked.WF.knrProto` asks
it of every old-style definition and each prototype of its symbol. An atomic type counts as changed when
its non-atomic type is (`_Atomic short` is, `_Atomic int` is not;
`compat_atomic_promo`). This is GCC's resolution of an unclear point:
C17 does not say whether the promotions apply to an atomic integer type
(6.2.5p27 makes `_Atomic short` a type distinct from `short`, and the
promotions are not preceded by the atomic lvalue conversion of
6.3.2.1p2), and GCC reports `int f();` and `int f(_Atomic short);` as
conflicting while accepting `int f(_Atomic int);`. The frontend takes
the other reading: its `selfPromoting` counts every atomic type as
unchanged. So it accepts `int f(); int f(_Atomic short);` in one unit
and merges the two into the prototype. The semantics refuses the same
declarations when they are in two units (`link_compat_c17` tests both
placements), so the result depends on where the declarations are
written. Aligning the two is a frontend change, outside this
repository. For now this cannot be reached: the intake refuses atomic
parameters (`profile.atomics`).
`Linked.CompatTy L u₁ u₂` takes the units of the two types, so that
tagged types, whose table indices are per unit, can be compared through
their entries: it is `tyCompatIn R (Linked.enumRel L u₁ u₂)` for some
relation `R` between the two units' composite tables (the witness of
`Linked.CompatBy`) that relates only entries of compatible definitions
(`Linked.CompRel`), and, within one unit, an entry only to itself (a
unit's table has one entry per type, 6.7.2.3p5). The relation between
enumerated types is no witness: it is fixed, `Linked.enumRel`, below. Two
structures or unions match (`CompMatch`) with the same tag (or none for
both) and kind and, if both are complete, a one-to-one correspondence
of their members (`memberMatch`: the same names, offsets and bit-field
data, and types compatible by `R` and `Linked.enumRel`) and the same size
and alignment, whether or not GCC's `packed` attribute was written (it
is no C type information; the layout it gives is what is compared:
`union __attribute__((packed)) U { char c; }` and `union U { char c; }`
are compatible, `compat_packed_layout`); a structure's members correspond in order, a
union's in any order (6.2.7p1; `MembersCorrespond`: some reordering of
one matches the other member by member; `compat_union_any_order`).
A member's recorded alignment (`Member.align`) is not compared
(`compat_member_align`). The frontend does not keep alignment specifiers
(`_Alignas(4) int x` and `int x` both have 4), and the driver refuses
them on members before elaboration (*Structures and unions*). So in the
driver's units the field holds only GNU layout data: what `packed` or
`aligned` makes of the type's alignment, or an atomic type's recorded
alignment, which the frontend can give differently for one type
(https://github.com/kim-em/lean-c-frontend/issues/162). The
layout is compared through the offsets, the bit-field data and the
structure or union's size and alignment. Packing a member can change that
layout: `union U { unsigned b : 3; }` has size and alignment 4, and 1
with `b` packed, so those do not link. Where another member keeps the
layout, it does not: `union U { int x; unsigned b : 3; }` links with
the same union with `b` packed, in another order, and so does
`struct S { int x; int y; }` with `x` packed. Members that differ only
in an alignment specifier therefore match, where 6.2.7p1 makes the
types incompatible (*Known imprecisions*).
For recursive types (`struct node { struct node *next; }`) compatibility
is the largest such relation, so any one shows it; the linking check
builds a candidate of the composite pairs the types meet (for unions,
the unnamed members paired in order among those of one key, `unnamedKey`:
the member's shape and, recursively, the keys of its members, in order
for a structure and sorted for a union, down to the names and the
unnamed bit-fields' layouts and types), prunes it to the pairs that
match, and checks it (`Driver.CLinkCheck.compatB`, `compatB_sound`). It
finds a union's correspondence in the order written or greedily (`corr`,
of the members sorted by name, an unnamed one by its key, when the
sorted keys agree: each member takes the first one left that it
matches). Two unnamed members of one union with one key make no name
accessible and are alike down to their bit-fields, so the greedy choice
loses nothing; it can miss a correspondence only where the key cannot
tell unnamed bit-fields of two enumerated types apart (it records an
enumerated type by its tag, or without one by its constants, the
tables' indices being the units' own, so two of one tag declared in
different scopes look alike), or where an unnamed bit-field of an
enumerated type corresponds to one of its compatible integer type and
another unnamed bit-field of the union keeps a key of either from
telling them apart (the check tries a second key, recording a complete
enumerated type by its compatible integer type, 6.7.2.2p4, which finds
the correspondence unless two such enumerated types then look alike,
or the bit-fields sit in an unnamed structure, whose key records the
tag), or in an elaborated AST whose union makes
one name accessible twice (a constraint violation, 6.7p3 with
6.7.2.1p13, which the frontend refuses), as the key records a named
member's name, not its type, or in a union with two anonymous atomic
structures whose members share names (`_Atomic struct { int x; };` and
`_Atomic struct { unsigned x; };`), which the frontend accepts, as it
makes no name visible through an atomic member, and whose keys are one,
so they are paired in order (DriverTests `link_compat_c17`; the driver's
guard on atomic members refuses them anyway), or where the 64-bit hashes by which a key
records its nested anonymous members' keys collide (`canonKey`): such
units are refused, the check being
sound, not complete. Enumerated types are
compared through their entries too (`Linked.enumRel`, `enumMatch`;
6.2.7p1): across units, the same tag (or none for both) and, if both are
complete, the same constants, names and values, in any order (a
one-to-one correspondence: the names of one enumeration's constants are
distinct, 6.2.1p4); within one unit, an entry only with itself (one entry
per enumerated type, 6.7.2.2p4). An incomplete entry (a GNU forward
reference, `enum e;`) is compatible with any entry of its tag
(`enum_match`, `enumRel_units`, `link_enum_by_constants`). An
enumerated type is also compatible with its compatible integer type
(6.7.2.2p4), the one its unit's table records (`EnumInfo.compatible`,
GCC's choice: `unsigned int` if no constant is negative, else `int`, or
a wider type that holds the constants; with GCC's `packed`, the
smallest character or `short` type that does, or failing those the type
it would have without `packed`: `enum __attribute__((packed)) E { A =
65536 }` is compatible with `unsigned int`), across units and within
one (`Linked.enumRel`'s `left` and `right`, `Linked.enumInt`): `enum e
f(void)` and `unsigned f(void)` are compatible for an `e` whose
compatible type is `unsigned int`, and so are `enum e *` and `unsigned
*`, and two `struct S` whose members are `enum e x` and `unsigned x`
(`compat_enum_int`, `compat_enum_ptr`, `callback_struct_enum_member`).
An incomplete enumerated type (a GNU forward reference) has no
compatible type yet (6.7.2.2p4: it is incomplete until the closing
brace), so it is compatible with no integer type. For the default
argument promotions (6.7.6.3p15), an enumerated parameter is changed as
its compatible type is (`promoChangesIn`: its rank is that type's,
6.3.1.1p1, so it promotes to `int` or `unsigned int` when that rank is
at most `int`'s, 6.3.1.1p2, which it is compatible with exactly when its
compatible type is one of these, and is left unchanged above it, as
with `unsigned long`): `int f();` and `int f(enum e x) { ... }` are compatible, as GCC
has them, and so with `_Atomic(enum e)`; with a packed `e` (`unsigned
char`), not (`compat_enum_promo`). A structure that ends in a flexible
array member (6.7.2.1p18) is compatible with one that ends in an array
of fixed length otherwise alike, as their last members' types are
(6.7.6.2p6): whether a structure has one (`hasFlexibleArray`) takes no
part in `CompMatch`, so `struct S { long a; char b; char c[]; }` and the
same with `char c[1]` are compatible (`compat_flexible`). `CompMatch`
still asks for the same size, offsets and alignment, a requirement of
the model rather than of 6.2.7p1, so `struct S { char tag; char data[];
}` and the same with `char data[1]`, of sizes 1 and 2, are not
(`compat_flexible_layout`). The alignment of an aligned typedef
(`typedef int AI __attribute__((aligned(8)))`, which the frontend
records with the qualifiers, `Quals.align`) is no qualifier and takes no
part (`qtCompatIn` and `Linked.WF.sameObjType` compare `Quals.cvr`): `AI
*` and `int *` are compatible, as GCC has them, also as a member's type
(`compat_aligned_typedef`, `compat_aligned_member`); `extern AI g;` and
`int g;` declare one object, whose alignment `Linked.WF.alignDef`
compares. Three departures from 6.2.7p1, each a restriction (C says
the types are compatible; here they do not link, so the program has no
semantics). That two enumerated types agree on having a fixed
underlying type, and then on that type, is no departure: C23 6.2.7p1
asks it (`enum e : unsigned int { A };` and `enum e { A };` are
incompatible), and on one target compatible underlying types are the
same type. The three: First, the layout `CompMatch` asks, above.
Second, `Linked.WF.knrProto` refuses every
old-style definition that a prototype declares with a parameter whose
recorded incoming type is atomic and changed by the promotions
(`promoChanges`, which has no enum tables: `_Atomic` of an integer type
of rank below `int`, of `float` or of any enumerated type, also one
whose compatible type is `unsigned int`, which `promoChangesIn` counts
as unchanged), whatever the prototype. Since lean-c-frontend 1c6036c
(#143) the frontend records an atomic parameter's incoming type with
its base promoted (`_Atomic short` comes in as `_Atomic int`), so the
guard does not fire on what it gives for an integer or floating base.
It still fires for `_Atomic enum E` when `E`'s compatible type survives
the promotions unchanged (`unsigned int` or `int`): the frontend keeps
that type as it is (`knrPromote`: the promotion would only replace `E`
by its compatible integer type), and `promoChanges` counts every
enumerated type as changed, so such a definition does not link with any
prototype, a matching `_Atomic enum E` one included (C17 6.7.2.2p4,
6.7.6.3p15; a restriction). An enumeration whose compatible type
promotes, such as `enum __attribute__((packed)) E { A, B }` (compatible
type `unsigned char`, 6.3.1.1p2), comes in as `_Atomic int`, as an
integer base does, so the guard does not fire: `int f(_Atomic int);`
against `int f(x) _Atomic enum E x; { ... }` links, as GCC 11 accepts it
(converting the byte on entry). Binding that parameter is a separate
question (`EnumParams`, above). For the integer case, `int f(_Atomic int);` against
`int f(x) _Atomic short x; { ... }` links (DriverTests
`link_compat_c17`), as GCC 11 accepts it (Clang 15 refuses it), and `int
f(_Atomic short);` against it does not, the incoming `_Atomic int` not
being compatible with `_Atomic short`. Other atomic parameters
(`_Atomic int`, `_Atomic(int *)`) promote to themselves, so their
recorded types are compared as they are, and GCC 11 and Clang 15 accept
the matching declarations.
DriverTests `link_compat_c17` checks this project's refusal, not the
host compilers. Third, two complete enumerated types without a fixed
underlying type must also have the same compatible integer type, which
differ for the same constants only with GCC's `packed` attribute or
`-fshort-enums`. The semantics has no values of enumerated or atomic
types in structures and unions (*Restrictions*). A complex member has
its rules (its loads, stores and parts, and `Red.memberVal`'s decoding
of it; *Complex types*), but complex types stay outside the intake,
ahead of compiler support. So the intake still refuses a structure or
union reaching an enumerated, complex or atomic member from any symbol
a unit defines or uses
(`Slice.checkLinkReach`), and the link check refuses one reached from
any declaration of a linked symbol
(`Driver.CLinkCheck.enumUnitsOK`, part of `Driver.CLinkCheck.wfCheck`,
which the driver's post-link gate runs, and `--check-image` of C units
alone; `--check-image` mixing a registry `--unit` with a `--c-unit`
does not run it, as it does not run the rest of the link check:
`Driver/CheckImage.lean`; issue #91). An enumerated type elsewhere in a
declaration's type is compared by its constants (a prototype returning
`enum e { A }` fails against a definition returning `enum d { B, C }`),
and the intake refuses it in a declaration the unit uses or defines, as
an enumerated type is not a type of the slice. The member-type guard is a
restriction, not a guard against a gap in `Linked.WF`, which
`wfCore` checks soundly but not completely. An unused declaration is
not refused. That leaves a gap: two units whose unused declarations of
the same function have incompatible enumerated types (`enum e { A };
enum e f(void);` in one, `enum q { B, C }; enum q f(void);` in the
other) link, although C17 6.2.7p2 makes declarations of one function
with incompatible types undefined. No unit uses or defines the
function, so it is no symbol of the link and its declarations are never
compared, and the model's behaviour of the program does not depend on
them. Such an unused declaration still takes part in the comparison
when the function is a symbol of the link, where `tyCompatIn` relates an
enumerated type to its compatible integer type (C17 6.7.2.2p4): `enum e
{ M = -1 }; enum e f(void);`, unused in one unit, links with another
unit's `int f(void)` definition (issue #130; `link_enum_signature_gap`). A caller with
elaborated units that have not passed the intake (`Slice.check`) gets
`Linked.WF` from the link check, but not the slice's other restrictions
(issues #111, #121). For a
K&R definition, 6.7.6.3p15 also compares a prototype's parameters with
the definition's promoted ones (`funCompat` cannot: a function type does
not record the definition's parameters); the linking check does
(`Linked.WF.knrProto`), and a call checks the arguments against them
too (`ArgsOK`).

**Tentative definitions.** The frontend merges the tentative definitions
of one unit into one zero-initialised definition (6.9.2p2). Two units
that each have a tentative (or any) definition of the same symbol do not
link (6.9p5: undefined in ISO C; GCC's default `-fno-common` rejects it
too), so they have no semantics.

**Visibility and interposition.** `Linked.WF` rejects symbol attributes
(weak, alias, section, visibility, used) and inline-only definitions:
units with them have their semantics through symbol resolution
(*Linkage attributes and inline definitions*), whose result has none.
`Linked.WF` does not look at `GlobalVar.common`; a common symbol is
refused by resolution (`ResolveOK.noCommon`) and by the intake
(`Slice.checkGlobal`). The link is an executable, PIE or not, and its
units may be compiled under any code model (`nonPic`, `pie`, or `pic`
for `-fpic` and `-fPIC` objects); a definition in the executable binds
every reference from the executable:
no other component can interpose it. TODO (code-model slices): shared
libraries, where a default-visibility definition can be interposed, so a
call to it is not known to be internal.

## Linkage attributes and inline definitions (`LinkAttrs.lean`)

The frontend's units record GCC's symbol attributes (`SymbolAttrs`:
`weak`, `alias`, `section`, `visibility`, `used`), the `common` attribute
(`GlobalVar.common`) and whether a function definition is only an
inline definition (`FunctionDef.inlineOnly`, C17 6.7.4p7). The semantics
of linked units (`Linked.WF`, `InitMem`, `openLTS`, `closedLTS`) refuses
the attributes and inline-only definitions (`Linked.WF`). It ignores
`GlobalVar.common`: a lone common tentative definition is an ordinary
object there (`InitBlock.objUnit`). `ResolveOK.noCommon` or the intake
rejects it. Units that have them get their meaning from **symbol
resolution** (`Linked.Resolves LE L L'`), which does what the static
linker does and maps them to units without attributes. Those units then
run in the existing semantics. This is a model choice: resolution is a
rewriting of the units' declarations and references, not new rules of
`Red` or `Step`.

**The semantics** of units `L` is the union of the semantics of their
resolutions. `openLTSA E` and `closedLTSA E` are the open and closed
semantics of the resolution that the state carries, which no step
changes (`closed_step_carries`, `open_step_carries`, `mix_closed_steps`,
`mix_resolution_kept`; both resolutions of an inline-only definition
start and boot, `mix_boots`), and `openInitA LE L`
and `closedInitA LE L` start from the initial states of any resolution
of `L`. `closedInitA` also requires that the environment does not
override `main`, and that a unit defines it (`Linked.mainDefined`, by a
body: a function alias named `main` has none, `main_alias_not_defined`). A foreign strong `main` prevailing over the units' weak one, or a
shared library's `main` when no unit defines one (GCC 11 links and runs
such a non-PIE executable), would be the program's entry, and the closed
semantics boots a unit's `main` (`main_overridden_no_closed_start`,
`foreign_main_no_closed_start`). Every resolution is included, so the behaviours are those of all
the choices resolution leaves open (below). Take units with no common symbol, no
inline-only definition, and no attribute other than (non-alias)
attributes on declarations of no symbol of the link: nothing defines
the symbol, and nothing in the unit refers to it (`Linked.plain`;
`Linked.inertObj`, `Linked.inertFun`; `inert_attrs_plain`). An unused
weak declaration of a symbol that another unit defines is not of this
kind: `Linked.WF` looks at every declaration of a symbol of the link,
so resolution drops the attribute (`live_decl_attrs_stripped`). In the
link environment that overrides nothing and leaves nothing undefined
(`LinkEnv.plain`), the only resolution of such units is `L` itself
(`resolves_plain`). The open semantics then coincides with the existing
one (`openInitA_plain`; the steps are `openLTS L`'s). So does the closed
semantics, provided no unit declares `main` `inline` or `_Noreturn`
and the external `main` has the C name `main` (no assembler name such
as `int entry(void) __asm__("main")`; `closedInitA_plain`,
`Linked.noInlineMain`; the check sees the frontend's merged
declarations, *Known imprecisions*), and a unit defines `main`
(`Linked.mainDefined`). The existing closed semantics checks neither
(C17 6.7.4p4; without a unit's `main` its start state cannot boot,
`CStep.boot` needing `MainDef`, though `CStep.bootUB` still takes an
undefined static initialiser to undefined behaviour, while `closedInitA`
has no such initial state at all), and
`closedInitA` checks both; the steps are `closedLTS L`'s. That gap of
`closedInit` is documented here, and a queued follow-up makes
`closedInit` itself require a unit-defined `main`. The driver's
freestanding link (`-nostdlib`), whose startup code calls `main`,
already refuses one without an `int main(void)` defined by a checked
unit (`Driver.CLinkCheck.mainProblem`): one that lean-cc compiles in the
same invocation, or one replayed from the record of a lean-cc object
(`lean-cc -c main.c`, then a `-nostdlib` link of `main.o`); a foreign
object's `main` is refused.
Its image check also requires the startup code to call that compiled
`main` (`Driver.CheckImage`, "the startup code's main is not in a unit
compiled here"). A hosted link does not go through that check. The intake (`Slice.check`)
refuses attributes on definitions and on declarations that something
refers to, and does not look at the others. It does so unit by unit,
while `Linked.plain` is a property of the link. Units it accepts are
not `Linked.plain` when one has an unused attributed declaration of a
symbol that another defines (`live_decl_attrs_stripped`). The intake's
references (those of the definitions it checks) may also differ from
the ones `inertObj` counts (`usedSyms`, `typedRefs`). Intake acceptance
alone therefore does not give the premise of `resolves_plain`, and the
switch must state `Linked.plain` as its premise. The main
theorems (`VerifiedCCSpec/Correctness.lean`) are still stated with
`openLTS`. They can switch to `openLTSA` without changing what they say
of the units they cover today. That switch changes the statement's text and waits for
the human.

**The link environment** (`LinkEnv`) says what the rest of the link does
with the units' external symbols, as far as resolution sees it.

* `undefined s`: no component that the link selects (the foreign objects,
  the static and shared libraries) defines `s`. Only a weak reference
  may stay undefined (`ResolveOK.weakRefs`: an undefined strong
  reference does not link).
* `overrides s`: a foreign object file linked into the executable has a
  strong definition of `s`, which prevails over a weak definition in
  the units. A shared library's definition never prevails over the
  executable's (the dynamic linker searches the executable first). Such
  a definition must not meet a strong definition of the units
  (`ResolveOK.envStrong`: two strong definitions do not link), and the
  environment does not both define a symbol and leave it undefined
  (`ResolveOK.env`).

`LinkEnv` is a fact about the foreign components, as the contracts
(`EnvSpec`) are. A symbol that is neither undefined nor overriding, and
that no unit defines after resolution, is defined by the environment as
before (`InitBlock.objEnv`, `fnEnv`), and its contract applies. A unit's
definition that resolution keeps (a strong one, or a weak one nothing
overrides: `weak_alone_kept`) is the unit's, not the environment's. A
symbol of the environment is in the startup memory only if a unit
still names it, so an external symbol of the units must still be one
after resolution, unless it is null or an alias renamed to its target
(`ResolveOK.extKept`; a symbol counts when a unit defines it or refers
to it as its external identifier, `Linked.usedExt`, a unit's `static` of
that name being another entity, 6.2.2, `static_ref_not_ext`; not for an inline-only body alone, which 6.9p5 does not ask to
have an external definition when unused, `inline_unused_not_kept`; a
weak definition overridden with a surviving reference stays the
environment's, `weak_env_override_kept`; also a function defined only by an unreferenced
weak alias that the environment overrides, which has no body,
`Linked.funAliasDef`, `env_alias_kept_refused`). Without that, a weak `f` that the environment
overrides and that no other unit names (`env_kept_refused`), or a
foreign `f` that only a dropped weak body names
(`foreign_kept_refused`), would have no block, and a foreign object's
pointer `p = f`, which a unit calls as `p()`, would have nothing to
point to (**model restriction**: such links, valid with GNU ld, are
refused). The same holds for a choice of an inline copy that leaves
the environment's external definition unnamed: that choice is refused. Likewise a symbol of the units with internal
linkage must still be one (`ResolveOK.localKept`,
`local_kept_refused`), so `Linked.WF.localDef` checks it: a dropped weak
body's use of a `static` function that is never defined violates 6.9p3.
GNU ld does not necessarily reject it (GCC 11 at `-O0` only warns and
leaves `s` undefined, which GNU ld may bind to another unit's external
`s`); the refusal follows C17. The exception is a block-scope `static`
of an inline-only body GCC emits nothing for (`deadStatic`), which
resolution drops with that body (`Linked.deadSym`; `pack_static_resolves` establishes `Resolves`
for such units). A statement for attributed units would derive
`LinkEnv` from the foreign components' symbol tables. Ambiguous cases are
refused, not modelled. A *weak* definition in a foreign object meeting a
weak definition of the units is chosen by link order, which `LinkEnv`
cannot say. Such a link is outside the semantics: a statement using
`LinkEnv` must exclude it in its link check.

**`weak`** (GCC manual, *Common Function Attributes*, `weak`; the ELF
symbol binding `STB_WEAK`).

A dropped weak function definition must have a prototype and no K&R
body (`ResolveOK.weakProto`, `weak_knr_dropped_refused`). Otherwise its
parameters would need checking against the prevailing definition's
prototype (6.7.6.3p15), which the declaration it becomes no longer
meets.

* A weak definition is **dropped**, and becomes a declaration
  (`Linked.overridden`, `Linked.dropped`), when a unit defines the
  symbol strongly, when the environment's definition prevails, or when
  an earlier unit defines it weakly too. The ELF linker keeps the first
  weak definition in link order, and the order of `L.units` is the link
  order. References to the symbol from the unit of a dropped definition
  resolve to the kept one: the definition can be overridden. This is a
  guarantee of the model that GCC does not always give: it may fold a
  read of a weak `const` object to its own initialiser (at `-O2`, in a
  non-PIE executable, `return w;` of `__attribute__((weak)) const int w
  = 1;` returns 1 against another unit's `const int w = 2;`), which the
  semantics never does. A dropped object
  definition loses its initialiser, and the kept one gives the startup
  value (`weak_obj_overridden`). An alias of a
  definition that is dropped (`aliasable`, `alias_overridden_target_refused`) is refused. The ELF linker
  would keep the dropped definition's code under the alias, which is
  obscure.
* A weak **reference** that nothing defines (`Linked.nullSym`: no unit
  defines it, and the environment leaves it undefined) has the null
  address, the value the ELF linker gives an undefined weak symbol.
  Resolution replaces every reference to it by `*(T *)0` (`nullDesig`,
  with `T` the reference's type), the decay of a weak array `xs` (or of `*&xs`, or of
  `*(T (*)[])&xs`: a null pointer converts to a null pointer, 6.3.2.3p4,
  whether the frontend gives it as `pointerToPointer` or, to the same
  pointer type, as `cast`;
  `nullArr`, `nullAddr`) by a null pointer constant (`weak_array_null`,
  `weak_array_deref_addr_null`, `weak_array_cast_null`,
  `weak_array_same_cast_null`), and the address in a static initialiser by eight
  zero bytes (`mapItem`). A declaration that makes the symbol weak
  only after a use of it (`extern int w; ... &w ...; extern int w
  __attribute__((weak));`) is an error for GCC ("declared weak after
  being used") only when it has already relied on the address being
  non-null: `int f(void) { return &w != 0; }` before the weak
  declaration is refused, which GCC folds to 1, but `int *p = &w;`
  before it links, and `p` is null when `w` is undefined (GCC 11). The
  frontend records the attribute on the merged declaration, which
  `ResolveOK.weakRefs` accepts, so the semantics gives every such
  program the weak meaning: GCC's in the second case, an **extension** in
  the first. The AST keeps the order of the declarations
  (`declLocs`) but not which of them supplied `weak`, so the two cases
  cannot be told apart. So `&w` is a null pointer
  (C17 6.5.3.2p3: `&*E` is `E`), and `if (&w)` takes the false branch
  (`weak_null_addr_false`). `int *p = &w;` resolves, starts, and `p`
  loads as the null pointer (`weak_p_starts_null`). Reading `w`, or calling it, is undefined
  (6.5.3.2p4; `weak_null_call_ub`: a call through a null pointer is
  `Step.callUB`; `weak_call_resolved_ub`: the call `w()` of a resolved
  unit goes wrong). `&w + 1` in a static initialiser is pointer
  arithmetic on a null pointer (6.5.6p8). The typed initialiser does
  not always reach that undefinedness, so such an initialiser is refused instead
  (`ResolveOK.nullItems`: an external reference to a null symbol only
  with offset 0, a unit's own `static` of that name being another
  entity; `weak_null_offset_refused`). A block-scope `static` that GCC
  does not emit (`deadStatic`), which resolution drops, is refused
  instead by `ResolveOK.deadInit` whenever these would refuse it: its
  typed initialiser may have only operations that cannot be undefined
  (`litInit`), as a dropped weak definition's (`droppedInit`), since in
  C17 it is an object of static storage duration, initialised before
  startup (6.2.4p3, 5.1.2), whose `(a + 3) - 2` for `int a[2]` is
  undefined (6.5.6p8) though GCC 11 links it (**model restriction**;
  `pack_static_null_refused` with `w + 1` for the null `w`,
  `dead_init_refused`). For the same reason a typed
  initialiser's scalar may refer to a null symbol only as `&w` itself,
  as the decay of the weak array or function (`int (*p)(void) = f;`),
  as a pointer conversion of one of those (`int *p = (int *)&w;`,
  whose same-type cast the frontend gives as `.cast`, `Conv.castPtr`;
  `void *q = &w;`, `pointerToPointer`), which keeps the null pointer
  (6.3.2.3p4), or as `&*` of one of those (`int *p = &*&w;`, which is
  `&w`, 6.5.3.2p3), or as the decay of `*` of one of those
  (`int (*p)(void) = *f;`), or as a conversion of one of those to an
  integer (`long l = (long)&w;`, zero on x86-64, 6.3.2.3p6,
  `Conv.ptrToInt`). The decay of `*f` is not defined by C: 6.5.3.2p4
  makes indirection through the null pointer undefined, and the `&*`
  cancellation of p3 does not apply. GCC folds it to the null address,
  and so does the semantics: `Red.deref` and function decay of a null
  function pointer do not go wrong, so `p` starts null (**extension**,
  GCC's behaviour; a call through it is still undefined)
  (`ResolveOK.nullTyped`, `nullInitOK`;
  `null_typed_refused`, `weak_fun_decay_typed_ok`, `weak_conv_typed_ok`,
  `frontend_weak_null`). The startup memory comes from the flattened
  initialiser, the same `.addr "w" 0` for each of these, which boots
  as eight zero bytes (`weak_p_starts_null`), merged with any zero run
  beside them so that the flattened form keeps its canonical shape
  (`mergeZeros`, the frontend's `zerosMerged`; `int *ps[2] = { &w, 0 };`
  becomes one run of 16 zero bytes, `weak_null_zeros_merged`, and from C source `frontend_weak_null`); the typed form only has
  to evaluate without undefined behaviour (`InitExprsOK`). `int *p = ((int *)&w) + 0;`, arithmetic on
  the null pointer, is refused (**model restriction**: GCC folds it to
  the null address). `_Bool b = &w;` with `w` already declared
  weak and undefined in the unit is no constant initialiser for GCC or
  the frontend (its value is known only at link time), so
  no AST reaches `ResolveOK`. Declared weak only after the initialiser,
  both fold it to `1`, the frontend in the typed initialiser too, which
  then no longer refers to `w`: `b` starts as 1 even when `&w` is null
  elsewhere in the program, as with GCC. Resolution removes a null
  symbol, so `Linked.WF` of the resolved units no longer checks its
  declarations; `ResolveOK` makes the same checks of them first: one
  kind, object or function (`ResolveOK.goneKind`, `null_kind_refused`),
  and compatible types, through the units' composite tables (6.2.7p2;
  `ResolveOK.goneDecls`, `null_decls_refused`; qualifiers compared as
  `Linked.WF.sameObjType` compares them, `Quals.cvr`, so an aligned
  typedef's alignment is no difference, `null_aligned_resolves`), agreeing on
  `_Thread_local` (6.7.1p3, as `Linked.WF.tlsAgree`; `gone_tls_refused`). The same checks
  are made of every external symbol of the units that resolution
  removes, and of a function defined by an alias, which has no body and
  so is a symbol of the units only if one refers to it
  (`Linked.funAliasDef`, `alias_gone_decls_refused`). The symbol is then no symbol of the
  program, and has no block. An undefined weak *thread-local* reference is
  refused: an external thread-local declaration of a symbol that the link
  refers to in what GCC emits (`Linked.liveExtRef`: a reference in an
  inline-only body using the pack that nothing calls does not count,
  `pack_tls_not_live`; as its external identifier: a typed initialiser's `&w` of
  a unit's own `static int w` does not count, `Linked.typedRefExt`,
  `static_typed_ref_not_ext`), in any unit, since resolution removes the symbol with all
  its declarations (6.7.1p3: they must agree on `_Thread_local`;
  `null_tls_other_refused`). A thread-local declaration of a symbol
  that nothing in the link refers to (and no typed initialiser refers to
  as an external identifier) is not refused on its own (`ResolveOK.nullTls`,
  `weak_tls_refused`). GCC does not
  make it null (its address is the thread pointer plus an offset), and
  in the semantics `&t` designates the evaluating thread's instance
  (C11 6.2.4p4, *Thread-local storage*), never a null pointer.

  **Restriction on the program**: only `&w` itself and the decay of `xs`
  are null. Any address arithmetic on them is pointer arithmetic on a
  null pointer, which is undefined (6.5.6p8), even with a zero offset:
  `&xs[0]` (`&*(xs + 0)`), `&w.m`, or `xs + 0`, in code (in a static
  initialiser a nonzero offset is refused, above). The ELF linker gives these the value null plus the
  offset, so `int *p = &xs[0];` holds a null pointer with GCC, but it is
  undefined here. A program that relies on it is outside the semantics.
  The decay of the weak array is null only where the array is named
  (`xs`, `*&xs`, `*(T (*)[])&xs`). Through a pointer object holding its
  null address (`int (*p)[2] = &xs; ... *p != 0`), `*p` is the
  indirection of a null pointer, undefined (6.5.3.2p4), although GCC
  folds the comparison to false (**model restriction**). *Less defined than the GCC image (GNU `weak`): kept out by* `slice.attribute` (tests/intake/reject/weak-array-addr.c, `&xs[0]` of a used unresolved weak array; attribute.c, the generic gate on a weak definition).

**`alias("t")`** (GCC: the alias denotes the same definition as its
target, which must be defined in the same unit). The alias `a` and its
target `t` are **one entity** with one block. Resolution renames every
reference to `a`, and every declaration of it, in every unit, to `t`
(`Linked.refMap`, `ren`; `Linked.aliasOf?`). The alias becomes a
declaration of `t` with the alias's own type and alignment. `Linked.WF`
then checks these against the target's: compatible types (6.2.7p2, as
all declarations of one entity; `alias_type_mismatch_unlinkable`), and
for an object alias, an alignment that divides the definition's
(`Linked.WF.alignDef`; a function's alignment is not modelled, and
every function block has alignment 1). GCC accepts mismatched types
with a warning (`-Wattribute-alias`); the semantics does not link them.
The renamed entries come after the unit's own entries, so that a lookup
by symbol (`declLinkage`, `Linked.funDefIn`) finds the target's
definition (`alias_fun_order`). The target must not be the symbol of a
string literal of any unit (an assembler name `.str.0`;
`ResolveOK.aliasStrings`, `alias_string_refused`): a unit declaring the
alias would then have its relocation to its own literal resolve to the
target. A weak alias (glibc's `weak_alias`) is a
weak definition and may be dropped. References to it then resolve to
the definition that prevails, not to its target
(`alias_weak_overridden`). Every alias, kept or dropped, has a target
that its unit defines (not inline-only), of the alias's own kind,
function or object: GCC refuses the unit otherwise, before any link
("aliased to undefined symbol", "alias between function and variable";
`ResolveOK.aliasLocal`, `aliasDefIn`; `alias_cross_kind_refused`,
`alias_undefined_dropped_refused`). Only this case is modelled
(`Linked.AliasOK`): an alias with external linkage and no section of its
own, and, for an alias resolution keeps (not a weak one dropped for
another definition, which is then an ordinary declaration):

* an alias with external linkage;
* a target with external linkage, other than the alias;
* a target defined in the alias's unit, not by an alias, and not
  dropped (`Linked.aliasable`);
* a target that is not itself an alias kept elsewhere;
* no section of the alias's own (GCC: an alias has its target's
  placement, and refuses a different one);
* no other strong definition of the alias's symbol (two would not link,
  and resolution, which makes the alias a declaration, would hide it);
* an alias other than `main` (the startup code calls `main` by name; a
  weak alias named `main` that another unit's ordinary `main` overrides
  is dropped, and is not refused);
* in every unit that declares the alias with external linkage, a target
  that is external there too or not declared there. Otherwise the
  renamed reference would bind to that unit's own `static t`.

Every object alias, kept or dropped, agrees with its target on
`_Thread_local` (`ResolveOK.aliasTls`, `alias_tls_refused`): GCC emits
the alias with its target's symbol type whatever the alias's own
declaration says, so a dropped non-TLS weak alias of a thread-local `x`
would meet another unit's ordinary `int a` in GNU ld, which refuses the
pair.

A unit that names both an object alias and its target, or two object
aliases of one target, must itself declare each alias it names with the
attribute, naming the target that resolution selects
(`ResolveOK.aliasSeen`, `Linked.aliasSeen`; `alias_unseen_refused`; a
weak alias of another target that another unit's strong alias overrides
does not count, `alias_seen_other_refused`). This is a **model
restriction**, broader than the rule it guards: the check is on names,
so a unit that only compares `&a == &t` is refused too, while GCC's
documentation is about access through both names: "in the
absence of the attribute GCC assumes that distinct declarations with
external linkage denote distinct objects. Using both the alias and the
alias target to access the same object is undefined in a translation
unit without a declaration of the alias with the attribute". GCC 11 at
`-O2` (`-no-pie`) returns 3 for `a = 3; t = 2; return a;` in such a
unit, while resolution makes `a` and `t` one object. Only the names the
unit refers to in what GCC emits count (`liveUsedSyms`,
`liveTypedRefs`). The function attribute has no such clause, and GCC 11
at `-O2` compares `&f == &g` of a function alias at run time, so
functions are not checked.

A kept function alias that some unit declares `_Noreturn` must have a
target that its unit declares `_Noreturn` too (`ResolveOK.aliasNoreturn`,
`alias_noreturn_refused`). Resolution renames the alias's declarations
to the target, so their `_Noreturn` would reach every call of the target
(`Linked.NoreturnFn`), a direct one too. GCC keeps the promise only on
calls through the alias, so a returning direct call of the target would
be spuriously undefined (**model restriction**). Not less defined: with `ResolveOK.aliasNoreturn` such a program is unlinkable, not undefined (`alias_noreturn_refused`), outside decision 72 as the inline-foreign case is; the intake refuses it too, by `slice.attribute` and `slice.function` (tests/intake/reject/noreturn-alias.c; attribute.c and noreturn.c, the generic gates). A `_Noreturn` target
with a plain alias is fine: the function is declared `_Noreturn`
(6.7.4p8), whichever name a call uses.

An alias or a section on an entity with linkage that has a block-scope
declaration is refused (`ResolveOK.blockAttrs`, `blockDecl`;
`block_attrs_refused`, `frontend_block_attrs`). GCC ignores `alias` on a
block-scope `extern` declaration and rejects `section` there. The
frontend rejects a block-scope `section` itself since lean-c-frontend
9a423d8 (`attr.section-not-allowed`, as GCC). It still merges a
block-scope `alias` into the entity, and the AST does not say which
declaration supplied it, so a file-scope attribute on an entity also
declared in a block is refused too (**model restriction**). A
block-scope `static`, which has no linkage, may have a section.

No entity of a unit may have the name of one of its sections
(`ResolveOK.sectionSyms`, `section_sym_refused`). GNU as makes a local
symbol of each section's name, so with `int x
__attribute__((section("s"))) = 1;` the unit's reference to an external
`s` binds to the start of the section (GCC: `x + s` is 2 against
another unit's `int s = 7;`), and a definition of `s` in that unit does
not assemble. Every entity of that symbol in the unit is refused, used
or not (**model restriction**).

When any unit of the link has attributes or inline-only definitions
(`L.plain = false`), no entity of any unit, attributed or not, may
have a symbol that GNU ld gives its own value over any definition
(`ldAssigned`: `__bss_start`, `_edata`, `_end`, which its default script
assigns, and `_DYNAMIC`, `_GLOBAL_OFFSET_TABLE_`, which it makes for a
dynamically linked executable, and `__GNU_EH_FRAME_HDR`, which it makes
with `--eh-frame-hdr`, which GCC passes; `ResolveOK.ldAssign`,
`ld_assign_refused`, `ld_dynamic_refused`): with `extern int _end __attribute__((alias("t")));`
in a unit defining `t`, ld gives `_end` the end of `.bss`, so another
unit's `&_end` is not `&t` as resolution would make it (**model
restriction**; a C program cannot otherwise declare these, 7.1.3p2
makes it undefined). The environment may not leave undefined a symbol
GNU ld defines (`ldAssigned` and `ldProvided`, the script's `PROVIDE`
symbols such as `end`, `etext` and `__init_array_start`, and
`__ehdr_start`) that a unit refers to and none defines (`Linked.usedExt`,
`anyDef`: ld provides none for `int end __attribute__((weak)) = 7;`;
`ResolveOK.ldEnv`, `Linked.LdEnvOK`, `ld_env_refused`): a weak reference
to `end` is not null with GNU ld. One that nothing refers to may be
absent, declared or not: GNU ld emits no `end` for
`extern int end __attribute__((weak)); int main(void) { return 0; }`. Nor, link-wide again, may a unit
declare with external linkage a symbol GNU ld may make unless the
semantics has its definition (`ResolveOK.ldRefs`, `Linked.ldRefOK`):
never an `ldAssigned` one; an `ldProvided` one only when a unit defines
it or the environment strongly does (`LinkEnv.overrides`: a foreign `int
end = 7;`, which ld uses instead of its `PROVIDE`, `ld_ref_foreign_def`);
a section bound `__start_n` or `__stop_n` only then or when it is a
bound of a section of the units (`bound_foreign_refused`: a foreign
object's section `n` makes ld define it at that object's data, which
the environment's blocks do not overlap). GNU ld's own is a section
boundary, a zero-size `NOTYPE` symbol, so `extern int end(void)
__attribute__((weak));` with a call `end()` would otherwise call a
foreign function the environment does not have (`ld_ref_refused`;
**model restriction**). Units with nothing to resolve keep the
semantics without attributes, in which the environment defines every
symbol the units do not. The link is taken to be GCC 11's default
x86-64 one here, a dynamically linked non-PIE executable (GNU ld's
`elf_x86_64.x` script, whose symbols `ldProvided` lists), for which GCC
passes `--eh-frame-hdr` (**model restriction**: a `-static` link has no
`_DYNAMIC` and, with GCC 11, no `__GNU_EH_FRAME_HDR`, and a PIE link's
script does not provide `__rela_iplt_start`, so each may leave a weak
reference undefined, which `ldEnv` refuses). The semantics states this
profile but does not check it; the queued driver follow-up closes the
gap: lean-cc refuses `-static`, `-static-pie`, `-pie` and `-nostdlib`
links that contain an attributed unit, and a host GCC that defaults to
PIE, or else checks them likewise. M6 makes PIE a supported code model,
so the follow-up may model a PIE profile instead of refusing it.

When any unit of the link has attributes or inline-only definitions
(`L.plain = false`), every entity's symbol in every unit, attributed or
not, must be spelt as the ELF symbol GNU as makes of it
(`ResolveOK.symSpell`, `symSpellOK`): a non-empty symbol beginning with
an ASCII letter or `_` (`symStart`; GNU as rejects an alias `9f`, a
local label reference, and a call of `$f`, an immediate:
`digit_sym_refused`) and continuing with ASCII letters, digits, `_`,
`$` and `.` (`symChar`) only (`quote_sym_refused`,
`space_sym_refused`, `frontend_asm_quoted`), and, for an entity with
linkage, no `.` (`symLinkOK`, `dot_link_refused`): the frontend names a
block-scope `static int x` `x.0`, and renames it `x.0.1` when an
assembler name `x.0` is taken, where GCC gives both the one symbol
`x.0` (with `extern int a __asm__("x.0") __attribute__((alias("t")));`, `t`
4 and `x` 7, GCC's `x + a` is 8, two objects' would be 11). GNU as reads
`extern int a __asm__("\"x\"") __attribute__((alias("t")));`, and the
same with `__asm__("x ")`, as an alias `x`, while the frontend keeps the
symbol with its quotes or its space, so another unit's `int x = 4;`
would be a second symbol where GNU ld rejects a duplicate definition
(**model restriction**: a non-ASCII identifier, which GCC emits as
UTF-8, is refused too in such links; a unit without attributes and
with a quoted assembler name is accepted alone and refused with an
attributed unit). A symbol may not
begin with `.` either (`dot_sym_refused`): GNU as predefines the section symbols `.text`,
`.data` and `.bss` and keeps `.L` names local, so `int h(void)
__asm__(".text") __attribute__((alias("g")));` does not assemble, though
resolution would erase the alias (**model restriction**).

The rest is refused (*Refusals*, below).

A dropped weak object definition's typed initialiser may contain only
operations that cannot be undefined (`ResolveOK.droppedInit`,
`litInit`: a literal, possibly converted to a type that is not a
pointer type or as a null pointer constant, or the address of an object
or function or the decay of an array (a string literal's included,
`static char *const p = "hello";`, and its address, `&"hello"`, an
address constant, 6.4.5p6 and 6.6p9; `frontend_dead_string_init`) or
function, not converted, since a conversion to a pointer type may be undefined, 6.3.2.3p5 and p7:
`(int *)(char *)1` is misaligned for `int`; `dropped_init_refused`). Resolution removes the definition, so
`InitExprsOK` no longer checks it, while C17 6.6p9 makes `int *w
__attribute__((weak)) = (a + 3) - 2;` for `static int a[2]` undefined
whichever definition prevails (**model restriction**).

**Model choice**: an object alias and its target are one object. A unit
may access it through both names only if it declares the alias with the
attribute, naming the target resolution selects (`ResolveOK.aliasSeen`,
above): GCC documents access through both names in any other unit as
undefined, and links in which a unit does so are refused. In the links
that pass `aliasSeen`, the two names are one object in every unit, and a
compiler checked against the semantics must treat them as one, also in
a unit that names only one of them and reaches the object through a
pointer derived from the other.

**`section`, `visibility`, `used`** do not change the C semantics, and
resolution drops them.

* `used` makes GCC emit an unreferenced definition, which C does not
  observe.
* `visibility` is dropped. **Model choice**: the environment may then
  reach a hidden definition by name (`ExportReach`), as an object file
  linked into the executable can, while a shared library cannot. That
  gives the environment more behaviours than a real shared library has.
  A compiler is held to them and a program must allow for them, so the
  semantics over-approximates rather than missing a behaviour.
  Otherwise `visibility` has no effect within one executable: no definition in it
  can be interposed (*Visibility and interposition*). That holds for a
  symbol that a unit defines. A hidden or protected reference to a
  symbol no unit defines binds only to a definition in an object file
  of the link, never to a shared library's; a weak one is null
  otherwise, even when a shared library defines the symbol. `LinkEnv`
  does not say which component defines a symbol, so this is refused
  (`ResolveOK.visDef`, `Linked.visOK`: an external symbol with a
  visibility other than the default that its unit refers to is defined
  by a unit; `hidden_undefined_refused`). Only the unit's own references
  count: GCC emits no symbol for a hidden declaration that its unit does
  not use, so another unit's reference through a default-visibility
  declaration may bind to a shared library's definition
  (`hidden_unused_ok`). GCC
  ignores the visibility of an internal symbol, and so does resolution
  (`hidden_static_ok`, `hidden_static_used_ok`).
* A section is a placement. A name that the linker or the C runtime
  interprets would change what the program does, so only allowed names
  are modelled (`sectionOK`):
  * for a function, `.text` or `.text.*`;
  * for an object, `.data` or `.data.*` (not a name starting with
    `.data.rel.ro`, which covers GNU ld's RELRO inputs `.data.rel.ro`,
    `.data.rel.ro.*` and `.data.rel.ro.local*`), and for a `const`
    object also `.rodata`, `.rodata.*`, or a name starting with
    `.data.rel.ro`;
  * for either, a name of letters, digits and underscores (a user
    section).

  Every name is made of letters, digits, underscores and dots only:
  GCC writes it unquoted in a `.section` directive, and GNU `as`
  rejects `.text.foo bar` (`section_names`; **model restriction**:
  names with other characters that `as` would accept are refused too). GCC's mergeable sections `.rodata.str*` and `.rodata.cst*`,
  which it fills with string literals and constants of the unit
  itself (a section type conflict with an object placed there), are
  refused too.

  `.data.rel.ro` is made read-only after relocation (RELRO), so a
  modifiable object there would fault on a write that C allows. The
  rest is refused (`.init_array` and `.ctors`, whose function
  pointers the runtime calls; `.bss`, `.tdata` and `.tbss`; `COMMON` and
  `LARGE_COMMON`, which the x86-64 default linker script reads as the
  common symbols it gathers into `.bss` and `.lbss`; a function
  in a data section, and so on). A user section `S` named by the
  characters of C identifiers (letters, digits and `_`; a leading digit
  too, as `9x`) also gets the linker's `__start_S` and `__stop_S`, the
  bounds of its contents, which the semantics does not place
  (`boundSyms`, `cIdent`: GNU ld makes none for `.data` or `.text.f`,
  whose `__start_.data` is an ordinary symbol; `bound_syms_ident`). A reference from the units to the
  bounds of a section of the units, by an external identifier, is refused (`ResolveOK.noBounds`,
  `Linked.boundsFree`, `Linked.boundRef`, `section_bounds_refused`; a use
  in the body of an inline-only definition no call uses does not count,
  `liveUsedSyms`, `pack_bounds_not_live`; a `static` spelled
  `__start_S` by an assembler name is the unit's own object,
  `bound_static_not_ref`; so is a definition of that name in any unit,
  `int __start_S = 7;`, or the environment's definition
  (`LinkEnv.overrides`, an object file of the link), for which GNU ld
  makes no bound, `bound_defined_not_ref`), in code or in a typed static initialiser
  (`typed_bounds_refused`). An `asm` block's template may name the
  bound too, or change a symbol's binding (`.weak f` makes a unit's
  ordinary `f` weak, so GNU ld keeps another unit's weak `f`), and its
  text does not show which symbols it reaches: a GNU assembler macro
  forms `__start_\s` from its argument, and `.include` reads another
  file. So units with a non-empty template, file-scope or in a body,
  may have nothing to resolve (`Linked.plain`): every such link with an
  attribute (other than on a declaration that is inert, `Linked.inertObj`,
  `Linked.inertFun`: a declaration, not an alias, whose symbol the link
  does not have and no typed initialiser of its unit names), a common symbol or an
  inline-only definition is refused (**model restriction**; `ResolveOK.asmPlain`, `asmTemplates`;
  `asm_bound_refused`, `asm_macro_bound_refused`, `asm_weak_refused`,
  `frontend_asm_bound`). One section of a unit holds one kind of
  entity: code, modifiable data, or read-only data (`sectionUses`: of the
  definitions only, since a declaration puts nothing in the section, and
  not a block-scope `static` of an inline-only body GCC emits nothing
  for, such as an uncalled one using the pack, `deadStatic`, `section_dead_static`,
  `frontend_section_dead_static`; so its section names no bounds and
  meets no `sectionSyms` check either; a
  `const volatile` object is modifiable data; `section_uses_defs`; an
  array is read-only data when `const` is on it or on any dimension of
  its element, as the frontend puts it on the innermost one, `roObj`,
  `section_2d_const_refused`).
  GCC refuses a unit
  that mixes them (a section type conflict), and so does resolution
  (`ResolveOK.sectionKinds`, `section_conflict_refused`). Every function
  definition counts as code, even an unreferenced `static inline` one
  that GCC does not emit (even at `-O0`) and so does not put in the
  section: such a unit is refused although GCC accepts it (**model
  restriction**, conservative).

A component of the environment must not refer to the bounds of a
section of the units (`LinkEnv.bounds`, `ResolveOK.envBounds`,
`env_bounds_refused`). It could reach the section's contents through
them, which the semantics does not model.

**`common`**: a common symbol is refused (`ResolveOK.noCommon`,
`common_refused`): a tentative definition that the frontend marks
`GlobalVar.common`, as it does for one with the `common` attribute. The
attribute on a definition with an initialiser (`int x
__attribute__((common)) = 1;`) makes no common symbol (GCC emits an
ordinary definition); the frontend records `common = false`, and it is
an ordinary definition. The `-fcommon` compiler flag is not in the AST: an
ordinary `int x;` looks the same whichever flag its object file was
built with. The semantics assumes `-fno-common` (GCC 10 and later's
default), under which a tentative definition is an ordinary
zero-initialised definition (6.9.2p2), and two of them in two units do
not link (*Tentative definitions*). This is a requirement on how the
inputs are compiled, not a check.

**Inline-only definitions** (6.7.4p7). By 6.7.4p7, a definition of a
function with external linkage is an inline definition when every
file-scope declaration of the function in its unit has the `inline`
specifier and none has `extern` (a `static inline` definition is an
ordinary internal definition, `.internal`). An inline-only definition
(`inlineOnly`) is either such a C99 definition, or a GNU `extern inline`
definition with `gnu_inline`, which the frontend gives the same
`inlineOnly`. It "does not provide an external
definition for the function", and "it is unspecified whether a call to
the function uses the inline definition or the external definition".

* Resolution makes the inline definition a declaration, plus an internal
  copy under a fresh name (`inlineCopy`, `LinkChoice.copy`; fresh with
  respect to every symbol of the units, string literals' included, and
  one per definition:
  `ResolveOK.fresh`, `copyInj`).
* Each direct call `f(...)` of the function in its unit calls the copy
  or the external definition, as the choice `LinkChoice.inlineAt` says,
  per call position (`Linked.refMap`, `callee`).
* An inline-only function whose external definition is the
  environment's keeps a block only while some reference to it survives
  (`extKept`). A choice of the copy at every call that leaves it
  unreferenced is refused, so `Linked.WF` still compares the other units'
  declarations with it (6.2.7p2; `inline_env_decl_refused`,
  `inline_env_weak_refused`). When its unit calls it directly, every
  choice is refused anyway, including the one that calls the external
  definition at every call (`inlineExt`, below and *Known
  imprecisions*), even if a call in another unit keeps it a symbol:
  the block checks give no fallback to the external call there; when
  it is named but not called directly there (`int (*p)(void) = f;`,
  `addr_only_not_called`), no call can use the copy.
* Every choice that meets `ResolveOK` is a resolution, so the semantics
  has the behaviours of all of them, and a compiler may choose any of
  them for each call. Almost always that is every choice. The exception
  is `typedKept`, below: a choice of the copy that takes away the block
  a typed initialiser needs, or the block of an environment's external
definition that nothing else names (`extKept`), is refused (**model
restriction**). An environment's external definition of a function that
its unit calls directly is a different case: `inlineExt` refuses every
choice, so these checks leave no choice that calls it. The
  external definition is the one the program has anywhere: another
  unit's, or the environment's (6.7.4p7, 6.9p5).
* Only direct calls may use the copy (**model restriction**: 6.7.4p7
  does not say a call through a pointer cannot use it, but GCC inlines
  only calls it can see as calls of `f`). The address `&f`, or a call
  through a pointer, is the external definition's: the inline
  definition provides no function of its own (`frontend_inline_copy`:
  with every call position choosing the copy, `&sq` is still `sq`).
  This excludes a choice GCC makes: with an inline-only `f` returning 1
  and an external `f` returning 2, `int (*p)(void) = f; return p();` in
  the inline definition's unit returns 1 at `-O2` (GCC sees through `p`)
  and 2 at `-O0`; the semantics allows only 2. <a id="c17-73"></a>*More defined than C17 (6.7.4p7): forbids* using the inline definition for a call made through a pointer (devirtualising `p()` into the inline body).

**Model choice**: the choice is made per call position, not per
evaluation. 6.7.4p7 allows a different choice at each evaluation of a
call; the semantics fixes one per call position for the whole execution.
A compiler that inlines one evaluation of a call and not another (by
loop peeling, say) is covered only where the two definitions behave
alike. This restricts the compiler, and it can also hide undefined
behaviour of the program: with an inline definition returning 1 and an
external one returning 2, a loop storing two results of one call `f()`
and then evaluating `10 / (r[0] == r[1])` is 10 under every choice of
the semantics, where 6.7.4p7 lets the two evaluations use different
definitions, making the division undefined (**model restriction**). <a id="c17-74"></a>*More defined than C17 (6.7.4p7): forbids* choosing different definitions at different evaluations of one call position (peeling a loop and inlining only one iteration's call) where the two definitions behave differently, and treating as undefined an execution that is undefined only under such a mixed choice.

An inline-only definition that uses `__builtin_va_arg_pack()` or
`__builtin_va_arg_pack_len()` is never used: every call of it calls the
external definition (`inlineUsable`, `usesVaPack`). It gets no copy.
What GCC emits for it is what it emits for any inline-only definition
(`liveFns`, below): nothing when nothing refers to it, so the symbols
its body uses do not count as uses of its unit (`liveUsedSyms`,
`weakRefs`, `pack_refs_not_live`). GCC 11 at `-O0` emits no relocation
for a `missing` such an uncalled body calls, so the link needs no
`missing`. Nor do they count as the unit's external uses elsewhere
(`Linked.usedExt`). Its block-scope statics, which the frontend lifts
to objects of the unit, are not emitted either (`deadStatic`,
`liveProg`). GCC 11 at `-O0` emits neither the body nor `static int
*const p = &missing;` in it, so their initialisers' references do not
count (`liveUsedSyms`, `liveTypedRefs`, in `weakRefs`, `noBounds`,
`visDef` and `Linked.typedRefExt`), and resolution drops them
(`pack_static_dead`, `frontend_pack_static_dead`). A called one is
counted as emitted: its statics and its body's uses count, and its
calls are direct calls, though the semantics runs the external
definition (`frontend_called_pack_static`,
`variadic_inline_not_caller`). When the wrapper is `always_inline`,
GCC inlines the call and does emit them (GCC 11.5 at `-O0`: a `static
const int k` in section `my_sec` conflicts with a modifiable `int c`
there, and a call of an inline-only `sq` in the body leaves `U sq`).
A wrapper without `always_inline` may instead be called through its
external definition, with nothing emitted from its body (GCC 11.5 at
`-O0`), so a wrapper calling an otherwise undefined helper can link.
The semantics counts every referenced wrapper alike, the conservative
direction (a spurious refusal at worst). This keeps those
builtins outside the semantics. The frontend accepts them only in
variadic inline-only definitions (`frontend_va_arg_pack_variadic`), and
they stand for the variadic arguments of the call being inlined, which
a call of the copy does not have. GCC's own fallback, when it does not
inline, is the external definition. This restricts the compiler (it
must not inline them when the definitions differ), and it can also omit
an execution of the source with undefined behaviour: an `always_inline`
wrapper returning `n / __builtin_va_arg_pack_len()`, called with no
variadic arguments, divides by zero when GCC inlines it, where the
semantics runs the external definition (**model restriction**). A
variadic inline-only definition without them is used as any other
(6.7.4p7 makes no exception; its copy is called by
`CallStep.internalVa`; `inline_variadic_never`; both resolutions are admitted, `var_resolves`).

The same holds for an inline-only definition that nothing GCC emits
refers to (`bodyDead`, `liveFn`, `liveFns`), by a call or by its address.
References are followed in chains from what is counted as emitted
(the bodies of the roots, `rootFn`: the external definitions and every
`static` one; and the initialisers of the objects other than the
block-scope statics of a function not emitted) through the inline-only
functions found, so an uncalled inline-only `helper` that is the only
caller of `f` keeps neither, and a call of `f` in its own body keeps
nothing (`inline_chain_dead`). An address-only use (`int (*p)(void) =
f;`) does keep the statics: GCC 11.5 at `-O2 -fno-pie` emits `f`'s
`static const volatile int k __attribute__((section("my_sec")))` for
it, into `my_sec`, though it emits no `k` for a plain `static const
int`. It emits no definition of `f`, though: `p` holds a relocation to
the external `f`, which the link must define (C17 6.9p5, `weakRefs`).
Whether it emits the static depends on the optimiser, so the semantics
counts the statics whenever the body is referred to
(`address_use_inline_live`; a spurious refusal at worst, while dropping
a static GCC emits would hide it from `envBounds` and the section
checks). Only a direct call may use the copy (`directlyCalled`).

Every `static` definition is a root, `static inline` too. GCC 11.5 at
`-O0` emits an unreferenced ordinary `static` function, with the
block-scope statics of an `always_inline` inline-only function it
calls (`frontend_static_caller_section`: a `static const int k` in
`my_sec` conflicts with a modifiable `int g` there). At `-O2` it emits
neither. It emits no unreferenced `static inline` function unless it is
marked `used`. But the frontend merges `isInline` over a function's
declarations, and GCC emits `static int t(void) { ... }` followed by
`static inline int t(void);` but not the two in the other order. So the
semantics counts every `static` definition, with what it calls and its
statics (`frontend_static_roots`), the conservative direction. This
also covers the `static` target of a weak alias, which GCC emits before
the linker decides whether the alias prevails
(`frontend_alias_target_root`: another unit overrides the alias, and
the target's callee's `k` still conflicts in `my_sec`). An inline-only
definition marked `used` is no root: GCC 11.5 at `-O0` emits nothing
for it. The uses of an unreferenced `static inline` body count too
(`liveProg` keeps it), though GCC 11.5 at `-O0` and `-O2` emits no
reference from it. Resolution keeps the body, so its references stay
symbols of the link (`unitSyms`), and a reference that resolves to
nothing would get storage of its own. So a strong `missing` used only
there needs a definition (`weakRefs`), and a use there of an undefined
weak `_Thread_local int t` is refused (`nullTls`), though GCC links
both (`frontend_static_inline_uses_kept`: a spurious refusal, the
conservative direction). GCC emits nothing for a definition
nothing refers to at any optimisation level: GCC 11.5 at `-O0` and
`-O2` emits neither its body nor its block-scope statics. It gets no
copy, its uses do not count (`liveProg`), its calls are no direct calls
(`directlyCalled`, so `inlineExt` does not refuse a foreign definition
that only it calls, `variadic_inline_not_caller`), and its statics are
dropped like those of a body using the pack (`deadStatic`; `uncalled_inline_static_dead`,
`frontend_uncalled_inline_static_dead`: a `static const int k` in
section `my_sec` of an uncalled `inline int helper(void)` does not meet a
modifiable `int c` in `my_sec`). As for the pack, C17 6.9p5 counts a use
in such a body as a use, which the GNU link does not need
(**model restriction** in the other direction: the semantics accepts
the GNU link).

An inline definition must keep the constraints of 6.7.4p3: no reference
to an identifier with internal linkage, and no definition of a
modifiable object with static or thread storage duration (a block-scope
`static`, which the frontend lifts to an object with no linkage). The
pinned frontend does not diagnose them
(`frontend_inline_constraints_unchecked`). A constraint violation leaves
the program without a meaning, so resolution refuses it
(`InlineRefsOK`, `ResolveOK.inlineRefs`):

* the body refers to no internal identifier, and to no modifiable object
  of no linkage;
* every block-scope `static` of the definition is `const`, used or not,
  and its initialiser (typed or flat) refers to no internal identifier.
  The frontend lifts these statics out of the body; `ownedBy` finds one
  by its position, as a block-scope object of no linkage whose position
  lies in the body. When a GNU `extern inline` body is followed by an
  out-of-line definition, the frontend may keep statics of the discarded
  body. If they lie after an inline-only definition and before the next
  definition the frontend keeps, they are attributed to the inline-only
  definition, which is then refused when it need not be. This refuses
  too much, never too little.

**Limitation (model choice)**: the frontend erases references that are
not evaluated before resolution sees the unit:

* the operand of `sizeof` and `_Alignof`;
* the controlling expression of `_Generic`, and the branches that are
  not selected (`static int s; inline int f(void) { return _Generic(s,
  int: 0); }` keeps no reference to `s`, so the 6.7.4p3 violation is
  not seen, and a controlling expression can hide a use from the 6.9p5
  external-definition check; `frontend_generic_control_erased`);
* an initialiser that a later designator overrides (C17 6.7.9p19 need
  not evaluate it): in `int a[1] = { [0] = s, [0] = 1 };` inside an
  inline definition with external linkage, no reference to a
  file-scope `static int s` is kept, so the 6.7.4p3 violation is not
  seen (`frontend_overridden_init_erased`);
* the arm of a conditional that constant folding discards, as in
  `1 ? (int *)0 : &s`.

A reference to a `static` identifier in these erased contexts is not
seen, and the definition is not refused. Likewise a use of an inline-only function
in them (`_Generic(0, int: 0, default: f())`) is not seen by the
external-definition check below, although C17 6.9p5 exempts only the
operands of `sizeof` and `_Alignof` whose result is a constant. The semantics gives it the meaning it has
without that reference, which is what GCC does: it diagnoses 6.7.4p3
only by a warning. This is more defined than C17, which gives a
constraint violation no meaning. <a id="c17-75"></a>*More defined than C17 (6.7.4p3, 6.9p5): forbids* rejecting the program, or discarding its elaborated execution, on the strength of an erased reference to a `static` identifier in an inline definition with external linkage, or of an erased use of an inline-only function with no external definition, or of a use of an undefined symbol in an uncalled inline-only body, which the AST keeps but link checks ignore (`liveUsedSyms` checks `liveProg` without that body, so `ResolveOK.weakRefs` asks no definition of `missing` for an uncalled `inline int helper(void) { return missing(); }`, though 6.9p5 counts the use).

A parameter's outer array bound (`int f(int a[static n])`), which the
adjustment of the parameter to a pointer type drops (6.7.6.3p7) although
6.9.1p10 evaluates it on entry, is not among the erased contexts: it is
kept (`Param.outerBound`, its
`static` flag), so its reference to `n` is seen
(`frontend_inline_constraints_unchecked`).

A called inline-only function needs an external definition (C17 6.9p5:
it is used in an expression). If no unit and no environment component
defines it, the units are refused (`ResolveOK.weakRefs`,
`inline_no_external_refused`). GNU exceptions: a call that only a body
GCC emits nothing for makes is not counted (`liveUsedSyms`,
`liveProg`). Such a body is an inline-only one that nothing GCC emits
refers to, with `__builtin_va_arg_pack_len()` or
`__builtin_va_arg_pack()` (`pack_refs_not_live`) or without them
(`inline_chain_dead`). An unreferenced `static inline` body is no
exception: resolution keeps it, and its uses count. GCC emits nothing for the inline-only body, so the GNU link
needs no definition, while C17 6.9p5 bases the requirement on use in an
expression, not on what is emitted. The use may also be a reference that
only a typed static initialiser keeps (`_Bool b = f;`, whose flat form
is the byte 1). `weakRefs` and `noBounds` look at typed initialisers
too (`typedRefs`, `typed_ref_undef_refused`). This holds even for a GNU `gnu_inline`,
`always_inline` function whose every call GCC inlines, which links with
GCC without an external definition (**model restriction**).

A reference of a typed initialiser that resolves in the units must
still resolve after resolution (`ResolveOK.typedKept`). A typed-only
reference does not make its symbol a symbol of the link (`unitSyms`
counts `usedSyms`), so resolution could take the symbol's block away:
when every definition of it in the units is dropped for the
environment's (`typed_dropped_refused`: a weak `a` overridden, and
`_Bool b = a;`), or when a dropped weak body was the unit's only other
reference to it (`typed_kept_refused`). A reference that still resolves
is allowed. `int *p = &w;` for an overridden weak `w` is, since the
flat relocation keeps `w` a symbol. So is `_Bool b = sq;` beside an
inline-only `sq` whose external definition is in another unit, where
calling the copy leaves `b`'s reference typed-only but `sq` keeps its
block (`typed_kept_inline_resolves`). When the external definition is
the environment's instead, and the unit calls `sq` directly, every
choice is refused (`inlineExt`; **model restriction**, *Known
imprecisions*).
This restriction, and the rule, would go if `unitSyms` counted typed
references, a change to a shared definition that is left open (the
semantics without attributes has the same gap: `extern int a[2];
_Bool b = a;` alone gives `a` no block).

A unit declaring a function with the C name `main` `inline` or `_Noreturn`, whatever its linkage, has no closed start
(C17 6.7.4p4: "no function specifier(s) shall appear in a declaration
of `main`"; `Linked.noInlineMain` in `closedInitA`;
`inline_main_refused`, `noreturn_main_refused`,
`static_inline_main_refused`; a `static inline` helper with another C
name and the assembler name `main` is another function,
`static_main_helper_allowed`). So does an external `main` whose C name
is not `main` (`int entry(void) __asm__("main")`, `main_asm_refused`):
the frontend merges a `_Noreturn int main(void);` declaration into that
entry and drops the specifier, so the check could miss it (**model
restriction**: such an entry point is refused even without one). The frontend records
GNU's `noreturn` attribute as `_Noreturn`, so it is refused on `main`
too. This
covers an inline-only `main`, which would leave startup to another
unit's `main`, and `extern inline int main(void)`. The open semantics,
whose units need not include the program's `main`, does not check it.
`closedInitA_plain` states the difference: the semantics without
attributes checks neither that constraint nor `Linked.mainDefined`.

An inline-only definition with a symbol attribute is refused
(`ResolveOK.inlineAttrs`), and so is one without a prototype, or with a
K&R body (`ResolveOK.inlineProto`): the body moves to the copy's fresh
internal symbol, so `Linked.WF.knrProto` would no longer check it
against the declarations of the external symbol (6.7.6.3p15, 6.2.7p2).
A call's argument conversions depend on the type of the called
expression at the call, which the copy's call keeps.

An external function declared `inline` without a definition in its unit
violates 6.7.4p7, which the frontend diagnoses except in a system
header, and except under another name: after `inline int f(void)
__asm__("g");`, a definition of `g` in the same unit defines the symbol,
so the frontend (`Elab.finish`, then `resolveSymbols`) merges the two
entries, a GNU extension (the asm-name merges of
kim-em/lean-c-frontend#153, *Known imprecisions*). There, as GCC does, it is an ordinary declaration: a call of it
calls the external definition (**extension**, GCC's behaviour; no rule
of `ResolveOK` looks at `isInline` on a declaration, except that a
referenced weak one is refused, `ResolveOK.weakInline`,
`weak_inline_decl_refused`).

An inline-only *definition* whose assembler name changes its symbol, on
the other hand, is refused (`inline int f(void) __asm__("g"); inline int
f(void) { return 1; }`, `ResolveOK.inlineAsm`, `inline_asm_refused`; an
ordinary declaration with one is not). The check compares the symbol
with the C name, so a label that repeats the name (`__asm__("f")` on
`f`) changes nothing and is accepted: the frontend keys a call by symbol, so a direct
call of another declaration of that symbol would look like a call of
the inline definition. That check sees only the merged entry: the pinned
frontend merges `int g(void) __asm__("f");` into a later inline-only
definition of `f`, losing `g`'s declaration, so the call `g()`, which
GCC makes of the external `f`, may use the copy in the semantics.
This is a known imprecision (*Known imprecisions*; frontend issue
kim-em/lean-c-frontend#153). `frontend_asm_inline_merge` records the
merge, and the intake refuses inline-only definitions. Conversely, with
`int g(void) __asm__("f"); int g(void) { return 2; }` and a later
`inline int f(void) { return 1; }`, the frontend keeps only `g`'s
external definition and drops the inline-only body of `f`, so the units
are plain, and neither `inlineAsm` nor the intake's refusal sees the
discarded body, which GCC 11 at `-O2` uses for `f()` (exit 1; 2 at
`-O0`). `frontend_asm_inline_body_erased` records it.

An inline-only definition declared `_Noreturn` is refused, and so is
one whose external function any unit declares `_Noreturn`, directly or
as the target of the alias that defines it (`int sq(void)
__attribute__((alias("g")))` with `_Noreturn int g(void)`; only external
declarations count, since a kept alias's target is external, `AliasOK`,
and a `static` namesake elsewhere is another function, 6.2.2p3,
`inline_noreturn_static_namesake`)
(`ResolveOK.inlineNoreturn`, `Linked.inlineSameFn`, `inline_noreturn_refused`,
`inline_noreturn_other_refused`, `inline_noreturn_alias_refused`), and so
is one whose function another alias of the same target declares
`_Noreturn` (`int sq(void)` and `_Noreturn int g(void)`, both aliases of
`t`, which resolution makes one function `t`;
`inline_noreturn_sibling_refused`): the
copy is an alternative definition of that function (6.7.4p7) under a
fresh internal symbol, which no `_Noreturn` declaration names. A
return from a `_Noreturn` function is undefined in the semantics
(6.7.4p8; `Step.retNoreturnUB`, `Step.extRetNoreturnUB`, *Returning
from a `_Noreturn` function*, under *Small constructs*), but only through a `_Noreturn`
declaration of the function called, so a call of the copy that returned
would resume its caller instead.

An inline-only definition that its unit calls directly, in a body that
resolution keeps (`Linked.directlyCalled`: not a call through a pointer,
`addr_only_not_called`, nor one in a dropped weak body,
`dropped_caller_not_called`, nor one in a body GCC emits nothing for,
such as an uncalled inline-only one using `__builtin_va_arg_pack`,
`variadic_inline_not_caller`; one in a called body using the pack does
count, since GCC inlines it), needs an external
definition in the units that the environment does not override
(`ResolveOK.inlineExt`, `inline_foreign_refused`): a call of the
environment's function checks its definition (its type against the
call's, 6.2.7p2, `ExtDefOK`; its contract, which may not return), and a
call of the copy, the other choice 6.7.4p7 allows, would skip those
checks (**model restriction**: the semantics does not know the foreign
definition's declaration when it chooses the copy; *Known
imprecisions*).

A function definition declared `inline` and `weak` is refused, and so
is such a declaration that the link refers to (`inline
__attribute__((weak)) int f(void);`, which the frontend accepts in a
system header; `ResolveOK.weakInline`, `weak_inline_refused`,
`weak_inline_decl_refused`, `frontend_weak_inline`): GCC ignores `weak` on an inline function
("inline function declared weak"), while the frontend records the
attribute. Where GCC emits the function (an external definition,
`extern inline` or a later non-inline declaration), the symbol is
strong, so resolution would drop a definition that the linker keeps,
and accept a duplicate definition the linker rejects. An inline-only
definition emits no symbol at all (GCC 11 leaves `f` undefined at
`-O0`, and may inline every call at `-O2`): `weak` does not supply the
external definition that 6.9p5 requires of a function used in an
expression (other than in the operand of a `sizeof` or `_Alignof`
operator whose result is an integer constant), which by
6.7.4p7 an inline-only definition is not. The refusal is conservative: with `weak` on a separate
declaration that is not `inline` (`int f(void) __attribute__((weak));
inline int f(void) { ... }`), GCC does emit a weak `f`, but the frontend
merges the two declarations' flags, so the AST cannot tell the cases
apart, and that valid link is refused too (**model restriction**;
`frontend_weak_inline`).

A weak symbol has external linkage (`ResolveOK.weakExt`,
`weak_static_refused`): GCC rejects a weak `static`, and the frontend
records `weak` on a block-scope `static` (`frontend_weak_static`).

**Refusals.** Units that fail `Linked.ResolveOK` have no resolution,
and so no semantics. Each refusal has a test in `SemTestsLinkAttrs.lean`:

| Refused | Field | Test |
|---|---|---|
| a common symbol | `noCommon` | `common_refused` |
| a section outside `sectionOK` | `objSection`, `funSection` | `obj_section_refused`, `fun_section_refused` |
| a section named after a function the compiler may call without the unit naming it: a reserved identifier, or an identifier with no `_` after its first character, the spelling of every library function GCC synthesises calls to (`printf("hello\n")` becomes `puts`, `(float)round((double)x)` becomes `roundf`, either bound by GNU as to a section of that name; **model restriction**: `sec` is refused, `my_sec` is not) | `sectionLib` (`compilerCalls`) | `section_puts_refused`, `compiler_call_names`, `frontend_section_roundf` |
| a section on a thread-local object (GCC makes the section a TLS section, whose `__start_`/`__stop_` bounds delimit the initialisation image, not a thread's instance) | `objSection` | `section_tls_refused` |
| an alias with internal linkage | `funAlias` (`AliasOK`) | `alias_fun_internal_refused` |
| an alias of a target with internal linkage | `objAlias` (`AliasOK`) | `alias_internal_refused` |
| a `_Noreturn` function alias of a target not declared `_Noreturn` | `aliasNoreturn` | `alias_noreturn_refused` |
| an alias or a section on an entity with linkage and a block-scope declaration | `blockAttrs` | `block_attrs_refused` |
| an entity of a unit with the name of one of that unit's sections | `sectionSyms` | `section_sym_refused` |
| an entity whose symbol is empty, begins with other than an ASCII letter or `_`, or has a character other than an ASCII letter, digit, `_`, `$` or `.`, in a link that is not plain (any unit) | `symSpell` | `dot_sym_refused`, `quote_sym_refused`, `space_sym_refused`, `digit_sym_refused`, `dot_link_refused` |
| an entity whose symbol GNU ld assigns (`_end`, `_edata`, `__bss_start`, `_DYNAMIC`, `_GLOBAL_OFFSET_TABLE_`, `__GNU_EH_FRAME_HDR`), in a link that is not plain (any unit) | `ldAssign` | `ld_assign_refused`, `ld_dynamic_refused` |
| an environment leaving undefined a symbol GNU ld defines | `ldEnv` | `ld_env_refused`, `ld_eh_frame_refused` |
| a dropped weak definition whose typed initialiser has an operation that may be undefined (not a literal, possibly converted other than to a pointer type, or a null pointer constant, or an unconverted address or decay) | `droppedInit` (`litInit`) | `dropped_init_refused` |
| an external declaration of a symbol GNU ld may make (`ldAssigned`; `ldProvided` or a section bound unless the units or the environment define it, or a bound of a unit's section), in a link that is not plain | `ldRefs` (`ldRefOK`) | `ld_ref_refused`, `bound_foreign_refused`, `ld_ref_foreign_def` |
| an alias of a target the unit does not define (or defines by an alias, or whose definition is dropped) | `AliasOK`, `aliasable` | `alias_undefined_target_refused`, `alias_overridden_target_refused` |
| an alias, even a dropped one, whose target its unit does not define as the same kind of entity | `aliasLocal` (`aliasDefIn`) | `alias_cross_kind_refused`, `alias_undefined_dropped_refused` |
| an alias meeting another strong definition of its symbol | `AliasOK` | `alias_dup_refused` |
| an alias with a section of its own | `AliasOK` | `alias_section_refused` |
| an alias named `main` that resolution keeps (a dropped weak one is not refused) | `AliasOK` | `alias_main_refused` |
| an object alias, kept or dropped, that disagrees with its target on `_Thread_local` (GCC gives the alias its target's symbol type, and GNU ld refuses a TLS definition against a non-TLS one) | `aliasTls` | `alias_tls_refused` |
| a unit that names an object alias and its target (or two aliases of one target) without declaring the alias with the attribute (GCC: "Using both the alias and the alias target to access the same object is undefined in a translation unit without a declaration of the alias with the attribute") | `aliasSeen` | `alias_unseen_refused` |
| an alias whose target is internal in another unit declaring the alias | `AliasOK` | `alias_static_clash_refused` |
| a modifiable object in `.data.rel.ro` | `objSection` (`sectionOK`) | `section_names` |
| an external reference to `__start_S` or `__stop_S` for a section `S` of the units named by C identifier characters, which neither a unit nor the environment defines | `noBounds` (`boundSyms`, `boundRef`, `boundsFree`) | `section_bounds_refused`, `typed_bounds_refused`, `pack_bounds_not_live` |
| a non-empty `asm` template of units with something to resolve (an attribute other than on an inert declaration, a common symbol, an inline-only definition: `Linked.plain`) | `asmPlain` (`asmTemplates`) | `asm_bound_refused`, `asm_macro_bound_refused`, `asm_weak_refused` |
| two kinds of entity (code, modifiable data, read-only data) in one section of a unit | `sectionKinds` | `section_conflict_refused`, `section_2d_const_refused` |
| a non-default visibility on an external symbol its unit refers to and no unit defines | `visDef` (`Linked.visOK`) | `hidden_undefined_refused`, `hidden_unused_ok` |
| the environment's strong definition meeting a strong one of the units | `envStrong` | `env_strong_refused` |
| an environment that both defines and leaves undefined a symbol | `env` | `env_conflict_refused` |
| an undefined strong reference | `weakRefs` | `strong_undef_refused` |
| an inline definition breaking 6.7.4p3 | `inlineRefs` (`InlineRefsOK`) | `inline_static_ref_refused`, `inline_static_modifiable_refused` |
| an unused modifiable block-scope `static` in an inline definition, or one whose initialiser refers to an internal identifier | `inlineRefs` (`ownedBy`) | `inline_unused_static_refused`, `inline_owned_init_refused`, `inline_owned_typed_refused` |
| an inline-only definition without a prototype, or with a K&R body | `inlineProto` | `inline_knr_refused` |
| a called inline-only function with no external definition | `weakRefs` | `inline_no_external_refused` |
| an undefined strong reference kept only by a typed initialiser | `weakRefs` (`typedRefs`) | `typed_ref_undef_refused` |
| an `inline` or `_Noreturn` `main` (closed semantics) | `closedInitA` (`noInlineMain`) | `inline_main_refused`, `noreturn_main_refused` |
| units none of which defines `main` (closed semantics: a shared library's `main` would be the entry) | `closedInitA` (`mainDefined`) | `foreign_main_no_closed_start` |
| a null symbol with a nonzero offset in a static initialiser | `nullItems` | `weak_null_offset_refused` |
| a block-scope `static` of an inline-only body GCC does not emit (one nothing GCC emits refers to, with the pack or without it, `bodyDead`) whose typed initialiser has an operation that may be undefined | `deadInit` (`deadStatic`, `litInit`) | `dead_init_refused`, `pack_static_null_refused` |
| a component of the environment referring to the bounds of a section of the units | `envBounds` | `env_bounds_refused` |
| a dropped weak old-style function definition | `weakProto` | `weak_knr_dropped_refused` |
| an undefined weak thread-local reference | `nullTls` | `weak_tls_refused` |
| an alias whose target is the symbol of a string literal of a unit | `aliasStrings` | `alias_string_refused` |
| an inline-only definition with symbol attributes | `inlineAttrs` | `inline_attrs_refused` |
| an inline-only definition whose assembler name changes its symbol (not one repeating the C name, `__asm__("f")` on `f`) | `inlineAsm` | `inline_asm_refused` |
| incompatible external declarations of a symbol that resolution removes, or ones disagreeing on `_Thread_local` | `goneDecls` | `null_decls_refused`, `gone_tls_refused` |
| a symbol that resolution removes declared both an object and a function | `goneKind` | `null_kind_refused` |
| a weak symbol without external linkage | `weakExt` | `weak_static_refused` |
| a symbol with internal linkage that resolution removes (a dropped weak body's use of an undefined `static`) | `localKept` | `local_kept_refused` |
| an external symbol, not null and not an alias, that resolution removes | `extKept` | `env_kept_refused`, `foreign_kept_refused`, `env_alias_kept_refused` |
| a typed initialiser's scalar referring to a null symbol other than as `&w`, the weak array's decay, the weak function's decay, a pointer conversion, `&*`, the decay of `*`, or a conversion to an integer of one of them | `nullTyped` | `null_typed_refused` |
| an inline-only definition declared `_Noreturn`, or whose function (directly, through its alias target, or through another alias of that target) a unit declares so | `inlineNoreturn` | `inline_noreturn_refused`, `inline_noreturn_other_refused`, `inline_noreturn_alias_refused`, `inline_noreturn_sibling_refused` |
| a weak inline function definition, or a referenced weak inline declaration | `weakInline` | `weak_inline_refused`, `weak_inline_decl_refused` |
| a called inline-only definition whose external definition is the environment's | `inlineExt` | `inline_foreign_refused` |
| a typed initialiser's reference that resolution stops resolving | `typedKept` | `typed_dropped_refused`, `typed_kept_refused` |
| a copy name that is not fresh (a symbol or string literal of the units), or shared | `fresh`, `copyInj` | `inline_fresh_refused`, `inline_fresh_string_refused`, `inline_copy_inj_refused` |

Also outside the semantics: GCC's other symbol-related attributes, which
the frontend keeps as hints and the semantics ignores (`always_inline`,
`noinline`: no effect on C's meaning); `weakref`, `ifunc` and
the `symver` attribute, which the frontend does not accept; a `.symver`
directive in a file-scope `asm`, which the frontend accepts and keeps
verbatim (`Program.fileAsms`), but which the semantics does not look at
(it refuses any non-empty template together with symbol resolution,
`asmPlain`) and the compiler's intake refuses with every file-scope `asm`
(`slice.asm`); and the
`__start_`/`__stop_` symbols of the units' sections (refused above).

The compiler's intake still refuses every common symbol and inline-only
definition, and every attribute on a definition or on a declaration that
a definition refers to (`Slice.check`, `Slice.checkAttrs`). It does not
look at the attributes of other declarations. Those that are inert in
the link (`Linked.inertObj`, `Linked.inertFun`: no typed initialiser
refers to them and their symbol is no symbol of the link) have no
effect: `Linked.plain` allows them, so `resolveOK_plain` applies. An
attribute on a declaration that is not inert (another unit refers to its
symbol) may take part in resolution, and is outside what this claim
covers (**limitation**). So the compiler, the totality theorem and the
proofs are unchanged.

## The startup state (`InitMem`)

The startup memory has one live block per symbol (5.1.2p1: objects with
static storage duration are initialised before program startup):

* a function defined by a unit, or a function of the environment;
* an object defined by a unit, holding its initialiser (the frontend's
  flattened `DataItem`s: zero runs, little-endian integers, addresses of
  symbols plus offsets, resolved through the unit's symbols), or zeros for
  a tentative definition (6.9.2p2, 6.7.9p10); read-only if its type is
  `const` (`objKind`). Every byte of the initialiser is an integer byte
  or a pointer fragment, none indeterminate: for scalars and their arrays
  that is exact, since they have no padding, unnamed bit-fields or
  unions, so the frontend's defined-bit mask (`--emit=data`, `defined`)
  covers the whole object (`tests/lean/IntakeTests.lean`). For
  structures and unions the bytes outside the mask (padding, unnamed
  bit-fields, a union's bytes beyond its initialised member) are zero,
  as the frontend's items give them and the compiler emits them: one of
  the values C leaves unspecified (indeterminate for an unnamed
  bit-field, 6.7.9p9), so more defined than C (*Structures and unions*,
  *Padding*); the size is `objSize` with the defining unit's table. <a id="c17-76"></a>*More defined than C17 (6.7.9p9, 6.7.9p10, 6.2.6.1p6): forbids* emitting other values for those bytes, or folding a character read of one to a value other than zero: the padding of an explicitly initialised object (an implicitly initialised object's padding is zero under 6.7.9p10 already), and, for any static union, the bytes beyond its initialised member (the first named member when 6.7.9p10 initialises it implicitly, the designated one otherwise), which 6.2.6.1p7 leaves unspecified (`static union { unsigned char c; unsigned char a[2]; } u;`, the second byte of `a`; with `= { .a = {1, 2} }` that byte is initialised to 2 and not in the tail);
* an object no unit defines (`extern`), owned by the environment, of the
  size its declarations give (if all declare an incomplete array, the
  environment's choice of a positive multiple of the element size, as
  any definition of it has: 6.7.6.2p1, 6.2.5p20; `extern_array_size`),
  aligned for every declaration (6.7.5p8: `_Alignas(32) extern int x;`
  in one unit and `extern int x;` in another give an alignment of 32,
  `env_obj_align_all_decls`), read-only if its type is `const`;
* the main thread's instances of the thread-local objects are these
  blocks, initialised in the same way (*Thread-local storage*);
* the environment's objects hold bytes it chose (`EnvBytes`): integers,
  or the eight fragments in order of a pointer stored whole, which keeps
  its provenance, to a block it can name (a symbol with external linkage
  or its own storage), never to a symbol with a thread-local declaration,
  the units' or the environment's (no static initialiser gives an
  instance's address, *Thread-local storage*): a foreign `int (*p)(void) = f;` holds a pointer to
  `f`'s block, which `ExportReach` shares and `p()` in the units calls
  (`foreign_fnptr_bytes`; PLAN.md's provenance model);
* after the symbols' blocks, one block per string literal of the units
  (`InitMem.strs`, *String literals*): read-only, of the literal's units
  and its terminating null;
* after those, any number of blocks of the environment's
  own static storage that no symbol of the units names (`EnvStatic`): the
  private static objects of a foreign component, reachable through the
  external objects (an `extern int *p` it defines to point to its private
  `int x`). They are shared and exposed, so integer bytes of `p`
  decode, by `Mem.IntToPtr`, to a pointer into the block of `x`, and
  `*p` in `main` is defined before any call (`env_static_startup`).
  Every object the environment owns at startup has a positive size, an
  external one and its own static storage alike (C17 6.2.6.1p2, 6.7.6.2p1:
  an object is one or more bytes; `env_static_zero_size`).

Every address in a static initialiser must be within its object, one
past the end included (`InitAddrsOK`: an address constant `&x + n`, 6.6p9,
is pointer arithmetic, 6.5.6p8), and the operations of the typed
initialiser (`StaticInit`, which the frontend keeps beside the flattened
items) must be defined: each scalar initialiser is evaluated by the
expression rules (`RedStar`, in a context with no automatic objects,
from the startup memory), and must reach no undefined redex
(`InitExprsOK`, `StaticExprUB`). An address constant is evaluated with
the semantic rules of the expression it is (6.6p9, p11), so
`(a + 3) - 2` for `int a[2]` and `(int *)(a + 1)` for an
`_Alignas(16) char a[16]` are undefined although their flattened
relocations `a + 4` and `a + 1` are within their objects
(`static_init_ops_ub`). Otherwise (`StartupOK` fails) the program is
undefined from startup (`openInit` starts in `wrong`, `CStep.bootUB`;
`static_addr_out_of_bounds_ub`).

No external function's definition is fixed yet (`Mem.extDefs` is empty:
the first call of each fixes it).

For which blocks are shared, exposed and revealed at startup, see
`InitMem`, `ExportReach` and `InitMem.placed`; for the open semantics'
initial state, see `openInit`.

## Closing: the whole-program semantics (`closedLTS`)

The whole program is linking plus closing. The closing environment is the
rest of the process:

* the C runtime calls `main` once at startup (5.1.2.2.1). `MainDef`
  boots the two hosted forms: `int main(void)` (or the equivalent `int
  main() { ... }`) and `int main(int argc, char *argv[])` or equivalent
  (*The program's arguments*); no ellipsis, and the return type `int`, so
  `int *main(void)` is not booted, `ptr_main_not_booted`, and its return
  is never an `exit` with a 64-bit status. Only closing restricts `main`:
  in open units it is an ordinary function.
  Returning `v` from
  `main` is calling `exit(v)` (5.1.2.2.3: "equivalent to calling the
  `exit` function with the value returned"): the event `extCall "exit"
  [v]`, after which the environment has control during `exit`
  (`exitFrame`, `CStep.mainRet`; `main_return_calls_exit`), checked
  against the precondition of `exit`'s contract as an explicit call is
  (otherwise undefined, `CStep.mainRetUB`). The exit
  processing (7.22.4.4p2–5: `atexit` handlers in reverse order, which may
  call back into the units, then flushing and closing streams) is what
  the contract of `exit` allows; the process terminates with the
  environment's `exit status ops` event (`ops`: the output of the exit
  processing);
* `exit` never returns to its caller (7.22.4.4p6): the closing
  environment makes no `extRet` from it, whatever the contract says
  (`exit_never_returns`);
* the remaining external functions (the C library) behave as their
  contracts allow, and never violate them; nothing else calls into the
  units, other than as callbacks during an external call.

The start state of the closed program is the startup memory with the
program's arguments (`CState.start m args`); `closedInit` allows every
startup memory (`InitMem`) and every list of arguments the host can
supply (`ProgArgs.OK`) that fits in memory beside it (`ArgsMem`), so the
whole-program behaviours are quantified over the arguments.

`exit` and returning from `main` (through `exit`) are the termination
events; `abort`, `atexit` handlers and stdio flushing are specified by the
contracts of the library functions involved (PLAN.md, *Behaviours*).

## The program's arguments (`Args.lean`, `CStep.boot`)

C17 5.1.2.2.1 lets `main` take two parameters, `int argc` and
`char *argv[]`, whose values the host environment supplies. Clause
numbers here are C17's (unchanged from C11).

* **The arguments are part of the start state.** `CState.start m args`
  carries them, a list of strings (`ProgArgs`, each its bytes without the
  terminating null character, `argc` the length of the list), and
  `closedInit` allows any the host can supply: `argc` representable in
  `int` and no null character inside a string (`ProgArgs.OK`;
  `args_ok`, `args_nul_not_ok`, `nul_arg_not_initial`), placeable in
  memory beside the startup memory (`huge_arg_not_initial`). A theorem
  about the whole program is thereby about every argument list, not a
  hidden constant. `argc = 0` is allowed, as 5.1.2.2.1p2 allows it
  (a model choice: Linux since 5.18 always passes at least one, possibly
  empty, string, so its starts are a subset). Any string may be
  `argv[0]`: "represents the program name" or is empty (p2) puts no
  constraint on its bytes.
* **The objects** (`ArgsMem`). At startup, after the static objects, the
  environment places one object per string, holding its bytes and the
  null character (`argStrBytes`), then the array `argv` of `argc + 1`
  pointers, each stored whole (eight fragments, as a store of a pointer
  writes them), to the first character of its string, and the null
  pointer last (`argvBytes`; p2: `argv[argc]` is a null pointer;
  `argv_reads`, `argv_null_end`). For the addresses, see `ArgsMem.mk`. Each object (`Mem.allocArg`) is
  * writable: p2 makes the parameters and "the strings pointed to by the
    `argv` array" modifiable (`argv_str_writable`). The array itself is
    writable too (`argv_array_writable`), a model choice more defined
    than the standard, which names only the parameters and the strings:
    on Linux the array is in writable stack memory (and glibc's `getopt`
    permutes it); <a id="c17-77"></a>*More defined than C17 (5.1.2.2.1p2): forbids* treating a path that overwrites an element of the `argv` pointer array (`argv[0] = p`) as unreachable on the ground that the array need not be writable (Linux gives it writable stack memory, which is why the choice is sound, not why it costs nothing).
  * alive until termination, never freed (`Owner.env`, static storage of
    the environment): p2, the strings "retain their last-stored values
    between program startup and program termination"; they stay alive
    during `exit`, so an `atexit` handler may read them;
  * shared with the environment, exposed, and revealed at its address
    (`argStrs_shared`): the host created them and knows where they are
    (glibc keeps `argv[0]` as `program_invocation_name`), so the library
    may read or write them whenever it has control, as its contracts
    allow, and an integer-to-pointer conversion of their addresses finds
    them;
  * an object of its own (a host whose argument strings share storage
    or an array object is outside the guarantee,
    *Restrictions*, 13), exactly as large as its string with the null
    character (a model choice). The null character ends the string, not
    necessarily the array that holds it (7.1.1p1): the standard does not
    say how large the host's arrays are, or how they are laid out. Here,
    an access past a string's original null character (the one it had at
    startup: a later store of a null character earlier in the string
    does not shrink the object), or past `argv[argc]`, is out of bounds
    of the model's object, and undefined (6.5.6p8, 6.5.3.2p4; `argv_str_oob_ub`,
    `argv_array_oob_ub`), although on Linux the strings are contiguous
    and `argv[argc + 1]` is `envp[0]` (the least defined reading, a
    restriction of the supported domain: *Restrictions*, 13).
* **The parameters** (`ArgvParams`). The frontend gives `char *argv[]`
  adjusted to `char **` (6.7.6.3p7). "Or equivalent" (footnote 10) is
  read as: any names; a typedef name for `int` or for `char *`;
  qualifiers on the parameters themselves (`const int argc`,
  `volatile int argc`, `char **const argv`, `char **restrict argv`),
  which do not change the function's type (6.7.6.3p15); and a K&R
  definition with these parameters, which are not promoted. A `volatile`
  parameter is initialised by a volatile write of its value, an event,
  before the body runs (`volEntry`, as for a call with volatile
  parameters; `vol_argc_booted`). Refused, and so not booted
  (implementation-defined forms, 5.1.2.2.1p1, outside the supported
  domain): any other type, among them `const char **argv`,
  `char *const *argv`, `unsigned char **argv` and `long argc`
  (`const_argv_not_booted`, `long_argc_not_booted`; at the frontend
  boundary `frontend_argv_forms`, `frontend_argv_refused`).
* **`char *argv[static n]`** (a known imprecision). With `static`, 6.7.6.3p7
  makes the call undefined unless `argv` points to an array of at least
  `n` elements. The requirement is on the array's actual extent, which
  C17 does not tie to `argc` (only `argv[argc]` must be null); the model
  supplies exactly `argc + 1` elements, so if the minimum were checked,
  `int main(int argc, char *argv[static 3])` started with one argument
  would violate it. The semantics does not check it: the frontend records
  the minimum (`Param.outerBound`, with
  `static`), but no rule reads it, so the semantics boots such a `main`
  as `char **argv`, more defined than C for those starts. <a id="c17-78"></a>*More defined than C17 (6.7.6.3p7): forbids* assuming that `argv` points to the `[static n]` minimum. The same holds of every function with
  a `[static n]` parameter (*Known imprecisions*).
* **`char *argv[argc + 1]`** (a variable length array parameter, a known
  imprecision). On entry the bound is evaluated (6.9.1p10) and must be
  positive (6.7.6.2p5). Since lean-c-frontend 9e5af26 the frontend keeps
  the bound (`Param.outerBound`, a `variable` length) and evaluates it at
  the body's entry into a hidden bound, by a `vlaBound` statement, which
  the source semantics runs (`Step.vlaBoundS`, `vlaBoundV`; *Variable
  length arrays and `alloca`*, *Bounds*): a bound that is not positive is
  undefined (`Step.vlaBoundUB`), where the frontend before it adjusted the
  type to `char **`, kept the bound only for its side effects and left it
  unchecked. <a id="c17-79"></a>*No longer more defined than C17 (6.7.6.2p5, 6.9.1p10):* the bound is evaluated (lean-c-frontend 9e5af26) and checked by the source semantics. The compiler's intake refuses such a `main` (`profile.vla`). The same holds of
  the outermost variable bound of every array parameter (*Known imprecisions*).
  An inner bound (`int a[1][n]`) stays in the adjusted, variably
  modified type, and the frontend emits a `vlaBound` entry statement for
  it, which the source steps evaluate as for any VLA parameter
  (*Variable length arrays and `alloca`*, *Parameters*): a non-positive
  inner bound is undefined. The compiler's intake refuses variable
  length array parameters and variably modified types (`profile.vla`),
  so no such program is compiled.
* **`envp`.** A third parameter `char **envp` (J.5.1, a common
  extension) is refused (`envp_main_not_booted`): it does not fall out of
  the two-parameter form, since the environment strings would need a
  model of their own shared with `getenv`, `setenv` and `environ`, whose
  changes `envp` does not follow.
* **The static initialisers** are checked (`StartupOK`, `CStep.bootUB`)
  in the memory with the arguments in place, the memory `main` starts
  in, so that a placement-dependent undefined initialiser (`RedUB.placed`)
  is judged against the placements the arguments' objects leave.
* **The call** (`CStep.boot`). The runtime binds the parameters of `main`
  to `argc` and to a pointer to `argv[0]` (`mainArgs`; `BindParams`, as
  for any call: the parameters are automatic objects of `main`, freed
  when it returns; `boot_argv`). `int main(void)` receives nothing, the
  arguments still being in memory. See `CStep.bootParamsUB`,
  `void_main_boot_defined` and
  `params_place_beyond` (a placement witness; a full boot witness is
  #350). For a `volatile int argc`, see `volEntry` and `initVolUB`.
* **Returning.** For a `return` from `main`, see `CStep.mainRet`
  (5.1.2.2.3); reaching the `}` of `main` returns 0, since the frontend
  appends `return 0;` to the body of `main` with parameters as without
  (`frontend_main_returns_zero`).
* **Intake.** Unchanged. Closing is not in the main theorems (they are
  about the open semantics, `openLTS`, in which `main` is an ordinary
  function, called by the environment as any exported function), so
  nothing in the statements changes. The intake applies its ordinary
  function checks to a `main` with parameters and adds no check of its
  own for the hosted forms, as before: a form `ArgvParams` boots can
  still be refused for other reasons (a K&R definition, refused by
  `Slice.checkFunction`; a `volatile` parameter, outside the slice's
  types). The freestanding link, whose
  startup code calls `main` with no arguments, still refuses it
  (`Driver/CLinkCheck.lean`, `mainProblem`).
* **The target side** (not modelled yet). On x86-64 Linux the process
  starts at `_start` with `%rsp` pointing at `argc` (eight bytes), then
  `argv[0]` to `argv[argc - 1]`, a null pointer, the `envp` pointers, a
  null pointer, and the auxiliary vector, with the strings above them
  (System V AMD64 psABI, 3.4.1, *Initial Stack and Register State*); the
  C runtime calls `main(argc, argv, envp)`. The correspondence will
  relate the source's start to that stack: the argument list is the
  strings the `argv` pointers point to, each string's block is revealed
  at its address on the stack, and the block of `argv` at `%rsp + 8`,
  its `8 (argc + 1)` bytes those pointers and the null pointer. The
  target's `CStep.boot` (`Open.mainEntry`) still calls `int main(void)`
  only.

## Small constructs (`SmallGaps.lean`, `Value.lean`, `Expr.lean`, `Step.lean`)

Constructs with small rules of their own. The intake refuses each of them
(`Slice`: `slice.type`, `slice.expr`, `slice.pragma`, `slice.function`,
`slice.range`, `slice.goto-back`), so they are for the semantics, not
yet for the compiler, with one exception: the intake checks only the
declarations a unit uses (`Slice.check`), so an unused `_Noreturn`
prototype in one unit passes it, and makes a return from the function
another unit defines undefined (`Linked.NoreturnFn`,
`frontend_noreturn_cross_unit`), which the
compiler's theorems then do not cover (as C allows: the return is
undefined). Model choices are marked *(choice)*.

* **Enumerated types across units** (C11 6.2.7p1): compared by their tags
  and constants, not by their table indices (*Type compatibility*;
  `Linked.enumRel`, `enumMatch`). Enumerated *values* cross the
  boundary with the environment as their compatible integer type
  (*Enumerated types at the boundary*). Enumerated *objects* have no
  rules yet: an `lvalue` conversion, a store, or an integer promotion or
  arithmetic, assignment or cast conversion with an enumerated source or
  destination type is outside the slice of the semantics (stuck;
  *Restrictions*), except one to or from a floating type (*Enumerated
  types and the floating types*); the conversions that do not ask an integer source,
  to `_Bool` (`Conv.toBool`), to `void` (`Conv.toVoid`) and an integer's
  cast to a pointer type (`Conv.intToPtr`, `Conv.intToFunPtr`), apply to
  an enumerated value (`enum_toBool`; *Enumerated types at the
  boundary*). A call into a definition with an
  enumerated parameter, which no rule binds, is outside the domain too
  (`EnumParams`; *Known imprecisions*). A follow-up gives them the rules of their
  compatible integer type (6.7.2.2p4).
* **Identity casts** (6.5.4): a cast of a pointer to a compatible pointer
  type (`(int *)p` with `p` an `int *`, which the frontend gives as a
  `cast` conversion, not `pointerToPointer`) is the value itself
  (`Conv.castPtr`, 6.3p2), also to a pointer to an atomic or complex
  type (`cast_ptr_identity_atomic`, `cast_ptr_identity`: `tyCompat`
  relates these types to themselves since 6.2.7p1 is followed, *Type
  compatibility*). So is GNU's cast
  of a structure or union to its own type (`(struct S)s`; GCC's manual,
  *Cast to a Union Type*), applied to the structure or union value that
  `s`'s whole read gives (`Red.loadAgg`, *Structures and unions as
  values*). That cast is `Red.castAgg`, not a value conversion
  (`cast_comp_no_conv`). The cast is no lvalue, so for a type with an
  array part its value is that of an object of temporary lifetime
  (`TmpFp`, 6.2.4p8), as for `?:` and `,`, and `u.dst = (struct S)u.src`
  is no inexact overlap (`cast_agg_tmp`, `cast_agg_identity`). The
  missing value of a call has no cast (undefined, 6.9.1p12,
  `cast_agg_void_none`). A cast to another structure type has no rule (a
  constraint violation, 6.5.4p2). The compiler's intake still refuses
  whole structure reads, so it refuses these casts too. A pointer to a dead object is kept, as
  `pointerToPointer` and a copy keep it: the semantics lets such a
  pointer be copied and converted and checks its uses (*Bytes and the
  uninitialised-read rule*, `Step.Passable`; 6.2.4p2 makes its value
  indeterminate, so this is more defined than C and only restricts the
  compiler). <a id="c17-80"></a>*More defined than C17 (6.2.4p2): forbids* treating the copy of a pointer to a dead object, or its conversion to another pointer type, as grounds to discard the execution (a conversion to an integer or to `_Bool` has no step, `Conv.ptrToInt` asking `Mem.LivePtr` and `Mem.ptrTruth` a live pointer) (eliminating such a copy as a dead store, when nothing uses it, stays allowed).
* **`__int128` and `unsigned __int128` and the floating types**
  (6.3.1.4): to `float` or `double` (`usualArith`, `assign`, `cast`;
  `Conv.wideToFlt`, `wideIntToFlt`) the value rounded to nearest, ties to
  even, as for the 64-bit types; the values from `2^128 - 2^103` up to
  `UINT128_MAX` to `float` give `+inf` (those between `FLT_MAX` and that
  bound round to `FLT_MAX`) *(choice: F.3, as `FltConv` takes a `double`
  beyond `float`'s range to an infinity; 6.3.1.4p2 alone makes it
  undefined; GCC's `__floatuntisf` gives `+inf`)*. <a id="c17-81"></a>*More defined than C17 (6.3.1.4p2): forbids* treating the conversion of an `unsigned __int128` beyond `float`'s range as unreachable. From a floating type
  (`assign`, `cast`; `Conv.fltToWide`) the value truncated toward zero
  if in range, otherwise undefined, as `fltToInt` (`wide_toFlt`,
  `flt_toWide`). The boundaries are tested in `SemTestsInt128Float`:
  rounding at `2^64`, `±2^127` and `2^128 - 1`, ties to even, `float`'s
  threshold at `2^128 - 2^103` (`fromInt128_double`, `fromInt128_float`);
  truncation at both ends of both ranges and undefined behaviour just
  outside them, for `-1.0` to `unsigned __int128`, and for NaNs and
  infinities (`toInt128_boundaries`, `conv_toInt128_ub`,
  `conv_toUInt128_neg_ub`); `__int128 x = 0; x += 0x1p64;` storing
  `2^64` and `x += 0x1p127` undefined (`fcompound_int128_step`,
  `fcompound_int128_range_ub`).
* **C23 `nullptr_t`** (C23 6.2.5p23, 7.21.2): its only value is
  `nullptr`, which the frontend gives as the constant 0 of type
  `nullptr_t`, and a null pointer constant converted to `nullptr_t` as a
  null pointer (`nullToPointer`); both stand for it (`NullVal`). An object
  has a pointer's size and alignment. Reading one (`Red.loadNullptr`) is
  `nullptr`: the object is loaded as an unsigned integer of a pointer's
  size, which is undefined if it is dead, out of bounds or misaligned
  (`RedUB.nullptrAccess`, `nullptr_load_dead_ub`), and its bytes must be
  zero, a null pointer's representation on this target (C23 7.21.2p3).
  They are compared by value, not by where they came from: a stored null
  pointer's fragments and zero-valued fragments of another pointer read
  as zero (and expose that pointer's block, as any integer read of a
  pointer's bytes does, TS 6010), while an uninitialised object or a
  nonzero byte written through a character type is undefined to read
  (`nullptr_load`, `nullptr_load_frag`, `nullptr_load_bad_rep_ub`,
  `nullptr_load_undef_ub`). `(_Bool)n` is 0 and a null pointer constant
  converted to `nullptr_t` is `nullptr`; both conversions are in the
  semantics' slice, so on a missing value (`.void`, a call that reached
  the `}` of a function returning `nullptr_t`) they are undefined
  (6.9.1p12; `nullptr_conv`, `nullptr_conv_void_none`). Storing (`Red.assignNullptr`) and
  initialising (`Step.initNullptr`) one write a null pointer's
  representation (C23 7.21.2); an initialiser whose value is not
  `nullptr`, the missing value of a call that reached the `}` of a
  function returning `nullptr_t`, is undefined (`Step.initNullptrUB`,
  6.9.1p12, `nullptr_init_void_ub`). `==` and `!=` of two `nullptr_t`
  operands are 1 and 0 (`Red.cmpNullptr`; C23 6.5.9p7); with a pointer,
  the frontend converts the `nullptr_t` operand to the pointer's type,
  and `ptrEq` compares them (`nullptr_load`, `nullptr_assign`,
  `nullptr_cmp`, `nullptr_init`). A volatile `nullptr_t` object has no
  rule (stuck; *Restrictions*), neither for an explicit initialiser nor
  for zero initialisation (`Step.initZeroVol`). A `nullptr_t` member of a
  volatile structure or union (`volatile struct { nullptr_t n; } s = {
  nullptr };`) is different: it is initialised through its declared,
  unqualified type, without an event, as an integer member is. 6.5.2.3p3
  makes such a member volatile, but the events of a volatile structure
  or union object are not modelled yet (*Volatile accesses*, *String
  literals*: `Step.initStore` sees the member's declared type
  everywhere). This is the existing limitation, not a new rule, and the
  intake refuses `nullptr_t`. A `nullptr_t` member of a packed
  structure, misaligned for its type, is accessed with a pointer's
  alignment, so its reads and stores are undefined or stuck, as for a
  packed member of any scalar type: packed members are outside the
  semantics' structures (*Structures and unions*, *Out of this step*).
* **GNU `i += p`** (`intPtrAddAssign`; GCC accepts it, C11 6.5.16.2p1
  does not), on a non-volatile integer object `i` (a volatile one has no
  rule, *Volatile read-modify-write*) and a pointer to an object (GNU's
  arithmetic on a function pointer, `i += &g`, has none, stuck,
  `intPtrAdd_funPtr_out`, `intPtrAdd_funPtr_no_step`; a `void *` is a
  pointer to an object type here, which GNU's arithmetic on `void *`
  steps by bytes, the element size 1 the frontend gives it): `i = (T)(p + i)` with `i` read once (`Red.intPtrAdd`): the
  integer's value scaled by the element size, added to the pointer as
  `ptrAdd` adds it (undefined outside the object, 6.5.6p8), the pointer
  converted back to `i`'s type (`pointerToInt`, or `toBool` for a
  `_Bool`) and stored; the read takes part in the conflict check
  (6.5p2), as for `compoundAssign`: `i += (i = 0, p)` has no step, the
  comma settling the write for the store but not sequencing it with the
  read (`intPtrAdd_step`, `intPtrAdd_long`, `intPtrAdd_read_conflict_ub`,
  `intPtrAdd_dead_ub`, `intPtrAdd_oob_ub`). As for every compound
  assignment, a write that a call in `p` settled is sequenced before the
  read (`CompoundNoConflict`; 6.5.2.2p10, 6.5.16.2p3): `i += g(i = 1)`
  is defined (`intPtrAdd_after_call`). The conversion back is the
  cast's, so an address that `i`'s type cannot represent is undefined
  (6.3.2.3p6, `intPtrAdd_int_high_ub`: an `int` and an address above
  `INT_MAX`) *(choice: GCC keeps the address's low bits, as it does for
  the cast; C defines neither, and the semantics treats the extension as
  the cast it is written as)*.
* **`#pragma`** in a function body (`Stmt.pragma`, 6.10.6): no effect
  (`Step.pragmaS`, `pragma_noop`), but for the standard pragmas of the
  floating-point environment, `STDC FENV_ACCESS` and C23's
  `STDC FENV_ROUND` and `STDC FENV_DEC_ROUND` (`pragmaNoop`): the
  semantics does not model the dynamic rounding mode or the flags
  (docs/PROFILE.md), so a body reaching one is stuck, outside the domain
  (`pragma_fenv_stuck`). `FENV_ACCESS` has lexical scope (C11 7.6.1p2),
  which control need not pass through, so the frontend also flags the
  operations in its scope (`fenvAccess`); the semantics evaluates a
  flagged operation in the default environment (*Known imprecisions*).
  The frontend refuses the pragmas whose effect it would have to model
  (`#pragma pack` among them, `unsupported.pragma`; lean-c-frontend
  `docs/AST.md`), so a pragma that reaches the semantics changes nothing
  it models: `STDC FP_CONTRACT` permits contraction, which the semantics does not
  do; GCC's loop pragmas are hints. A `FP_CONTRACT` pragma placed
  anywhere but outside external declarations or before all explicit
  declarations and statements of a compound statement is undefined
  (7.12.2p2), even `OFF`; the frontend's `stdcPragma` accepts it without
  a placement check, and `Step.pragmaS` (`pragmaNoop`) continues. <a id="c17-82"></a>*More defined than C17 (7.12.2p2): forbids* treating a body with a misplaced `FP_CONTRACT` pragma as unreachable, even with no floating expression to contract. An explicit `#pragma STDC FP_CONTRACT
  ON` differs from the implementation-defined default (the profile's
  `fpContract`): in its scope C17 permits contraction (6.5p8, 7.12.2),
  and the semantics still rounds each operation. <a id="c17-83"></a>*More defined than C17 (6.5p8, 7.12.2): forbids* contraction that can change the result relative to separate rounding in the scope of an explicit `#pragma STDC FP_CONTRACT ON` (a fused instruction that gives the separately rounded result, the product being exact, stays allowed).
* **A declaration without an initialiser reached again** (6.8p3): its
  object becomes indeterminate (`Step.initIndet`; *`switch`, labels and
  `goto`*).
* **GNU range designators with side effects** (`[lo ... hi] = x`): the
  frontend evaluates `x` once, into a temporary `__range.N`
  (`isRangeTempVar`) that the first store of the range assigns and the
  later ones read (lean-c-frontend `docs/AST.md`, *Initialisers*). The
  evaluations of an initialiser's expressions are indeterminately
  sequenced (6.7.9p23), and the initialisation occurs in list order
  (p19). The semantics takes the frontend's steps in their order, each
  an evaluation and its store, the first first (`Step.initStore` and the
  other `Step.init*` rules take only the first pending step), so the
  store of a range temporary comes before the stores that read it, as
  GCC evaluates `x` once before the range's stores (`range_temp_first`,
  `range_temp_order`, `range_temps_in_order`), and in `int a[2] =
  {(a[1] = 9, 1), 2};` the store of 2 into `a[1]` follows the comma's
  write of 9, so `a[1]` ends as 2, as 6.7.9p19 requires. The frontend's
  order is the list's since lean-c-frontend 63fa194 (*Known
  imprecisions*): for `volatile int a[2] = { [1] = 1, [0] = 2 };` the
  write of `a[1]` comes first, where GCC 11 at `-O0` writes both
  elements in one 8-byte store. `lean-cc` refuses designators for volatile objects (*Volatile
  accesses*, issues #79, #123).
* **`restrict`** (6.7.3.1) is ignored: a program with a `restrict`
  violation runs as one without the qualifier *(choice: a sound
  strengthening; 6.7.3.1p4 makes the violation undefined, so every
  behaviour of the program here is one C allows)*. <a id="c17-84"></a>*More defined than C17 (6.7.3.1p4): forbids* restrict-based alias analysis, the profile field `restrict` (*The profile and its costs*).
* **Returning from a `_Noreturn` function** (C11 6.7.4p8;
  `__attribute__((noreturn))` and C23 `[[noreturn]]` too, which the
  frontend merges into `FunctionDecl.noreturn` over a unit's
  declarations) is undefined (`Step.retNoreturnUB`, `noreturn_ret_ub`),
  also by falling off its end, and also when only another unit declares
  the function (with external linkage) so (`Linked.NoreturnFn`, 6.2.2p2:
  the same function; `noreturn_cross_unit`), and also when the
  environment defines the function: a return from it that its contract
  allows is undefined after its event (`Step.extRetNoreturnUB`,
  `noreturn_ext_ret_ub`). C11 makes it so for a function declared `_Noreturn` (and C23 for
  one with `[[noreturn]]`); GCC's attribute promises the same ("cannot
  return"), so the semantics treats the three alike *(choice)*. The
  return is undefined even though the semantics could continue: C
  permits this execution any behaviour, which is preferred to running
  on.

## The profile and its costs

The semantics is meant to be exactly as defined as C17 within an
explicit profile (decision 51): the choices GCC makes selectable by flags
are named, and every other place where the semantics is more defined
than C17 says what it forbids (*Conventions*).

**Profile choices.** These are fixed today, with the cost of each. The
profile record that names them (`C.Profile`, one per unit,
`Linked.profile`; *Linking*, *The profile of each unit*) and the driver
flags that select them (docs/DRIVER.md, *The profile*) have landed
(#232); each choice field has one value, so no rule reads it yet (the
profile's edition, `std`, is read by the library clauses alone: *The
edition and the C99 citations*). The rules
that will read the fields, with their further values, come later
(docs/design/C17-PROFILE.md, sections 3 and 8).

| Choice | C17 | Forbids |
|---|---|---|
| effective types not enforced (*Effective types*) | 6.5p7 | type-based alias analysis (GCC's `-fstrict-aliasing`, on from `-O2`) |
| `restrict` ignored: a `restrict`-qualified pointer is an ordinary pointer | 6.7.3.1 | restrict-based alias analysis: vectorising a copy loop, or hoisting a load past a store through another pointer, when `restrict` would supply the missing disjointness proof (with disjointness proven otherwise or checked at run time, both stay allowed) |
| no contraction of floating expressions (docs/PROFILE.md, `FP_CONTRACT` off; an explicit `#pragma STDC FP_CONTRACT ON` is not honoured either, its own row below) | 6.5p8 | contraction that can change the result relative to separate rounding, such as a fused multiply-add whose product is inexact (GCC's default for GNU C is `-ffp-contract=fast`); a fused instruction that gives the separately rounded result stays allowed |
| an iteration statement that does not terminate diverges, also one whose controlling expression is not a constant expression and that makes no input or output, volatile access, synchronisation or atomic operation in its body, its controlling expression or (for `for`) its third expression | 6.8.5p6 | deleting such a loop, or hoisting code past it on the assumption that it terminates |
| signed overflow undefined, as C17 | 6.5p5 | nothing (C17's own choice; `-fwrapv` would be more defined) |

### The edition and the C99 citations

Each unit's profile records its edition of C (`Profile.std`; decision
70(b)): `.c99` for ISO/IEC 9899:1999 with its corrigenda (cited from
WG14 N1256), `.c17` for C11 and C17 (cited from N1570, with C17's
corrections; docs/SOURCES.md). The driver selects it from `-std=`
(docs/DRIVER.md, *Dialect*: the C99 modes are `.c99`; the C11, C17 and
C18 modes, and no `-std=`, are `.c17`; C23 is refused with C input).
`Profile.ofStd` is the profile of an edition, `Profile.base` C17's.

Only the library clauses of the contracts read it today, at the edition
of the unit a call is made from (*Edition-indexed library clauses*).
Every other rule is the same at both editions: a C99 unit has the
semantics this document gives. The table below checks that semantics
against C99 for each choice it resolves: the fields of the choice record
(docs/design/CHOICE-ORACLE.md, section 3) and the profile's choice
fields. Where C99 leaves more freedom than C11/17, the semantics keeps
C11/17's, so a C99 unit's behaviours are among those C99 allows. Where
C99 leaves less, the row says so. The other C99-only departures are
listed apart: `c17-127` (*Bytes and the uninitialised-read rule*) and
the edition-sensitive rules of docs/design/CHOICE-ORACLE.md, section 4.

**Sequencing.** C99 orders evaluation by sequence points (N1256
5.1.2.3p2, listed in its Annex C). Between two of them, the order of
evaluation and of side effects is unspecified (6.5p3). An object
modified twice, or modified and read other than to determine the value
stored, is undefined (6.5p2). C11 orders evaluation by "sequenced
before" and indeterminate sequencing (5.1.2.3p3, 6.5p2). The semantics
reads a C99 unit's evaluation with C11's relation (*Evaluation positions
and order*, *Unsequenced accesses*), whose edges include every sequence point of
C99's core language (those of library operations, such as the
conversions of a formatted input or output function, are the
contracts'). Two readings apply where C99's words are weaker:

* A called function's body runs as a whole, before or after each of the
  caller's other evaluations (C11 6.5.2.2p10). C99 states no such rule.
  It has a sequence point before the call (6.5.2.2p10) and one at the
  end of each full expression of the body (6.8p4), and the semantics
  reads these as C11 states the rule. A compound assignment's read,
  with respect to a call in its right operand (C11 6.5.16.2p3), is read
  the same way.
* The expressions of one initialiser list are indeterminately sequenced
  (C11 6.7.9p23). In C99 the order of their side effects is unspecified
  (6.7.8p23), and an initialiser is one full expression (6.8p4) with no
  sequence point between its list's expressions. So
  with `int i = 0;`, `int a[2] = { i++, i++ };` is undefined in C99
  (6.5p2) and defined in C11. The semantics is more defined than C99 here: it forbids treating
  such an initialiser in a C99 unit as undefined.

| Field | C11/17 | C99 (N1256) | A C99 unit |
|---|---|---|---|
| `order.interleave` | 6.5p2, p3, 5.1.2.3p3; 6.5.2.2p10 | 6.5p2, p3; 5.1.2.3p2 and Annex C; 6.5.2.2p10 (a sequence point before the call) | C11's, by the reading above |
| `order.store` | 6.5.16p3, 6.5.2.4p2, 6.5.3.1p2, 5.1.2.3p3 | 6.5.16p3 and 6.5.2.4p2 (the store "between the previous and the next sequence point"), 6.5.3.1p2 (`++E` is `E+=1`), 5.1.2.3p2; 6.5p2 (the prior value read only to determine the value stored) | the same freedom, but for a read of the stored object that determines where it is stored (`int a[1] = {0}; a[a[0]] = 1;`): undefined in C99 (6.5p2), defined in C11, whose store is sequenced after the value computations of both operands (6.5.16p3); the semantics defines it, keeping C11's; a store beside a sibling call, and a postfix `++`/`--` as a single evaluation with respect to a call (C11 6.5.2.4p2, which C99 lacks), by the reading above |
| `order.compoundRead` | 6.5.16.2p3, 6.5.2.2p10 | 6.5.16.2p3 (`E1` evaluated once), 6.5.2.2p10 | C11's, by the reading above |
| `order.volRMW` | 6.5p2, 6.5.16.2p3, 6.5.2.4p2, 5.1.2.3p6 | 6.5p2, 6.5.16.2p3, 6.5.2.4p2, 5.1.2.3p5 (volatile objects stable at sequence points) | the same, but for a call in the right operand (`v += f()`) and for a call beside the update (`v++ + f()`, `(v += 1) + f()`: C11 6.5.2.4p2 and 6.5.16.2p3 make the update a single evaluation with respect to the call, which C99 lacks; N1256 5.1.2.3p15's example defers postfix work beside a call; see `order.store`), by the reading above |
| `assignReread` | the footnote to 6.5.16p3 | 6.5.16p3 ("the value of the left operand after the assignment"), with no footnote | the same words in both editions (the value of the left operand after the assignment); C11's footnote makes explicit that an implementation may read the object back to find that value, a second access for a volatile one (`volatile int v; ... return (v = 1);`), and what is an access of a volatile object is implementation-defined in both (6.7.3p6). The semantics' choice, the same in both editions, is the stored value with no reread |
| `order.bitField` | 6.5p2, 6.5.16p3, 6.5.16.2p3 | 6.5p2, 6.5.16p3, 6.5.16.2p3 (the left operand evaluated once, with no rule relative to a call) | the same, but for a call in the right operand (`s.b += f()`) and for a call beside the update (`(s.b += 1) + f()`: C11 6.5.16.2p3's single evaluation with respect to an indeterminately sequenced call, which C99 lacks), by the reading above |
| `order.init` | 6.7.9p23, p19 and its footnote, p10, p21 | 6.7.8p23, p19 and its footnote 132, p10, p21 | C11's indeterminate sequencing, more defined than C99 (the reading above) |
| `order.litInit` | 6.7.9p23 and the footnote to p19, through 6.5.2.5p6; 6.8p4 | 6.7.8p23 and footnote 132, through 6.5.2.5p7; 6.8p4 ("an initializer" a full expression, but not "an expression that is part of another expression") | as `order.init` for the order of the initialisers. For the last initialiser's pending side effect relative to the use of the literal's value (`int r = (int){ i++ } + 1;`), the reading taken of N1256 6.8p4 is that a compound literal's initialiser, part of the enclosing expression, is no full expression, as C11 and C17 6.8p4 say explicitly; so the effect may come before or after the use, in both editions, and the semantics stores it first (docs/design/CHOICE-ORACLE.md, `order.litInit`) |
| `order.paramWrites` | 6.9.1p10, p11 | 6.9.1p10, p11 | the same |
| `padding.store` | 6.2.6.1p6 and its footnote; 6.7.2.1p18 and Example 2 | 6.2.6.1p6 and footnote 42; 6.7.2.1p16 and its example, p17 to p22 (`*s1 = *s2` copies only `n`; elements within the structure's size "might be copied or simply overwritten with indeterminate values") | the same |
| `padding.member` | 6.2.6.1p7 | 6.2.6.1p7 | the same |
| `padding.memberEnclosing` | 6.2.6.1p6, with the zero padding of 6.7.9p10, p21 | 6.2.6.1p6; 6.7.8p10 and p21 zero an omitted subobject's members, not its padding | C99 leaves more freedom (the padding of an omitted subobject need not stay zero); C11's is kept |
| `padding.autoInit` | 6.2.6.1p6, p7; 6.7.9p9, p10, p21 | 6.2.6.1p6, p7; 6.7.8p9 (unnamed members indeterminate even after initialisation), p10, p21 | C99 leaves more freedom (no zero padding for an omitted subobject); C11's is kept |
| `padding.static` | 6.7.9p10, p19, p21, p9; 6.2.6.1p6, p7 | 6.7.8p10 (null pointers and arithmetic zeros, with no clause on padding), p19, p21, p9; 6.2.6.1p6, p7 | C99 leaves more freedom (padding need not be zero). The model takes the bytes of the frontend's flattened initialiser as given, padding included (`initBytes`); `Linked.WF`'s `initOK` checks only that they are in the slice and have the object's length, not that padding is zero. A tentative definition is all zeros (`initBytes`). The pinned frontend writes zero into the padding of what it initialises, omitted members included (`struct O { int x; struct S { char c; int i; } s; } a = { 1 };`), which meets C11/17 at both editions; that zero padding is a property of the pinned frontend, not a condition of `Linked.WF` |
| `atomic.weakCas` | 7.17.7.4p3, p4, p5, in C17's numbering (N2176), as the choice record cites. C17 corrected the rule as well as renumbering it: N1570 7.17.7.4p2 compares the values, N2176 p3 the contents of memory (representations: `+0.0` and `-0.0` compare unequal), and the choice record takes C17's rule | none: C99 has no atomics | C17's (the representation comparison), reached in a C99 unit only through an extension that the frontend's C99 dialect accepts |
| `indet.charRead` | 3.19.3, 6.2.6.1p4, p5; 6.2.4p2 (a pointer becomes indeterminate when the object it points to, or just past, reaches the end of its lifetime) with DR 260, DR 451 | 3.17.3 (unspecified value), 3.17.2, 6.2.6.1p4, p5; 6.2.4p2 (a pointer to the object, with no words for one just past it) with DR 260, a report against C99 | the rule this document gives (*Bytes and the uninitialised-read rule*, *Pointers through bytes*), the same at both editions: a pointer just past a dead object is treated as C11 words it, a reading of C99, whose words do not cover it. On the literal N1256 reading, such a pointer keeps its value when the object dies, so a use of one of its bytes read through a character type is defined in C99 and goes `wrong` here (`int f(void) { int *p; { int a[1]; p = a + 1; } return ((unsigned char *)&p)[0] + 1; }`: the byte read is of the live `p`, N1256 6.2.6.1p4, p5, and the model decodes the dead block's pointer fragment as indeterminate). That is a case less defined than C99's words, apart from `c17-127`; the interpretation taken is that N1256 6.2.4p2's pointer "to" the object includes one just past it, as C11 makes explicit, so that the model is the same at both editions. The choice record's DR 451 reading (a report against C11) is docs/design/CHOICE-ORACLE.md's proposal, not today's rule |
| `strings` | 6.4.5p7, 6.5.2.5p7 (p5 for the storage duration) | 6.4.5p6, 6.5.2.5p8 (p6 for the storage duration) | the same |
| `inline` | 6.7.4p7 | 6.7.4p6 | the same |
| `vlaSizeof` | 6.7.6.2p5 | 6.7.5.2p5 | the same |
| `order.vlaBounds` | C11: 6.7.6p3 (the end of a full declarator is a sequence point), 6.8p4; C17 (N2176), which drops that sentence: 6.8p4 (the bounds of a variably modified type are evaluated in an implicit full expression, unsequenced with one another), p5 and Annex C; 6.5.2.2p10 | 6.7.5p3, 6.8p3, p4, 6.5.2.2p10 | the same; a call in a bound by the reading above |
| `placement` | 6.2.4p2, 6.5.9p6 | 6.2.4p2, 6.5.9p6 | the same |
| `nan` | 5.2.4.2.2p3 with 6.2.6.1p1, 5.2.4.2.2p1, p4; 7.12.7.2p2, 6.5.3.3p3; 5.2.4.2.2p9 and the footnote to 6.6p5 | 5.2.4.2.2p3 with 6.2.6.1p1, 5.2.4.2.2p1, p4; 7.12.7.2p2, 6.5.3.3p3; 5.2.4.2.2p8 (`FLT_EVAL_METHOD` 0: every operation and constant at its type's range and precision) and 6.6p5 (translation-time evaluation at least as precise as execution), without C11's footnote applying `FLT_EVAL_METHOD` at translation time | the same: both editions let NaNs be unsigned (5.2.4.2.2p4, a sign then unspecified when retrieved and ignored when set), and the semantics' IEEE representation gives every NaN a sign, its choice; the semantics and the frontend take method 0 at translation time too, in both editions; the C99 wording differs only by the missing footnote |
| `vaEnd` | 7.16.1.3p2 | 7.15.1.3p2 | the same |
| profile `aliasing` | 6.5p7 | 6.5p7 | the same |
| profile `restrict` | 6.7.3.1 | 6.7.3.1 | the same |
| profile `fpContract` | 6.5p8 | 6.5p8 | the same |
| profile `loops` | 6.8.5p6 | none: C99 does not let an implementation assume that a loop terminates | `preserved` is C99's own rule |
| profile `overflow` | 6.5p5 | 6.5p5 | the same |

**Other choices more defined than C17**, in the order of this document:

| Section | C17 | Forbids |
|---|---|---|
| [Scope of the first slice](#c17-1) | 7.1.3p1, p2 | discarding a definition or an execution solely because an otherwise accepted identifier is reserved |
| [Bytes and the uninitialised-read rule](#c17-2) | 6.3.2.1p2 | treating the read of an uninitialised automatic object whose address is never taken as undefined (deleting the path that makes it, even when the value read is discarded or only copied) |
| [Effective types](#c17-3) | 6.5p7 | type-based alias analysis (GCC's `-fstrict-aliasing`, on from `-O2`), the profile field `aliasing` (*The profile and its costs*) |
| [Alignment](#c17-4) | 6.3.2.3p1, p7 | inferring the destination type's alignment from the conversion alone (folding a later test of the pointer's low bits, say); a direct load or store of the destination type through the pointer still has that alignment (`Mem.Aligned`), so alignment-based loads and stores at such an access stay allowed; a member access does not (`Red.member` forms the member's designator from a misaligned structure pointer and `Mem.Load` checks only the member's alignment, *Pointer arithmetic within a structure*), so a `char` member read through a `struct S *` from `void *` is no evidence of `struct S`'s alignment |
| [Pointer operations](#c17-5) | 6.3.2.3p7, 6.5.6p8 | using the first element's representation as the bound of a character pointer derived from it (`(unsigned char *)&a[0] + 5` for `int a[2]`), to rule out its reaching the next element; the library's rule for `memcpy` covers only the library's accesses, not ordinary character-pointer arithmetic |
| [Integers](#c17-137) | 6.5.7p4 | taking the sign of `E1`, or that `E1 × 2^E2` is not representable, alone as the reason a signed left shift `E1 << E2` of evaluated operands with `0 ≤ E2 <` the width of the promoted left operand is undefined (deleting its path, or inferring from the operator alone that the result is non-negative or equals `E1 × 2^E2` as an integer) |
| [Builtins](#c17-6) | 6.7.3p6 | discarding the path of a nonempty copy into a `const` member of a writable object, or assuming the member unchanged across it (PR 3's `WritableAt` makes the structure case undefined; a union whose overlapping member is writable, `union { const int x; int y; } u` copied into through `(void *)&u.x`, still passes until decision 52 (whose designation, kept apart from a `void *` cast's widened bounds, judges it), though the expression names `u.x`, and a copy of the whole union whose writable witnesses come from an alternative other than the one last stored (`{ .x = 1 }` copied to through `&u`, or bits spread over alternatives) stays defined beyond it, until the semantics records the union's last-stored member, and so does a copy into a `const` flexible array element that lies within the structure's size, which also has an unqualified padding witness (a copy through `&s.a[0]` until decision 52; a copy of the whole structure through `&s` beyond it, a separate follow-up): PR 3 keeps #162's designation check for volatility only, and adds none for `const`) |
| [Builtins](#c17-7) | 7.1.4p1, 7.24.1p2 | using a zero-length copy's `const`-member destination to discard the path (PR 3 keeps it for a pointer that may also designate a writable enclosing object, and decision 52's designated subobject makes it exact; docs/design/C17-PROFILE.md section 4.4) |
| [Atomics](#c17-8) | 6.7.3p6 | treating an atomic access through a non-volatile `_Atomic` lvalue of a volatile object (`*(_Atomic int *)(void *)&v`) as unreachable; the semantics gives it a non-volatile atomic step |
| [Structures and unions](#c17-9) | 6.2.6.1p6, p7 | a store wider than the member that changes the padding next to it, or the bytes of a union beyond the stored member, when a character read can observe them |
| [Structures and unions](#c17-10) | 6.7.9p9, 6.7.9p10, 6.2.6.1p6 | emitting other values for those bytes, or folding a character read of one (byte 1 of a static `struct { char tag; int value; } s = { 1, 2 };`, explicitly initialised, say; an implicitly initialised one already has zero padding under 6.7.9p10) to a value other than zero |
| [Structures and unions](#c17-11) | 6.7.9p10, p23, 6.2.4p6 | leaving out the zero write to an explicitly initialised member when an initialiser can observe it, and, after PR 3, assuming on a re-entry a value other than zero for a byte C17 still leaves indeterminate that the prefill zeroes |
| [Structures and unions](#c17-12) | 6.2.6.1p6, p7 | leaving out the zero stores to an initialised automatic aggregate's padding and to a union's bytes beyond its initialised member, when a later byte read can observe them, for the bytes whose observed value the prefill determines (padding inside a member written by a whole-value step, `Step.initAggV` with `PadStore` in `struct Outer { struct S s; } o = { .s = seed };`, may hold any value), and the zeroing of an omitted union subobject's whole representation by its implicit zero step (`Step.initZero`: in `struct Outer { int tag; union { unsigned char c; unsigned char bytes[2]; } u; } o = { (o.u.bytes[1] = 42, 1) };` it overwrites the 42, which 6.2.6.1p7 lets the byte beyond `c` keep; the intake's refusal of that initialiser limits reachability, not the semantic cost) |
| [Structures and unions](#c17-13) | 6.7.9p10 | nothing (`Step.initIndet` stays an alternative, so a compiler may leave the bytes as they are; `Step.initAgg` only adds behaviours) |
| [Structures and unions](#c17-14) | 6.5.6p8, J.2 | field-sensitive alias analysis (`s.a[i]` does not alias `s.b`), treating as unreachable the formation of a pointer past a member array's bounds without an access (`s.a + 3` evaluated and discarded for `struct { int a[2], b[2]; } s` has a step under `Red.ptrAdd` and `Mem.PtrAdd.blk`), treating as unreachable the subtraction of pointers to distinct members (`&s.b - &s.a` for `struct { int a, b; } s`, defined by `Red.ptrDiff` and `Mem.SameObj.blk` as both are in one block, where 6.5.6p9 asks for one array), treating as unreachable a relational comparison of pointers into different member arrays (`&s.a[0] < &s.b[0]` for `struct { int a[2], b[2]; } s` steps under `Red.ptrRel` and `Mem.SameObj.blk`, where 6.5.8p5 orders only members of one structure and elements of one array), and using a subobject's size (what `__builtin_object_size(p, 1)` reports; the intake refuses the builtin) as a bound on later accesses, which decision 52's subobject provenance will allow |
| [Structures and unions](#c17-15) | 6.7.3p6 | assuming that a `const` member keeps its value across a store through a pointer to the enclosing object (no compiled program pays it: the intake refuses such members; the typed blocks of docs/design/C17-PROFILE.md make the store undefined, except where overlapping union alternatives supply a writable witness for each bit written, or into a flexible array element within the structure's size, as for a copy (*Builtins*); decision 52 makes a store through a member pointer, `&s.a[0]` included, exact (its designation, not a cast's widened bounds, judging the qualifiers), a byte write over a whole union with writable witnesses from an alternative other than the one last stored waits for a record of the union's last-stored member, and a byte write through the whole structure over the flexible element's bytes for a separate follow-up; a typed whole-object assignment to either is already a constraint violation, 6.3.2.1p1, 6.5.16p2) |
| [Structures and unions](#c17-16) | 6.3.2.3p7, 6.5.2.3p4, 6.5.3.2p4 | using the enclosing structure's alignment, rather than the accessed member's, at an access through a member (widening or merging accesses to a `char` member to the structure's alignment, say) |
| [Structures and unions](#c17-128) | 6.3.2.3p7 | inferring, beyond any alignment the conversion checks (`Quals.align`), the alignment of a pointer to an incomplete structure or union type from its conversion (folding a later test of its low bits) where the unit has no layout of the type; a later checked conversion to the completed type or a whole-aggregate access checks it there, and a use of a member checks only what it uses |
| [Arrays of arrays](#c17-17) | 6.5.6p8, p9, 6.5.8p5, J.2 | assuming that an index, a pointer difference or a relational comparison stays within one row (dependence analysis that interchanges or vectorises loops over `a[i][j]`, or treating `&a[1][0] - &a[0][0]` or `&a[0][0] < &a[1][0]` as undefined) |
| [Arrays of arrays](#c17-18) | 6.7.9p10 | nothing (`Step.initIndet` stays an alternative for these objects too, its `objSize` premise covering nested arrays, so a compiler may leave the bytes as they are; `Step.initAgg` only adds behaviours) |
| [Arrays of arrays](#c17-19) | 6.3.2.1p3 | treating a path as unreachable because it indexes or passes a `register` array |
| [Arrays of arrays](#c17-20) | 6.7.6.3p7 | assuming that a `[static n]` parameter points to `n` elements, as under *Known imprecisions* |
| [Structures and unions as values](#c17-21) | 6.3.2.1p2 | treating the member read, or the whole-object read (`struct S s; struct S t = s;`, `Red.loadAgg`), of such an object as undefined, as for scalars |
| [Structures and unions as values](#c17-22) | 6.9.1p12 | replacing such a return with a trap or an unreachable path on the ground that the foreign caller uses the result (the result bits themselves stay arbitrary) |
| [Structures and unions as values](#c17-23) | 6.2.4p2 | assuming that a pointer member received from the environment is dead after its object's lifetime ends (dead-pointer reasoning on such values) |
| [Structures and unions as values](#c17-24) | 6.7.3p6 | assuming that a `const` member keeps its value across a whole store into it through a cast |
| [Structures and unions as values](#c17-25) | 6.2.4p2, 6.5.6p9, 6.5.3.2p4 | the same lifetime assumption for pointers the environment stores in a structure, and carrying the provenance one use of such a pointer resolved to another use of it (each load resolves afresh, so `s.p - a` and `*s.p` are both defined) |
| [Bit-fields](#c17-26) | 6.2.4p6, 6.7.9p10 | giving the never-written neighbouring bits different values at different uses: the model fixes them at the store, where C17 leaves them indeterminate (an unspecified value at each use, or undefined to use where 6.3.2.1p2 applies); PR 4's per-bit determinacy (docs/design/C17-PROFILE.md, section 6) keeps the choice, and retiring it is a later PR of its own (section 9 there, the retirement obligation) |
| [Bit-fields](#c17-27) | 6.2.4p6, 6.7.9p10 | giving the field different values at different uses: the model fixes its bits at the copy, where C17 leaves it indeterminate (an unspecified value at each use, or undefined to use where 6.3.2.1p2 applies): the field holds determinate bits in the model |
| [Bit-fields](#c17-28) | 6.3.2.3p7, 6.5.2.3p4, 6.5.3.2p4 | assuming a structure's alignment for a bit-field access through a misaligned structure pointer |
| [Bit-fields](#c17-29) | 6.5p2 | treating an unsequenced character access to a byte holding a bit-field, in either direction, as undefined when the character lvalue is the structure's representation |
| [Floating point](#c17-30) | 6.5p5, 6.5.5p5 | treating a floating division by zero, an overflow or an invalid operation as unreachable |
| [Floating point](#c17-31) | 6.3.1.5p1 | treating a `double` to `float` conversion out of range as unreachable |
| [Floating point](#c17-32) | 7.6.1p2 | discarding a path because it tests status flags or sets control modes with `FENV_ACCESS` off (reading the rounding mode, `fegetround`, or clearing flags, `feclearexcept`, is not undefined on that ground), and treating as undefined a function of a unit whose `FENV_ACCESS` state is off, entered from a foreign caller under a non-default mode (`Step.callIn` does not check the mode, and `FltArith` evaluates in the default one; docs/PROFILE.md's concrete-execution premise keeps that callback out of the theorem, not out of the source relation) |
| [Deferred stores and early reads](#c17-33) | 6.5.16p3, 6.5p2 | treating as undefined an execution whose conflict arises only in the order that uses a store's value through an unresolved ambiguous pointer before the store (`u.bytes[(*p = 1) - 1]` with `p` possibly designating `u.i` cannot read the old byte), and returning the old byte in that order: with `u.i` zero and `p` committing to `u.i`, the read sees the new low byte, 1, never the old 0 (`Red.defer` cannot let the dependent read run before the store) |
| [Unsequenced accesses (6.5p2)](#c17-34) | 6.5p2 | treating the character read as undefined, and, in this dependent form, deferring the field's postfix store past the read: `Red.bfIncDec` commits the store before the old value selects the byte, so the read sees the updated byte |
| [Unsequenced accesses (6.5p2)](#c17-35) | 6.5.2.3p4 | treating a member designation through a pointer to an aggregate type that is not there as unreachable (`((union U *)&x)->c` for `int x`) |
| [Unsequenced accesses (6.5p2)](#c17-36) | 6.5p2, 6.5.2.3p3 | treating an unsequenced store to one union member and a read of another of a different size or offset as undefined on the reading of footnote 97 under which the read accesses the stored member's value (C17 does not establish that reading: 6.5.2.3p3 designates the named member, and the footnote explains why the shared bytes affect the result), or assuming that the two do not overlap; either order of the two stays allowed |
| [Unsequenced accesses (6.5p2)](#c17-37) | 6.5.16.1p3 | assuming that the source and destination of a scalar assignment do not overlap inexactly, or overlap exactly only with compatible types (or treating such an assignment as undefined: `u.i = u.n` for an `int i` and an initialised `unsigned int n` of one union has a step), and, for a structure or union assignment, assuming that an exactly overlapping source has a compatible type (`AggSrcOverlap` excludes equal offsets and compares no types, so an exact overlap of incompatible aggregates reached through a cast has a step) |
| [Statements](#c17-38) | 6.7.9p19 | evaluating an overridden initialiser whose effects would be observable (the elaborated program never runs it), and inferring from an overridden initialiser that its evaluation is defined, or discarding the execution on that basis (`int a[1] = { [0] = 1 / n, [0] = 42 };` gives 42 with `n` zero, and `n != 0` may not be assumed) |
| [Statements](#c17-39) | 6.7.9p23 | a schedule of the initialisers that changes an observation relative to evaluating each immediately before its own store, in the frontend's step order (evaluating `f()` and `g()` of `{f(), g()}` before either store stays allowed when nothing can observe the array; evaluating `a[0]` of `{1, a[0]}` before the store of 1 does not, for a value the frontend leaves in place; the frontend's own hoisting of such a value is less defined, kept out by `Slice.checkHoisted`) (the steps are in list order since lean-c-frontend 63fa194: the explicit writes follow 6.7.9p19's list order, and `{ [1] = f(), [0] = g() }` runs `f()` first, one of the evaluation orders 6.7.9p23 leaves unspecified; a value that names the object, in a store after the first elaborated step (which may be an implicit zero), the frontend evaluates before every store, `hoistSelfReads`, which the intake refuses unless it is an address that cannot be undefined, `Slice.checkHoisted`, `Slice.Expr.hoistSafe`) |
| [Statements](#c17-40) | 6.8.5p6 | deleting such a loop, or hoisting code past it on the assumption that it terminates (the profile's `loops`, *The profile and its costs*) |
| [Variable length arrays and `alloca`](#c17-117) | 6.7.6p3, 6.8p4 | treating as undefined, or interleaving, unsequenced side effects on one object in the size expressions of one full declarator (`int a[i++][i++]`) |
| [Variable length arrays and `alloca`](#c17-118) | 6.5p5 | assuming that the size of a VLA type is representable in `size_t` (folding a comparison of `sizeof(Row)` on that assumption) |
| [Variable length arrays and `alloca`](#c17-119) | 6.7.6.2p5 | skipping the evaluation of a size expression that does not change a `sizeof` result of VLA type, or evaluating one under a `sizeof` of fixed size |
| [Variable length arrays and `alloca`](#c17-120) | 6.5.3.4p2, 6.5p5 | assuming that the element size of pointer arithmetic on a pointer to a VLA type is representable (deducing `p + 1 != p`) |
| [Variable length arrays and `alloca`](#c17-121) | 6.5p2 | treating as undefined, or reordering, a side effect in an evaluated `sizeof` operand of VLA type that is unsequenced with another access to the same object in the full expression |
| [Variable length arrays and `alloca`](#c17-122) | 6.7.6.2p5 | (withdrawn: the bound is evaluated by a `vlaBound` entry statement, which the semantics checks positive) |
| [Variable length arrays and `alloca`](#c17-123) | 6.7.6.2p6 | assuming that variably modified operands whose types must be compatible have equal evaluated lengths (folding a comparison, or a difference's scaling, on that assumption) |
| [Compound literals](#c17-41) | 6.2.4p6, 6.7.9p10 | giving the field different values at different uses: the model fixes its bits at the copy, where C17 leaves it indeterminate (an unspecified value at each use, or undefined to use where 6.3.2.1p2 applies); PR 4's per-bit determinacy keeps the choice, and retiring it is a later PR of its own (docs/design/C17-PROFILE.md, section 9) |
| [Compound literals](#c17-42) | 6.7.9p23 | evaluating another initialiser between the writes of a zero step over a structure or union, or over an array of scalars (`Red.litZero` zeroes an omitted `int a[2]` member in one step, so an initialiser reaching the earlier instance never sees one element zeroed and the other still holding its old value), and splitting a string initialiser's character writes from its zero-filled tail so that a sibling initialiser runs between them (`Red.litString` writes both in one `Mem.setBytes`: on a re-evaluation of a literal whose `char a[4]` member is initialised by `"x"`, a sibling never sees the new `a[0]` with the old `a[3]`, though 6.7.9p14 and p21 do not tie the explicit characters to the implicit zeros; `Step.initString` does the same for a declared array, *Arrays initialised from a literal*), and moving a zero step relative to the explicit stores: `Red.litZero` takes only the first pending step, so on a re-evaluation of a literal with steps for `.a`, an omitted `.b` and `.c`, a sibling reading the earlier instance never sees the new `c` with the old `b`, though 6.7.9p19 does not place the implicit zero relative to the explicit stores |
| [Compound literals](#c17-43) | 6.2.6.1p6, p7 | leaving out the zero stores to a compound literal's padding and to a union's bytes beyond its initialised member, when a later byte read can observe them, and, for an omitted nested union member, leaving another member's bytes beyond the first named member unchanged (`Red.litZeroAgg` zeroes the whole union, so a previously nonzero `a[1]` of `union { unsigned char c; unsigned char a[2]; }` reads 0 after a re-evaluation, where 6.7.9p10 and p21 initialise only the first named member and padding), and, on a re-evaluation, changing the value of those bytes once they are determinate, for the bytes no step covers (a store of a different value, a fresh zero over a nonzero byte included; writing back the value a byte already holds changes nothing a read sees) |
| [Compound literals](#c17-44) | 6.7.9p10, p23 | leaving out the start's zero write to the field bits of such a byte when an initialiser can observe it (through a pointer to an earlier instance, after a byte copy made the byte indeterminate) |
| [Compound literals](#c17-45) | 6.5.2.5p7 | sharing storage between `const` compound literals with equal values or overlapping representations (the tail of `(const int[]){1, 2}` holding `(const int[]){2}`), and between a `const` compound literal and a string literal (6.5.2.5's EXAMPLE 6: `(const char []){"abc"} == "abc"`, which may yield 1, yields 0 here, as the two are distinct blocks); decision 49:d's mergeable storage lifts it for file-scope ones only, and whether it covers tail sharing is strings PR-A's (*Known imprecisions*) |
| [Calls](#c17-46) | 6.5.2.2p6, p9 | treating an external call without a contract type as undefined when the environment's actual definition is incompatible with it (`int f();` called as `f(1)` with a foreign `int f(double)`, undefined under 6.5.2.2p6), since the model may choose a compatible definition (`int f(int)`) and take the call step; the call must keep the ABI of such a definition |
| [Variadic functions](#c17-47) | 7.16.1.1p2, 6.7.3p10 | treating `va_arg` at a qualified or atomic type of an unqualified argument as unreachable, or one whose type name is an inline declarator to which appending `*` gives no type (`int (*)(void)`), which is read as the typedef spelling |
| [Variadic functions](#c17-48) | 7.16.1.1p2, 6.5p2 | discarding an expression with two `va_arg` on the same `ap` that an implementation's unsequenced cursor updates would make undefined (`va_arg(ap, int) + va_arg(ap, int)` takes both steps: `Red.vaArgReg` updates the cursor and returns the operand's footprint unchanged) |
| [Variadic functions](#c17-49) | 7.16.1.3p2 | treating a return without `va_end` as unreachable |
| [Variadic functions](#c17-50) | 7.16.1p1 | treating a `va_end` in another function as unreachable |
| [Variadic functions](#c17-51) | 7.16.1.4p3, 7.16.1.2p2 | treating a repeated `va_start` or `va_copy` as unreachable |
| [Variadic functions](#c17-52) | 7.16.1.4p4 | treating a `va_start` whose `parmN` is not the last named parameter, or is `register`, an array, a function or of a type that promotes, as unreachable |
| [Variadic functions](#c17-53) | 7.16.1.1p2, 7.16.1.3p2 | treating `va_arg` on a byte copy as unreachable, or `va_end` on one that `VaListGet` and `VaStarted` recognise though no `va_start` or `va_copy` initialised it (`Red.vaEnd`), and keeping a `va_list`'s state anywhere but its bytes (registers, say) when they can be copied so |
| [Variadic functions](#c17-54) | 7.16p3 | keeping the caller's cursor in registers across a call that is given `ap` (the caller's next `va_arg` must see the callee's advance), and treating that `va_arg` as unreachable |
| [Variadic functions](#c17-55) | 7.16.1.1p2 | treating a `va_arg` from the environment's list as unreachable when its type does not match the argument, or when it reads past the last actual argument (bytes left in the save area are read) |
| [Variadic functions](#c17-56) | 7.16.1.2p2 | treating a `va_copy` of a list that was not started as unreachable |
| [Volatile accesses](#c17-57) | 6.7.9p19 | moving the implicit zeroing of a subobject away from its place among the stores (right after the explicit step that precedes it in layout), for volatile objects (where it is an event) and ordinary ones alike: in `int a[2] = { (a[1] = 9, 1) };` the zero of `a[1]` comes after the store of `a[0]`, whose value writes 9 to `a[1]`, so `a[1]` ends as 0, and moved first it would end as 9 (the intake refuses this list, `Slice.checkInitOrder`) |
| [Volatile accesses](#c17-58) | 6.7.9p23 | a schedule of the initialisers that changes an observation relative to evaluating each immediately before its own store, in the frontend's step order (evaluating `f()` and `g()` of `{f(), g()}` before either store stays allowed when nothing can observe the array; evaluating `a[0]` of `{1, a[0]}` before the store of 1 does not, for a value the frontend leaves in place; the frontend's own hoisting of such a value is less defined, kept out by `Slice.checkHoisted`), for volatile and other objects alike (with each initialiser in place, `int a[2] = {1, a[0]};` reads `a[0]` after its store; the frontend evaluates that value, which names the object, before every store, `hoistSelfReads`, so it reads `a[0]` indeterminate, and the intake refuses it, `Slice.checkHoisted`) |
| [Volatile accesses](#c17-59) | 6.5.2.2p4, 6.9.1p10 | emitting the volatile parameter writes in another order than the parameter list's, an order the trace observes |
| [Volatile accesses](#c17-60) | 6.7.3p6 | treating a non-volatile access to a volatile object in storage the semantics records no range for (a foreign unit's private static reached through a pointer, a block announced by `EnvOp.alloc`) as unreachable |
| [Volatile accesses](#c17-124) | 6.7.3p6, 6.5.16p3 | cutting the execution off before the events of the right operand's evaluation up to the point where no call is left in it (the volatile read of `w` in `*(int *)&v += (w ? 1 : f())`) on the strength of the early read through a non-volatile lvalue of a volatile object |
| [Volatile read-modify-write](#c17-61) | 6.5.16p3 | re-reading the volatile object for the value of a compound or a simple assignment (`VolStep.store` makes the same choice: `return (v = 1);` makes one write and returns the stored value), an extra observable read that C17's footnote permits (GCC does not make it either) |
| [Volatile read-modify-write](#c17-62) | 6.5p2, 5.1.2.3p3; decision 26 | reordering the right operand's volatile accesses after the read, or a sibling's between the read and the write |
| [Atomics](#c17-63) | 6.5p2, 6.5.5p5 | (withdrawn: lean-c-frontend 83f9764 evaluates every non-constant order, and the GNU `weak` operand of a sized compare-exchange, `_n` or of 1, 2, 4, 8 or 16 bytes, `__int128` included, #152, #158; the unsized generic `libatomic` call, of another size, drops `weak`, as GCC does) |
| [Atomics](#c17-64) | 7.17.7.1p2, 7.17.7.2p2, 7.17.7.4p2, 7.17.8.2p2 | treating an atomic operation as unreachable because its runtime order argument is one the operation does not allow, as the frontend's helper call reaches no order check, and likewise for `atomic_flag_clear_explicit(p, order)` with a runtime `memory_order_acquire` on an environment's `atomic_flag`, whose `__atomic_clear` the frontend's `memOrderOf` turns into a `seq_cst` store that `AtomicStep.store` accepts |
| [Atomics](#c17-65) | 7.1.4p1 | treating an otherwise valid compare-exchange with a read-only `*expected` that cannot fail as unreachable (a weak one whose spurious failure would write `*expected` stays undefined, `AtomicUBSome.casFailBack`) |
| [Atomics](#c17-66) | 7.1.4p1, 6.3.2.1p2 | treating a value operand of C17's by-value atomic functions (the value stored or exchanged, a compare-exchange's `desired`) whose evaluation or passing is undefined (an indeterminate value where 6.3.2.1p2 applies, a dangling pointer) as unreachable (an unspecified value, such as a byte read through `unsigned char *` from uninitialised allocated storage, is a valid operand and not this case); the pointers to `object` and `expected` must still resolve to live storage (`Mem.AStore`) |
| [Atomics](#c17-67) | 6.7.3p6 | assuming that a `const` atomic member keeps its value across an atomic operation through a pointer to it, as for an ordinary `const` member (*Writability*) |
| [Atomics](#c17-68) | 6.5p2 | treating an unsequenced update of an `_Atomic` object by an operator, with another access to it, as undefined (`x = x++`) |
| [Atomics](#c17-69) | 6.5.5p5, 7.1.4p1 | treating a folded lock-free query as undefined on the basis of its dropped argument's evaluation (the AST semantics never sees it), apart from the wrong result when a dropped argument, one GCC does not evaluate either, has defined side effects |
| [Thread-local storage](#c17-70) | 6.9.2p2, 6.9p5 | treating a use of a bare file-scope `_Thread_local` object with no other definition as unreachable for lack of an external definition (the intake refuses thread-local objects today, `intake_refuses_tls`, so no compiled program pays it) |
| [Inline assembly](#c17-71) | 6.2.7p2, 6.7.1p3 | treating an execution as undefined only because the declarations of a symbol that no unit uses or defines disagree, a disagreement no execution can observe |
| [String literals](#c17-72) | 6.4.5p7 | merging identical string literals and tail merging (`-fmerge-constants`, GCC's default when optimising); decision 49:d's mergeable storage lifts it |
| [Linkage attributes and inline definitions](#c17-73) | 6.7.4p7 | using the inline definition for a call made through a pointer (devirtualising `p()` into the inline body) |
| [Linkage attributes and inline definitions](#c17-74) | 6.7.4p7 | choosing different definitions at different evaluations of one call position (peeling a loop and inlining only one iteration's call) where the two definitions behave differently, and treating as undefined an execution that is undefined only under such a mixed choice |
| [Linkage attributes and inline definitions](#c17-75) | 6.7.4p3, 6.9p5 | rejecting the program, or discarding its elaborated execution, on the strength of an erased reference to a `static` identifier in an inline definition with external linkage, or of an erased use of an inline-only function with no external definition, or of a use of an undefined symbol in an uncalled inline-only body, which the AST keeps but link checks ignore (`liveUsedSyms` checks `liveProg` without that body, so `ResolveOK.weakRefs` asks no definition of `missing` for an uncalled `inline int helper(void) { return missing(); }`, though 6.9p5 counts the use) |
| [The startup state](#c17-76) | 6.7.9p9, 6.7.9p10, 6.2.6.1p6 | emitting other values for those bytes, or folding a character read of one to a value other than zero: the padding of an explicitly initialised object (an implicitly initialised object's padding is zero under 6.7.9p10 already), and, for any static union, the bytes beyond its initialised member (the first named member when 6.7.9p10 initialises it implicitly, the designated one otherwise), which 6.2.6.1p7 leaves unspecified (`static union { unsigned char c; unsigned char a[2]; } u;`, the second byte of `a`; with `= { .a = {1, 2} }` that byte is initialised to 2 and not in the tail) |
| [The program's arguments](#c17-77) | 5.1.2.2.1p2 | treating a path that overwrites an element of the `argv` pointer array (`argv[0] = p`) as unreachable on the ground that the array need not be writable (Linux gives it writable stack memory, which is why the choice is sound, not why it costs nothing) |
| [The program's arguments](#c17-78) | 6.7.6.3p7 | assuming that `argv` points to the `[static n]` minimum |
| [The program's arguments](#c17-79) | 6.7.6.2p5, 6.9.1p10 | (withdrawn: lean-c-frontend 9e5af26 evaluates the bound by a `vlaBound` entry statement, which the semantics checks positive; refused by the intake) |
| [Small constructs](#c17-80) | 6.2.4p2 | treating the copy of a pointer to a dead object, or its conversion to another pointer type, as grounds to discard the execution (a conversion to an integer or to `_Bool` has no step, `Conv.ptrToInt` asking `Mem.LivePtr` and `Mem.ptrTruth` a live pointer) (eliminating such a copy as a dead store, when nothing uses it, stays allowed) |
| [Small constructs](#c17-81) | 6.3.1.4p2 | treating the conversion of an `unsigned __int128` beyond `float`'s range as unreachable |
| [Small constructs](#c17-82) | 7.12.2p2 | treating a body with a misplaced `FP_CONTRACT` pragma as unreachable, even with no floating expression to contract |
| [Small constructs](#c17-83) | 6.5p8, 7.12.2 | contraction that can change the result relative to separate rounding in the scope of an explicit `#pragma STDC FP_CONTRACT ON` (a fused instruction that gives the separately rounded result, the product being exact, stays allowed) |
| [Small constructs](#c17-84) | 6.7.3.1p4 | restrict-based alias analysis, the profile field `restrict` (*The profile and its costs*) |
| [Restrictions of the supported domain](#c17-85) | 5.1.2.2.1p2 | nothing (the strings are the host's, not the compiled code's: the model fixes `argv[1] == argv[2]` as false, and the guarantee covers only the hosts that give each string its own array) |
| [Restrictions of the supported domain](#c17-86) | 6.6p4, 6.5p5 | , for a unit already elaborated (the driver refuses the source), treating its execution as unreachable or replacing the folded value on the basis of the overflow |
| [Restrictions of the supported domain](#c17-87) | 6.5.6p8 | discarding the execution of an elaborated unit on the basis of the erased pointer arithmetic, or replacing the observable folded value on that basis (the folding has lost the arithmetic) |
| [Known imprecisions (TODO)](#c17-88) | 6.5.2.5p7 | merging block-scope `const` compound literals with equal values or overlapping representations |
| [Known imprecisions (TODO)](#c17-89) | 6.7.4p4 | rejecting the program, or discarding its execution from startup, on the strength of the erased function specifier on `main`, and likewise, with no erasure, for a `main` that is an external inline definition (`extern inline int main(void) { return 0; }`: `closedInit`'s `Linked.WF` premise excludes only inline-only definitions, and `MainDef` does not check the specifier it keeps) |
| [Known imprecisions (TODO)](#c17-90) | 6.7.4p8 | discarding the returning path of the inline copy on the strength of the erased `_Noreturn` specifier |
| [Known imprecisions (TODO)](#c17-91) | 6.5p2, 6.5.16p3, 6.5.2.4p2 | treating as undefined an execution whose conflict arises only in the order that computes a volatile, bit-field or aggregate store's value, and the accesses it selects, before the store, and returning the result of that order: with `g.i` zero, `g.b[(g.i = 1) - 1]` reads the new byte, 1, where C17 also allows the old 0 (`VolStep.store` makes the write before the assignment's value is given) |
| [Known imprecisions (TODO)](#c17-92) | 6.7.9p23, 6.5p2 | treating as undefined an execution whose conflict arises only in the order that makes a compound literal initialiser's pending store after the literal's value computation, and returning that order's result: with `g.i` zero, `g.b[(int){g.i++}]` alone reads the new byte, 1 (`Red.litEval` waits for the increment's store), where C17 also allows the old 0 |
| [Known imprecisions (TODO)](#c17-93) | 6.5.16.2p3, 6.5p2 | treating as undefined an execution whose conflict arises only in the order that makes a volatile or bit-field compound assignment's read before its right operand's side effects, and returning that order's result: with `g.i` zero in a union of `int i` and a volatile byte `c`, `g.c += (g.i = 2, 1)` yields 3 (`VolRMW.compound` waits for the right operand), where C17 also allows 1 |
| [Known imprecisions (TODO)](#c17-94) | 6.5.16.2p3, 6.5p2 | treating as undefined an execution whose conflict arises only from a compound assignment's early read past a builtin, statement expression, atomic operation or call left in its right operand, and returning the early read's result there (with `g.i` zero and `g.c` a non-volatile byte of the same union, `g.c += (g.i = 2, flag ? __builtin_popcount(n) : 1)` with `flag` zero yields 3, where C17 also allows 1: `RExpr.earlyOk` checks both arms, so the read waits until after the comma's store) |
| [Known imprecisions (TODO)](#c17-95) | 6.5p2 | cutting the execution off before the events of that longer prefix (the volatile read of `v` in `(x += v) + (x = 2)`) on the strength of the earlier conflict |
| [Known imprecisions (TODO)](#c17-96) | 6.5.16.2p3 | returning the result of an order whose early read makes its exposure before the right operand's evaluation, where it differs from the late exposure's (a right operand whose defined result depends on whether `x` is exposed; where the late order is undefined, as in the example, so is the program) |
| [Known imprecisions (TODO)](#c17-97) | 6.7.2.3p3, 6.5.4p2 | (withdrawn: lean-c-frontend 1fc0531 rejects the cast, #176) |
| [Known imprecisions (TODO)](#c17-98) | 6.5.6p8 | field-sensitive alias analysis across a member array's end, and treating the formation of such an element pointer (without an access) as unreachable (decision 52) |
| [Known imprecisions (TODO)](#c17-99) | 6.5.16.1p3 | assuming that the source and destination of a scalar assignment do not overlap inexactly, or overlap exactly only with compatible types |
| [Known imprecisions (TODO)](#c17-100) | 6.5.2.3p4, 6.5p2 | treating such a byte read and an unsequenced store to the other object as undefined, or assuming that they do not overlap; either order of the two stays allowed |
| [Known imprecisions (TODO)](#c17-101) | 6.5p2 | reordering a bit-field's store or compound read past an overlapping member's access that the semantics orders before or after it, which changes the result (`u.a += (u.c = 1, 1)`) or the element incremented, and treating the execution as undefined on the basis of an order the semantics does not take (*Volatile and bit-field compound assignments read last*, *Stores made when the node reduces*) |
| [Known imprecisions (TODO)](#c17-102) | 6.7.6.3p7 | assuming that a `[static n]` parameter points to `n` elements (speculative loads, hoisting them out of conditionals) |
| [Known imprecisions (TODO)](#c17-103) | 6.7.6.2p5, 6.5.5p5 | (withdrawn: lean-c-frontend 9e5af26 evaluates the bound by a `vlaBound` entry statement, which the semantics checks positive) |
| [Known imprecisions (TODO)](#c17-104) | 6.3.2.1p1, p3, 6.5.6p8 | using row bounds (dependence analysis per row), and treating as unreachable the decay of an array designator that designates no array object (a path where it is reached, even if the resulting pointer is never used) |
| [Known imprecisions (TODO)](#c17-105) | 6.7.5p8 | treating a program whose declarations of one object have different alignment specifiers, or whose other declaration has a specifier where the definition has none (`int g = 1;` with `extern _Alignas(4) int g;`, which `Linked.WF.alignDef` accepts as the alignments agree), as unreachable (the emitted layout makes its accesses work; it does not restore 6.7.5p8's requirement) |
| [Known imprecisions (TODO)](#c17-106) | 6.3.2.3p7 | (withdrawn: `Conv` takes the unit's program, so a checked conversion asks the alignment of structure, union, enumerated, atomic, complex and x87 `long double` pointees with a layout in the acting unit, issue #418; an incomplete structure or union has natural alignment 1, asking only its `Quals.align`, [c17-128](#c17-128)) |
| [Known imprecisions (TODO)](#c17-107) | 6.7.9p23 | a schedule of the initialisers that changes an observation relative to evaluating each immediately before its own store, in the frontend's step order (evaluating `f()` and `g()` of `{f(), g()}` before either store stays allowed when nothing can observe the array; evaluating `a[0]` of `{1, a[0]}` before the store of 1 does not, for a value the frontend leaves in place; the frontend's own hoisting of such a value is less defined, kept out by `Slice.checkHoisted`) |
| [Known imprecisions (TODO)](#c17-108) | 6.5.3.2p4, 6.5.6p8 | committing an ambiguous pointer to the upper block at the decay of `*p` and then treating `*p - 1` as undefined |
| [Known imprecisions (TODO)](#c17-109) | 6.7.9p9, 6.7.9p10, 6.2.6.1p6 | emitting other values for those bytes, or folding a character read of one to a value other than zero |
| [Known imprecisions (TODO)](#c17-110) | 6.2.7p1, p2 | treating a program that declares an object with both types as unreachable (no compilation by the driver pays it: it refuses alignment specifiers on members) |
| [Known imprecisions (TODO)](#c17-111) | 6.3.1.4p1 | exploiting the initialiser's undefined behaviour to discard the execution, or emitting a byte other than the frontend's folded one |
| [Known imprecisions (TODO)](#c17-112) | TS 6010, 6.5.2.3, 6.5.16p3 | committing the ambiguous pointer at the designator, before `f(p)` runs: `Red.member` commits at designation, so a designator-first schedule chooses the block then, and `f`'s `p - 1` becomes the undefined use, after `f`'s earlier events; the model's later commitment lets `f`'s subtraction choose the other block, so the cost is the earlier commitment, not an earlier undefined behaviour (the intake refuses bit-field accesses, so no compiled program meets it) |
| [Known imprecisions (TODO)](#c17-113) | 6.5.16.1p3 | assuming that the source and destination of a bit-field or member assignment do not overlap inexactly, or overlap exactly only with compatible types (an initialised `unsigned int n:3` assigned to an overlapping `signed int i:3` of the same union has a step under `Red.bfAssign`) |
| [Known imprecisions (TODO)](#c17-114) | 6.5p2 | treating such an unsequenced character access as undefined (or the execution as unreachable), and reordering the field's read-modify-write past the character access so that the result is none of the semantics' orders (a character store lost on the write-back) |
| [Known imprecisions (TODO)](#c17-115) | 6.2.4p6, 6.7.9p10 | giving the field different values at different uses: the model fixes its bits at the copy, where C17 leaves it indeterminate (an unspecified value at each use, or undefined to use where 6.3.2.1p2 applies); PR 4's per-bit determinacy (docs/design/C17-PROFILE.md, section 6) keeps the choice, and retiring it is a later PR of its own (section 9 there, the retirement obligation) |
| [Known imprecisions (TODO)](#c17-116) | 6.2.4p6, 6.7.9p10 | giving the never-written neighbour different values at different uses, or, where 6.3.2.1p2 applies, treating a branch on it as undefined (retiring it lets uses differ, and makes the branch undefined only there) |

**Less defined than C17**: the parts of the entries above that are
undefined where C17 is defined, or allow an outcome C17 excludes, each
kept out of the compiler's domain by an intake refusal, blocked on a
named refusal PR, or, in the *Not yet kept out* row, open and waiting
for a ruling or for an agreed fix (decision 72; *Conventions*). The
table is a selected index: an entry tagged in place without an anchor
may have no row (those kept out by `slice.range`, `slice.fenv`,
`slice.conv`, `slice.function`, `slice.attribute` or `profile.vla`,
among others); the in-place sentences (*Less defined than ...*) are the
list, as far as the audit has tagged it (*Conventions*). One row, `c17-127`, is
less defined than C99, not C17: a C99-only departure. The other entries in
that direction are under *Restrictions of the supported domain* and
*Known imprecisions*.

| Section | C17 | Kept out by (refusal and test), or blocking follow-up |
|---|---|---|
| Structures and unions | 6.2.4p6, 6.8p3 | `slice.goto-reinit` (tests/intake/reject/goto-reinit.c) and `slice.jump-init` (tests/intake/reject/goto.c) |
| Structures and unions | 6.2.6.1p6, p7 | `slice.init` (`Slice.checkCompInit`; tests/intake/reject/struct-uninit-padding.c, struct-union-uninit.c, `comp_init`) and `slice.jump-init` (tests/intake/reject/goto.c) |
| Compound literals | 6.5p2 | `slice.expr`, which refuses compound literals (tests/intake/reject/complit-bitfield.c) |
| Known imprecisions (initialiser values the frontend hoists) | 6.7.9p23, 6.7.9p10, 6.5.6p8 | `slice.init-order` (`Slice.checkHoisted`, which admits only an address that cannot be undefined, `Slice.Expr.hoistSafe`: `a + k` and `&a[k]` with a literal `k` (`constIdx?`) up to one past the end, 6.5.3.2p3, a converted one only in 0..127, 6.3.1.3p1; tests/intake/reject/init-hoisted-read.c; against GCC's order, decision 43, the lost side effect, init-hoisted.c, and the trapping call first, `init_hoisted_rejected`, `hoisted_unsafe_rejected`) |
| Volatile accesses | 6.7.3p6, 6.7.2.1p15, p16, p18, 6.5p7 | `slice.type` and `slice.member` (`Slice.memberOk`; tests/intake/reject/union-volatile-member.c, union-volatile-member-ptr.c, union-volatile-char-arith.c, nested-union-volatile.c, struct-volatile-enum-member.c, union-volatile-enum-member.c, flexarray-volatile-enum.c, union-flex-volatile-copy.c, memcpy-union-whole.c, union-enum-compat-cast.c, union-char-cast-member.c, struct-volatile-bitfield-ptr.c) and `slice.asm` (tests/intake/reject/asm-volatile-union-output.c) |
| Atomics | 7.17.7, 6.7.3p6 | `profile.atomics` (the frontend's profile; tests/intake/reject/atomic-call-cast-away-volatile.c) |
| Atomics (buffer forms, no rule: lock-free, constant order, matching non-volatile buffer; GCC's `atomic_init` among them; stuck, a coverage restriction listed here for the refusal, not a decision-72 case) | 7.17.7.1–7.17.7.4, 7.17.2.2 | `slice.atomic` (tests/lean/IntakeTests.lean, the `__atomic_load(&x, &out, 0)` guard) and, in the driver, `profile.atomics` |
| Atomics (a volatile byte exchange of an indeterminate byte, `__atomic_test_and_set`, `__atomic_exchange_n` or `__sync_lock_test_and_set`, `Step.atomicVolUB`: a GNU builtins' loss against main) | none (GNU) | `slice.atomic`, a **blocker** of lifting it for these builtins until [#387](https://github.com/kim-em/lean-verified-c-compiler/issues/387) (and #281's N1) |
| Atomics (a compare-exchange whose comparison covers padding or an unspecified non-trapping byte, an untouched `malloc` byte as `*expected` among them: `cas_indet_ub`, and docs/design/CONCURRENCY.md 3.1's corollary exclusion) | 7.17.7.4p3, 6.2.6.1p4–p5, 7.22.3.4p2 | a **blocker**: [#504](https://github.com/kim-em/lean-verified-c-compiler/issues/504), lifted by docs/design/C17-PROFILE.md 5.2's cas-padding comparison (`ReprSame`) |
| Atomics | 6.5.2.2p4, 7.17.5.1, 7.1.4p1 (the library form; a call argument GCC drops too) | `profile.atomics` (the driver's frontend profile: the error is recorded during elaboration, before the fold, and the driver rejects the result; tests/intake/reject/atomic-lock-free.c) |
| [Variable length arrays and `alloca`](#intake-refusals-for-vlas) | 6.2.4p7, 6.5.2.4p2, 6.5.6p9, 6.5.16.2p3, 6.7.2.1p18, 6.7.6.2p5, 6.9.1p10 | `slice.vla` (tests/lean/IntakeTests.lean `vla_nodes_rejected`, the dedicated nodes `vla_nodes_forbidden`), and the dedicated refusals of *Intake refusals for VLAs*, each with its test and mutant, that stay when it is lifted; of the cases with no dedicated refusal (the list in *Lifting `slice.vla`*), these are less defined: a builtin between a VLA pointer update's read and its deferred store ([#319](https://github.com/kim-em/lean-verified-c-compiler/issues/319); `SemTestsVla.vm_rmw_builtin_steps`), the volatile early read (the next row, [#320](https://github.com/kim-em/lean-verified-c-compiler/issues/320)), and, **blockers** of lifting until #320 restores main's early read, the non-volatile `p += e` early reads lost to `heldBytes` (a pointer held as an integer's representation) and to `RExpr.earlyOk` (a builtin left in `e`, an untaken `?:` arm included); and the model restriction of a type name's or an outer parameter bound to `size_t` (`Red.vlaBoundL`, `Step.vlaBoundUB`), and the outer bound's evaluation with every restriction of the model's expressions (an enumerated read, [#416](https://github.com/kim-em/lean-verified-c-compiler/issues/416); an x87 value; an indeterminate operand); the non-volatile `sizeof *p` elision (lean-c-frontend #219), also in that list, is more defined, not listed here |
| [Known imprecisions (volatile compound assignments)](#c17-93) | 6.5.16.2p3, 6.5.6p8 | `slice.vla` (tests/lean/IntakeTests.lean `vla_nodes_forbidden`) and, independently, `slice.type` (a volatile pointer to a VLA; the `int (*volatile p)[n]` guard of tests/lean/IntakeTests.lean), until [#320](https://github.com/kim-em/lean-verified-c-compiler/issues/320): a volatile VLA pointer's `p += e` reads last only, losing the defined early-read execution |
| [Known imprecisions (early reads with a builtin or call left)](#c17-94) | 6.5.16.2p3, 6.5.6p8 | `slice.vla` (tests/lean/IntakeTests.lean `vla_nodes_forbidden`), a **blocker** of lifting it until [#320](https://github.com/kim-em/lean-verified-c-compiler/issues/320): a non-volatile VLA pointer's `p += e` (`vmPtrCompoundAssign`) reads early only of a pointer's bytes (`heldBytes`) and with no builtin left in `e`, an untaken `?:` arm included (`RExpr.earlyOk`), losing early-read executions that main's desugared `p = p + e` defined |
| [String literals, *Refusals* (volatile)](#c17-138) | 6.7.9p14, p15, 6.5.2.3p3 | an automatic string step (`InitStep.string`) into an array with a volatile part or inside a volatile object (see `C.Step.initString` and `Slice.strArrOk`; for the steps from a designator's expansion see `C.Step.initStore`, `C.Step.initV`, `C.Step.initVol` and `C.Step.initZeroVol`): `slice.init` (see `Slice.strArrOk`; tests/intake/reject/string-init-volatile.c, the wide `volatile unsigned short s[3] = u"ab"` and the volatile structure member in tests/lean/IntakeTests.lean) and `slice.type`, for a designated initialiser of a volatile-qualified object, or of an array of volatile elements, see `Driver.frontendSlice` and `Driver.VolInit.volDesignators` (`slice.volatile-designator`) (tests/intake/reject/string-init-volatile-designator.c). A static volatile array takes no string step (its bytes are startup data); it is kept out by `slice.type`, an intake restriction, not this gap |
| [String literals, *Refusals* (enumerated arrays)](#c17-139) | 6.7.9p15, 6.7.2.2p4 | an array of an enumerated element type initialised from a wide literal: static, a standalone array (see `C.Linked.WF.defTypes`): `slice.type`; automatic (see `C.Step.initString`): `slice.type` and `slice.init` (tests/lean/IntakeTests.lean, `enum E a[] = U"ab"`) |
| [The decision-72 refusals](#the-decision-72-refusals) | 6.5p2, 6.2.5p20 | `slice.union-addr` (tests/intake/reject/union-addr.c; `d72_union_addr`) |
| [The decision-72 refusals](#the-decision-72-refusals) | 6.5p2, 6.2.5p20 | `slice.union-unseq` (tests/intake/reject/union-unseq.c; `d72_union_unseq`) |
| [The decision-72 refusals](#the-decision-72-refusals) | 6.3.2.3p5–6 (TS 6010), 7.24.2.1p2, 6.5.8p2, p4–5 | `slice.ptr-bytes` (tests/intake/reject/ptr-bytes-union.c, ptr-bytes-union-cmp.c, ptr-bytes-union-cmp-left.c, ptr-bytes-union-cmp-right.c, ptr-bytes-memcpy.c, ptr-bytes-memcpy-cast.c, ptr-bytes-incomplete.c; `d72_ptr_bytes`, `d72_ptr_bytes_memcpy`, `d72_ptr_bytes_range`); a copy through a pointer read from an object or returned by a call, aimed past a member, is *Not yet kept out*, the gap being a later relational comparison of distinct unresolved ambiguous pointers that share a candidate under which it is defined |
| [The decision-72 refusals](#the-decision-72-refusals) | 6.5.2.2p10, 6.5p2 (GCC's builtins as callees) | `slice.builtin-rmw` (tests/intake/reject/builtin-rmw.c; `d72_builtin_rmw`) |
| [The decision-72 refusals](#the-decision-72-refusals) | 6.5.2.2p10, 6.5p2 | `slice.call-order` (tests/intake/reject/call-order.c; `d72_call_order`) |
| [Not yet kept out](#the-decision-72-refusals) | the entries' own | none yet: each waits for a ruling or its agreed fix (*The decision-72 refusals*, *Not yet kept out*; issues #358, #440) |
| [Not yet kept out](#the-decision-72-refusals) (relational comparison of distinct unresolved ambiguous pointers that share a candidate under which it is defined, *Byte, member and union views through converted pointers*) | 6.3.2.3p5–6 (TS 6010 baseline), 6.5.8p2, p4–5 | none yet: not yet kept out, [#440](https://github.com/kim-em/lean-verified-c-compiler/issues/440) |
| [Alignment](#c17-129) (a checked pointer conversion, of any pointee (scalar, structure, union, array or atomic aggregate, for example), whose alignment an unrevealed block may or may not meet) | 6.3.2.3p7 | blocking: the choice-oracle work (docs/design/CHOICE-ORACLE.md, #267's design, the mechanism; its Correctness.lean changes await ledger item 82) and [#433](https://github.com/kim-em/lean-verified-c-compiler/issues/433), the compiler's instance (`σ_gcc`) |
| [Bytes and the uninitialised-read rule](#c17-127) | N1256 6.7.8p10, 6.2.6.1p3 (C99 units only) | blocking: the widening milestone, which defines these uses in C99 units or excludes them from the domain of the internal bridge, the widened statements and the external C99 bridge (docs/design/CHOICE-ORACLE.md, section 9); a deliberate C99-only departure, which the pre-PR-3 indeterminate-read fix keeps |


## Restrictions of the supported domain

Each is undefined behaviour in the semantics without a clause of the
standard, listed here as PLAN.md requires (*Undefined behaviour must be
justified*):

1. **Running out of address space** (issue #309;
   docs/design/RESOURCE-FAULT.md). For the bound, see `Block.Fits` and
   `Mem.Placement` (for what is shown of deep recursion,
   `SemTestsRecursion.recursion_diverges` and *Lazy addresses, exposure,
   placements*; #350). For the undefined cases, 1 (a) and 1 (b), see
   `SemTestsRestriction1.Class` and `SemTestsRestriction1.table`, which
   classifies every UB constructor; at the open startup, see also
   `openInit`.

   For what a matched target execution reaches, see
   `Bridge.MemInv.placement` and docs/design/RESOURCE-FAULT.md
   (follow-up: a matched resource fault, #313; the legacy per-placement
   rules, #375). Kept: C17
   5.2.4.1p1 only bounds the translation and execution capabilities an
   implementation must have; the outcome is the model's restriction. Not less defined than C17: the standard does not specify a
   program whose data exceeds the capacity of the system (1p2).
2. **Passing or returning an indeterminate value** (`undef`, `mixed`) or
   a pointer to an object whose lifetime has ended (`Step.Passable`),
   as an argument of an internal or external call, as the value
   returned into the units or to the environment, or as the value stored
   to, initialising or read from a volatile object (`VolStep`,
   `VolRMW`, `Step.initVolUB`, which make it an ABI value, `VolAbi`), or as an
   input of an `asm` block or the value of a read-write register output
   (`AsmArgs`, `asm_indet_input_ub`). C passes such values
   on (6.2.4p2 makes the pointer indeterminate, not its passing
   undefined). Kept, applied uniformly: the ABI boundary has no
   representation of an indeterminate value, and internal calls are
   treated like it, so that linking (which turns external calls into
   internal ones) does not change what is defined. Falling off the end of
   a non-`void` function is no longer in this list: only a use of the
   missing value is undefined (6.9.1p12). *Less defined than C17 (6.5.2.2p4, 6.8.6.4p3): not yet kept out* (*The decision-72 refusals*, *Not yet kept out*).
3. **A relational comparison or subtraction of two different unresolved
   ambiguous pointers** (`Mem.SameObj`). Kept: TS 6010's user
   disambiguation resolves an ambiguous value by its use, and a use that
   does not tell the candidates apart resolves neither. *Less defined than TS 6010's user disambiguation (C17 6.3.2.3p5–6 leaves the mapping implementation-defined): kept out by* `slice.conv` (tests/intake/reject/inttoptr.c, which checks the refusal of the integer-to-pointer conversion only) and `slice.ptr-bytes` (tests/intake/reject/ptr-bytes-union.c, with a relational witness; ptr-bytes-memcpy.c, which checks the refusal path only; ptr-bytes-memcpy-cast.c, a relational witness with each pointer-holding operand cast to `char *`) for the pointers the units make from integers by a conversion, a union member or a direct `__builtin_memcpy`; not yet kept out for a `__builtin_memcpy` through a pointer read from an object or returned by a call, aimed past a member (*Not yet kept out*, that entry), and for a copy or character store through a converted pointer held in a variable or returned by a call (*Not yet kept out*, #440); for subtraction, of any two pointers, by `slice.expr` (`Slice.checkExpr` refuses every pointer subtraction; `slice.vla` for variably modified pointees); not yet kept out for relational comparisons of the pointers from the environment: those read from bytes it writes, those its calls return, and those the units' own character writes reshape through a character pointer the environment handed over (*The decision-72 refusals*, *Not yet kept out*, the second entry).
4. **Calling a function pointer with empty provenance**: one read from
   bytes through an object pointer type (`Mem.Decode.ptrInts` never
   yields a function block; through a function pointer type,
   `Decode.fnInts` finds the exposed function), or the address of a function of the
   environment that the units neither declare nor were given (no block
   represents it). Kept for this slice: the trace names an external
   function by its symbol (`Event.extCall`), so a call to an anonymous
   function of the environment cannot be an event yet. Integer-to-pointer
   conversions to a function pointer type, and function pointers from
   the environment, do find exposed function blocks (`Mem.IntToFunPtr`). *Less defined than C17 (6.5.2.2p9): kept out by* `slice.type` (tests/intake/reject/funptr.c): the slice has no function pointers. The C17 witness is a foreign helper returning a pointer to its own private function, called through a compatible type (6.5.2.2p9; 6.3.2.3p8 covers only conversions between function pointer types). A conversion of a function pointer to an object pointer type and back is a GNU/POSIX extension, not C17; a conversion to an integer and back is implementation-defined (6.3.2.3p5–6), with no round-trip guarantee; each is classified with its own premises (the exposure `Mem.IntToFunPtr` finds). A copy of a function pointer object's bytes into `unsigned char` storage and back is a representation copy C17 defines (6.2.6.1p4, 7.24.2.1), not an extension.
5. (Lifted: a call to a variadic definition of the units passes its
   variadic arguments, *Variadic functions*.)
6. **An object of the environment on the stack** (restricting the
   environment, not the units): an allocation (`EnvOp.alloc`) meeting
   the image's area is a contract violation, and the bridge
   (`Bridge.Correct`, `ImageAreaOK`) asks the area to cover the whole
   stack, so a foreign function's automatic object that it shares with
   the units (passing its address to a callback) ends the guarantee at
   that allocation, although System V lets the environment use the
   stack below the stack pointer. TODO: an area that follows the stack
   pointer (the units' frames only), with the flat machine's `Owned` to
   match.
7. **A pointer that a foreign component stores in its data at startup**
   (restricting the guarantee, not the semantics; PR 21's second
   review). The semantics lets a foreign object's startup bytes hold a
   whole pointer with its provenance, and the foreign component's
   private static storage be blocks (`EnvBytes`, `EnvStatic`), but the
   main theorems choose the source's initial state among those matching
   the loaded image (`Main.ImageStart`, `Main.ImageMem`): no block but
   the symbols', and every byte of a foreign object the loaded byte as
   an integer. So with a foreign `static int x = 7; int *p = &x;`, a
   `*p` in our units is undefined in the source the theorems compare
   with (the integer has no provenance, and `x` has no block), and the
   guarantee ends there: foreign pointers in foreign data are outside
   the slice-1 guarantee. Preserving them needs the relocations and the
   local symbols of the foreign pieces, which the link model does not
   have (its foreign pieces are opaque).
8. **Foreign storage that an announcement cannot describe** (restricting
   the guarantee; PR 21's third review; see *External contracts*,
   *Foreign static storage exposed through a call*). A foreign function
   exposing its own writable static storage announces it
   (`EnvOp.alloc` and `EnvOp.write` of its bytes in the response), but:
   (a) *read-only* foreign data (a pointer into the foreign `.rodata`,
   `const char *name(void) { return "abc"; }`, `strerror`) cannot be
   announced: an allocation at the target names no read-only byte
   (`Open.Ops.alloc`, `alloc_not_readOnly`), and the source's allocation
   is always writable (`.object true`); (b) foreign data inside the
   `.text` hull is in the loaded image's footprint, which the image's
   area covers, so its allocation is a violation (`allocBad`); (c) the
   announced bytes are integers (`EnvOp.write`), so a pointer stored in
   the announced object has its provenance only through the
   integer-to-pointer rules (exposure, `Mem.IntToPtr`); (d) a foreign
   object *with a symbol* that no unit declares (a GCC unit's global
   `int count;`, or one only foreign code names) is in the loaded
   image's footprint too (`Open.footprint` reserves every object
   symbol's extent, PR 21's sixth review), so a foreign function
   returning `&count` cannot announce it either: the allocation is a
   violation (`EnvSpec.imageArea`), and without it the pointer has empty
   provenance (PR 21's seventh review; the checked image runs normally,
   the source is undefined at the dereference). A unit that declares the
   object (`extern int count;`) makes it one of the environment's
   objects with a block from startup (`Open.Iface.objs`,
   `C.InitBlock.objEnv`), which avoids the restriction. With such
   storage the pointer has empty provenance in the source and the
   guarantee ends after the return that hands it out. TODO: a read-only
   allocation operation (`EnvOp.alloc` with a writability flag, a
   `.object false` block at the source, read-only bytes allowed at the
   target), and an announcement of existing foreign storage distinct
   from an allocation (an `EnvOp` that gives a block to bytes of the
   footprint that no block of the units holds, matched at the target by
   the object symbol's extent; FOLLOWUP-6).
9. **The placement of unrevealed internal blocks** (restricting the
   guarantee; PR 21's fourth review, deferred to issue #29). The
   statements' startup memory: see `Main.ImageStart`, `Main.ImageMem`,
   `InitMem`, `ExportReach` and `Mem.Placement`. The source may take an outcome of an unspecified
   comparison (`&a + 1 == &b` of two `static int`s,
   `Mem.PtrEq.unknownMay`) or reveal an address (a conversion to an
   integer) that the image cannot have, and reach undefined behaviour
   there: `compile_safe` then does not apply to the image, and the
   refinement may excuse later target behaviour by that source
   execution. The fix pins the placement of every symbol's block to its
   link address through recorded placement facts (`Main.pin`,
   `Main.pins`, `tests/lean/ImageStartTests.lean`,
   `pinned_image_placement`), which the statements do not use yet:
   starting the chain of lemmas from the pinned memory (`Bridge.Start`,
   `Proof.Lower.correct`, `Linearise.correct` take a memory with no
   recorded facts) is the follow-up's work. *Less defined than the loaded image: not yet kept out* (issue #29, decision 72's placement pinning; *Not yet kept out*).
10. **The environment's activity between top-level calls** (restricting
   the guarantee; PR 21's seventh review). Both semantics give the
   environment's memory operations and observable I/O, as normal
   responses, an event only as the operations of an event it makes
   while it has control: whenever it has control, a call in
   (`callIn fa args ops`), `exit` or `abort`; during an external call
   also `envStep` and `extRet`; in the source, during a pending C `asm`
   block, also its assembly responses `asmStep` and `asmRet`. With nothing pending
   (before the first call in, between top-level calls, after the last
   return) there is no allowed `envStep`, and the state is final
   (`Open.lts`, `C.openLTS`). The source also labels a violation with
   the operations it attempts (an unsolicited `envStep` or `extRet`,
   `Step.envBad`; an `asmStep` or `asmRet` with no block pending or one
   the block's contract forbids, `Step.asmBad`,
   `asm_noblock_impossible_read`; a call in of a definition outside the
   domain, `callInUncovered`), when the event has the applicable shapes
   and its operations are possible or bad (one whose read disagrees with
   memory before any violation is no step at all): such an event ends
   the source trace as an environment violation, and is no successful
   top-level activity. So an environment that, at the top level, makes
   operations and then never calls in or ends the process (a host that
   calls an exported function and then reads its exported state for
   ever, or writes output for ever) has those operations in no trace
   but a violation trace's last event:
   the behaviour the theorems relate ends at the last top-level return
   (`Beh.term`), and they say nothing about the later reads, writes and
   output. Interactions at the top level are covered only when a call
   in, `exit` or `abort` follows and carries them. The memory such
   reads start from is constrained, though: a return to the environment
   carries the memory at the return (`Event.retOut`'s snapshot,
   `Mem.SnapOK`; #36's snapshot part, decision 61:a). For a `retOut`
   the source witness actually matches (one before the source's trace
   is cut off, by undefined behaviour or by an environment violation,
   `envBad`; `SafeStatement`'s safety premise excludes the first), each byte of a
   live object shared with the environment is mapped in the machine's
   data memory at the return, even one with no value in the source (an
   undefined shared byte, `not_snapOK_undef_unmapped`; the padding of a
   shared structure is one application), and is the
   source's byte wherever `intByte` defines one; the target's event
   carries its whole data memory. That fixes the bytes
   at the boundary only: what the environment does afterwards is in a
   trace only as the operations of a later event that carries them (a
   call in, `exit` or `abort`; with an external call pending, `envStep`
   or `extRet`; with an `asm` block pending, its `asmStep` or `asmRet`);
   successful top-level activity that no such event follows is in no
   trace, and the guarantee covers no target behaviour after it. TODO: top-level
   environment steps governed by `EnvSpec.topLevel`, in the C semantics,
   every intermediate language and the target (FOLLOWUP-7).
11. **Linux's grow-down main stack** (restricting the guarantee; PR 21's
   eighth review). The statements take the stack as a parameter
   (`Link.Linked.Stack`): `[stackLo, top)` mapped at startup, and below
   it an unmapped guard `[guardLo, stackLo)` (`Open.LinkLoaded`), into
   which a stack access is exhaustion (`Open.Step.guard`, final: the
   behaviour `fault`). The real initial state has that shape with
   `stackLo` the bottom of the main stack's initial mapping, but Linux
   does not treat the pages below it as a fixed guard: an access there
   (the code generator's probe of a new stack extent, say) extends the
   mapping, up to `RLIMIT_STACK`, and succeeds. So a real execution is
   covered **only up to its first access below the initial
   mapping**: up to there the model's states are the machine's, and at
   that access the model ends the behaviour in `fault`, which the
   theorems allow after any source trace prefix (stack exhaustion);
   what the real program does after its stack grows is not covered.
   Programs whose stack stays within the initial mapping (Linux's
   `setup_arg_pages` maps 128 KiB beyond the arguments and environment,
   less if `RLIMIT_STACK` is smaller) are covered in full. TODO: a startup that runs our units on a fixed
   stack with a mapped-out guard, or a model of growth (FOLLOWUP-2).
12. **Allocations in gaps inside the `.rodata` hull** (restricting the
   guarantee; PR 21's eighth review). The target image takes as
   read-only the hull of the image's `.rodata` pieces, one range when the
   image has `.rodata` pieces (`Link.Linked.toImage`; besides it the kept `PT_GNU_RELRO` ranges,
   `Linked.relro`, each page of which the image check requires a
   `PT_LOAD` to map at startup, `ImageCheck.relroMapProblems`), and an environment
   allocation touching it is no `Open.Ops.alloc` step. When the
   `.rodata` pieces lie in two loadable segments with unmapped pages
   between them (a far read-only
   section, `-Wl,--section-start`), Linux leaves those pages free, and
   an allocator that maps writable storage there and hands it out has
   a response outside the target's traces: such an execution is not
   covered from that allocation on. The pages of the hull are the
   environment's to keep free (a condition on the environment of
   images with such gaps; images from the default `ld` layout have one
   read-only data segment, and no gap). TODO: the read-only data as its
   loaded ranges, or the image check refusing gaps (FOLLOWUP-3).
13. **The exact extent of the program's arguments** (`ArgsMem`; *The
   program's arguments*). The model's `argv` array has exactly `argc + 1`
   elements and each argument string exactly the characters and the null
   character it had at startup, so an access past `argv[argc]` or past a
   string's original null character is undefined (`argv_str_oob_ub`, `argv_array_oob_ub`). C17
   does not fix the extent of the host's arrays, so such an access may be
   defined in some C17 execution, for example a store to `argv[2]` in
   `int main(int argc, char *argv[static 3])` started with one argument,
   where the caller's array has three elements. Kept: the least defined
   reading of an extent that 5.1.2.2.1p2 leaves to the host. The
   guarantee is for programs that access only `argv[0]` to `argv[argc]`
   and the strings up to their null characters.
   The model's strings are also distinct objects: 5.1.2.2.1p2 does not
   require `argv[1]` and `argv[2]` to point to different strings, but
   `ArgStrs` gives each its own block, so `argv[1] == argv[2]` is false
   in every start, and `argv[2] - argv[1]` is undefined (6.5.6p9: not
   the same array object), although a host that put `"a\0b"` in one
   array and pointed `argv[1]` and `argv[2]` into it would make it 2.
   The guarantee is for hosts that supply each argument string in an
   array object of its own, as Linux's `execve` does. <a id="c17-85"></a>*More defined than C17 (5.1.2.2.1p2): forbids no optimisation* (the strings are the host's, not the compiled code's: the model fixes `argv[1] == argv[2]` as false, and the guarantee covers only the hosts that give each string its own array).
14. **Undefined behaviour of `asm` blocks without a clause** (*Inline
   assembly*). `asm` is a GNU extension (J.5.10), so the standard has no
   clause for these cases, and GCC's manual leaves them unspecified:
   * conflicting accesses of two operands of one block
     (`Step.asmConflictUB`, `Step.asmUB`; `asm_conflict_ub`). The
     frontend makes the operands unsequenced, and 6.5p2 is applied to
     them as to the operands of an operator;
   * a block whose contract's precondition fails (`AsmContract.pre`;
     `asm_pre_ub`, `asm_s0_pre_ub`). This is the counterpart of an
     external function's precondition, whose library clause the
     contract cites; an `asm` contract cites the block's specification
     instead;
   * a memory output of an object that may not be modified (a `const`
     object, through a cast), even when the block does not write it
     (`AsmArgs.outMem`, `asm_readonly_output_ub`). A memory output says
     the block writes the object, and it may do so at any point while it
     runs, so the semantics asks for writability when the block starts.
     A register output is different: it is stored only when the block
     returns, and is checked then;
   * a memory operand that names a member misaligned for its type (a
     packed structure's): GCC passes its address, and x86 accesses it
     unaligned, but the semantics asks a memory operand's object to be
     aligned for its type (`AsmArgs.inMem`, `AsmArgs.outMem`), as it asks
     of every access. The intake refuses packed structures and members
     (*Out of this step*), so no accepted program has one.

   Kept: without them a block's meaning would depend on an evaluation
   order the frontend leaves open, or on inputs its author excluded.
   Two of the four are less defined than GCC: the packed memory operand
   (GCC passes the address and lets x86 access it unaligned), and a
   `const` object as a memory output, against GCC 11.5's observed
   behaviour. The first three are restrictions of the project's
   assembly operand contract (a memory output is a write the block may
   make at any point, operands are unsequenced, the contract's
   precondition holds); C17 J.5.10 names the extension and gives no
   operand rule. GCC can still emit a block the semantics makes
   undefined (`const int c = 1; ... __asm__
   volatile("" : "=m" (*(int *)&c)); return c;` is an ordinary return
   with GCC 11.5, where the model's writable-output check fails before
   the empty template runs; 6.7.3p6 concerns an attempt to modify a `const`
   object). They are restrictions of the contract, like an external
   function's precondition. All four are kept out
   by `slice.asm` (tests/lean/IntakeTests.lean, the `asm` guards): the
   slice has no `asm`. *Less defined than GCC's `asm`, for the packed
   memory operand, and, against GCC 11.5's observed behaviour, for a
   `const` object as a memory output: kept out by* `slice.asm`.
15. **Objects an `asm` template names without an operand** (restricting
   the guarantee; *Inline assembly*, *Symbols named in a template*). A
   block that accesses a private object of the units (one never shared,
   a file-scope `static` named in the template), or an `extern` object
   that no linked unit defines and only templates name (it is no
   symbol of the link) unless the startup memory has an object of the
   environment at its address, is the
   environment's violation, so an execution that makes such a block
   access it is not covered from that access on. A block that gives back
   the address of a private object named only in its template (an
   `"=r"` output of `leaq s(%rip)`) gives a pointer that designates no
   object (`Mem.IntToPtr` finds only exposed objects), so a use of it
   is undefined in the semantics though not in the compiled program:
   such an execution is not covered past that use. A direct call from a
   template to a private function of the units whose address never
   escaped is likewise the environment's violation (`CallInTarget` asks
   for a shared function block), and is not covered. In the checked
   units, inline assembly is kept out by `slice.asm`
   (tests/lean/IntakeTests.lean, the `asm` guards); a foreign
   component's own assembly is a restriction on the environment that no
   refusal of the units can see (*The decision-72 refusals*, **Not yet
   kept out**).
16. **Threads of the environment** (restricting the environment and
   the guarantee). A thread start (`EnvOp.threadStart`: a successful
   `thrd_create` or `pthread_create`, or a foreign component's own
   thread) is a contract violation (`Mem.EnvBadOps.threadStart`) once it
   is announced: the specification of the environment must give each
   thread-creating function a contract requiring the announcement in its
   success responses (a backstop), and under every specification the
   caller must label the execution faithfully, announcing a thread start
   in the first response it can affect (a call into the units from the
   new thread may come before the creating call returns), since an
   unannounced thread start is otherwise
   an ordinary response (*Thread-local storage*); the same holds for
   the end of the main thread below. It is refused since
   the single-threaded semantics cannot give the new thread its
   instances of the thread-local objects, run the units in it, or
   interleave it with the main thread (*Thread-local storage*); so is
   the end of the main thread before the process (`EnvOp.threadExit`,
   `Mem.EnvBadOps.threadExit`: `thrd_exit` or `pthread_exit` on the only
   thread, after which the `atexit` handlers run with its thread-local
   objects dead, C17 7.26.5.5p5, 6.2.4p4). The target model has neither
   operation (`Open.Ops`), and refinement excuses a target behaviour by
   a source contract violation only once the target's trace contains the
   violating response (`Beh.Improves`), so these executions are not
   covered by the `envBad` exception: they are outside the target model,
   and the main theorems say nothing about a real execution from its
   first thread start or main-thread exit on. A thread the environment
   starts without the units' knowledge (a library's helper thread) is
   outside the model in the same way, and must be announced as any
   thread start, unless its activity has no effect the model can
   observe (such a thread need not be announced, and the execution is
   covered as if it did not exist): it touches no memory the units can observe,
   never calls into them, and makes no observable input or output
   (`EnvOp.output`, `EnvOp.input`) or volatile access, since the target
   model cannot interleave such an effect with the units' steps. The
   checklist covers indirect effects too: a helper that touches only the
   foreign component's private state is still observable, and must be
   announced, if that state decides any response the units see (whether
   or when a pending external call returns, the value it returns, the
   operations before it, whether it calls back into the units) or the
   termination of the process. TODO (concurrency milestone): threads, with their own instances
   (`TlsInstance`, `Linked.resolveIn`, `TlsExit`).

### The decision-72 refusals

The semantics may resolve a choice C17 leaves open, but must never be
less defined than C17 (decision 72). An undefined behaviour C17 does not
have weakens the main theorems for the program: the safety statements
assume that no source execution reaches undefined behaviour, so they
say nothing about such a program, and the version with undefined
behaviour lets the target do anything after the trace prefix of a source
execution that reaches it, which constrains nothing when the prefix is
empty (PLAN.md, *Refinement*). An outcome C17 excludes lets a wrong
result count as correct. Documenting such an
entry is not enough: the intake keeps its programs out (the slice
check with the driver's frontend profile, `frontendProfile`, which
refuses some sources, such as a folded `__atomic_is_lock_free`, before
the tree the check sees; a client of the tree alone does not get
those refusals). Entries above
and elsewhere in this document that are less defined than C17 say so in
a sentence of the form "*Less defined than C17 (clause): kept out by*
the refusal (its test)", or "*not yet kept out*" (with another baseline
where the entry names one; *Conventions*). Most are kept out by refusals the slice already
had (no whole structure or union accesses, no type-changing access
inline through a pointer conversion, `slice.pun`, no
attributes, inline-only definitions, `asm`, atomics, ...). These
refusals were added for most of the rest (`Slice.checkD72`, a pass of its own
over the full expressions of the function bodies and the address
constants of the static initialisers). Each is a coarse syntactic
over-approximation, and refuses more than the programs it is for:

* `[slice.union-addr]`: the address of a member of a union, or of a
  subobject of one, taken by `&` or by an array's decay (`&g.b[0]`,
  `g.b` as a value, `&g.s.a`, `&p->i`), unless it is dereferenced
  directly there (`g.b[k]`, `*(&g.b[0] + 1)`, `(&g)->b[2]`, `*&g.c`, which
  designate the member: *Byte accesses through a member*; not through a
  conditional's arms, so `*(flag ? &g.c : &g.c)` is refused). Under
  pointer arithmetic only an array's elements are exempt
  (`Slice.d72PtrArith`, also through `&*`, which cancels, 6.5.3.2p3):
  `*(&g.c + (1 - 1))` and `*(&*(&g.c) + (1 - 1))` with a scalar byte
  member `c` are representation accesses in the semantics (`C.elemRepr`), and
  are refused. A character access through
  a pointer whose syntax no longer identifies the member (`*p` for `p =
  &g.c`; `*&g.c` is recognised as the member, `lvRepr`) is a
  representation access in the semantics, so
  through a pointer to a declared byte member it conflicts with an
  unsequenced access to an overlapping wider member, where C17 defines
  it (*Known imprecisions*, *A byte member reached through a pointer*,
  *The classification is syntactic and conservative*); and two pointers
  to members with the same bytes meet `Touch.Same`'s one-object reading
  (*Union members of the same size at the same offset*). Test:
  tests/intake/reject/union-addr.c.
* `[slice.union-unseq]`: a full expression with two or more member
  accesses to unions and a write, other than at its root, to an lvalue
  through a member of a union (`(g.i = 1) + g.u`, `g.i = (g.u++ != 0)`,
  `h(g.i = 1, g.u)`). A write at the root (`g.i = (g.u != 0)`, `g.i += (g.u != 0)`,
  `g.u++`) is sequenced after its operands' value computations, and is
  admitted (*Union members of the same size at the same offset*). Also a
  full expression with a member access to a union, a dereference, and a
  write, other than at its root, through a union member or a dereference
  (`((g.i = 2) != 0) + *q`, `g.i = (*q = 1)`): `q` may be the address of
  `g`'s byte member that the environment computed from `&g`, which the
  units' code cannot see. Test: tests/intake/reject/union-unseq.c.
* `[slice.ptr-bytes]`: a member access to a union of two or more
  members that holds a pointer at some depth, and a `__builtin_memcpy`
  to or from an object holding a pointer other than between objects of
  the same type up to qualifiers (the same slice type, or the same
  structure or union, `QualType.compObject?`: pointers to
  qualified and unqualified versions of a type have one representation,
  6.2.5p28; `const int *p` from `int *q` is admitted; the comparison
  drops qualifiers at every level, so `int **` against `const int **`
  passes too, by the pinned x86-64 representation, where every object
  pointer has one 8-byte representation, not by 6.2.5p28), in a multiple
  of its size; and a copy through the address of a subobject `e` of a
  structure or union holding a pointer, as the operand itself computes
  it (`&e`, `e` decayed, and through `&*`, `->`, casts, pointer arithmetic by a
  constant, comma, assignment and conditional operands: `&*(&s.tag)`, `(char *)&s.tag`,
  `&s.tag + 0`, `(q = &s.tag)`, `flag ? &s.tag : w`, `(&s.head)->tag`,
  `s.tags + 1`; `Slice.copyWithin`), past `e` (beyond `sizeof e` from
  the computed offset: `__builtin_memcpy(&s.tag, words, sizeof s)`
  with `struct S { unsigned long tag; int *p; } s`). `Red.memcpy`
  bounds a copy by the complete object, the whole-object reading of
  7.24.2.1p2 this document takes for character views (*The bound is the
  whole object*), for both operands; glibc's fortified `memcpy` takes it
  for the destination (it passes `__glibc_objsize0`, GCC's object-size
  mode 0, the whole object). So such a copy reaches the pointer though the pointee types agree.
  `&*p`, and so `&s.a[k]` and `&(&s.tag)[1]`, are measured on through
  `p` (`&*` cancels, 6.5.3.2p3); an offset that is not a constant is
  refused, conservatively (issue #369); a pointer read from an object,
  or returned by a call, aimed at the subobject is not seen (*Not yet
  kept out*), nor is the conversion behind a pointer held in a variable
  or returned by a call: the checks of this guard (`Slice.memcpyChainOk`,
  `Slice.memcpyRangeOk`) follow each operand's pointer value only as far
  as a load or a call result, and still apply to what they see
  (*Not yet kept out*: the gap is a later
  relational comparison of distinct unresolved ambiguous pointers that
  share a candidate under which it is defined, #440). The type
  rule is checked at every type the operand is computed through, down
  to a pointer read from an object or returned by a call (`Slice.memcpyChainOk`:
  its casts, the frontend's conversions, pointer arithmetic, comma,
  assignment and both arms of a conditional), so a cast below the
  conversion to `void *` hides no pointer: `(long *)&q`, `(unsigned
  char *)&p + 7`, `(unsigned char *)&s` and `(unsigned char *)(void
  *)&p` are refused like `&q`. Either could make a pointer
  from bytes that are not one pointer's, with the provenance of an
  integer-to-pointer conversion, possibly ambiguous (restriction 3).
  An incomplete structure or union counts as holding a pointer, since
  another unit may complete it with one. Tests:
  tests/intake/reject/ptr-bytes-union.c, ptr-bytes-memcpy.c,
  ptr-bytes-memcpy-cast.c, ptr-bytes-incomplete.c.
* `[slice.builtin-rmw]`: `__builtin_memcpy` or an overflow builtin in a
  full expression with a `++`, `--` or compound assignment, other than
  at its root, of an lvalue the builtin may reach: any but an automatic
  object whose address the function never takes (*Known imprecisions*,
  *Callee-like builtins and deferred read-modify-write stores*). Test:
  tests/intake/reject/builtin-rmw.c.
* `[slice.call-order]`: a full expression with a call or a builtin, and
  a write other than at its root with another access unsequenced with it
  that may be to the same object. A call's body is indeterminately
  sequenced with every evaluation of the full expression not otherwise
  sequenced with it (6.5.2.2p10: in `h(x = 1)` the argument precedes the
  body), so it can order two of them when one precedes the body and the
  other follows it (two of its own arguments both precede it; the guard
  still counts such a pair, conservatively), and what the program
  then does can depend on the order it took: with `x = y = flag = 0`,
  `*pick() += (x = 1, 1)` (`pick` returning `x ? &x : &y`), `(x = 1) +
  (peek() && x)`, `((x = 1) + mark()) + (flag && x)` (`mark` doing `flag
  = x` and returning 0), `(x = 1, y = 1) + (x = get())` (`get` looping
  unless `y`, a `volatile`, so that 6.8.5p6 does not apply) and `(n = 1, set()) + (flag && n)` (`set` doing `flag = 1`
  and returning 0) are defined in
  C17. Sibling operands' accesses are checked against each other
  whatever settled them (`Conflict`; *Unsequenced accesses*), so each
  can go wrong here on an execution C17 defines (`peek()` running after
  `x = 1` and returning it); a store and a compound assignment's read
  are checked only against what no sequence point, or no call, settled
  (`WriteClash`, `CompoundNoConflict`). Sequenced pairs are not counted: a write's own operands' accesses (all of them, though the store follows only their value computations, 6.5.16p3, not their side effects: in `x = (x = 1)` the pair is still counted, from the inner write's own count), accesses
  across a sequence point from it or in the other arm of a conditional, the root's store after a write before
  a sequence point or in a call's arguments, and a root compound
  assignment's read after a write the semantics settles by a call (in
  its arguments, or before a sequence point with a call after it that
  runs whenever the write does; or one that may be skipped, when it has
  all the calls of the full expression, since a run that skips it has
  nothing to order the pair in C17 either: `x += (x = 3, skip &&
  __builtin_popcount(15u))` stays in, `*pick() += (x = 1, skip && noop(),
  1)` does not). The exemptions apply to the store and the compound's
  read as written; a write in the left operand's designator with no call
  to settle it is still paired with the root's read, so `(*((x = 1),
  &x)) += h()` (`h` with no side effect) is refused, conservatively,
  where `*idp((x = 1, &x)) += 1`, the write in a call's argument, stays
  in. Two
  accesses may be to one object (`Slice.mayMeet`) unless they name two
  different variables, one is not a variable (a member or a
  dereference) and the other names an automatic object whose address
  the function never takes, or their
  sizes cannot alias. `buf[n++] = getc(fp)`, `q += *idp(q++)`, `x +=
  ten(x = 4)` (at the root: the exemptions for a write in a call's
  arguments, or before a sequence point with a call after it, against
  the update around it apply to the root's store and read only, so
  `return (x += ten(x = 4)) + 1;` is refused, conservatively, while a
  pair across a sequenced operator's operands, `return (x = 1, x) +
  h(1);`, is exempt anywhere), `if ((p = strchr(s, c)) && p[1])` and `(c = getc(fp)) !=
  EOF && n < max` stay in (`n` an automatic object whose address is
  never taken; a global `n` may meet the store through `buf`). The check counts at most 64 distinct accesses
  and 64 writes not at the root (tested at every merge of two summaries:
  a nested operator's operands and its own access, as in `(x = x + a0 +
  ... + a62 + h()) + 1`, whose assignment adds its write to 64 reads,
  and a call's arguments joined in turn, before they are merged; the
  root's own store and read are kept apart and do not count, so `x = (y
  = 1, a0 + ... + a62 + h())` stays in); past either cap, a full expression with a
  call and a write not at its root is refused. Test:
  tests/intake/reject/call-order.c.

The regression tests are in tests/lean/StructsTests.lean (the
decision-72 section), and the mutations `m72-*` of
scripts/mutation_check.py (docs/design/MUTATIONS.md).

**Not yet kept out.** These entries are less defined than their
baseline for programs the intake accepts (C17, unless the entry names
another: TS 6010's disambiguation, GCC's builtins, the loaded image, or
the environment's contract), and no syntactic refusal of the
elaborated program short of refusing common programs keeps them out;
each waits for a ruling (decision 72), or, where one is recorded, for
its agreed fix (`__builtin_expect`, issue #358: a frontend node or
profile refusal):

* *Pointers the environment hands over* (*A byte member reached through
  a pointer*, *Union members of the same size at the same offset*):
  `void f(unsigned *pi, unsigned char *pc) { *pi = (*pc = 1); }` is
  spuriously undefined when the environment passes `&u.i` and `&u.b[0]`
  of a union of its own, and `void f(int *p, unsigned *q) { (*p = 1) +
  *q; }` with `&u.i` and `&u.u`. The units' code cannot see the union;
  keeping these out means refusing every unsequenced pair of accesses
  through pointers with a write, such as `s->buf[s->len++] = c` with a
  `char *buf`. The same holds for a union of the units whose address
  crosses the boundary (Codex round 2 of PR #279): with foreign helpers
  `word(&g)` and `byte(&g)` returning `&g.i` and `&g.c`, `((*p = 2) !=
  0) + *q` has no member selector. A refusal by type (any object or
  function of external linkage, or call to a function not defined in
  the unit, whose type reaches a union of two or more members) would
  refuse every exported union and every interface mentioning one.
  Inside the units, the pointers are kept out by `slice.union-addr`
  (`unsigned char *p = &g.c; ((g.i = 2) != 0) + p[0]`). A pointer
  conversion is admitted since #221. A type-changing access written
  inline through one is refused by `slice.pun` (tests/lean/VoidPtrTests
  `voidptr_outside`, `((unsigned char *)&x)[0]`). Views through a
  converted pointer held in a variable or returned by a call are the
  entry *Byte, member and union views through converted
  pointers* below: member-aware accesses through them are #455, and
  where they rewrite pointer storage the remaining gap is a later
  relational comparison of distinct unresolved ambiguous pointers that
  share a candidate under which it is defined (#440).
* *Ambiguous pointers from the environment* (restriction 3). A pointer
  the environment stores into shared memory is integer bytes
  (`EnvOp.write`), and read by the units it has an integer-to-pointer
  provenance, which can be ambiguous. So does a pointer an external call
  returns (`OfAbi.ptr` resolves it from its address, with a fresh
  ambiguity each time: with adjacent exported arrays `a` and `b`, two
  calls of a foreign `start()` returning `&b[0]` give pointers whose
  `p < q` is undefined here and false in C17). And a character pointer
  the environment hands over into a pointer object of the units (a
  foreign `view(&p)`) lets the units' own character stores replace a
  fragment of `p` by an integer byte, after which two loads of `p` can
  be differently ambiguous. Keeping these out means refusing relational
  comparisons of pointers from the environment or from shared memory,
  or character stores through pointers. (Subtraction of two pointers,
  the restriction's other operation, is refused already, whatever the
  pointers: `slice.expr`, 6.5.6p9.)
* *Passing or returning an indeterminate value or a dangling pointer*
  (restriction 2): C17 copies it as if by assignment (6.5.2.2p4,
  6.8.6.4p3), where evaluating it is itself defined: not for an
  automatic object whose address is never taken (6.3.2.1p2), nor for a
  trap representation read through a non-character type (6.2.6.1p5),
  which are undefined in C17 too. Keeping it out means refusing every argument and return
  value whose value can be indeterminate.
* *Using an indeterminate value* (*Bytes and the uninitialised-read
  rule*): any use other than a copy is undefined in the semantics, where
  for a type with no trap representation (every integer type here other than `_Bool`, whose bytes other than 0 and 1 the model treats as traps, and
  `unsigned char` always) C17 gives an unspecified value unless 6.3.2.1p2
  applies. Keeping it out means refusing every read of an object that
  may be uninitialised.
* *The placement of unrevealed internal blocks* (restriction 9, issue
  #29; baseline: the loaded image's placement, a claim distinct from
  C17's pointer equality, 6.5.9p6): the source may take an outcome of an unspecified comparison that
  the loaded image cannot have. Keeping it out means refusing pointer
  comparisons, or internal-linkage objects.
* *Restrictions on the environment* (restrictions 6, 7, 8, 15 and 16;
  baseline: the environment's contract and the theorems' boundaries,
  PLAN.md *Refinement*, rather than adding undefined behaviour to
  C17's): undefined behaviour or an end of the guarantee caused by what
  a foreign component does, which no refusal of the units can see. They
  differ in kind:
  - contract violations, which end the guarantee at the violating
    event: restriction 6 (an environment object on the stack), the
    accesses restriction 15 makes the environment's, and an announced
    thread start or main-thread exit (restriction 16, on the source
    side);
  - limits of the initial state's representation, with no violating
    event: restriction 7 (a foreign pointer in foreign startup data is
    integer bytes in `Main.ImageStart`, so a load of it in the units
    can be undefined in the source), restriction 8 (storage an
    announcement cannot describe), and restriction 15's pointer to a
    private object named only in a template;
  - operations the target model lacks: restriction 16's thread start
    and main-thread exit are not in `Open.Ops`, so the `envBad`
    exception does not cover the real execution, and the theorems say
    nothing about it from that point on.
* *A copy past a subobject through a pointer read from an object or
  returned by a call*: `unsigned long *t = &s.tag; __builtin_memcpy(t,
  words, sizeof s)` (or `tagp()` returning `&s.tag`) with `struct S {
  unsigned long tag; int *p; } s` reaches `s.p` with integer bytes
  (restriction 3), as the direct `&s.tag` form that `slice.ptr-bytes`
  refuses does; the pointer's target is not visible to a syntactic
  check. Under the project's whole-object reading of 7.24.2.1p2 (the
  copy bounded by the enclosing structure, as for the guard above),
  `Red.memcpy` reduces the copy under its own premises, and the copy is
  defined where, besides, neither range touches a volatile object
  (`RedUB.volCopy`; in C17 a destination object defined with a
  `const`-qualified type is undefined too, 6.7.3p6, while the model
  checks only that the destination block is writable, *Builtins*). With
  `words` holding integer bytes, `s.p` then reloads by reconstruction
  (a copied pointer's eight fragments, of one pointer and in order,
  would instead reload whole, `Mem.wholePtr`, `Mem.Decode.ptrWhole`),
  and the gap is a later relational comparison of reloads of `s.p` that are distinct
  unresolved ambiguous pointers sharing a candidate under which it is
  defined (*Byte, member and union views through converted pointers*,
  #440). A refusal at the copy site would have to reject copies
  through pointers that may point into a structure or union holding a
  pointer.
* *`__builtin_expect`'s erased call boundary and dropped hint* (issue #358).
  The frontend elaborates `__builtin_expect(e, c)` to `e` converted to
  `long`, and to `e` itself when `e` is a `long`, so the sequencing
  boundary the profile's reading of GCC's builtins as callees gives it
  (as for `x = __builtin_popcount(x++)`, whose node survives) is erased
  before intake. `int x = 1; int f(void) { x = __builtin_expect(x++,
  1L); return x; }` is admitted and undefined here (the increment's
  write is unsettled at the store, `WriteClash`), where under that
  reading the increment precedes the builtin's result (6.5.2.2p10) and
  the store takes the old value (6.5.16p3): GCC 11.5 returns 1. The
  elaborated form cannot be told apart from `x = x++`, so no refusal of
  the slice can keep it out alone; the fix is a node or a profile
  refusal in the frontend. Of the builtins the frontend resolves itself
  it is the only one lowered to an evaluated operand:
  `__builtin_expect_with_probability` and `__builtin_assume_aligned`
  are rejected by the frontend (`unsupported.builtin`),
  `__builtin_object_size`, `__builtin_dynamic_object_size` and the
  `_overflow_p` predicates keep a node where they survive elaboration and
  are refused (`slice.builtin`; one in a constant expression is folded,
  *Object sizes, overflow predicates and the checking functions*),
  `__builtin_constant_p` does not evaluate its operand, and the
  `__builtin___*_chk` forms are calls. The lost boundary matters also
  when neither operand has a side effect: in `x += (x = 1,
  __builtin_expect(2L, 2L))` the write `x = 1` is not settled as a
  call's preceding writes are, so it conflicts with the compound's read
  (`CompoundNoConflict`), where under that reading it precedes it (GCC
  11.5 stores 3). And the hint is dropped: GCC evaluates `c`
  (`__builtin_expect(v, (hint = 1, 1L))` stores to `hint`), the
  frontend keeps only `e`, so every execution here omits that store.
* *Byte, member and union views through converted pointers*
  ([#440](https://github.com/kim-em/lean-verified-c-compiler/issues/440);
  Codex round 21 of PR #279, after #221 admitted pointer conversions
  through `void *` and between scalar pointee types of no stricter
  alignment). The decision-72 guards
  recognise a union member by its selector and pointer storage by its
  type. A pointer that went through a conversion and is then held in a
  variable or returned by a call shows neither where it is used. An
  access written inline through the conversion is refused (`slice.pun`:
  `*(int **)(void *)&u`, `*(int *)(void *)&g = 1`; a direct `(int *)&g`
  of a union is `slice.conv`), and so is a `__builtin_memcpy` operand
  that shows it (`slice.ptr-bytes`, `Slice.memcpyChainOk`). The form
  left in is a relational comparison of two distinct, still unresolved
  ambiguous pointers that share a candidate under which the comparison
  is defined (for operands that satisfy 6.5.8p2's constraint, so not
  `&g.i < &g.u` of incompatible pointee types, 6.5.8p4–5: a common block is necessary, not sufficient,
  as both must still point to the same object (a scalar counting as a
  one-element array, so `&x` and `&x + 1` included), into, or one
  past, one array object, or to members of one structure, later-declared members comparing greater,
  or of one union, comparing equal; a subtraction of them, under
  6.5.6p3's complete object types and 6.5.6p9's
  same-array requirement, is the same gap in the semantics only: the intake
  refuses an `int *` subtraction by `slice.expr`, one of variably
  modified pointers by `slice.vla`). Ambiguities with no common
  candidate, `(A, B)` against `(C, D)`, are undefined under every
  disambiguation, and one already resolved to a common candidate is a
  block pointer that the existing rules compare, provided that, after
  `Mem.norm` at the comparison, it still points into, or one past, a
  live candidate
  of the other operand (a recorded choice of a block that has since
  died is compared by no rule, consistent with 6.2.4p2). With `int **slot =
  (int **)(void *)&u;` for a union `u` holding a pointer, `*slot` is no
  member access, so it gets past `slice.ptr-bytes`. Where the pointer
  member holds integer bytes (from an initialiser such as `union U u =
  { .bits = n };` with `union U { int *ptr; unsigned long bits; }`, an
  8-byte `bits` on the pinned target, which has no member access, or
  from the environment)
  spelling the address at the boundary of two adjacent live, exposed
  objects at the time of the load, the only candidates there (a
  zero-size exposed block at the boundary, in a manually constructed
  `Mem` state, would be a third),
  each load decodes them as the ambiguity between the two
  (`Mem.Decode.ptrInts`, `Mem.IntToPtr.two`) with a fresh identifier
  (`ptrInts_amb_fresh`, `boundary_load_every` in
  VerifiedCC/C/SemTestsPtrBytes.lean), which `Mem.norm` keeps while
  neither identifier has a recorded choice and both candidates are
  alive. In `*slot < *slot` both operand loads step, and the final
  `Red.ptrRel` reduction, which compares the normalised operands, has
  no step (`boundary_two_loads_ints`, `boundary_load_every_ints`,
  `sameObj_distinct_amb_none`). Under TS
  6010's user disambiguation both operands take one of the common
  interpretations, either gives `<` false and `<=` true, and the
  comparison does not tell which was taken. The same holds of `p <= p`
  for a pointer one of whose fragments was replaced by an integer byte
  through a converted pointer: after `p = &x` and `v[7] = v[7]` with
  `unsigned char *v = (unsigned char *)&p` at such a boundary, `y`
  live and exposed at both reloads (`boundary_stored_chain`,
  `boundary_two_loads_stored`; the read exposes `x` itself, as the
  fragments are of `&x`: a one-past pointer `y + 4` spelling the same
  address would expose `y` instead, by `Mem.ExposeFrags`, untested, and with `x` unexposed both reloads
  are `y + 4` and `p <= p` is defined), or a
  `__builtin_memcpy(v + 7, &zero, 1)` once both candidates are already
  exposed and the resulting bytes spell their boundary (copying an
  integer byte; `Red.memcpy` copies a fragment as it is and exposes
  nothing, so with `x` unexposed both loads are `y`'s one-past pointer
  and `p <= p` is defined; this form rests on `Red.memcpy`'s byte copy,
  not on those theorems); the copy through the loaded `v`, or
  through a call's result, is past `Slice.memcpyChainOk`. And of two
  ambiguities that share only one candidate: for three adjacent live,
  exposed objects `A`, `B`, `C`, the only candidates at their
  boundaries, with `B` a complete array of `N` elements, and two pointer
  slots both holding bytes that `Mem.Decode.ptrInts` decodes, spelling
  `&B[0]` and `B + N` (intact fragments would reload as the block
  pointers, and one ambiguity against a block pointer is related: an
  intact `&B[0]` against a reconstructed `B + N`, `.blk B 0` against
  `.amb B C j`, by `SameObj.firstAmb`, and a reconstructed `&B[0]`
  against an intact `B + N`, `.amb A B i` against `.blk B (m.blockSize B)`, by
  `SameObj.ambSecond`, with the reverse orders by `ambFirst` and
  `secondAmb`), the reloads are ambiguities between `A` and `B` and between
  `B` and `C`; only `B` makes `<` on them defined, and it has no rule
  in either order (`sameObj_shared_amb_none`). *Less defined than TS
  6010's user disambiguation (C17 6.3.2.3p5–6 leaves the mapping
  implementation-defined): not yet kept out* (#440; the fix is a
  `Mem.SameObj` rule for two unresolved ambiguities that share a
  candidate under which the comparison is defined, as above: it selects
  an admissible interpretation and supplies its block and the two
  offsets, at the model's block granularity, which `Red.ptrRel` then
  compares, while C17's own condition, which 6.5.8p4–5 states for
  subobjects (two scalar members of one structure `B` share its block
  but only member order applies), stays a separate premise; a unique common candidate commits both identifiers to it,
  so that a later use cannot pick another, while two indistinguishable
  common interpretations leave the candidate undecided but record that
  the two identifiers choose alike, so that later accesses through
  either agree with one interpretation, as one identifier does under
  `ambSame`). The
  control: two loads of the intact fragments of an ambiguous pointer
  keep that pointer and its identifier (`Mem.Decode.ptrWhole`), and `ambSame` relates them
  (`whole_amb_control`).

  Two forms this entry listed before are not less defined than C17:
  - with `union { int i; unsigned u; } g = {0};` and `int *p = (int
    *)(void *)&g; unsigned *q = (unsigned *)(void *)&g;`, the pointers
    point to the union's storage (6.7.2.1p16), and `(*p = 1) + (*q =
    2)` is two unsequenced side effects on one scalar object: under the
    agreed reading both selector-free lvalues access the same scalar,
    and 6.5p7 lets the signed or unsigned type access it,
    so it is undefined in C17 (6.5p2) as here (`Touch.Same`). The
    intake admits this program; lifting the union guards for the forms
    they refuse, and the related settled work of decision 72's item
    16, is issue #455;
  - a character-pointer view of pointer storage obtained by any
    conversion, `unsigned char *v = (unsigned char *)&p;`, for a
    writable, non-volatile pointer object `p` holding the intact
    fragments of a pointer into a live object `x` whose dereference
    `*p` is valid (in bounds and aligned for its type, 6.3.2.3p7,
    6.5.3.2p4). The same-byte copy `v[7] = v[7]`, which keeps the
    numeric address (unlike `v[0] = v[1]`, which can change it: at
    `0x1000` it gives `0x1010`), keeps `*p` defined where the address has one candidate, or two of which `x`
    is the upper (below): `v[7] = v[7]` reads the fragment, which exposes `x` (TS
    6010: a non-pointer read of a pointer's representation), so the
    reload of the bytes, no longer one pointer's fragments in order, is
    the integer-to-pointer conversion of their value
    (`Mem.Decode.ptrInts`). The read is a character access, which 6.5p7
    allows to any object, of byte 7, which the converted character
    pointer reaches (6.3.2.3p7), of the pointer's byte representation
    (6.2.6.1p4); on the pinned target the representation is 8 bytes,
    little-endian, so byte 7 is the high byte; and the store follows the
    value computations of both operands (6.5.16p3). Where `x` is the only
    candidate of the address, the reload is the original offset in `x`
    (`Mem.IntToPtr.one`; for `p = &a[1]`, `&a[1]` in the array's block,
    `interior_chain`). For a scalar `x` revealed at a fixed address,
    every step of `v[7] = v[7]` then `*p` is checked for every
    execution (`char_read_every`, `char_store_every`,
    `charcopy_reload_every`, `charcopy_deref_every`); with `x`'s
    address not yet revealed, every read exposes it
    (`char_read_unrevealed_every`), and one execution, at one
    placement, supplies the first step (`char_read_unrevealed`), from
    which the fixed-placement chain continues. The tests fix the
    placement; every placement would need the byte lemmas of the
    address encoding. Where a separate live, exposed object block ends
    at the start of `x`'s block, the two being the only candidates there,
    and the reconstructed address is that boundary
    (`Mem.IntToPtr.two`; the elements of `int a[2]` are one block, and
    `&a[1]`, at `0x1004`, has the one candidate even with such a block
    below `a`), the reload is an
    ambiguity, and `*p` accesses its upper candidate, `x`, and records
    that choice (`boundary_deref`, `boundary_deref_every`). In a
    manually constructed `Mem` state, not one a program reaches (the
    intake refuses zero-length arrays and `EnvOps.alloc` needs a positive
    size), a zero-size exposed block `z` at the boundary would be a
    third candidate, and
    the outcome follows the upper candidate of the ambiguity chosen:
    `(y, x)` and `(z, x)` read `x` and record it, while `(y, z)` has no
    access
    (`Mem.Resolve.amb` needs the upper block to hold the requested
    bytes, 4 for the `int` fixture; the
    lower one-past interpretation cannot be dereferenced, 6.5.3.2p4,
    6.5.6p8). A store into `p` of a byte that was not read
    from the fragment, `v[7] = 0` (the same value), or a
    `__builtin_memcpy(v + 7, &zero, 1)` copying an integer byte from a
    separate source object into `p` (7.24.2.1p2) through `v` or
    through a local `char *id(char *)` returning its argument
    (`__builtin_memcpy(id((char *)&p) + 7, &zero, 1)`, with `unsigned
    char zero = 0`), exposes
    nothing (`Red.memcpy` itself exposes nothing; an `id` of the
    environment would share `p`, the call's sharing closure would
    expose `x`, `Mem.ExposeClosure`, and the bytes and live candidates
    after the call decide the reload; if the call ends the referent's
    lifetime and a surviving fragment's pointer still designates a dead
    object after `Mem.norm`, that fragment is indeterminate, 6.2.4p2,
    and so is the reload, `Mem.Decode.ptrIndet`, while a fragment of an
    unresolved ambiguity one of whose candidates survives normalises to
    that candidate and stays determinate), so, where
    the reconstructed bytes are determinate, the reload of `p` has
    empty provenance exactly when the address its bytes spell has no
    live, exposed candidate (`charwrite_reload`, `charwrite_no_access`,
    `charwrite_unrevealed_no_access`, `addr_no_access`). With a
    live, exposed object `y`, the only candidate, just below an
    unexposed `x` at the time of
    the reload, and bytes that
    still spell `x`'s address, the reload is `y`'s one-past pointer,
    and `*p` is undefined all the same (`lower_only_chain`,
    `lower_only_reload_every`, `lower_only_no_access`). DR 260's
    committee response lets an implementation track the origin of a
    pointer, so that two bitwise identical pointers need not be the
    same value, and TS 6010 (PNVI-ae-udi), the baseline restriction 3
    takes, gives such a pointer the provenance of the conversion of its
    address. *Not less defined than C17 (DR 260 / TS 6010 baseline).*

  Keeping the `void *` form out by a cast restriction, where the
  union's origin is no longer visible, would mean refusing `void *` to
  `T *` conversions of loaded pointers and of call results, such as
  `int **slots = malloc(n * sizeof *slots)` (the hidden origin being
  `void *base = &u; int **slot = base;`); a guard on the relational comparison itself
  would leave those conversions available.

And restrictions that make programs stuck or unlinkable rather than
undefined: a `main` other than `int main(void)` and `int main(int argc,
char *argv[])` (`ArgvParams`; implementation-defined,
5.1.2.2.1p1; the closed program is stuck at startup); a definition
less aligned than a declaration of its object in another unit (6.7.5p8
makes it undefined; `Linked.WF.alignDef`, `def_align_unlinkable`). The
declaration's alignment is the one the frontend gives it, the ABI's 16
for an array (of any rank) of at least 16 bytes, so `_Alignas(4) int
g[2][3] = {{1}};` (or `int g[6]`) with a plain declaration of `g` in
another unit is unlinkable here too, although C17 6.7.5p8 asks no
specifier of the declaration and GCC links it; a refusal. The intake
refuses the matrix by its type (`Slice.checkObjTy`), but not the
one-dimensional array: `Slice.checkAlign` admits an explicit alignment
equal to the element's, so `_Alignas(4) int g[6]` with a plain
declaration elsewhere is a unit the intake accepts and a program the
link check refuses (unlinkable, not miscompiled).

And refusals before the semantics (the frontend and the driver), a
different boundary: a
constant expression whose signed arithmetic overflows (a constraint
violation, 6.6p4: the frontend folds it modulo `2 ^ width` and warns
`const.overflow`, so the elaborated `int x = 2147483647 + 1;` no longer
shows the overflow and `InitExprsOK` cannot see it. <a id="c17-86"></a>*More defined than C17 (6.6p4, 6.5p5): forbids*, for a unit already elaborated (the driver refuses the source), treating its execution as unreachable or replacing the folded value on the basis of the overflow. In the source the overflow is both a constraint violation (6.6p4, which asks for a diagnostic) and an undefined evaluation (6.5p5); the elaborated AST has neither the operation nor the overflow to exploit. `lean-cc` rejects
the file at intake instead, with or without `-w`, also inside a system
header: the frontend drops the warnings of system headers, and user code
can pass for one (a system macro such as `<stdbool.h>`'s `true` expanded
into it, a `#line` to a header's name, a line marker written in the
source), so the driver elaborates the unit again with no system headers
and refuses an overflow anywhere; without the leniency the frontend gives
system headers (under `-std=c17`, `sizeof (void)` in one) that pass may
stop at an error before an overflow, and then the unit is refused too,
as depending on that leniency, `Driver/Overflow.lean`, PR #53); a `%` or `%=` that the elaborated
program does not evaluate at run time: one the frontend folds (in an
array bound, a static initialiser, an enumerator, a `case` label) is
refused whatever its fold checks (its fold once did not check that the
quotient is representable, 6.5.5p6: `1 + (LLONG_MIN % -1L)` folded to
`1` with no warning; the frontend now reports that overflow), and one in an operand that is never evaluated (`sizeof (1 %
0)`, 6.5.3.4p2) is discarded, not evaluated; `lean-cc` refuses both, every
`%` and `%=` token of the preprocessed unit, system headers included,
that is no remainder node of an elaborated function body
(`Driver/FoldedRem.lean`, issue #48, PR #53), also the defined
`int a[10 % 3];` (TODO: the check in lean-c-frontend's
`ConstEval.foldIntArith`, then a repin, lifts the folded case); a static
initialiser of an integer object outside an allowlist of tokens
(`Driver/BoolInit.lean`, PR #53): the frontend folds a pointer's
conversion to `_Bool` there without checking its arithmetic (6.5.6p8) or
its index's overflow and keeps only the 0 or 1, so `int a[2]; _Bool f =
a + 100;` and `int x = (_Bool)(a + 100);` would hide undefined
behaviour (the elaborated program has the folded value, not the 6.5.6p8
violation. <a id="c17-87"></a>*More defined than C17 (6.5.6p8): forbids* discarding the execution of an elaborated unit on the basis of the erased pointer arithmetic, or replacing the observable folded value on that basis (the folding has lost the arithmetic). The driver rejects the unit after elaboration and before compilation, from the source tokens and the elaborated program together (`Driver/Frontend.lean`, `BoolInit.boolInitPtrsIn`), which an AST-only intake cannot do); a `_Bool`'s initialiser may have only integer and character
constants, operators, parentheses, commas and one outer pair of braces,
another integer object's no identifier, no `_Bool` (or C23 `bool`) and
no `typeof`, `typeof_unqual` or GNU `__typeof__`/`__typeof` (C23
`(typeof(true))p` converts to `_Bool`: issue #62) outside the operand of
`sizeof`, `_Alignof`, C23 `alignof` or GNU `__alignof__`, which is not
evaluated (a conservative token scan: a parenthesised operand, or a
unary one of primary expressions and postfix operators, is skipped, and
anything else, such as `__alignof__ __extension__ g`, is scanned) (also `sizeof _Generic(...)`; so `unsigned long n =
alignof(typeof(true));` passes in C23, issue #54),
and a structure or union's none of these `_Bool` and `typeof`
keywords (any spelling above) and no typedef name declared with one (`compInitBad`: its initialiser may name
objects, `&g`; this also refuses the defined
`_Bool f = a;`, `_Bool b = (_Bool)1;` and `int x = E;` with an
enumerator; TODO: the frontend keeps the converted operand, as it
does for a pointer converted to an integer, then a repin); a GNU `case`
range (`case lo ... hi`): `lean-cc` refuses every `case` label of the
preprocessed unit, system headers included, with a `...` outside
parentheses, brackets and braces before the `:` that ends it (a `:`
pairing with a `?` of a conditional in the label does not end it), `[slice.case-range]` (`Driver/CaseRange.lean`, PR #69).
It was added because the frontend tested a range for emptiness on its
endpoints as written, before converting them to the controlling type
(6.8.4.2p5), and dropped one it found empty (in a `switch` on an
`unsigned int`, `case 4294967296UL ... 1:`, `0 ... 1` after the
conversion, was lost); lean-c-frontend 9a423d8 converts first
(kim-em/lean-c-frontend#92, fixed), so the refusal is now only a
restriction, which issue #72 tracks lifting; a
designator in the initialiser of an automatic object (a block-scope
object or compound literal) whose type is volatile-qualified or an array
of such a type (`Slice.QualType.volatileHeld`; `Driver/VolInit.lean`,
issue #79; an unqualified structure with a `volatile` member is not
scanned, and the slice refuses its type, `slice.type`): the frontend
emits the initialisation steps in the list's order since
lean-c-frontend 63fa194 (`frontend_designators_list_order`: `volatile
int a[2] = { [1] = 2, [0] = 1 };` writes `a[1]` first), while GCC 11 at
`-O0` can change the order, width and number of the writes (that `a` is
one 8-byte store; `volatile int a[4] = { [0] = 1 }` is two 8-byte zero
stores and then a 4-byte store back at offset 0), so its volatile
accesses can differ in number, width and order; decision 43 follows GCC, so `lean-cc` refuses every designator there in `Program.functions` (not a retained shared-name body), in order or
not; a function declared
in a `for` clause 1 (a constraint violation, 6.8.5p3): a clause 1 that
declares no object, only a function (also through a `typedef` name or
`typeof`), is rejected by the frontend itself (`[stmt.for-decl]`,
"declares no object"); a function declarator beside an object, which the
frontend's elaboration erases, is rejected by `lean-cc` from the syntax
tree (`[stmt.for-decl]`, `Driver/Frontend.lean`: in the statements its
walk reaches, which does not descend into expressions, so a `for` inside
a statement expression is not checked, issue #316);
enumerated types of different units,
when both are complete, only with the same compatible integer type and
use of a fixed underlying type (an incomplete `enum e;` matches any
complete `enum e` with the same tag) (*Type compatibility*); objects of an enumerated type (*Small constructs*);
a conversion between a floating type and an incomplete enumerated type,
and one from a floating type to a C23 enumeration with fixed underlying
type `bool` (*Enumerated types and the floating types*);
volatile `nullptr_t` objects (*Small constructs*); objects declared with a type outside the slice (other
than an unused declaration); no attributes or inline-only definitions
(which the semantics gives a meaning through symbol resolution, *Linkage
attributes and inline definitions*, with the refusals listed there), and
no GNU `aligned(N)` on a defined function (the slice does
not place code at a requested alignment); a compound assignment or
`++`/`--` whose target is a `_Bool` (`slice.expr`; TODO: lower the
conversion back as `toBool`), and a function definition with a `_Bool`
parameter (`slice.type`; a declaration of one, its calls and `_Bool`
results are in; TODO: the proof's parameter binding must know that an
incoming `_Bool` is 0 or 1, or the entry must normalise it); an
expression whose value is discarded and whose category after
elaboration is not rvalue: an expression statement, a `for` loop's
first clause (an expression statement before the loop in the AST) or
third clause, or a comma's left operand, without its conversion
(`[slice.discarded-lvalue]`, issue #28). C17 6.3.2.1p2 converts such an
lvalue, and p3 decays an array one (the frontend always emits the
conversion, `.lvalue` or `.arrayDecay`, so `int a[1]; a;` is in), but
the frontend's `WellTyped` admits an AST without it,
which `Typed` and the lowering have no rule for; the totality theorem
against `WellTyped` (`TotalWTStatement`) is stated over the slice, so
the slice refuses it; and, for the same reason (the judgement admits
them, `Typed` does not, and the frontend never emits them): a compound
assignment whose conversion to the computation type is not tagged
`usualArith` or `intPromotion`, or whose conversion back is not tagged
`assign` (`compoundConvOk`, an allowlist of tags that does not look at
the operator: the frontend picks the integer promotions for a shift and
the usual arithmetic conversions otherwise, as C17 6.5.16.2p3 makes
them, and the two lower alike),
a byte swap whose result type is not its operand's (`checkBuiltinTy`;
the judgement asks only an unsigned type of the width of each),
`return e;` with a `void` `e` (`[slice.return-void]`; a constraint
violation in a `void` function, C17 6.8.6.4p1, which the frontend
refuses), a `__builtin_memcpy` size that converts an integer constant
whose type is not an integer type of the slice, `const` or not (an
enumerated, `__int128` or `volatile` one; `memcpyLen?`: the frontend
gives an integer literal an unqualified standard type, and a C17
enumeration constant type `int`, 6.7.2.2p3; but a constant of a C23
enumeration with a fixed underlying type has the enumerated type (C23,
*Enumeration specifiers*), and so have all the constants of one without
a fixed type once one of them is outside the range of `int` (C23; the
frontend does this in GNU17 too, with a warning), so
`enum count : unsigned int { N = 1 };` or
`enum count { N = 1, WIDE = 4294967296UL };` and
`__builtin_memcpy(d, s, N)` is refused from source too, and the
restriction stays until the slice has enumerated types), and a
`__builtin_memcpy` whose own type is not `void *` (`slice.expr`; the
judgement asks only that it be `d`'s type up to typedef names, so
`void * const`, an aligned `void *` and `const void *` are admitted,
against C17 7.24.2.1p1). TODO: lean-c-frontend#138 makes the judgement ask these,
then a repin lifts them;
an `asm` block with a register output of a volatile type, a register
operand of a type other than an integer, pointer, `float` or `double`
type (`long double`, complex, enumerated, atomic), a register output
of a `bits` type, a bit-field operand, a memory operand of a type
without a layout in the semantics or of size 0, or two register outputs
whose objects overlap (*Inline assembly*: stuck, not undefined), and
`asm goto` (refused by the frontend);
constructs outside the slice.

The restriction "calling a function through a type compatible with, but
not identical to, its definition's" is gone: calls and declarations are
checked for compatibility (*Type compatibility*).

### Refusals kept for agreement with GCC

These are not decision-72 refusals: they address agreement with GCC at
translation time and introduce no semantic rule. Where the frontend drops an attribute that GCC can honour, or answers a feature query differently,
GCC's object can differ from `lean-cc`'s in where an object or function
is placed (`section`, `noinit`, `persistent`, `retain`), in how its
symbol is emitted or resolved (`used`, `weak`, `common`, `nocommon`,
`gnu_inline`; without `alias`, a unit can fail to link, the alias having
no definition, C17 6.9p5), in the code that accesses a thread-local
object (`tls_model`, under `-fPIC`; such an object is refused anyway,
`[slice.global]`), or in which branch of the unit is compiled (a feature
query). `lean-cc` refuses, as
`[slice.placement-attribute]` (`Driver/PlacementAttr.lean`), the
following; the two written-attribute cases are looked for in every
`__attribute__((...))` or `__attribute((...))` group and C23 `[[gnu::...]]`
or `[[__gnu__::...]]` one of the
preprocessed unit, system headers included, except inside the arguments
of a C23 attribute that the frontend keeps as unparsed tokens (GCC
ignores an unknown vendor attribute, such as `vendor::note(...)`, with
its arguments, and rejects some standard ones given arguments, such as
`maybe_unused(...)`; a `*` there is no pointer declarator). The C23
forms describe the scan in a C23 dialect, which `lean-cc` does not reach
today: it refuses the C23 modes at dialect selection (`cEdition`), and in
GNU C17 the frontend's parser rejects `[[`:

* `noinit`, `persistent` and `retain`, which the frontend discards
  wherever they are written (with at most a warning, and none in some
  positions, such as on a label), and with which GCC (11.5 and 14,
  x86-64), on some of the declarations they can be written on, puts an
  object in `.noinit` or `.persistent`, or flags the section of an
  object or function `SHF_GNU_RETAIN` (possibly a section of its own,
  such as `.data.x`), where `lean-cc` would place it as it places any
  other (when GCC honours them is not modelled): every one, whether or
  not GCC would honour it there;
* after a pointer declarator's `*` (any `*` of several), where the
  frontend keeps only `aligned`, the symbol attributes `section`,
  `used`, `common`, `nocommon`, `weak`, `alias`, `tls_model` and
  `gnu_inline`, which GCC can attach to the declaration there (not after
  the first `*` of `int * __attribute__((section(".bank"))) *z;`, where
  it ignores `section`), and, conservatively, `visibility`, which GCC
  11.5 and 14 ignore there with a warning;
* conservatively, any `__has_attribute`, `__has_cpp_attribute` or
  `__has_c_attribute` query on one of these attributes, unscoped or
  under `gnu::` or `__gnu__::` (not another namespace), that the built-in
  preprocessor evaluates, a set in which
  the built-in preprocessor answers some queries differently from GCC
  (by GCC's version and dialect: it answers `__has_attribute(noinit)`
  with 0, GCC 11.5 and 14 with 1), so that a guard could select a
  different branch, though it answers others as GCC does
  (`__has_c_attribute(retain)`, 0 in both), except a plain
  `__has_attribute` that the frontend answers 1, as GCC 11.5 and 14 do.

Both the scan and the queries see the unit as the built-in preprocessor
selects it. A branch it skips is not seen, and a guard on GCC's own
version can skip one that GCC takes: the frontend advertises GNU C 4.2.1,
so `#if __GNUC__ >= 11` around `__attribute__((retain))` hides it, and
the unit is accepted though GCC honours the attribute; around a query,
it hides the query, which GCC evaluates (a unit can return
`__has_attribute(retain)` there, 1 under GCC, its fallback 0 under
`lean-cc`). Modelling GCC's predefined macros is outside this refusal
(#340).

Elsewhere, where the frontend records `section` and `used` on a symbol
entry (`Ast.SymbolAttrs`), the intake's existing check refuses them on
the entries and references it walks (`[slice.attribute]`; with GNU
`__asm__` names, see *Linking*: a kept other name's own body is not
checked), and `common` and `nocommon` set whether the object is a
common symbol (`GlobalVar.common`), the intake refusing a resulting
common symbol (`[slice.global]`; `int x __attribute__((nocommon));`
gives none). A position
outside the pointer part where the frontend drops `section` and GCC
rejects it (a `typedef`'s declarator, `typedef int *P
__attribute__((section(".bank")));`) is outside this refusal; after a
`*`, `typedef int * __attribute__((section(".bank"))) P;` is refused by
the rule above. The refusals are reported with the intake's
reasons, so a unit that an earlier check refuses (preprocessing,
parsing or elaboration errors of the frontend, possibly several, or an
earlier check of the driver) reports only those, with no placement
refusal.

## Known imprecisions (TODO)

* **Block-scope `const` compound literals stay distinct** (6.5.2.5p7,
  which lets literals with `const`-qualified types share storage). The
  mergeable storage of decision 49:d (docs/design/C17-PROFILE.md,
  section 4.2) covers string literals and file-scope `const` compound
  literals, which are initialised once before the program starts. A
  block-scope literal is initialised again each time its expression is
  evaluated (6.5.2.5p5, p6, and p15's example), so two that agreed when placed can come to
  differ after their shared address was observed, and the semantics
  would need the merged blocks to stay byte-compatible for their shared
  lifetime. It keeps them distinct, which is more defined than C. <a id="c17-88"></a>*More defined than C17 (6.5.2.5p7): forbids* merging block-scope `const` compound literals with equal values or overlapping representations.

* **An inline-only definition whose external definition is foreign**
  (6.7.4p7). `ResolveOK.inlineExt` refuses the units when a unit may
  call an inline-only definition and the external definition is the
  environment's (no unit defines the function, or the environment
  overrides a unit's weak one). C17 gives such a program a meaning
  (each call uses either definition). The refused units have no
  resolution, so neither semantics has an initial state for them: the
  program is excluded from the model, which is not undefined behaviour
  (no execution goes wrong), but leaves its behaviours as unconstrained
  as undefinedness would, so the refusal is spurious, a **model
  restriction**: a call of the copy would skip
  the checks that a call of the environment's definition makes (its
  type, 6.2.7p2, `ExtDefOK`; its contract, which may be `_Noreturn`).
  No compiled program reaches it: the intake refuses every unit with an
  inline-only definition, called or not (`slice.function` in
  `Slice.checkFunction`; `prune` removes only definitions with internal
  linkage, so a system header's is checked too; tests/intake/reject
  `inline.c`, `inline-foreign.c`, `inline-gnu-foreign.c`). TODO: lift it
  when the slice admits inline-only definitions, by checking the
  environment's declaration on the path that calls the copy. Not less
  defined than C17 in the decision-72 sense: the program is excluded
  from the model, not undefined in it (*Restrictions*, the link
  exclusions); the intake's `slice.function` keeps it from the compiler
  too (tests/intake/reject/inline-foreign.c).


* **An assembler-name declaration merged into an inline-only
  definition** (6.7.4p7). The frontend merges `int g(void)
  __asm__("f");` into a later inline-only definition of `f`, losing
  `g`'s declaration entirely, so the call `g()` is a call of `f` in the
  AST. GCC calls the external `f` there. Symbol resolution may let the
  call use the inline copy, a behaviour GCC never has. No rule over the
  AST can tell the program apart from a plain call of `f`
  (`frontend_asm_inline_merge`, *Linkage attributes and inline
  definitions*). The compiler's intake refuses inline-only definitions,
  so no compiled program reaches this. Conversely, an inline-only
  definition of `f` after `int g(void) __asm__("f");` and a definition of
  `g` is dropped: the units are plain, with `g`'s body for `f()`, where
  GCC at `-O2` may use the inline one (`frontend_asm_inline_body_erased`).
  An intake that accepts the units compiles `g`'s body, a choice GCC
  makes at `-O0`. TODO: the frontend to keep the
  declaration apart (kim-em/lean-c-frontend#153), then `ResolveOK` to
  refuse the collision. *An outcome GCC excludes (GNU assembler names,
  which C17 does not specify), in the first case: kept out by*
  `slice.function` (tests/intake/reject/inline.c), which sees the
  retained inline-only body. The converse case has no inline-only body
  left for the intake to see, and the units it accepts compile `g`'s
  body, a choice GCC makes (at `-O0`), so it is no outcome GCC
  excludes.

* **A weak declaration merged into a strong definition by an assembler
  name.** With `extern int wx __asm__("x") __attribute__((weak)); int x
  = 1;`, GCC emits a
  strong `x`: the attribute is on a declaration of `wx`, which names no
  definition. The frontend merges that declaration into `x` and marks
  `x` weak, so another unit's `int x = 2;` makes resolution drop this
  definition, and the units link where GNU ld rejects the duplicate.
  The merged entry looks like `int x __attribute__((weak)) = 1;`, so no
  rule over the AST can refuse it alone. The compiler's intake refuses
  every attribute on a definition. TODO: with the frontend keeping the
  declaration apart (kim-em/lean-c-frontend#153), refuse it. Not less
  defined: the model links units GNU ld rejects (more permissive, with
  no GNU image to compare). The intake refuses them all the same, by
  `slice.attribute` (tests/intake/reject/attribute.c).

* **`main` renamed by an assembler name and then merged** (6.7.4p4).
  The same merge loses a declaration of `main` with an assembler name
  (`int main(void) __asm__("foo"); _Noreturn int main(void); int
  foo(void) { ... }`): the frontend keeps only `foo`, without the
  specifier and without the C name `main`, so `Linked.noInlineMain`
  cannot see the `_Noreturn` `main` that 6.7.4p4 forbids, and with an
  ordinary `main` in another unit `closedInitA` starts the program. <a id="c17-89"></a>*More defined than C17 (6.7.4p4): forbids* rejecting the program, or discarding its execution from startup, on the strength of the erased function specifier on `main`, and likewise, with no erasure, for a `main` that is an external inline definition (`extern inline int main(void) { return 0; }`: `closedInit`'s `Linked.WF` premise excludes only inline-only definitions, and `MainDef` does not check the specifier it keeps).
  TODO: as above, once the frontend keeps the declaration apart
  (kim-em/lean-c-frontend#153), `noInlineMain` to look at it.

* **Block scope lost by an assembler-name merge** (resolved). With `int
  a = 2;` and, inside `main`, a declaration of `other` with
  `__asm__("a")` and `section("foo")`, GCC rejects the block-scope
  section. The frontend before lean-c-frontend 9a423d8 merged the
  declaration into `a` and kept the section; it now rejects the program
  as GCC does (`attr.section-not-allowed`;
  `frontend_asm_block_section_merge`).

* **Statics of a GNU `inline` body replaced in its unit.** After an
  inline-only GNU `inline` definition of `f`, an ordinary definition of
  `f` in the same unit replaces it (GCC uses the later body). The
  frontend drops the first body but keeps the block-scope statics it
  lifted from it. When that body was the unit's first function, no
  function owns them (`bodyAt` finds none), so they count as emitted.
  A `static const` there in a named section beside a modifiable object
  of the same section is then refused as a section type conflict, which
  GCC 11.5 links at `-O0` and `-O2`. The refusal is spurious, and safe:
  the program has no semantics, and no execution is wrongly allowed.
  When the body was not the first function, the statics are counted as
  the previous function's, again only adding refusals. The compiler's
  intake refuses every attribute and every inline-only definition, so
  no compiled program reaches this (`frontend_replaced_inline_statics`).
  TODO: the frontend to drop the replaced body's statics, or to record
  their owner.

* **`_Noreturn` lost by an assembler-name merge** (6.7.4p8). After `int
  other(void) __asm__("f");`, the frontend merges `_Noreturn int
  f(void);` into the entry for `other`, of symbol `f`, without the
  specifier (`frontend_asm_noreturn_merge`). With an inline-only `f`
  called in another unit, `ResolveOK.inlineNoreturn` cannot see that `f`
  is `_Noreturn`, so it accepts a copy whose return C makes undefined.
  The compiler's intake refuses inline-only definitions, so no compiled
  program reaches this. <a id="c17-90"></a>*More defined than C17 (6.7.4p8): forbids* discarding the returning path of the inline copy on the strength of the erased `_Noreturn` specifier. TODO: as above (kim-em/lean-c-frontend#153).

* **Callee-like builtins and deferred read-modify-write stores.**
  `__builtin_memcpy` and the overflow builtins act as callees (their
  accesses are marked as a call's), but they step by `Step.exprStep`,
  which a read-modify-write in progress (`RExpr.rmwOpen`) does not hold
  back, unlike `Step.call`. So the builtin may run between the read of
  `i++` and its deferred store: `i++ + __builtin_add_overflow(5, 0, &i)`
  from `i == 0` may leave `i` 1, as well as 5 or 6
  (`rmw_builtin_outcomes`, `rmw_builtin_steps`). The semantics allows more outcomes here than
  the call model intends, so the guarantee is weaker for these
  programs. None of the three is undefined in this expression, and the
  compiler's order (no store deferred) is among the allowed ones. But
  the extra outcome can make a later part of the program undefined where
  the call model's would not: followed by `return 10 / (i - 1);`, the
  outcome 1 divides by zero, while 5 and 6 do not. The semantics then
  has an undefined execution that the call model does not, and after
  its prefix the refinement guarantees nothing for that program. The fix, a premise of
  `Step.exprStep` for such builtins, is follow-up
  [#319](https://github.com/kim-em/lean-verified-c-compiler/issues/319).
  The update of a pointer to a variable length array (`p++`, `p += n`:
  `vmPtrIncDec`, `vmPtrCompoundAssign`) is such a read-modify-write too,
  so `(p++, 0) + (__builtin_memcpy(&p, &q, sizeof p), 0)`, with `p == a`
  and `q == a + 2`, may leave `p == a + 1` besides `a + 2` and `a + 3`
  (`SemTestsVla.vm_rmw_builtin_steps`). The intake refusal
  `Stmt.vmRmwCall`, which covered this case for VLAs, went with the
  frontend's dedicated nodes (*Intake refusals for VLAs*); `slice.vla`
  keeps it out of the compiler, and an intake refusal of callee-like
  builtins with a read-modify-write must count these nodes. *Less
  defined than C17 (6.5.2.4p2, 6.5.16.2p3, 6.5.2.2p10, under the
  profile's reading of GCC's builtins as callees): kept out by*
  `slice.builtin-rmw` (tests/intake/reject/builtin-rmw.c), and, for the
  VLA pointer updates, which `slice.builtin-rmw` does not count, by
  `slice.vla` (tests/lean/IntakeTests.lean `vla_nodes_forbidden`).
* **Stores made when the node reduces.** The store of a volatile
  object (`VolStep.store`, `VolRMW`), of a bit-field (`Red.bfAssign` and
  its kin) and of a structure or union (`Red.assignAgg`) is made when
  its node reduces, and its value is given after it; `Red.defer` does
  not apply to them. C17 also allows the value computation, and the
  accesses it selects, before the store (6.5.16p3, 6.5.2.4p2). (A
  compound literal's initialisation, `Red.litStore`, is no such store:
  the literal's value is that of the object initialised (6.5.2.5p5). What
  may be pending there is a side effect of an initialiser, as the store
  of `i++` in `(int){i++}`: *Stores pending in a compound literal's
  initialiser*.) So with `g.i` a volatile member,
  `a[g.b[(g.i = 1) - 1]]++ + a[0]` is undefined in C17 in the order that
  reads `g.b[0]` before the store (6.5p2), as its non-volatile
  counterpart is (*Deferred stores and early reads*), while the
  semantics only makes the store first. The compiler's order is among
  the allowed ones, but undefined executions are missed. <a id="c17-91"></a>*More defined than C17 (6.5p2, 6.5.16p3, 6.5.2.4p2): forbids* treating as undefined an execution whose conflict arises only in the order that computes a volatile, bit-field or aggregate store's value, and the accesses it selects, before the store, and returning the result of that order: with `g.i` zero, `g.b[(g.i = 1) - 1]` reads the new byte, 1, where C17 also allows the old 0 (`VolStep.store` makes the write before the assignment's value is given).
* **Stores pending in a compound literal's initialiser.** A store
  pending in the value of a compound literal's initialiser is made before
  that value is held (`Red.litEval`): `liftThrough` and `liftSeqd` are
  false for a literal. C17 orders the initialisers' evaluations only with
  respect to each other (6.7.9p23), and an initialiser is no full
  expression (6.8p4). So the store of the last initialiser evaluated may
  come after the literal's value computation and after the accesses that
  value selects: with `g.i` 0, `a[g.b[(int){g.i++}]]++ + a[0]` is
  undefined in C17 in the order that reads `g.b[0]` before the store
  (6.5p2), while the semantics makes the store first. Undefined
  executions are missed. The compiler's order is among the allowed ones. <a id="c17-92"></a>*More defined than C17 (6.7.9p23, 6.5p2): forbids* treating as undefined an execution whose conflict arises only in the order that makes a compound literal initialiser's pending store after the literal's value computation, and returning that order's result: with `g.i` zero, `g.b[(int){g.i++}]` alone reads the new byte, 1 (`Red.litEval` waits for the increment's store), where C17 also allows the old 0.
* **Volatile and bit-field compound assignments read last.** The read of
  a compound assignment to a volatile object (`VolRMW`) or a bit-field
  is made only once its right operand is a value. C17 also allows it
  before the right operand's side effects (6.5.16.2p3), and that order
  can select a different object of a later access: with `g.c` a volatile
  `char` overlapping `g.i`, `a[g.c += (g.i = 2, 1)]++ + a[1]` may modify
  `a[1]` in the order with the early read, which is then undefined
  (6.5p2), while the semantics only reads after the write. So this is
  not only fewer defined outcomes: undefined executions are missed. The
  update of a volatile pointer to a variable length array, `p += e`
  (`VolRMW.vmPtrCompound`), reads last too, an order its earlier
  frontend form `p = p + e` did not impose. A union member cannot have a
  variably modified type (6.7.2.1p9; the frontend refuses it,
  `decl.vm-member`), so take `union { int (*volatile p)[2]; unsigned
  w[2]; } u` with `u.p` pointing to the first row of an `int[3][2]`
  array, and `n == 2`: `*(int (*volatile *)[n])&u.p += (u.w[0] = 0,
  u.w[1] = 0, 1)` updates `u.p` through a volatile pointer-to-VLA lvalue.
  Read last, it reads the null pointer the writes leave and is undefined
  (6.5.6p8); C17 also allows the read before the writes, an execution
  with no conflict, which advances `u.p` by one row and is defined. That defined execution is lost: the
  semantics has only the undefined one (main's form had both). The fix
  is follow-up
  [#320](https://github.com/kim-em/lean-verified-c-compiler/issues/320). <a id="c17-93"></a>*More defined than C17 (6.5.16.2p3, 6.5p2): forbids* treating as undefined an execution whose conflict arises only in the order that makes a volatile or bit-field compound assignment's read before its right operand's side effects, and returning that order's result: with `g.i` zero in a union of `int i` and a volatile byte `c`, `g.c += (g.i = 2, 1)` yields 3 (`VolRMW.compound` waits for the right operand), where C17 also allows 1. *Less defined than C17 (6.5.16.2p3, 6.5.6p8): kept out by* `slice.vla` (tests/lean/IntakeTests.lean `vla_nodes_forbidden`) and, independently, `slice.type` (the `int (*volatile p)[n]` guard of tests/lean/IntakeTests.lean), until #320: a volatile pointer to a VLA's `p += e` (`VolRMW.vmPtrCompound`) reads last only, so an execution defined only in the early order (the union example above) is undefined. The non-volatile VLA update's lost early reads are under [c17-94](#c17-94).
* **Early reads with a builtin or call left.** A compound assignment's
  read is made early only with no builtin, statement expression or
  atomic operation left in its right operand, counting both arms of `?:`
  (`RExpr.earlyOk`), and of a pointer only when it reads one, not
  an integer's or indeterminate bytes (`heldBytes`); and a failing early read is
  undefined only with no call left either (`RedUB.earlyRead`). C17
  allows the read before a builtin or call that is not reached, so
  orders, and undefined executions, are missed in those programs. <a id="c17-94"></a>*More defined than C17 (6.5.16.2p3, 6.5p2): forbids* treating as undefined an execution whose conflict arises only from a compound assignment's early read past a builtin, statement expression, atomic operation or call left in its right operand, and returning the early read's result there (with `g.i` zero and `g.c` a non-volatile byte of the same union, `g.c += (g.i = 2, flag ? __builtin_popcount(n) : 1)` with `flag` zero yields 3, where C17 also allows 1: `RExpr.earlyOk` checks both arms, so the read waits until after the comma's store). The
  stores of a compound literal in the right operand count only while
  their value is not held (`litSlotsEarlyOk`); the one being evaluated
  counts as written, so a call it has already made still holds the read
  back, conservatively. *Less defined than main's form (6.5.16.2p3,
  6.5.6p8): kept out by* `slice.vla`, a **blocker** of lifting it
  until [#320](https://github.com/kim-em/lean-verified-c-compiler/issues/320):
  the update of a non-volatile pointer to a VLA, `p += e`
  (`vmPtrCompoundAssign`), has both limits, where main's desugared
  `p = p + e` had neither. With `u.p` overlapping `unsigned long bits`
  and `unsigned w[2]`, `u.bits = (unsigned long)&a[0]` and `n == 2`,
  `*(int (**)[n])&u.p += (u.w[0] = 0, u.w[1] = 0, 1)` cannot read early
  (`heldBytes` refuses integer bytes), and with `u.p = a`, an index
  `(u.w[0] = 0, u.w[1] = 0, flag ? __builtin_popcount(n) : 1)` with
  `flag` zero cannot either (`RExpr.earlyOk`); each reads the null
  pointer the writes leave and is undefined, where main's form could
  read first and advance by one row.
* **Conflicts of a held read found when the compound steps.** A read
  held by `Red.compoundRead` has no footprint until the compound steps
  (`Red.compoundHeld`), so `ExprConflict` does not see it before then.
  In `(x += v) + (x = 2)` with `volatile int v`, the order that reads `x`
  early and then makes `x = 2` is undefined in C17 at once. The
  semantics finds the conflict only when the compound steps, after the
  read of `v`. The undefined behaviour is still found in that order, but
  after a longer prefix (ruling of 2026-12-17). A later report is the
  safe direction: the source is more defined, and the compiler must
  produce the events of the longer prefix first, so its obligation is
  stricter, never weaker. <a id="c17-95"></a>*More defined than C17 (6.5p2): forbids* cutting the execution off before the events of that longer prefix (the volatile read of `v` in `(x += v) + (x = 2)`) on the strength of the earlier conflict. The compiler's order (the compound read last)
  is among the allowed ones. Giving the held operand the read's access
  once no call is left in the right operand is queued after this change.
* **Exposures of an early read.** An early read must leave the memory
  as it is (`Red.compoundRead`): a read into an integer of a pointer's
  bytes, which exposes the pointer's object (`Mem.ExposeFrags`), is made
  only when the compound steps, with its exposure. C17 also allows the
  read, and the exposure, before the right operand's evaluation. With
  `u.p = &x` and `x` not exposed, `u.n += *(int *)addr_of_x` has a
  defined order in which the read of `u.n` exposes `x` before the cast,
  and the semantics misses that order. It adds no undefined behaviour:
  the order the semantics keeps for such a program, the cast and load
  before the read of `u.n` and its exposure, is one C17 allows too
  (6.5.16p3 leaves the operands unsequenced), and in it the load finds
  no exposed object (TS 6010), so the program is undefined in C17 as
  well, and only the missed order's outcome, which no longer
  constrains anything, is lost. <a id="c17-96"></a>*More defined than C17 (6.5.16.2p3): forbids* returning the result of an order whose early read makes its exposure before the right operand's evaluation, where it differs from the late exposure's (a right operand whose defined result depends on whether `x` is exposed; where the late order is undefined, as in the example, so is the program). Fewer orders, and their outcomes, are
  allowed. The read is not made early with its exposure left to the
  compound: that joins an early value to a late exposure, an order C17
  does not have, which can be undefined when none of C17's is. Dropping orders cannot create
  undefined behaviour: a program is undefined when some allowed order is,
  and every order kept is one C17 allows. So the compiler's obligation
  becomes stricter, never weaker. The compiler's order is among the
  allowed ones. Keeping the read's exposures instead would leave them
  after `Red.compoundDrop` gives the read up, so a callee could see an
  object exposed by a read not yet made.
* **A conversion to an enumerated type completed later** (resolved).
  The frontend before lean-c-frontend 1fc0531 accepted `enum F; double
  f(double d) { return (enum F)d; } enum F { A };`, which the semantics
  then converted through `F`'s final compatible type; it now refuses the
  cast (`conv.incomplete`), as GCC does ("conversion to incomplete
  type"; kim-em/lean-c-frontend#176). <a id="c17-97"></a>*No longer more defined than C17 (6.7.2.3p3, 6.5.4p2):* fixed in lean-c-frontend 1fc0531, which rejects the program.
* **A byte member reached through a pointer.** `Touch.repr` is decided
  by the lvalue's syntax (`lvRepr`; *Byte accesses through a member*),
  and a pointer value does not record which member it was taken from. So
  a character-typed (or, in the semantics, `_Bool`) access through a
  pointer to a declared byte member of a union, or to an element of a
  byte array member
  (`unsigned char *q = g.b; ((g.i = 2) != 0) + *q`), conflicts with an
  unsequenced access to an overlapping wider member, which the semantics
  makes undefined; C17 (in the reading the semantics takes for `g.b[0]`)
  defines it. It cannot be told apart from `*(unsigned char *)&g.i`, a
  representation access. Before the decision-72 refusals the intake
  accepted such programs with character-typed members (it refuses
  `_Bool` members and arrays of `_Bool`, `Slice.memberOk`), a spurious
  undefined behaviour, in the unsafe direction, in programs that are
  rare. It now refuses the units' forms (`slice.union-addr`, *The decision-72 refusals*); the
  environment's remain open (*Not yet kept out*, the first entry). The fix needs
  pointer values to carry the declared object they designate, which the
  memory model does not have. *Less defined than C17 (6.5p2, 6.2.5p20): kept out by* `slice.union-addr` (tests/intake/reject/union-addr.c), for the pointers the units take (*Restrictions*, *The decision-72 refusals*), except a member reached through a converted pointer, whose member-aware accesses are #455; not yet kept out for the pointers the environment hands over, into its own unions or into the units' unions whose address crosses the boundary (*The decision-72 refusals*, *Not yet kept out*, the first entry).
* **A member array indexed out of its bounds.** `lvRepr` does not flag
  an element of a member array, whatever the index, and the semantics
  checks pointer arithmetic against the whole object, not the member
  (*Pointer arithmetic within a structure*). So with `struct S { unsigned char a[1];
  unsigned b; } s;`, `((s.b = 2) != 0) + s.a[4]` reads a byte of `s.b`
  through `s.a` without a conflict, and is defined here; C17 makes the
  subscript undefined (6.5.6p8). More defined than C, the safe direction
  (before byte accesses through a member were told apart, the conflict
  made it undefined). <a id="c17-98"></a>*More defined than C17 (6.5.6p8): forbids* field-sensitive alias analysis across a member array's end, and treating the formation of such an element pointer (without an access) as unreachable (decision 52). The fix, queued as its own PR, is for pointer
  arithmetic to check the bounds of the array it points into.
* **Scalar assignment from an overlapping object** (C17 6.5.16.1p3).
  For a scalar assignment, the semantics does not check that a stored
  value read from an object that overlaps the destination overlaps it
  exactly with a compatible type (a structure or union assignment does
  check it, `Red.assignAgg`, `AggSrcOverlap`), so
  `g.i = g.c` and `g.i = g.c++` (*Byte accesses through a member*) are
  defined here. More defined than C, the safe direction. The check is
  queued as its own PR. <a id="c17-99"></a>*More defined than C17 (6.5.16.1p3): forbids* assuming that the source and destination of a scalar assignment do not overlap inexactly, or overlap exactly only with compatible types.
* Declarations of an external identifier that no unit uses or defines
  are not compared across units: incompatible ones are linked, although
  C17 6.2.7p2 makes the program undefined. This holds of functions
  (`int f(void);` in one unit, `void f(void);` in another) and of
  objects (`extern int x;` and `extern long x;`) alike. Such a
  declaration makes no symbol of the link (`unitSyms`), and the link
  check (`wfCore`) compares the types of the link's symbols only. For
  example, unused declarations of one function with incompatible
  enumerated types (`enum e { A }; enum e f(void);` and `enum q { B, C };
  enum q f(void);`) are linked; the intake refuses an enumerated type
  only in declarations a unit uses or defines (*Type compatibility*;
  `link_enum_signature_gap`).

* **A member reached through a loaded pointer is a member access.**
  `p->c`, with `p` a pointer read from an object (a parameter, a
  variable, a union member holding `&x` read as a `union u *`), is not
  flagged (`memberBaseCast` sees only the conversions written in the
  lvalue, `ptrCast`). If `p` in fact points into another object `x`
  (no `union u` there, which C17 makes undefined, 6.5.2.3p4), the byte
  read does not conflict with an unsequenced store to `x`, so the
  semantics misses that undefined behaviour: more defined than C, the
  safe direction. <a id="c17-100"></a>*More defined than C17 (6.5.2.3p4, 6.5p2): forbids* treating such a byte read and an unsequenced store to the other object as undefined, or assuming that they do not overlap; either order of the two stays allowed. The false positives of the next entry go the other
  way. Both need the pointer value to carry the designated object
  (pointer provenance, queued).
* **The classification is syntactic and conservative.** `lvRepr` flags
  every pointer form it does not recognise, so some that designate a
  declared byte member are checked as representation accesses: a
  conditional with one flagged arm, whichever arm is selected
  (`*(k ? &g.c : q)`, 6.5.15p4), an offset that is a constant expression
  equal to 0 but not the literal (`*(&g.c + (1 - 1))`), and any other
  form not listed in *Byte accesses through a member*, and a member
  reached through a converted pointer even when the conversion is back
  to the enclosing union (`((union u *)&g.i)->c`, which 6.7.2.1p16 makes
  designate `g.c`; the intake accepts a conversion to a structure or
  union pointer only in recognised forms, a round trip, a conversion of
  a pointer read from an object or returned by a call, or a chain
  starting at a null pointer constant, and refuses this
  one, `Slice.checkBackCast`, decision 72, until subobject provenance,
  ledger decision 52, widens the list): any pointer
  spelling other than the listed ones (conditional arms, pointer
  arithmetic, and the rest) is classified conservatively, pending
  pointer provenance. With an unsequenced access to a wider member these
  are spurious undefined behaviours, in rarely written forms; each was
  already undefined before byte accesses through a member were told
  apart, so this narrows a pre-existing imprecision. Telling them apart
  needs the pointer value to carry the designated object (as for *A
  byte member reached through a pointer*); that follow-up is queued. *Less defined than C17 (6.5p2, 6.2.5p20): kept out by* `slice.union-addr` (tests/intake/reject/union-addr.c), for the pointers the units take (*Restrictions*, *The decision-72 refusals*), except a member reached through a converted pointer, whose member-aware accesses are #455; not yet kept out for the pointers the environment hands over, into its own unions or into the units' unions whose address crosses the boundary (*The decision-72 refusals*, *Not yet kept out*, the first entry).
* **Overlapping members of a union.** Distinct declared members are
  distinct objects (6.5p2), so unsequenced accesses to two overlapping
  scalar members of a union do not conflict (except members of the same
  size at the same offset, next entry), bit-fields included (`(u.a
  = 1) + (u.b = 2)`, `(u.a = 1) + u.c`, `u.c = 1 + u.a++`; *Bit-fields*,
  `union_member_bf_defined`, `bf_union_overlap_defined`). C17 leaves the
  order of their accesses unspecified. The semantics allows the orders
  of the other stores and compound reads (*Deferred stores and early
  reads*), but fixes those of a bit-field: its store is made at once
  (`Red.bfAssign`, `Red.bfIncDec`), and a compound assignment to it
  reads it last (`Red.bfCompound`). So the result is that of the
  semantics' orders: fewer allowed results than C (`u.a += (u.c = 1,
  1)` from a zero byte gives only 2, where reading `u.a` before the
  store to `u.c` would give 1), the safe direction. With `(u.c = 1)`
  itself as the right operand the store may be deferred (`Red.defer`),
  so the read may see 0 and give 1. The fixed order can also hide
  undefined behaviour that another order C17 permits would have
  elsewhere, which is more defined than C: with `u.c` zero,
  `x[(u.a += (u.c = 1, 1)) - 1]++ + x[0]` increments `x[1]` in the
  semantics (`Red.bfCompound` reads `u.a` after the store to `u.c`),
  while reading `u.a` first would make it `x[0]`, in conflict with the
  read of `x[0]` (6.5p2: undefined if any permitted order is). Defined
  in the semantics, the program's compiled code must follow its order. <a id="c17-101"></a>*More defined than C17 (6.5p2): forbids* reordering a bit-field's store or compound read past an overlapping member's access that the semantics orders before or after it, which changes the result (`u.a += (u.c = 1, 1)`) or the element incremented, and treating the execution as undefined on the basis of an order the semantics does not take (*Volatile and bit-field compound assignments read last*, *Stores made when the node reduces*).
* **Union members of the same size at the same offset.** `Touch.Same`
  treats two accesses to the same bytes with the same size as accesses
  to one scalar object (*Unsequenced accesses*), whatever lvalues they
  come from. Two distinct members of a union that coincide
  (`union { unsigned char a; signed char b; } g;`, `(g.a = 1) + g.b`,
  or `int` and `unsigned`) are distinct member objects in C17 (6.2.5p20),
  and 6.5p2 does not clearly make such an expression undefined; the
  semantics does, which may be a spurious undefined behaviour (the unsafe
  direction). Telling the members apart would need the touch to record
  which member it went through. Model choice, kept for now. *Less defined than C17 (6.5p2, 6.2.5p20): kept out by* `slice.union-unseq` (tests/intake/reject/union-unseq.c) through the units' member accesses, and `slice.union-addr` (tests/intake/reject/union-addr.c) through the pointers they take, except a member reached through a converted pointer, whose member-aware accesses are #455; not yet kept out for the pointers the environment hands over, into its own unions or into the units' unions whose address crosses the boundary (*The decision-72 refusals*, *Not yet kept out*, the first entry). Bit-fields are refused (`slice.expr`, tests/intake/reject/bitfield.c). The same
  holds for two bit-fields of a union with the same first bit and width
  (`union { unsigned a:3, b:3; } u;`, `(u.a = 1) + u.b`: one bit range,
  `bf_union_same_layout_conflict`), as on main; overlapping bit-fields
  of different layouts do not conflict (*Bit-fields*).
* **The frontend interpreter's unsequenced-access check is stricter.**
  lean-c-frontend's interpreter (`checkUnseq`, pinned in
  `lake-manifest.json`) reports any two unsequenced accesses with
  overlapping bytes, one a store, as undefined, so it rejects
  `((g.i = 2) != 0) + g.c`, which the semantics defines (*Byte accesses
  through a member*); it already did so for an `int` and a `short`
  member. The interpreter is not yet tied to the semantics (no soundness
  proof, last item of this list), so no theorem relies on the two
  agreeing. The differential tests do, when their interpreter hook is
  on: `tests/difftest/difftest.py` classifies an interpreter `ub`
  verdict as `invalid`, a failure (`FAILURES`; generated and corpus runs
  exit nonzero), so a union-member case the semantics defines fails a
  differential run until the interpreter is aligned. Its check is to be aligned upstream, with
  `Touch.Same`, before that proof (lean-c-frontend#156).

* **The order of an initialiser's writes.** The semantics takes a
  declaration's initialisation steps (`Step.initStore`, `initZero`,
  `initString`, and for bit-fields `initStoreBF`, `initZeroBF`) first
  pending step first, each initialiser evaluated just before its store:
  the writes in the frontend's order, which is initialiser-list order
  since lean-c-frontend 63fa194 (the entry on initialiser evaluation
  order above), and the evaluations in that order too, one of those
  6.7.9p23 allows, except for a value that names the object in a store
  after the first elaborated step: the frontend hoists it
  (`hoistSelfReads`), so it is evaluated at its temporary's
  initialisation, before every store of the object (in `int a[2] = {1,
  a[0]};`, `a[0]` is read before the store of 1). GCC 11 at `-O0`
  can use another order. The intake refuses, conservatively, a list
  with a value that may read or modify an object, where the stores are
  out of layout order or such a value names the object beside a zero or
  string step (`Slice.checkInitOrder`, `slice.init-order`), and, separately, a hoisted value unless it is an
  address that cannot be undefined (`Slice.checkHoisted`,
  `Slice.Expr.hoistSafe`, also `slice.init-order`).

* **`[static n]` array parameters** (6.7.6.3p7). The frontend adjusts
  `T a[static n]` to `T *a` and records the minimum (`Param.outerBound` with `static`), but no rule checks it, so a
  call whose argument points to fewer than `n` elements is defined in
  the semantics, where C makes it undefined; in particular `int
  main(int argc, char *argv[static n])` with `argc + 1 < n`, where the
  model's array has `argc + 1` elements (*The
  program's arguments*). More defined than C, the safe direction. <a id="c17-102"></a>*More defined than C17 (6.7.6.3p7): forbids* assuming that a `[static n]` parameter points to `n` elements (speculative loads, hoisting them out of conditionals). TODO:
  the semantics to check the minimum the frontend now records
  (kim-em/lean-c-frontend#148, fixed in 205c176).

* **Variable length array parameter bounds** (6.9.1p10, 6.7.6.2p5). The
  frontend adjusts `T a[e]` with a non-constant outermost bound `e` to
  `T *a` (an inner bound is not erased: *The program's arguments*) and,
  since lean-c-frontend 9e5af26, keeps the bound (`Param.outerBound`, a
  `variable` length), which the body's entry evaluates into a hidden
  bound by a `vlaBound` statement. The source semantics runs it (*Variable
  length arrays and `alloca`*, *Bounds*: `Step.vlaBoundS`, `vlaBoundV`),
  undefined behaviour of the evaluation included, and a value that is not
  positive is undefined (`Step.vlaBoundUB`; `frontend_vm_param_outer`),
  where before the bound went unchecked. <a id="c17-103"></a>*No longer more defined than C17 (6.7.6.2p5, 6.5.5p5):* the frontend evaluates the bound (lean-c-frontend 9e5af26) and the source semantics checks it (#157). This includes `int main(int argc, char *argv[argc -
  1])` (*The program's arguments*). The compiler's intake refuses such
  parameters (`profile.vla`).

* Pointer arithmetic within a row of an array of arrays is bounded by the
  whole object, not the row: `a[0][3]` for `int a[2][3]` is `a[1][0]`,
  where C17 6.5.6p8 (and J.2) make it undefined (*Arrays of arrays*).
  The same for subtraction and relational comparison of pointers into
  different rows. Likewise, the decay of an array designator checks a
  range of bytes (`arrayExtent`, `Mem.Resolve`: enough bytes, aligned for
  the element), not that an array subobject starts there: for `int
  a[2][2][3]`, `*(int (*)[2][3])((char *)&a + 4)` decays, although no
  `int [2][3]` starts 4 bytes in (6.3.2.1p3). More defined than C; the
  compiler must not use row bounds. <a id="c17-104"></a>*More defined than C17 (6.3.2.1p1, p3, 6.5.6p8): forbids* using row bounds (dependence analysis per row), and treating as unreachable the decay of an array designator that designates no array object (a path where it is reached, even if the resulting pointer is never used).
* Alignment specifiers are not compared across units: the link check
  (`Linked.WF.alignDef`) asks only that a declaration's alignment divide
  its definition's, so `_Alignas(8) int g[2][3] = {{1}};` with `extern
  _Alignas(4) int g[2][3];` in another unit links, as `_Alignas(8) int
  x;` with `extern _Alignas(4) int x;` does, where C17 6.7.5p8 makes
  different specifiers undefined. The link check compares the
  effective alignments (`GlobalVar.align`), not the specifiers that the
  frontend also records per declaration (`GlobalVar.declLocs`:
  `DeclLoc.alignas`, `DeclLoc.gnuAligned`). More defined than C. <a id="c17-105"></a>*More defined than C17 (6.7.5p8): forbids* treating a program whose declarations of one object have different alignment specifiers, or whose other declaration has a specifier where the definition has none (`int g = 1;` with `extern _Alignas(4) int g;`, which `Linked.WF.alignDef` accepts as the alignments agree), as unreachable (the emitted layout makes its accesses work; it does not restore 6.7.5p8's requirement). The intake refuses
  every array of arrays (`Slice.checkObjTy`), but not every such pair:
  `Slice.checkAlign` admits an alignment equal to the element type's or,
  for an array of at least 16 bytes, 16, so `_Alignas(16) int g[6] =
  {1};` with `extern _Alignas(4) int g[6];` in another unit passes the
  intake and the link check: a difference from C17 that reaches the
  compiler.
* The checked branch of `Conv.ptrToPtr` (not from `void *`, not adding
  only qualifiers: *Alignment*) to a pointer to a structure, union or
  enumerated type, an atomic aggregate, a complex type or the x87 `long
  double`, or to an array (of arrays) of them, now checks the type's
  alignment: `Conv` takes the unit's program, and `ptrAlign` asks the
  composite table, the frontend's layout of the unit (`alignOfTy`:
  enumerated, atomic, complex and `long double` types) and the type's
  own `Quals.align` (issue #418; SemTestsConvAlign); the natural
  alignment falls back to 1 where neither gives one (an incomplete
  structure or union, an `_Atomic` of one, a GNU incomplete `enum E;`:
  *Alignment*). <a id="c17-106"></a>*No longer more defined than C17 (6.3.2.3p7):* `(struct S *)((char *)&s + 1)` and `(struct S (*)[2][2])((char *)&a + 1)`, for a `struct S` of four-byte alignment, and `(enum E *)(raw + 1)` for an `_Alignas(4) unsigned char raw[8]` and an `E` of four-byte alignment, are undefined at the conversion, as in C17; for the GNU `aligned(16)` typedef of `int` (a GNU extension: C17 6.7.5 has no alignment specifier in a typedef), the model applies 6.3.2.3p7 to the alignment the frontend records, so a conversion at an address that is a multiple of 4 only is undefined; a pointer to an incomplete structure or union asks only its kept `Quals.align`, its natural alignment being 1 (*Structures and unions*, *Incomplete pointees*). The
  intake refuses a conversion to a structure or union pointer (or to an
  array of them) from a pointer to an object type other than (possibly qualified) `void` (a function pointer is refused elsewhere) whose pointee type is less aligned
  (`Slice.checkCompCast` compares the destination's `compAlign`, from the
  table, with the source's `srcAlign`, an estimate: the larger of its kept `Quals.align` and its `objAlign`, which falls back to 1 where it has no layout; `checkBackCast`
  applies independently; `(struct S *)(char *)sp`,
  defined in C17 for a suitably aligned `sp`, is refused: issue #361),
  as it cannot show such a pointer aligned; the enumerated, atomic,
  complex and x87 pointees, and pointers to arrays of structures, stay
  outside the slice. The other exemption stays a model choice: a
  conversion **from** `void *` (`struct S *s = v`, `int *p = v`) checks
  no alignment for any destination type (`fromVoidPtr`, *Alignment*, and
  the entry on `void *` round trips below).
* `Step.initAgg` zeroes an automatic structure or union declared
  without an initialiser (`struct S s;`, for which the frontend emits
  `init s #[]`), or an array (of arrays) of them (`struct S a[2][3];`),
  so its members read 0 rather than indeterminate (6.7.9p10). The intake
  refuses such objects (`Slice.checkCompInit`; an array of arrays of
  them by its type, `Slice.checkObjTy`). The fix is for `initAgg`
  to apply only to an initialisation with steps, the object's bytes
  otherwise left as allocated (indeterminate).
  (`Step.initIndet` is an alternative for the same `init s #[]`: it
  makes every byte indeterminate, on entry and when a backward `goto`
  reaches the declaration again (C17 6.8p3; *Small constructs*). An
  execution through it that reads a member is undefined, so such a read
  is undefined in the semantics, as in C. The zeroing alternative
  remains, and it should go.)

* An assignment whose value is read from an object that overlaps the
  destination other than exactly is not undefined here (C17 6.5.16.1p3).
  Given `union { double _Complex a; struct { double pad; double _Complex
  b; } s; } u;`, `u.s.b = u.a` copies between 16-byte objects at
  offsets 8 and 0, and `Red.assign` stores it. This is specific to
  scalar (complex) assignment: a whole structure or union is assigned
  by `Red.assignAgg`, which already has no step on a partial overlap
  (`AggSrcOverlap`). A complex object's
  alignment (8) is below its size (16), so this is the first scalar
  type for which a partial overlap of two objects of the type is
  possible. This leaves out undefined behaviour; it adds none. The fix
  is for the assignment to know that its value was read from an object
  (an lvalue conversion as the right operand, not a computed value such
  as `u.a + 0.0`) and where, and to have no step on a partial overlap
  (issue #190).
* The initialisation of a member of a volatile structure object is not
  treated as a volatile store. Given `volatile struct { int n; int m; }
  s = {1};`, the implicit zero of `s.m` (and the store of `1` to `s.n`)
  is an ordinary initialisation, with no event (C17 6.7.9p10, p19 zero
  the member; 6.7.3p7 makes every access to an object of volatile type
  an event): the initialiser's subobjects carry the member's own type,
  which drops the enclosing object's qualifiers, so `Step.initVolUB` and
  `Step.initZeroVol` do not see the volatile. The same holds for a
  complex member (`volatile struct { int n; double _Complex z; } s =
  {1};` zeroes `z` with no event), although a volatile complex object's
  own initialisation is outside the domain. This predates the complex
  types and belongs to the volatile semantics: the fix is for the
  initialisation to carry the qualifiers of the object being
  initialised down to its subobjects.
* A part of a complex object accessed through a pointer to it read from
  an object (`p = &__real__ z; *p`) or converted to another pointed-to
  type (`((double *)&z)[0]`), rather than through `__real__`, `__imag__`
  or the forms of `lvThrough` (`*&__real__ z`, `*(&__real__ z + 0)`,
  `*(const double *)&__real__ z`; `isPartLv`),
  is a `plain` access (`touchKind`), not a `part`. Its conflict with an
  unsequenced access of the whole object is not seen: `(z = w) + ((double
  *)&z)[0]` is defined here, though the read is of an element of `z`
  (C17 6.2.5p13, 6.5p2). This leaves out undefined
  behaviour; it adds none. The fix is for the pointer to carry the
  fact that it designates a part. The same holds for a part given to an
  `asm` statement as a register output, as the operand's item does not
  record that it designates a part (`AsmArgs`). For a read-write one
  (`"+r"(__real__ z)`) that matters: its read is among the operands'
  accesses that `asmFootprints` checks against each other, so in `asm
  ("" : "+r"(__real__ z) : "r"((z = 2.0) != 0))` its conflict with the
  input's write of the whole `z` (6.5p2) is not seen. For a write-only
  one (`"=r"(__real__ z)`) it does not: the block's store is after the
  operands' evaluation, in no conflict check, so only the store's own
  touch is `plain`.
* The decay of a member array of a GNU packed structure placed off its
  element type's alignment is undefined (`Red.arrayDecay` resolves the
  array with its alignment, `Mem.Resolve`), though GCC forms the address
  without an access: `&s.a[1]` for `struct __attribute__((packed)) {
  char c; int a[2]; } s`, and so `&__imag__ s.z[1]` for a `double
  _Complex z[2]` member at offset 1 (GCC 14: offset 25). `isMemberLv`
  recognises the element (`frontend_member_part_forms`), so
  `Red.complexPartLoc` would take it; the decay is the shared rule's.
  This is spurious undefined behaviour of the shared rule, for every
  element type; the fix is for `Red.arrayDecay` to waive the alignment
  of a member operand, as `Red.member` does, in its own change.
* The pinned frontend folds `__builtin_complex` of two constants into a
  complex constant, so its call sequencing (`RExpr.isBuiltin`) is lost:
  `x += (x = 3.0, __real__ __builtin_complex(2.0, 0.0))` is undefined,
  while the same with a non-constant operand is defined
  (`frontend_builtin_fold`, `builtinComplex_settles`). The elaboration
  loses the sequencing: C17 does not specify the builtin, and 6.5.16p3
  and 6.5p2 make undefined only the folded expression, so against the
  model's choice for the builtin it is spurious undefined behaviour. The fix is
  for the frontend to keep the builtin (or mark the folded constant).
* A compound literal's zero step over a scalar that is not complex
  (`Red.litZero`) writes its bytes one by one (`byteWrites`), while an
  explicit store of the same member writes it as one scalar
  (`Red.litStore`). The byte writes meet any access over those bytes,
  so a union member of another type that the explicit store would not
  meet conflicts with the zero step. For `union U { unsigned long bits;
  float _Complex z; }`, `(union U){.bits = {}}` evaluated again with an
  unsequenced read of the earlier instance's `z` is undefined here,
  but defined when spelled `.bits = 0`. The same holds for `union {
  int i; short s[2]; }` and a read of `s[1]`. This adds undefined
  behaviour. It predates the complex types and belongs to the shared
  zero-step rule: the fix is for a zero step to write each scalar it
  covers as one access of that scalar. A complex subobject's zero
  step already does this (`zeroWrites`).
* A declared object's initialisers are evaluated in list order only
  (`Step.initStore` and the other `Step.init*` rules take only the first
  pending step, each initialiser evaluated just before its store), one
  of the orders 6.7.9p23 allows, so this is more defined than C17 where
  another order would expose undefined behaviour. A value in a store
  after the first elaborated step that names the object is the exception
  (the first step may be an implicit zero, so `int a[2] = { [1] = a[0]
  };` hoists its only explicit initialiser, and a GNU range's one written
  value gives several stores): the frontend evaluates
  it into a temporary before every store of the object (lean-c-frontend
  63fa194, `hoistSelfReads`), so in `int a[2] = {1, a[0]};` it reads
  `a[0]` before the store of 1, an indeterminate value, where GCC 11 at
  `-O0` reads it after (1). The hoisting also moves the value before the
  initialisers before it: in `struct S { int x; int *p; } s = {first(),
  &s.x + 32};` it makes the out-of-bounds addition (6.5.6p8) before
  `first()`, which GCC calls first, so if `first` traps the execution is
  defined in GCC's order and undefined in the hoisted one. The intake
  refuses a hoisted value unless it is an address whose evaluation
  cannot be undefined (`Slice.Expr.hoistSafe`: names, members, `&`, the
  decay of an array or function designator, and a literal index (`constIdx?`) into a
  decayed array of a fixed length, up to one past its end for an
  addition and for `&a[k]` (6.5.3.2p3), and before it for a subscript
  that is read; a converted index only when the constant is in 0..127,
  which the conversions `constIdx?` follows (not one to `_Bool`) keep (6.3.1.3p1), so
  `(unsigned int)(signed char)255` is refused), so `.x = &s.y`,
  `&s.a[1]` and `&s.a[2]` of an `int a[2]` stay accepted (`Slice.checkHoisted`, `slice.init-order`;
  `init_hoisted_rejected`, `hoisted_unsafe_rejected`,
  tests/intake/reject/init-hoisted.c, init-hoisted-read.c), following
  GCC (decision 43); main, before the frontend hoisted, admitted
  `{1, a[0]}` and the trap example, so this refusal is new. It
  goes when the frontend keeps such a value in place or marks the
  hoisting (kim-em/lean-c-frontend#233). *Less defined than C17 (6.7.9p23, 6.7.9p10): kept out by* `slice.init-order` (`Slice.checkHoisted`, `Slice.Expr.hoistSafe`; tests/intake/reject/init-hoisted-read.c, `init_hoisted_rejected`, `hoisted_unsafe_rejected`): the hoisted order reads an indeterminate value, where C17 also allows the order with the value evaluated in place. Where it loses a side effect to a later store (tests/intake/reject/init-hoisted.c: `a[1] = 9` zeroed again, where GCC 11.5's layout order keeps 9), or makes an undefined operation before an initialiser that ends the execution (`first()`, which traps, called first by GCC, where C17 6.7.9p23 also allows evaluating `&s.x + 32` first), the baseline is GCC's order (decision 43), not C17, which leaves those choices open (6.7.9p19, p23); the same refusal keeps them out. <a id="c17-107"></a>*More defined than C17 (6.7.9p23): forbids* a schedule of the initialisers that changes an observation relative to evaluating each immediately before its own store, in the frontend's step order (evaluating `f()` and `g()` of `{f(), g()}` before either store stays allowed when nothing can observe the array; evaluating `a[0]` of `{1, a[0]}` before the store of 1 does not, for a value the frontend leaves in place; the frontend's own hoisting of such a value is less defined, kept out by `Slice.checkHoisted`). The order is the frontend's steps', which is initialiser-list order
  (C17 6.7.9p19) since lean-c-frontend 63fa194 (kim-em/lean-c-frontend#166):
  each explicit step at its initialiser's place in the flattened list
  (an explicit `{}`, GNU and C23, and a string included), the elements
  of a GNU range at the range's place in layout order, an implicit zero
  step right after the explicit step that precedes it in layout (first
  if none does), equal places in layout order. The frontend before it
  gave layout order. GCC 11 at `-O0` can use
  another order. C17 orders the
  initialisations by the list (6.7.9p19) and leaves the evaluations of
  the initialiser expressions indeterminately sequenced with each other
  (6.7.9p23); decision 43 follows GCC where C17 leaves the choice open,
  and the two orders differ: in `int a[2] = {[1] = (a[0] = 9, 2), [0] = 1};` GCC
  stores 1 into `a[0]` first and then evaluates the comma, so `a[0]` ends
  as 9, while the steps (`Step.initStore` writes in step order) end with
  1; and `{.y = g(), .x = h()}` calls `h` first in GCC, `g` first here.
  Such an initialiser is refused: the intake refuses a list whose step
  order differs from layout order (`layoutDescentAt?`: with
  the stores stably sorted by their subobject paths into layout order,
  the source offsets of their values descend somewhere, a GNU range's
  value counting at each of its elements; values at equal offsets are
  no descent) when one of its values may have a side effect or read an
  object (`Slice.checkInitOrder`, `slice.init-order`;
  `init_order_rejected`, tests/intake/reject/init-order.c,
  init-order-struct.c), and accepts such a list of values that read
  nothing (tests/intake/accept/init-order-const.c), for which the two
  orders give the same object. For a list with no hoisted value,
  `checkInitOrder` refuses exactly the lists it refused before 63fa194; the test now sorts the list-ordered
  stores into layout order before looking for the descent of source
  positions it looked for in the layout-ordered steps. Two further
  refusals stand beside it: a GNU range's value that reads an object
  (`checkReplicated`, `slice.range`), and a value naming the object with
  a zero or string step (below). The values the frontend now hoists (above) it no
  longer sees in place, and `checkHoisted` refuses them instead,
  unless the value is an address that cannot be undefined
  (`Expr.hoistSafe`). Lifting the refusal means the semantics adopting layout order
  (decision 43; docs/COMPLETENESS.md). Zero steps and string steps carry
  no source position. An explicit `{}` (GNU and C23) and a string take
  their initialiser's place in the list, and an implicit zero, for a
  subobject left out, the frontend's choice of place (right after the
  explicit step before it in layout), which the intake does not
  rely on: in `int a[3] = { [0] = 1, [2] = (a[1] = 9, 2) };` the
  frontend evaluates the comma before every store (it names `a`, in a store
  after the first step), so before the zero step of `a[1]`, which `a[1]`
  then holds (0), where GCC zeroes `a[1]` first (9), and the intake
  refuses it (`checkHoisted`; tests/intake/reject/init-hoisted.c). The
  intake refuses an initialiser of `x` with such a step and a value with
  a side effect that names `x` (`Expr.namesLocal`;
  `init_order_names_rejected`, tests/intake/reject/init-order-empty.c,
  init-order-string.c). That is the only way to reach `x` during its
  initialiser in the slice (the escape argument): its address cannot be
  taken before its declarator, whose scope begins there (6.2.1p7); a jump
  back to the declaration in its block, or into its scope past it, is
  refused (`slice.goto-reinit`, `slice.jump-init`); statement
  expressions and compound literals are outside the slice; and a pointer
  to the instance of an earlier iteration of a loop around its block is
  to an object whose lifetime has ended (6.2.4p2). So `int a[4] =
  {f()};` and `struct S s = {.n = n};` are accepted
  (tests/intake/accept/init-zero-call.c), as is a value writing a later
  element in list order, `int a[2] = {(a[1] = 9, 1), 2};`
  (tests/intake/accept/init-order-self.c). A read counts as reaching the
  object too, conservatively, so `int a[3] = {1, a[0]};` (a zero step for
  `a[2]`) is refused. A compound literal's writes
  follow the same order, list order since 63fa194 (`Red.litStore` writes
  in step order); compound literals are outside the slice (`slice.expr`).
  Their evaluation again reaches the earlier instance through a pointer,
  so the order is observable there: in `(struct S){.y = 2, .x = 1, .seen
  = p ? (p->x == 1 && p->y == 7) : 0}`, evaluated again with `p`
  pointing to the earlier instance (both members 7, `x` laid out first),
  the steps write `y` before `x`, as C17's list order has it, where GCC
  11's layout order writes `x` first. A schedule that evaluates `seen`
  between the two stores gives 1 in layout order and 0 in list order; GCC 11 at
  `-O0` evaluates it after both stores and gives 0, so the difference is
  between possible schedules, not one GCC shows (the frontend before
  63fa194 gave layout order). A literal's zero step
  of a structure or union (`Red.litZeroAgg`) puts every byte of it in
  the footprint as a write, including its padding and the bytes of a
  union's members other than the first named one, which 6.7.9p10 does
  not initialise as scalars (padding is no scalar subobject; the other
  members' bytes take unspecified values, 6.2.6.1p7): a read of a padding
  byte as `unsigned char`, or of such a member's scalar disjoint from the
  first member, through a pointer to an earlier instance and unsequenced
  with the literal, conflicts here (`RedUB.exprConflictUB`) and is
  defined in C17. *Less defined than C17 (6.7.9p10, 6.2.6.1p7): kept
  out by* `slice.expr` (compound literals are refused;
  tests/intake/reject/complit-bitfield.c); the
  fix is a footprint of the initialised scalars only, with the same
  follow-up. `lean-cc`
  also refuses designators in initialisers of volatile objects
  (*Volatile accesses*), which stays needed: GCC can change the order,
  width and number of such an object's writes (one 8-byte store for
  `volatile int a[2] = {[1] = 2, [0] = 1}`; for `volatile int a[4] =
  {[0] = 1}`, two 8-byte zero stores and then a 4-byte store back at
  offset 0).
* A structure or union declaration with an initialiser, reached again
  by a backward `goto`, is zeroed before its stores (`Step.initAgg`), so
  an initialiser that reads the object's earlier value reads 0: `struct
  S s = { again ? s.n + 1 : 10 };` gives `s.n` the value 1, not 11, the
  second time. 6.8p3 resets only an object without an initialiser, and
  6.7.9 does not order the implicit zeroing of the other members
  (6.7.9p21) against the evaluation of the explicit initialisers. Even
  so, zeroing the explicitly initialised member before its initialiser
  is evaluated gives a value that keeping the old bytes would not. The
  first slice refuses such a jump (`slice.goto-reinit`). The fix is for
  `initAgg` to zero only the bytes that no step stores. *Less defined than C17 (6.2.4p6, 6.8p3): kept out by* `slice.goto-reinit` (tests/intake/reject/goto-reinit.c).
* The decay of an array designated through an ambiguous pointer does not
  commit it (`Red.arrayDecay` checks the array with `Mem.Resolve`, which
  takes the object after the pointer, but leaves the memory unchanged).
  Given `int (*p)[2]` both one past one object and the start of an
  `int[2]` after it, `*p - 1` may still pick the end of the first
  object, although `*p` designates the second (6.5.3.2p4, 6.5.6p8). This
  is outside the compiler's slice (pointers to arrays are not slice
  types; the operand of a decay there is a variable or a member, which
  `Red.member` has committed). The fix is for `Red.arrayDecay` to commit
  an unresolved ambiguous pointer to the candidate `Mem.Resolve` actually
  resolves it to (`Resolve.amb`: the object after it), and to leave a
  pointer `Mem.norm` has already resolved (a candidate dead) as it is;
  not to commit by the extent it checks. <a id="c17-108"></a>*More defined than C17 (6.5.3.2p4, 6.5.6p8): forbids* committing an ambiguous pointer to the upper block at the decay of `*p` and then treating `*p - 1` as undefined. (The extent can be 0: a flexible
  array member, `decayExtent`; an array of length 0, or of fixed length
  of rows whose size nothing gives here), and committing by 0 commits
  nothing. It needs the compiler's proof to know
  that the operand of a decay in the slice is never an unresolved
  ambiguous pointer. It is also less defined: with adjacent exported
  arrays `a` and `b` and a foreign `int (*row(void))[2]` returning `&b`,
  `int *p = *row(); int *q = *row(); return p < q;` keeps the two fresh
  ambiguities `OfAbi.ptr` gives (each decay resolves its array to `b`
  but commits neither), so the comparison is undefined here
  (`Mem.SameObj`, restriction 3), where the decays designate `b`
  (6.3.2.1p3) and C17 gives false (6.5.8p5). *Less defined than C17
  (6.3.2.1p3, 6.5.8p5; TS 6010's user disambiguation): kept out by*
  `slice.type` (tests/intake/reject/ptr-to-array.c and matrix.c: no
  pointers to arrays or arrays of arrays).
* The initialisation of a structure, union or array of them by an
  initialiser list zeroes the whole object first (`Step.initAgg`, as the
  lowering does), the explicitly initialised members included. Reached
  again by a backward `goto` without its block being left, a list that
  reads the object (`struct o v = { .s = again ? v.s : seed };`) then
  reads zeros, where C17 6.2.4p6 keeps the members' previous values until
  their stores (6.7.9p19, p21 initialise only the omitted subobjects
  implicitly). The intake refuses the jump (`slice.goto-reinit`). The fix
  is to zero only the bytes no store step covers, in the semantics and
  the lowering. (A single expression for the whole object, `wholeInit`,
  is not zeroed first.) *Less defined than C17 (6.2.4p6): kept out by* `slice.goto-reinit` (tests/intake/reject/goto-reinit.c).
* The home of an external definition is a unit of the program
  (`ExtDefOK`), so the definition's type can only name the structures,
  unions and enumerations some unit's tables have. If two units declare
  `int f();`, each completes `struct S` with different members, and each
  calls `f` with a `struct S *`, the environment may define `f` with a
  pointer to a `struct S` it only declares, which is compatible with
  both (C17 6.2.7p1). Without a unit that only declares `struct S`, no
  home has that type, and the second call is undefined (`Step.callUB`)
  where C defines it. The converse holds too: the definitions the
  environment may choose depend on the units' tables. If the first call
  passes a pointer to a `struct S` its unit only declares, and a later
  one a pointer to a complete `struct S`, adding a unit that completes
  `struct S` with other members adds a definition (one C allows as
  well) that the first call may fix and under which the later call is
  undefined. The fix would
  give the environment a table of its own; it is refused as an obscure
  corner (two incompatible complete
  `struct S` in one program, passed to one external function).
  Programs the intake accepts rarely reach it: a structure or union
  passed or returned by value is complete at the call (6.5.2.2p4,
  6.7.6.3p4), so the caller's own unit is a home whose tables have the
  definition's type, and a call through a pointer to a structure is
  only left without a home if the program's units complete that tag in
  mutually incompatible ways. The residual case is exactly that: two
  or more calls of one external function, each passing (or receiving)
  a pointer to a `struct S` or `union S` that its unit completes
  differently from another caller's, with no unit in which `S` is only
  declared and no unit whose `S` is compatible with every caller's.
  Borrowing a unit's tables also borrows its type identities: within
  one unit, `Linked.CompatTy` relates an entry only to itself. So in a
  single unit declaring `void f(struct S *)` with a file-scope `struct
  S`, a call through a cast to a pointer to a function taking a
  block-scope `struct S` with the same tag and members is undefined,
  where a definition in another translation unit may be compatible with
  both (6.2.7p1). *Less defined than C17 (6.2.7p1, 6.3.2.3p8, 6.5.2.2p9): kept out by* `slice.function` for the `int f();` case (tests/intake/reject/unproto.c), and for the call through a cast by the intake's direct-call check (`slice.expr`; tests/intake/reject/fncast-blockstruct.c, passing a block-scope `struct S` object's address through the cast).
* Initialisation does not give a subobject its object's qualifiers: in
  `volatile struct o { struct a s; int n; } x = { .s = v, .n = 1 };`,
  the member `n` has volatile type (6.5.2.3p3), but `Step.initStore`
  and `Step.initZero` take the type `subobject` gives, its declared
  `int`. Its store or zeroing is then an ordinary write with no event
  (in its place among the steps), where the planned inherited-qualifier
  rule (docs/design/C17-PROFILE.md) makes it a volatile write in list
  order (6.7.9p19), as for a volatile scalar's initialisation: the model
  admits a trace without that event (docs/PROFILE.md records none yet
  for a volatile structure, so C17 alone, 6.7.3p7, does not require it). Against that rule it is not a refinement: the
  trace misses an event the rule requires, so it is an imprecision, which the
  intake keeps out of reach by refusing volatile structures (the typed
  blocks of docs/design/C17-PROFILE.md fix it for scalar members with a
  volatile store rule: PR 3 makes their stores and zeroing take the
  inherited qualifier, as volatile writes in list order; an
  inherited-volatile complex member keeps this plain write, enumerated
  and x87 `long double` members keep having no leaf rule, and volatile string and bit-field steps stay
  without a rule; an implicit zero step over a subtree containing such a
  leaf is zeroed by one plain write over it, without its volatile
  events (main's silent `Step.initZero` transitions are kept, and the
  fallback can supply one where main has none), its section 4.4). Only a string step (`Step.initString`) and a structure
  or union store (`Step.initStore`) inside a volatile object check
  `volAbove`, and they have no rule. The intake refuses volatile
  structures and unions, so no compiled program has such an
  initialiser. The fix for scalar members, in PR 3, is for `initStore`
  and `initZero` to take the inherited qualifier. *Less defined than the profile's planned inherited-qualifier rule (docs/design/C17-PROFILE.md, init-inherited-vol; C17 6.7.3p7 leaves what constitutes a volatile access implementation-defined, and docs/PROFILE.md records no event yet for a volatile structure's initialisation): kept out by* `slice.type` (tests/intake/reject/volatile.c, struct-volatile-member.c, volatile-struct-init.c; issue #289).
* A conversion from `void *` is not checked for alignment (`c17-4`).
  A pointer to `T` not aligned for `T` (an implementation-defined
  integer conversion, bytes, the environment or an unchecked conversion
  from `void *` make one) converted to a pointer to another non-`void`
  type and back is undefined at the conversion back, as in C17: the
  result is not correctly aligned for `T` (6.3.2.3p7), however aligned
  the intermediate pointer; through `void *` the model gives the equal
  pointer and is more defined (`c17-4`). A suitably aligned pointer's
  round trip is defined in both (in the model at a revealed or known
  address; an unrevealed one is `c17-129`'s case). The intake refuses a conversion from a
  pointer other than `void *` to a pointer type of a stricter alignment
  (#221, decision 72; `Slice.checkBackCast`: `(int *)(unsigned char
  *)p`), whatever the value, a conservative refusal for an aligned one
  (issue #361), while `(int *)(void *)(unsigned char *)p`, checked by no
  alignment, is in. The refusal is by `Slice.checkBackCast` (tests/lean/VoidPtrTests
  `voidptr_outside`, the `slice.conv` assertions on `(int *)(unsigned
  char *)p`). The alignment is approximated by `Ty.size`, in which a
  structure or union counts as 1: `(int *)p` of a `struct s { int a; }
  *p` is refused although the alignments are equal (C17 6.7.2.1p15
  makes it point to `a`), and a structure or union destination is
  judged by `Slice.checkCompCast`, which compares only the pointee types'
  alignments (the destination's `compAlign` from the unit's composite
  table, the source's `srcAlign`, an estimate falling back to 1 where
  `objAlign` has no layout), with `checkBackCast` applying
  independently: for a `struct S` of alignment above 1 (`struct S { int
  x; }`), `checkCompCast` refuses `(struct S *)(char *)sp` (which
  `checkBackCast` admits) also for a suitably aligned `sp`, whose round
  trip C17 6.3.2.3p7 defines (with `struct S { char x; }` both admit it), a conservative refusal of the intake (issue #361),
  apart from what the semantics does at a known address; for a
  misaligned `sp` the conversion back is undefined in C17 by 6.3.2.3p7,
  as in the model.
* The target lifting (`Target/X64/Open.lean`, docs/TARGET-SEMANTICS.md)
  carries these events (lanes G2 and G3): the `EnvOp.alloc`/`EnvOp.free`
  annotations and the silent environment step, the callee address of
  `Event.callIn`, the environment's operations with a call pending
  (`Event.envStep`), the ABI-width events, the I/O operations, and the
  operations of `exit` and `abort`. A callback whose parameters cannot
  be placed (`Step.callInUB`) has the ordinary `callIn` event at the
  target. The target produces no `EnvOp.output`/`EnvOp.input` of its own:
  they are the environment's listed operations, unconstrained there.
  The image's area (`EnvSpec.imageArea`, lane C4) is a field of the
  environment's specification: the target does not produce it. The main
  theorems assume an environment that keeps its allocations out of our
  image: their premise `∀ x, Open.footprint L st (ifaceOf
  Target.x86_64_linux units) x → E.imageArea x` (`ifaceOf T units` in the
  target-parametric `RefinesAt` and `SafeAt`) (the loaded image's footprint: the stack with the 16
  bytes below it, the `.text` hull, our pieces and the symbol table's
  objects), from which the composition gives `Bridge.ImageAreaOK`
  (`Main.imageAreaOK_of_footprint`).
* The startup bytes of an explicitly initialised object come from the
  frontend's flattened items alone, which give padding as zero (*The
  startup state*). For structures and unions that is more defined than
  C (padding unspecified, an unnamed bit-field indeterminate, 6.7.9p9);
  the compiler emits the same bytes, so it only restricts the compiler. <a id="c17-109"></a>*More defined than C17 (6.7.9p9, 6.7.9p10, 6.2.6.1p6): forbids* emitting other values for those bytes, or folding a character read of one to a value other than zero.
  A more precise semantics would make the bytes outside the frontend's
  defined-bit mask indeterminate; the mask is not in the AST
  (lean-c-frontend computes it for `--emit=data`, `Elab.definedMask`).
* The semantics follows GCC's reading of whether the default argument
  promotions apply to an atomic type (*Type compatibility*), under which
  `int f();` and `int f(_Atomic short x) { ... }` are incompatible. The
  frontend takes the other reading (`selfPromoting`), so `int f(); int
  f(_Atomic short);` is accepted in one unit and refused across two;
  aligning the frontend is
  https://github.com/kim-em/lean-c-frontend/issues/159. The intake
  refuses atomic parameters.
* Different from C17 for an atomic parameter of an old-style definition
  (queued with the `CallReady` case below; Codex rounds 12 and 13 on PR
  #205): the pinned frontend records such a parameter's incoming type
  unpromoted (`_Atomic unsigned char x`, `_Atomic enum c x`), where the
  argument has the promoted type (6.5.2.2p6). `CallReady` compares a
  call's argument with that type's non-atomic type, so
  `((void (*)())f)(1)` into `void f(x) _Atomic unsigned char x; {}` is
  undefined, and the callback rules (`Step.callIn`, `EnvViolation.callIn`)
  read a callback's argument at that type's width, so a correct 32-bit
  argument is the environment's violation and an 8-bit one is read. For
  an enumerated parameter `IntEnumCall` does not compare such an
  argument (*Enumerated types at the boundary*); the callback width is
  as for any other atomic type. The intake refuses `_Atomic`, so no
  compiled program meets it. *Less defined than C17 (6.5.2.2p6): kept out by* `profile.atomics` (tests/intake/reject/atomic-param-oldstyle.c) and `slice.function` (tests/intake/reject/knr.c).
* Less defined than C17 where the frontend gives one atomic structure
  type two alignments (https://github.com/kim-em/lean-c-frontend/issues/162):
  `typedef _Atomic struct S A;` before `struct S { int a, b; }` is
  completed records `A`'s alignment as 4, after it as 8, so with `union
  U { A x; }` the two units' `union U` have alignments 4 and 8.
  `CompMatch` asks for the same alignment (the layout is a requirement
  of the model), so the units do not link, and a `va_arg` read of a
  `union U *` from one in the other is undefined, though the types are
  compatible (6.2.7p1). The model
  does not paper over the frontend's layout: the fix is the frontend's.
  The intake refuses atomic types, so lean-cc does not reach this
  (DriverTests `link_compat_c17`). *Less defined than C17 (6.2.7p1): kept out by* `profile.atomics` (tests/intake/reject/atomic-struct.c, an atomic structure declared incomplete and completed later, refused during elaboration, before the slice check) and `slice.type` (`tests/lean/IntakeTests.lean`, the atomic types).
* Less defined than C17 for compatible structures of different layouts:
  `CompMatch` asks compatible structures and unions for one size,
  alignment and member offsets (a requirement of the model, *Type
  compatibility*), so `struct S { char tag; char data[]; }` (size 1) and
  the same with `char data[1]` (size 2) are not compatible here, though
  6.2.7p1 and 6.7.6.2p6 make them so. Declarations of one object or
  function with them do not link, a call between them is undefined
  (`Step.callUB`), and so is a `va_arg(ap, struct S *)` in one unit of a
  `struct S *` passed from the other (`VaArgOK`), although reading the
  pointer touches no pointee. No compiled program reaches it: the
  intake refuses a member access through a structure with a flexible
  array member (`tests/intake/reject/flexarray-compat.c`, the unit with
  `char data[]` of such a pair, `slice.member`) and has no `va_arg`;
  a unit that only passes or compares pointers to it is accepted, and
  the pair is then refused by the link check, as `C.Linked.WF` does not
  hold (DriverTests `link_compat_c17`). The layout requirement is to be
  revisited with the typed blocks and subobject provenance of the
  redesign (decisions 51 and 52). *Less defined than C17 (6.2.7p1, 6.7.6.2p6): kept out by* `slice.member` for a member selection (tests/intake/reject/flexarray-compat.c) and by the varargs refusals for `va_arg` (7.16.1.1; `slice.function` for a variadic definition, tests/intake/reject/variadic.c; `va_arg` itself by `slice.expr`, `ExprNode.forbidden?`, tests/intake/reject/va-arg.c); a unit that only passes pointers is accepted and the pair is unlinkable, which is no undefined behaviour (the link check, DriverTests `link_compat_c17`).
* More defined than C17 for members that differ only in an alignment
  specifier: `memberMatch` does not compare a member's recorded
  alignment, so `struct S { _Alignas(8) int x; long y; }` in an
  elaborated unit and the same without the specifier (both of size 16
  and alignment 8) are compatible here, where 6.2.7p1 makes them incompatible (and
  a program declaring an object with both, undefined, 6.2.7p2). This is
  sound: the offsets, the bit-field data and each structure or union's
  size and alignment are still compared, so the two declarations
  describe the same bytes, and every access agrees. <a id="c17-110"></a>*More defined than C17 (6.2.7p1, p2): forbids* treating a program that declares an object with both types as unreachable (no compilation by the driver pays it: it refuses alignment specifiers on members). It is also out of
  reach of the driver, which refuses alignment specifiers on members of
  structures and unions before elaboration (`alignedMemberRejections`,
  DriverTests `aligned_member_at`); a caller with elaborated units of its
  own gets the more defined reading (whose cost is the one above; matching layouts make the execution possible, they do not restore C17's incompatibility).
* Enumerated types across units must have the same compatible integer
  type (*Type compatibility*), so some valid multi-unit programs do not
  link. The same comparison checks calls to the environment across the
  caller's and the definition's home tables (`ExtTypeOK`), so there too a
  union's members may be listed in any order, and enumerated types must
  agree on their compatible integer type.
* A call whose callee has a parameter of type `nullptr_t`, and a call to
  the environment with a `nullptr_t` argument, is undefined
  (`Step.callUB`: the type has no parameter binding, `BindParams`, nor
  an ABI value, `ToAbi`), where C defines it. Results are the same in
  both directions: an external function returning `nullptr_t` has no
  ABI result (`OfAbiRet`), so any return from it, even a conforming null
  one, is the environment's violation (`Step.envBad`), and a function of
  the units returning one to the environment is undefined
  (`Step.retOutUB`: no `ToAbiRet`). The intake refuses the type, so no
  compiled program meets it. *Less defined than C23 (7.21.2; `nullptr_t` is C23's): kept out by* `slice.type` (tests/lean/IntakeTests.lean, the `nullptr_t` guards; the parameter and result guards check the signature check's own message, by role).
* Calls with enum parameters are outside the domain until enum objects
  get an `accessOf`: a call into a definition with a parameter of
  enumerated type, by the units (`IntEnumCall` in `CallUBGuard`: one
  that could be valid, each enumerated type counted as its compatible
  integer type), has no step, where C defines it (6.9.1p10), as
  `BindParams` cannot store the argument; one by the environment is not
  covered (`DefCovered`) and is its violation, `callInUncovered`.
  Enumerated values themselves cross the boundary (*Enumerated types at
  the boundary*). The intake refuses enumerated types, so no compiled
  program meets it; the follow-up that gives enumerated objects their
  rules lifts it (*Small constructs*).
* A floating-point operation in the scope of `#pragma STDC FENV_ACCESS
  ON` (its `fenvAccess` flag) is evaluated in the default environment,
  rounding to nearest with no flags, as outside it (`Red.farith` and the
  conversions ignore the flag), where C17 7.6.1 lets the program change
  the rounding mode and test the flags there. Reaching the pragma
  statement itself is stuck (`pragmaNoop`), but its scope is lexical: a
  `goto` past it, or a pragma at file scope, which is no statement,
  reaches flagged operations without it. The intake refuses every
  flagged operation (`slice.fenv`), so no compiled program meets it; a
  model of the floating-point environment (docs/PROFILE.md) lifts it. *Less defined than C17 (7.6.1): kept out by* `slice.fenv` for a flagged operation (tests/lean/IntakeTests.lean, the source guard `#pragma STDC FENV_ACCESS ON` with `x > 1.0`; `fenv_rejected` checks a hand-built flagged node) and, with floats, for the file-scope pragma itself, in any state (`fenvPragmas`; the `!x` guards, since the frontend does not flag an implicit truth test); a floating builtin such as `__builtin_sqrt` in its scope is refused by the builtin's own gate (`slice.expr`, which `Slice.checkExpr` returns before checking the builtin's type or operand; a `double` declaration or enclosing expression can add its own `slice.type` outside the floats slice), not by `slice.fenv`.
* The decidable slice predicate of the theorems (`InSlice`) lives with
  the compiler; the semantics does not depend on it. It holds of the
  unit the intake returns (`Slice.intake`): the elaborated unit without
  the definitions of system headers with internal linkage that nothing
  else in the unit refers to and that have no symbol attribute (a `used`
  one, which GCC emits all the same, or one in a `section`, which may be
  reached through it, is kept, and refused: `Slice.prune`; lean-c-frontend's
  `<math.h>` defines `static inline` helpers on `float` and `double`).
  That unit is also the one compiled, so the theorems' domain and the
  compiled unit are the same program.
* **GNU range designators whose value has no side effects**
  (`[lo ... hi] = x`): a store per element, each with the same value
  expression. A compound literal evaluates it once and holds the value
  for each element (`Red.litHold`), as GCC does. A declared object's
  stores each evaluate it again, in step order: a sibling store laid out
  between two of them (`struct P a[2] = {[0 ... 1].x = i, [0].y = ++i};`,
  `a[0].y` between `a[0].x` and `a[1].x`) is evaluated between the two
  reads, a result GCC's single evaluation excludes, which can lead to
  undefined behaviour the program does not have under GCC (`1 / (a[0].x
  == a[1].x)`). The intake refuses such a declaration (`slice.range`,
  `Slice.checkReplicated`): two stores of one initialiser whose values
  have the same byte offset in the preprocessed text (the frontend's
  replication of a range value; distinct expressions differ in it even
  where `#line` repeats a file, line and column, and two positions the
  frontend made up, offset 0, are conservatively taken as one) are
  refused unless the value is built so that it can read no object and
  have no side effect (`Slice.Expr.readsNothing`: constants, addresses,
  the byte swap and bit counts, and operators over them, so that every
  evaluation gives the same value; a syntactic check, so `0 && i` is
  refused too). A constant range value stays in the slice. Lifting that
  refusal needs the declared-object follow-up of the initialiser-order
  change (the value evaluated once and held for the range's stores, as
  for a compound literal). *Less defined than GNU C (C17 6.7.9p23 makes
  the initializer expressions' evaluations indeterminately sequenced,
  and 6.7.9p19 orders the initialisation in list order; the
  evaluate-once rule of `[lo ... hi]` is GNU's range designators'): kept out by* `slice.range` (tests/intake/reject/range-seed.c, a witness the current steps still tell apart: `int a[3] = {[0] = seed(a + 1), [1 ... 2] = *p + 1};`, with `int *p = &z` initially and `seed(q)` setting `p = q` and `*q = 1`, where the first range store changes what the second evaluation reads (`a[2] == 3`), and a single evaluation gives `a[2] == 2` (seed first, GCC 11.5's order) or 1, in either order C17 6.7.9p23 allows; range-read.c and range-read-member.c, refusal tests of the replicated reads with no temporary, whose own example the frontend's grouping of the reads before `++i` no longer separates; range.c, the generated range temporary).
* A static object's bit-field initialised from a floating constant out
  of the field's range (`struct { int a:3; } s = { 8.0 };`, undefined
  by 6.3.1.4p1) has the frontend's flattened bytes, which convert to
  the declared type first and then reduce to the width (here 0; GCC
  warns and emits 3): the startup state takes the frontend's items
  (*The startup state*), so this is more defined than C. The intake
  refuses bit-field accesses, but not this initialiser: the frontend
  folds it into bytes before `Slice.checkStaticInit` sees it, and
  `Slice.memberOk` allows the member, so `lean-cc` accepts
  `struct { int a:3; } s = { 8.0 };` (and a union of it with an
  `unsigned char raw` member read by `return u.raw;`). The folded bytes
  thus reach an accepted program, whose compiled image holds them: the
  compiled code agrees with the semantics, both more defined than C. <a id="c17-111"></a>*More defined than C17 (6.3.1.4p1): forbids* exploiting the initialiser's undefined behaviour to discard the execution, or emitting a byte other than the frontend's folded one.
* A bit-field designator does not commit an ambiguous pointer (one past
  one object and the start of the next): the choice is made at the
  access (`m.commit p true` in the bit-field rules), not at designation
  as `Red.member` does. In `p->a = f(p)`, `f` may compute `p - 1` and
  produce events before the store finds the choice incompatible and is
  undefined. The operands are unsequenced (6.5.16p3), so C17 has
  schedules that differ in when the pointer is committed: committed at
  the designator, before `f` runs, `f`'s `p - 1` is then the undefined
  use, so `f`'s events before the subtraction happen and those after it
  need not; committed at the access, as here, `f` may run whole. The
  model has only the second, so it is more defined than C. <a id="c17-112"></a>*More defined than C17 (TS 6010, 6.5.2.3, 6.5.16p3): forbids* committing the ambiguous pointer at the designator, before `f(p)` runs: `Red.member` commits at designation, so a designator-first schedule chooses the block then, and `f`'s `p - 1` becomes the undefined use, after `f`'s earlier events; the model's later commitment lets `f`'s subtraction choose the other block, so the cost is the earlier commitment, not an earlier undefined behaviour (the intake refuses bit-field accesses, so no compiled program meets it). Committing at designation needs a step of the
  designator of its own.
* No assignment checks C17 6.5.16.1p3 (a value read from an object
  that overlaps the one stored, other than exactly and with a compatible
  type, is undefined): `u.narrow = u.wide`, of two overlapping
  bit-fields of a union, or `u.s = u.i` of a `short` and an `int`, are
  defined, the stored value being the one read; more defined than C. <a id="c17-113"></a>*More defined than C17 (6.5.16.1p3): forbids* assuming that the source and destination of a bit-field or member assignment do not overlap inexactly, or overlap exactly only with compatible types (an initialised `unsigned int n:3` assigned to an overlapping `signed int i:3` of the same union has a step under `Red.bfAssign`).
  The compiled code, which reads before it stores, gives that value. So
  is `u.a = u.b++` with `unsigned a:3; unsigned b:1;` of a union, whose
  increment of `b` does not clash with the store to `a` (distinct
  members, *Bit-fields*; `union_bf_assign_incdec_defined`): `a` takes
  `b`'s old value, stored after the increment, as the semantics orders
  them (*Overlapping members of a union*).
* **Character accesses to a bit-field's bytes.** A character access to a
  byte holding a bit-field does not conflict with an unsequenced access
  to the field, in either direction (*Bit-fields*, *Unsequenced
  accesses*): `(s.a = 1) + *(unsigned char *)&s`, `(s.a = 1) +
  (*(unsigned char *)&s = 2)`, `s.a = (*(unsigned char *)&s = 2)`,
  `*(unsigned char *)&s = s.a++` and `((unsigned char *)&s)[s.a++ - 1]`
  are defined (`bit_char_defined`, `bf_byte_store_defined`,
  `load_byte_bf_defined`), as is a compound literal's field
  initialisation against a character read of its byte
  (`lit_bf_full_byte_char_defined`). When the character lvalue is the
  representation of the structure, C17 makes these undefined (6.5p2), so
  this is more defined than C, in the safe direction. <a id="c17-114"></a>*More defined than C17 (6.5p2): forbids* treating such an unsequenced character access as undefined (or the execution as unreachable), and reordering the field's read-modify-write past the character access so that the result is none of the semantics' orders (a character store lost on the write-back). The semantics
  cannot tell such a view from an access to a declared character member
  through a pointer (`unsigned char *q = &u.c; (u.a = 1) + *q`, which
  C17 defines, `union_member_ptr_defined`), and takes the defined side
  for both rather than add a spurious undefined behaviour. The result is
  that of one of the semantics' orders of the two accesses. *Compiler
  obligation:* the compiled code must perform the bit-field's
  read-modify-write and the character access each as a whole, in an
  order the semantics' reduction rules allow, as far as the program can
  observe: either, where both
  operands can step first; the semantics' fixed order where its rules
  fix one, which C17 may not (`*(unsigned char *)&s = s.a++` commits
  the increment, `Red.bfIncDec`, before the store, so with `a` one in
  the low bits the byte ends at the stored old value, 1, never 2).
  Instructions may interleave when no result changes (a character read
  between the load and the store of the read-modify-write sees the byte
  as before it). The optimisation this forbids is reordering a
  bit-field read-modify-write past a character access to the same byte
  so that the result is none of those: a character store between its
  load and its store, lost on the write-back, or an access moved against
  the sequencing, as a compiler relying on 6.5p2 for a character view of
  the object might
  (*Bit-fields*, *Storing*). This is revisited when pointer values carry
  the designated subobject (decision 52).
* An indeterminate value copied into a bit-field (`Red.bfAssignIndet`,
  `Step.initBFIndet`, `Red.litBFIndet`) gives the field an arbitrary determinate value of
  its width, where C leaves it indeterminate: more defined than C, as
  for the neighbouring bits below. <a id="c17-115"></a>*More defined than C17 (6.2.4p6, 6.7.9p10): forbids* giving the field different values at different uses: the model fixes its bits at the copy, where C17 leaves it indeterminate (an unspecified value at each use, or undefined to use where 6.3.2.1p2 applies); PR 4's per-bit determinacy (docs/design/C17-PROFILE.md, section 6) keeps the choice, and retiring it is a later PR of its own (section 9 there, the retirement obligation).
* A bit-field store into indeterminate bytes gives the other bits of
  those bytes arbitrary determinate values (`fillIndet`; *Bit-fields*,
  *Model choice (indeterminate neighbours)*). After a `goto` past the
  declaration of `struct S s;`, a store to `s.a` makes `s.b` in the same
  byte determinate, so branching on `s.b` is defined, more defined than
  C. <a id="c17-116"></a>*More defined than C17 (6.2.4p6, 6.7.9p10): forbids* giving the never-written neighbour different values at different uses, or, where 6.3.2.1p2 applies, treating a branch on it as undefined. PR 4's per-bit determinacy keeps this; retiring it, which lets uses differ and makes such a branch undefined only where 6.3.2.1p2 applies, is a later PR (docs/design/C17-PROFILE.md, section 9).
* Bit-field accesses are value-level about indeterminacy, where the byte
  model would keep more. A read of a partly initialised field is wholly
  indeterminate (`bfVal` gives `undef`, not a `mixed` value): copying a
  full-width `unsigned a:32` whose low byte alone was written through a
  character pointer (`unsigned copy = s.a;`) leaves every byte of `copy`
  indeterminate, where a copy of an ordinary `unsigned` keeps the
  initialised byte. And copying a `mixed` value into a field
  (`Red.bfAssignIndet`, `Step.initBFIndet`) stores arbitrary bits, even
  those whose source bytes are known (`u` with only its low byte 42,
  assigned to `unsigned a:8`, may store any byte). C17 makes both values
  wholly indeterminate, so neither is undefined where C is not. PR 4's
  per-bit determinacy keeps this, and a later narrowing PR can make a
  read or store case precise only where each outcome it drops is one
  C17 excludes (docs/design/C17-PROFILE.md, section 6).
* **Variable length arrays** (*Variable length arrays and `alloca`*)
  are more defined than C17 in these places. An array type with a
  variable length is compatible with any array type of compatible
  elements, whatever the evaluated lengths (6.7.6.2p6 makes a mismatch
  undefined in a context that needs the types compatible): a call or an
  assignment between `int (*)[n]` and `int (*)[2]` with `n = 3` is not
  checked, nor between two variable lengths, nor a pointer comparison
  (`p == &a` for `int (*p)[n]` with `n = 2` and `int a[3]`: the frontend
  converts `&a` to the type of `p`, a `.pointerToPointer` conversion
  whose operand keeps `&a` and its type `int (*)[3]`, and `Red.ptrEq`
  compares the converted values without asking the operand's type, so
  it gives equal, where 6.5.9p2 and 6.7.6.2p6 make the comparison
  undefined; the check needs no frontend change, only a rule that asks
  the conversion's operand type, which the semantics does not have yet),
  nor a conditional operator whose arms the frontend converts to a
  common pointer type (`c ? p : &a` with `n = 2` and `int a[3]`: 6.5.15p3
  asks compatible pointed-to types, and 6.7.6.2p6 makes the unequal
  evaluated bounds undefined whichever arm is chosen; here the
  conversion of `&a` is not checked, as for the comparison), nor a
  conditional whose composite type needs a bound that is not evaluated
  (`0 ? (int (*)[n])a : a` for `int a[2][n]`: the unchosen arm's cast
  sets a fresh bound that `Red.condL` skips, and 6.2.7p3 makes forming
  the composite type from a VLA whose size expression is not evaluated
  undefined; here it is defined). A subtraction is checked (`SameVmSize`, `SameShape`:
  `vmPtrDiff` asks the two pointee types' evaluated lengths to agree in
  every dimension where both are known, so `int (*)[n][m]` with `n = 3`
  and `m = 4` and `int (*)[2][6]`, of one size, differ too
  (`vm_ptr_diff_same_size_shape_ub`), while `int (*)[m]` and `int
  (*)[k]` with distinct bounds both holding 4 agree
  (`vm_ptr_diff_equal_bounds`), and so do lengths
  behind pointers in the pointee, as in `int (*(*)[m])[n]` with `n = 3`
  and `int (*(*)[m])[4]`, pointers to arrays of `m` pointers to rows,
  and lengths behind `_Atomic` types and function return types;
  `vm_ptr_diff_bounds_mismatch_ub`, `vm_ptr_diff_shape_mismatch_ub`,
  `vla_shape_inner_mismatch`, `vla_shape_pointer_mismatch`,
  `vla_shape_atomic_function_mismatch`). Lengths in function parameter
  types are not compared: there too the semantics is more defined than
  C (6.7.6.2p6, 6.7.6.3p15), with the same intake refusal. Only the
  frontend's `vmPtrDiff` node is checked: a subtraction of pointers
  whose pointee has a fixed size, with variable lengths only behind
  pointers in it (`int (*(*)[2])[n]`, whose stride is the fixed size of
  two pointers), is the ordinary `ptrDiff`, and the lengths behind the
  pointers are not compared there: there the semantics is more defined
  than C (6.7.6.2p6). The intake refuses such a subtraction for itself
  (*Intake refusals for VLAs*); checking it needs a premise on
  `Red.ptrDiff`, which the lowering proofs use (a queued follow-up).
  Pointer arithmetic and
  subtraction are bounded by the whole VLA object, not by the subarray
  the operand points into (6.5.6p8, p9: in `int a[2][2][n]`,
  `a[0] + 3` and `a[1] - a[0]` on `int (*)[n]` pointers are defined
  here), and so is the decay of a row designator: `*p` for `int (*p)[n]
  = a[0] + 2` is one past the inner array, which 6.5.6p8 forbids
  dereferencing, but decays here, as a row fits at that offset in the
  block. This is the same whole-object bounding as for the subobjects of
  structures and character views (*Pointer operations*); a model choice.
  It holds for a flexible array member too: for `struct S { int tag; int
  data[]; } s = {5};`, `s.data` decays (it asks no size, *Intake refusals for VLAs*), and `s.data[-1]` reads `s.tag` here, undefined in C
  (6.5.6p8, 6.7.2.1p18); so does an access to the structure's tail
  padding through the decayed member (`*(int *)s.rows = 7` for `struct
  S { long tag; char c; int rows[][3]; } s;`, `rows` at offset 12 of 16
  bytes, where no row fits: defined here, undefined in C, 6.7.2.1p18);
  the intake refuses such structures (`StructsTests`, the flexible-member
  reject tests).
  Conversely, an array of unknown length of rows of size 0 (`int
  (*p)[][0] = &a` for GNU's `int a[1][0]`) asks one byte at its decay,
  so that a designator one past an object does not decay; `*p` there,
  designating the zero-byte `a` at its start, has no step either, as the
  two are the same address of a block with no bytes. Less defined than
  GCC's extension, which C17 does not have (6.7.6.2p1 asks a positive
  length); the intake refuses arrays of arrays.
  The size expression of a parameter's outermost dimension (`int a[n]`,
  adjusted to `int *`) is not checked positive, and the frontend
  evaluates it only if it has side effects. A `static` in that
  dimension (`int a[static n][n]`) is not checked either: 6.7.6.3p7
  requires the argument to give access to at least `n` elements, and a
  call with fewer is undefined even if the body does not use them, but
  the adjustment drops the requirement (as it does for fixed lengths).
  The size expressions of one full declarator (`int a[n++][n++]`) are
  evaluated as sequenced statements, each settled before the next, and
  those of one type name (`sizeof(int[n++][n++])`) as nested
  `vlaBoundExpr`s, each `rest` (a cast's operand too) sequenced after
  its `size`, while C17 has a sequence point only at the end of the full declarator
  (6.7.6p3), so two conflicting side effects in it are undefined in C
  and defined here. The fixed order (GCC's: innermost dimension first)
  also loses traces C allows: in `int a[f()][g()];` with positive results
  and distinct observable events, C17 does not order the two calls
  (they are unsequenced, and each call is indeterminately sequenced with
  the other's evaluation), so either event may come first, while here
  only `g`'s first is a trace. This admits fewer behaviours than C, so
  the compiler is held to GCC's order; it is a model choice, separate
  from the extra defined behaviour above. Likewise the `(void)` comma before a `sizeof`
  operand of VLA type settles its side effects, so `i = sizeof a[i++]`
  is defined here and undefined in C (6.5p2); both are model choices,
  more defined than C. The size expression of an inline VLA type name
  (`vlaBoundExpr`) is an ordinary operand, so its accesses are in the
  conflict check (`sizeof(int[i++]) + i` is undefined, as in C,
  `vla_bound_expr_unseq_ub`) and its evaluation interleaves with its
  siblings' as C17 allows (6.5p3). A checked conversion (`Conv.ptrToPtr` not from
  `void *` and not adding only qualifiers; an identity cast, `Conv.castPtr`,
  checks none) to a pointer to a VLA type checks
  the alignment of the innermost element (`ptrAlign`, `rowAlign`;
  `vm_ptr_conv_misaligned_ub`), of the slice, in the frontend's layout
  (`long double`), or a structure, union or enumeration from the unit's
  tables, as for a pointer to one of fixed size (*Structures and
  unions*, *Alignment checks*; SemTestsConvAlign `vla_struct_conv_ub`,
  `vla_union_conv_ub`, `vla_enum_conv_ub`: for a `struct S { int x; }
  a[2]` and an `n > 0`, 6.7.6.2p5, `(struct S (*)[n])((char *)&a + 1)` is
  undefined at the conversion, as C17 6.3.2.3p7 makes it).
  A conversion from `void *` is never checked (the value may be a pointer
  of the destination type converted to `void *`, 6.3.2.3p1; an access
  through the result is still checked). An `aligned` attribute on a typedef (a
  GCC extension: `typedef int Elem[8] __attribute__((aligned(32)));
  typedef Elem Row[n];`, whose `_Alignof(Row)` the frontend gives as 32)
  is kept by the frontend on the type (`Quals.align`,
  `frontend_aligned_row`), and the VLA checks ask it at every depth: at a
  conversion to `Row *` (`ptrAlign`, `rowAlign`) and at a decay
  (`rowAlign`, `decayExtent`; `vm_ptr_align_typedef`), members included. A conversion to a
  pointer to a type of fixed size asks the type's `Quals.align` too
  (`typedef int A __attribute__((aligned(16)));`: the checked `(A *)p` for
  a `char *p` asks 16, so neither 4 nor 8 does; from a `void *p` it asks
  nothing; issue #418, SemTestsConvAlign
  `aligned_typedef_conv_ub`, `aligned_typedef_void_ok`).
  Packed and under-aligned members are refused (*Intake refusals for
  VLAs*). A VLA designator's decay asks its
  exact size from the saved bounds (`decayExtent`, `vlaExact`;
  `vla_decay_exact_extent`, `vla_decay_short_no_step`), and an array of
  unknown length of VLA rows (`Row (*p)[]` for `typedef int Row[n]`)
  asks one row's exact size (`vla_decay_incomplete_rows`). When no size
  is known (a length `[*]` in a callee's parameter type) it falls back
  on `arrayExtent`: one row (`rowSize`: 8
  bytes for `int[n][2]`, in the frontend's layout for elements the slice
  has no values of, `vla_ld_rows_extent`, `vla_enum_rows_extent`), and
  for an array of fixed length whose rows have a run-time length
  (`int[2][n]`) one byte, at the innermost element's alignment: enough
  to make a designator one past the end of the object undefined
  (`vla_rows_one_past_no_step`), not its whole size. Rows of fixed
  length are asked in full (`int[2][3]` asks 24 bytes,
  `fixed_rows_extent`). Every decay of an array of unknown length asks at
  least one byte, also for rows of size 0 (`int[][0]`, a GNU extension,
  `incomplete_zero_rows_extent`). A flexible array member (6.7.2.1p18;
  outside the slice, *Structures and unions*) asks no size at its decay
  (`flex_member_decay_extent`): with no room for a row it behaves as if
  it had one element, so `int (*p)[3] = s.data;` is defined for `struct S
  { long tag; char flag; int data[][3]; }`. The decay knows it from the
  operand, a member of incomplete array type, which only a flexible
  array member can be (6.7.2.1p3), also through `*&` (`*(&s.data)`,
  6.5.3.2p3; `derefAddr`, `flex_member_decay_deref_addr`), and through
  an address that is a comma expression's value, through any chain of
  right operands (`*((void)0, &s.data)`, `*((void)0, ((void)0,
  &s.data))`, 6.5.17p2; `addrTarget`, `flex_member_decay_comma_addr`).
* Atomics (*Atomics*): the operators on `_Atomic` objects are sequenced
  like the generic functions, which is more defined than C17 6.5p2; the
  atomic versions of structures, unions and (on the baseline target)
  `long double`, and the volatile read-modify-writes, exchanges and
  compare-exchanges, are outside. The `libatomic` calls (non-lock-free
  objects, non-constant orders) are of two kinds. Those with evaluable
  arguments (a load, the generic buffer builtins with a runtime order or a
  buffer of another type) reach the environment
  as external calls and are constrained only by the contract the
  environment specification gives them (`Contract.any` by default), since
  no contract states `libatomic`'s behaviour. Those that pass a value
  through a compound literal (`__atomic_store_n`, `__atomic_exchange_n`,
  `__atomic_compare_exchange_n`) evaluate the literal first, then are
  the same (*Lock-freedom*). The memory model is milestone 10.
* **GCC's buffer forms have no rule (frontend fixed, semantics owed).**
  The frontend before lean-c-frontend 1c6036c lowered `__atomic_load(&x,
  &out, 0)` as `out = load(x)`, a typed load, which differs from GCC's
  byte copy where the bytes are no value of the type: a pointer buffer
  whose bytes do not encode one whole pointer (integer bytes spelling an
  address, or fragments of two pointers) lost their provenance, and a
  `_Bool` byte 2 was undefined to load (6.2.6.1p4–5); a whole pointer
  (`int *x = &a` into a matching `int *out`) kept it (`Decode.ptrWhole`). The
  buffer forms are now nodes of their own (`buffer`,
  kim-em/lean-c-frontend#154,
  `SemTestsAtomicsFrontend.frontend_buffer_forms`), with no rule yet
  (*Buffer and write-back forms*): a program reaching one is stuck. Their
  rules should copy bytes, as the failed compare-exchange's write-back
  does (`Mem.CasWriteBack`, `cas_ptr_writeback_bytes`). A
  matching-buffer `atomic_load` (and store, exchange and
  compare-exchange) through GCC's `<stdatomic.h>` on a lock-free object,
  with a constant order and a non-volatile buffer (the cases that
  elaborate to `buffer = true`), is
  now stuck, less defined than C17 (7.17.7.1 to 7.17.7.4). Of these,
  main's value-form rules stepped a load or store that `atomicAccessOf`
  admits and an exchange or compare-exchange that `atomicAccessNV`
  admits, so only those are newly stuck; a
  volatile object's exchange or compare-exchange, and a lock-free
  structure or union, were stuck on main too. A coverage restriction
  (stuck, outside decision 72), refused by `profile.atomics`
  (tests/intake/reject/atomic-buffer.c, GCC's `_Bool` buffer load) and
  `slice.atomic` (`tests/lean/IntakeTests.lean`, the `__atomic_load(&x,
  &out, 0)` guard), so none of this reaches the compiler.
* **Spurious undefined behaviour through `<stdatomic.h>`'s statement
  expressions.** GCC 11's `atomic_load` and the other generic functions
  with a pointer argument are statement expressions around the atomic
  node, and a statement expression's value is not sequenced as a call's
  return (`Step.stmtExprVal` fills it by `Plug`), so `i += (i = 1, ({
  __atomic_load_n(&x, 5); }))`, a statement expression around the value
  form, is undefined here. Through the pinned header, `atomic_load(&x)`
  on a lock-free object with a constant order elaborates to the buffer
  form (`atomicLoad ... true`), which has no rule (the entry above), so
  `i += (i = 1, atomic_load(&x))` is stuck before the conflict; the
  header's expansion keeps the statement expression all the same, and
  the conflict is the one a rule for the buffer form would meet. Three rules meet here. ISO C:
  the generic function as an actual call defines it (6.5.2.2p10), and
  7.17.1 and 7.1.4p1 let it be a macro, which may omit the call's
  sequence points or keep them (by expanding to a call of a helper), so
  ISO C leaves the outcome to the implementation's expansion. GNU C:
  GCC's expansion is a statement expression, whose evaluation GCC's
  manual says is not interleaved with the rest of the expression "as
  with a function call" (*Statement Exprs*, docs/SOURCES.md), and the
  semantics already delays the compound's read past its start
  (`Step.stmtExprS`, `RExpr.rmwOpen`). That the compound assignment is
  then a single evaluation relative to it, as C17 6.5.16.2p3 says of an
  indeterminately sequenced call, is the profile's reading of that rule,
  not a GCC guarantee (GCC 11.5's code for the fixture has that order).
  The model: no statement expression settles the enclosing expression's
  earlier writes as a call does (no `byCall` marking, `PlugRet`): the
  comma settles `i = 1` for the compound's store (`WriteClash`), but
  not as a call, so it conflicts with the compound's read
  (`CompoundNoConflict`), and the step fails. The node written directly is sequenced as a
  call (*Sequencing* under *Atomics*). *Less defined than the project's
  GNU sequencing convention for statement expressions (the reading of
  GCC's rule above, observed in GCC 11.5), for a statement expression around a
  value-form node (C17 6.5.16.2p3, 5.1.2.3p3 for the sequencing; 7.17.1,
  7.1.4p1 for the macro): kept out by* `slice.expr` (statement
  expressions are refused, and intake does not look inside one;
  tests/lean/IntakeTests.lean, the `__atomic_load_n` statement-expression
  guard), and in the driver by
  `profile.atomics` (tests/intake/reject/atomic-stmtexpr-value.c). The
  header's own expansion (tests/intake/reject/atomic-macro.c) reaches the
  buffer form and is stuck: a coverage restriction, outside decision 72,
  refused by the same `profile.atomics` (the harness checks the id in
  the fixture's own file, where the expansion of `atomic_load` is the
  only atomic form).
* **Spurious undefined behaviour for atomic structure or union
  parameters.** A definition with a parameter of atomic structure or
  union type (`int g(_Atomic(struct S) arg)`) has no binding rule: the
  atomic type has no size (`objSize`, `atomicScalarOk`), so neither
  `BindParams.cons` nor `consAgg` binds it. Its argument is read through
  `_Atomic` as a structure (`OfAbiList` of `CType.nonAtomic`, the
  structure ABI), so a direct call with a valid argument is
  `Step.callUB`, even if `g` never reads `arg`, where C defines the call.
  A callback into `g` is not covered (`DefCovered`: the parameter is no
  scalar), so it is the environment's violation, `callInUncovered`. The intake refuses atomics, so
  this does not reach the compiler: such a parameter is refused in a
  definition and in a called external declaration (`slice.type`,
  pinned in `tests/lean/IntakeTests.lean`). A return of atomic
  structure type is the same: `Step.retOutUB` checks the padding layout
  (`AggsLaidOut`) on the declared type, vacuously for the atomic
  wrapper, while `ToAbiRet` encodes the structure (`CType.nonAtomic`),
  so returning such a structure with an unsupported layout to the
  environment is undefined, where the same return without `_Atomic` is
  outside the domain. The intake refuses `_Atomic(struct S) f(void)`
  too (pinned in the same file). The fix is an exclusion like
  `VolAggParams` for these parameters (out of the domain, not undefined),
  or a size and binding for atomic aggregates. *Less defined than C17 (7.17, 6.2.5p27): kept out by* `slice.type` for atomic aggregate parameters and results (the signature guards of `tests/lean/IntakeTests.lean`, `_Atomic(struct S)` as a parameter of a definition and of a called declaration, and as a result; the called declaration's and the result's are checked by the signature check's own message, by role), and by `profile.atomics` before any of them reaches the slice (the same `_Atomic` refusal; tests/intake/reject/atomic-struct.c, an object).
* **Unlabelled atomic undefined behaviour (owed to milestone 10).**
  `Step.atomicUB`, `Step.atomicVolUB` and `Step.atomicUBSome` step to
  `.wrong` with no label: they do not record which access of the
  operation is undefined, nor whether it is undefined from the access
  itself (dead, out of bounds, misaligned, read-only, a forbidden order)
  or from the value read (an indeterminate value, an arithmetic result,
  a result with no conversion back). `Step.atomicUB` is negative (an
  `AtomicRedex` with no `AtomicStep`, also once more addresses are
  revealed), so it has no access to name. With one thread the label
  is not needed, since the value read is the memory's. The memory model
  needs it to check a value-dependent UB against the history entry it
  chose, because another thread's write may supply a value that makes
  the operation defined. Milestone 10 will replace the negative rule with
  positive undefined cases, one per access and kind, each labelled like
  `AtomicAcc` with no default (concurrency design, R12).
* No proofs about the semantics yet (progress, the interpreter soundness
  and adequacy results of PLAN.md).

## Validation

`VerifiedCC/C/SemTests.lean` checks the key rules from the definitions
only, and `scripts/mutation-check.sh` checks that each of its tests
rejects a deliberate bug (`docs/design/MUTATIONS.md`, *Milestone 3, C
semantics*): integer overflow, wrap-around, `INT_MIN / -1`, shift
widths, the arithmetic right shift, signed conversion; unsequenced
conflicts and their absence for two reads, `i = i++`; alignment in both
directions; read-only stores; `_Bool` representations; pointer-to-integer
range; relational comparison across objects; branching on indeterminate
values; environment allocation and freeing; contracts restricting
returns; callbacks only to shared functions; symbol resolution; linking
making calls internal; array layout. `VerifiedCC/C/SemTestsR1.lean`
covers the first review of the semantics (*PR 10 review 1, C semantics*
in `docs/design/MUTATIONS.md`): sequence points inside operands, `++`/`--`
on an operand with a side effect, type compatibility, internal calls
entering the callee, unused declarations, linking at open startup, the
type of external calls, function pointers from the environment, bounds of
static addresses and of pointer arithmetic, character views of arrays,
alignment at conversions, falling off a non-`void` function, dangling
arguments, initialiser order, the environment's static storage, and
returning from `main` through `exit`. `VerifiedCC/C/SemTestsR2.lean`
covers the second review (*PR 10 review 2, C semantics*): sequence
points of short-circuited `&&` and `||`, the read of compound
assignment, the event of a callback that is undefined, typed static
initialisers, indirection before array decay, K&R parameters on entry
and against prototypes, external calls against the definition's type,
callbacks into K&R definitions, out-of-range placements at
pointer-to-integer conversions, the size of external incomplete arrays,
unresolved internal-linkage references, impossible reads, contracts and
divergence, and contracts and observable I/O.
`VerifiedCC/C/SemTestsConvAlign.lean` covers the alignment a checked
pointer conversion asks (issue #418; *Issue #418* in
`docs/design/MUTATIONS.md`): structures (one GNU-aligned), unions,
arrays of structures at fixed, unknown and run-time lengths, two
enumerations with different compatible integer types (6.7.2.2p4), an
`unsigned int` one and an `unsigned long` one (the fixed underlying type
`enum F : unsigned long`, C23 syntax the frontend accepts), an atomic structure and `_Complex long
double`, the GNU alignment of a typedef, of a pointer declarator (`aligned_ptr_conv`) and of an array row, VLAs of
structures, unions and enumerated types, an incomplete structure, a
`char *` holding address 0, the exemptions of a conversion from `void *`
and of one adding `const` (the identity cast and the implicit
qualifier-only conversion are covered by SemTestsSmallGaps and
SemTestsQualCmp; here only a cast removing `const` is checked and the
implicit one is not), a pointer into an object, and the redex rule's use
of the acting unit's table (at run time and in a static initialiser's
`staticCtx`, a constructed redex; an incomplete tag judged by its own
unit's table when another unit completes it compatibly; an aligned revealed cast not undefined).
`VerifiedCC/C/SemTestsCompoundCall.lean` covers compound assignment
after a call (*Compound assignment after a call*): the read of the left
operand comes after the calls of the right operand, internal, external
and builtin, after a comma that follows them, and after the sequenced
operators that precede a call or a builtin (`PlugRet`, `PlugRed`), on
integers and on pointers,
while the left operand's own reads still conflict.
`VerifiedCC/C/SemTestsR3.lean`
covers the third review (*PR 10 review 3, C semantics*): the
environment's state across calls, placements in the target's address
space, unsequenced conflicts before later calls, operations before a
call diverges, old-style external definitions, empty old-style
definitions against prototypes, one-past designators of incomplete
arrays, `const` automatic objects and parameters, the type of `main`
at closing, and placements that are not angelic.
`VerifiedCC/C/SemTestsJump.lean` covers the jumps of milestone 4
(*Milestone 4, `switch` and `goto`*): `case` labels inside a loop of the
body (Duff's device), `case` before `default`, no match, GNU ranges, the
labels of nested `switch`es, `break` and `continue` inside a `switch`,
fall-through, a `switch` on an indeterminate value, and a `goto` that
keeps, leaves or enters a block (without reusing a dead instance).
`VerifiedCC/C/SemTestsR4.lean` covers the fourth review and the bridge
lanes' requests (*PR 10 review 4, C semantics*): whole pointers in
foreign static initialisers and function pointers from integer bytes,
one definition per external function, preconditions that see the trace
(also for the `exit` of `main`'s return), no steps after a conflict,
character aliases of a scalar, writability of static objects from
their qualifiers, `void *` round trips, alignment across declarations,
forbidden silent divergence, call-ins by address, and environment
allocations over the units' objects.
`VerifiedCC/C/SemTestsVolatile.lean` covers volatile accesses
(*Milestone 4, volatile*): the stored value at a read (with a
pointer's provenance) and at a write, no silent access, the address of
the event, pointer accesses that expose nothing, misaligned accesses,
placement-dependent undefined behaviour, indeterminate stores, conflicts
and the comma's order, initialisation (in list order, and of a whole
array by `= {}`), the trace of parameter entry, and events in callbacks
and the functions they call (the nearest pending call only), and the
undefined non-volatile access to a volatile object (a read that `Red` would
make, a write, a character read; not the volatile access, nor the entry
read of a volatile parameter, an access to a volatile member's bytes but
not another member's) with the volatile bytes at each allocation (locals,
parameters, startup blocks, the environment's storage and allocations);
`VerifiedCC/C/SemTestsFltCompound.lean` covers floating compound
assignment and `++`/`--` (*Milestone 4, floating compound assignment*):
the mixed cases through their conversions, the undefined conversion
back to `int`, the accesses' checks, the format of the kind, and the
nodes in and outside the slice; `SemTestsFltCompoundFrontend.lean`
checks the computation types and conversions the frontend gives them.
`VerifiedCC/C/SemTestsCompat.lean` covers type compatibility across
units (*Type compatibility*): union members in any order and one to
one, atomic, complex and variable length array types, GCC's `packed`
attribute taking no part, and the refusal
of old-style definitions with atomic parameters that the promotions
could change, each beside an
incompatible case (enumerated types: `SemTestsSmallGaps.lean`,
`enum_match` and `enumRel_units`); tests/lean/DriverTests
`link_compat_c17` links the same cases from C source, and
`tests/fixtures/union-order` (`tests/run.sh`) compiles and runs two units
that declare a union with its members, the unnamed one included, in
opposite orders, one storing to members the other reads.
`SemTestsVolatileFrontend.lean` checks that the frontend converts
discarded volatile lvalues, and the initialisation steps it emits for
volatile arrays (in strict C17 too, and in list order for designators).
`VerifiedCC/C/SemTestsCompLit.lean` covers compound literals and
statement expressions (*Compound literals and statement expressions*):
the initialisation of a literal with its values evaluated in any
order and written in the steps' order, a GNU range's value evaluated
once, a literal evaluated again over its earlier instance's bytes (as
in 6.5.2.5p15), its aggregate zeroing and the zero step of a structure
in one step, a new object for each
iteration of a loop body, a `const` literal, the initialisers' conflicts with the enclosing
expression and their absence among themselves, refused volatile
literals, the value, lvalue and `void` results of a statement
expression, jumps out of it and inside it, and its objects;
`SemTestsCompLitFrontend.lean` checks the frontend's representation
of both (the block a literal belongs to, file-scope literals, the
frontend's own literals and statement expressions, refused jumps into
a statement expression). `SemTestsCompLitBF.lean` covers the bit-fields
of literals: the frontend's steps at a bit-field, a store and a zero
step, through a member and within a zeroed structure, the copied
indeterminate value, the undefined void and out-of-range floating
values, the refused volatile bit-field, and the settled footprint.
`VerifiedCC/C/SemTestsVarargs.lean` covers variadic functions (*Variadic
functions*): the psABI layout (registers, the overflow area, `__int128`
in two registers or rounded to 16, an argument that does not fit not
using up the registers), the slots, `va_start` and its absence outside a
variadic function, `va_arg` from the registers and the overflow area,
the type check and its two exceptions (with their limits), reading past
the last argument and out of order, `va_arg` without `va_start` and
after `va_end`, `va_copy`, entry into a variadic definition (and only
into one, with its frame; `f(1, 5)` entered), a floating argument
outside the domain, and the variadic mismatch of a call's type;
`SemTestsVarargsFrontend.lean` checks the frontend's `va_list`
structure, the macros' nodes, the default argument promotions, the
rejection of `va_start` outside a variadic function, and that the intake
refuses variadic definitions.

`VerifiedCC/C/SemTestsAsm.lean` covers inline assembly (*Inline
assembly*): the operands' order and their conflicts, what a block
receives (register and memory operands, a block without operands), its
precondition, the stores of its register outputs, output values that
are not of their types, labels, memory permissions with and without
`"memory"` (callbacks included), input and output, its operations and
silent steps, the events recorded for a pending call, its contract, and
undefined behaviour at its start and after its end;
`SemTestsAsmFrontend.lean` checks the AST the frontend gives a block:
register and memory operands, read-write outputs, clobbers, basic and
implicitly volatile blocks, `asm goto` refused and file-scope `asm`.
`VerifiedCC/C/SemTestsStrings.lean` covers string literals (*String
literals*; *The strings slice* in `docs/design/MUTATIONS.md`): the
frontend's literals (narrow, wide, `u8`, concatenated, one object per
occurrence, the too-long initialiser refused), the literal's startup
block (size, alignment, bytes, read-only, sharing through an exported
pointer), static initialisers taking its address and linking, distinct
storage for equal literals and for the same symbol in two units,
designation, reads, the undefined store, and automatic arrays initialised
from a literal (full, null dropped, zero fill, wide, a member at an
offset; stuck when too long, volatile, or inside a volatile structure).
`VerifiedCC/C/SemTestsVolRMW.lean` covers multi-event steps and
volatile read-modify-write (*Multi-event steps and volatile
read-modify-write* in `docs/design/MUTATIONS.md`): the drain of pending
events, in order and with nothing between them, the read and write of
`v += 3`, `v++`, `--v`, `p++` and `p += 1`, the trace and the
recorded history in that order, undefined behaviour after the read
(`v += INT_MAX`) and before it (a misaligned access); and
`SemTestsVolRMWFrontend.lean` checks the frontend's nodes for them.
`VerifiedCC/C/SemTestsMainArgv.lean` covers the program's arguments
(*`int main(int argc, char *argv[])`* in `docs/design/MUTATIONS.md`):
the boot step binding `argc` and `argv`, reads of the strings and of
`argv[argc]`, writes to the strings and the array, out-of-bounds reads,
the arguments a host can supply, the sharing of their objects, and the
refused forms of `main`; `SemTestsMainArgvFrontend.lean` checks the
forms of `main` the frontend gives and that it appends `return 0;` to a
`main` with parameters.

`VerifiedCC/C/SemTestsSmallGaps.lean` covers the small constructs
(*Small constructs*; *Small constructs, C semantics* in
`docs/design/MUTATIONS.md`): enumerated types across units, identity
casts, the 128-bit integer types' floating conversions, `nullptr_t`
loads (by the bytes' value), conversions, stores, initialisations and
comparisons, GNU `i += p` (out of bounds too), `#pragma`,
a declaration reached again, the order of range designators' stores and
returning from a `_Noreturn` function (an external one too); `SemTestsSmallGapsFrontend.lean`
checks the shapes the frontend gives them, and `tests/lean/DriverTests.lean`
(`link_enum_by_constants`) the link check on enumerated types.
`VerifiedCC/C/SemTestsEnumAbi.lean` covers enumerated types at the
boundary (*Enumerated types at the boundary*; *Enumerated types at the
boundary* in `docs/design/MUTATIONS.md`): an external enumerated result
read as its compatible type, the signedness and width of that type, the
environment's violation at another width, a callback's enumerated
argument, passing an enumerated value and the missing value of an
enumerated function, and the calls into definitions with an enumerated
parameter, outside the domain; `SemTestsEnumAbiFrontend.lean` checks the
compatible types the frontend chooses.
`VerifiedCC/C/SemTestsInt128Float.lean` tests the 128-bit integer
types' floating conversions at the boundaries of their ranges, in a
compound assignment, and at the frontend.
`VerifiedCC/C/SemTestsEnumFloat.lean` tests the conversions between the
enumerated types and the floating types (*Enumerated types and the
floating types*; the section of that name in `docs/design/MUTATIONS.md`):
both directions through the compatible type (`unsigned int`, `int`, a
packed `unsigned char`, C23 `bool` and `__int128`), the undefined cases
out of that type's range, and the refused ones, with the frontend's
conversion kinds and compatible types.

`VerifiedCC/C/SemTestsVla.lean` covers variable length arrays and
`alloca` (*Variable length arrays and `alloca`*): bounds stored, and
non-positive, too large and indeterminate ones undefined; exact sizes
(wrapped products, `PTRDIFF_MAX`, the frontend's layout, unknown
layouts stuck); the new block's size, alignment, binding and
writability, unplaceable sizes; freeing at the block's end and on jumps
out (`break`, `continue`, `goto` back, and `return` after its value);
`sizeof` from the saved bounds; scaled pointer arithmetic and
subtraction with their undefined cases; decay extents and alignment at
conversions; compatibility of run-time lengths; and `alloca`'s
allocation, lifetime to the function's return, size 0, unplaceable and
indeterminate sizes and its dependence on the declaration;
`SemTestsVlaFrontend.lean` checks the statements and nodes the frontend
emits for them (bounds, size expressions, block locals, parameters),
its rejection of jumps into a VLA's scope, and `__builtin_alloca` as an
embedder builtin.
`VerifiedCC/C/SemTestsAtomics.lean` covers atomics (*Atomics*): the
atomic types' sizes, chunks and compatibility, lock-freedom, loads and
stores with the orders they allow, exchange, read-modify-writes on
integers (signed overflow, wrapping, nand), pointers (scaled, out of
bounds, on the address) and `double`, compare-exchange (success, failure
and its write-back, strong and weak, the orders, indeterminate values,
`const` objects, floating bit patterns), the fences, `Step.atomic`,
`Step.atomicUB` with placement-dependent undefined behaviour, volatile
atomic loads (`Step.atomicVol`, `Step.atomicVolUB`), and what is outside;
`SemTestsAtomicsFrontend.lean` checks the nodes, orders and operations
the frontend gives the operators and builtins, its rejection of invalid
constant orders, the layout and the lock-freedom macros.

`VerifiedCC/C/SemTestsTls.lean` covers thread-local storage
(*Milestone 4, thread-local storage*): agreement of the declarations at
linking, address constants of thread-local objects, block-scope
thread-local objects (two of one name in one unit are two objects), a
well-formed linked program with thread-local objects that boots from a
startup state, the main thread's instances at
startup and fresh instances as copies of the startup blocks, designation and reads of the current thread's instance,
another thread's instances, the end of a thread (all its instances at
once), exported thread-local
objects at startup, and thread starts by the environment (under a
contract requiring their announcement, and under `EnvSpec.any`); and, at the
frontend boundary, which declarations are thread-local (a bare one is
a definition, zero), the constraints
the frontend diagnoses, and the intake's refusal.
