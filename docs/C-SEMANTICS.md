# The C semantics

**Status: draft for the first slice (milestone 3), awaiting human review.**
This document is part of the trusted base (PLAN.md, *The source
semantics*; *Changes that wait for the human*). It explains every design
choice of the definitions in `VerifiedCC/C/`, with the clauses of the
standard that justify them. Clause numbers are those of ISO/IEC 9899:2011
(WG14 N1570); C17 does not change them for anything used here. Pointer
provenance follows ISO/IEC TS 6010 (PNVI-ae-udi). Where the semantics
fixes something the standard leaves to the implementation, or restricts
the supported domain beyond the standard, this is said explicitly
(*Implementation-defined behaviour*, *Restrictions*).

The memory model is the one fixed by the milestone-2 spike
(`docs/design/MEMORY-SPIKE.md`, `VerifiedCC/Spike/Mem.lean`), generalised
as described under *Memory*. Decisions taken there and reviewed there are
summarised here, not re-argued.

## Contents of `VerifiedCC/C/`

| File | Defines |
|---|---|
| `Mem.lean` | blocks, pointer values, bytes, values, placements, loads and stores, pointer operations, sharing with the environment |
| `Value.lean` | the slice's types, integer arithmetic, conversions, truth values, ABI-level values |
| `Program.lean` | linked translation units, symbols, linking checks (`Linked.WF`), the startup memory (`InitMem`) |
| `Env.lean` | trace events, the environment's memory operations, external contracts |
| `Expr.lean` | runtime expressions, evaluation positions (`Plug`), footprints, redex rules (`Red`) |
| `Step.lean` | statements, calls, returns, the environment's steps; the open semantics `openLTS` |
| `Closed.lean` | linking (`Linked.link`) and closing: the whole-program semantics `closedLTS` |
| `SemTests.lean` | definitions-only regression tests (see *Validation*) |

The semantics is relational (Plotkin-style small steps): each step is a
relation between states, nondeterministic where C is. It is a labelled
transition system in the sense of `VerifiedCC/Sem/Behaviour.lean`, whose
behaviours are termination, divergence (silent or reactive), undefined
behaviour after a trace prefix, and environment contract violation after
a trace prefix.

## The input: the frontend's elaborated AST

The semantics is defined directly over `LeanCFrontend.Ast` (lean-c-frontend
at `d66eb89`; its `docs/AST.md` and `docs/INTERFACE.md`). The frontend makes
every implicit conversion an explicit, tagged `conv` node and resolves
every operator to a typed form (`ArithKind`, `CmpKind`), so the semantics
never applies C's conversion rules itself (C11 6.3.1.1, 6.3.1.8): it gives
each tagged node its meaning. Sizes, alignments and signedness come from
the frontend's `Target` record (`Target.x86_64_linux`), never from the
semantics.

## Scope of the first slice

The slice is `int` (and the other integer types, which cost nothing
extra), pointers, one-dimensional fixed-size arrays of scalars,
functions, `if`/`while` (and `do`, `for`, `break`, `continue`), blocks,
initialisations, `return`, globals, external calls and callbacks.

Precisely, the expression nodes with rules are: variables, integer
constants, the conversions `lvalue`, `arrayDecay`, `functionDecay`,
`intPromotion`, `usualArith`, `defaultArgPromotion`, `assign`, `cast`
(integer to integer), `toBool`, `nullToPointer`, `pointerToInt`,
`intToPointer`, `pointerToPointer`, `toVoid`; `unary`, `logNot`, `arith`
and `cmp` on integers, `cmp` on pointers, `ptrAdd`, `ptrDiff`, `logAnd`,
`logOr`, `cond`, `comma`, `deref`, `addrOf`, `assign`, `compoundAssign`,
`ptrCompoundAssign`, `incDec`, `ptrIncDec`, and `call` (direct, through
a function pointer, internal or external). Statements: `expr`, `init`
(scalar stores, array element stores, zero steps), `block`, `ite`,
`while`, `doWhile`, `for`, `break`, `continue`, `ret`, `null`.

A construct outside this set has no rule; an execution that reaches one
is stuck (`Beh.stuck`). This is not undefined behaviour: the theorems
will restrict their domain by the compiler's slice predicate
(`InSlice1`, `VerifiedCC/Frontend/Slice1.lean` on the frontend-intake
branch), which accepts a subset of what the semantics covers (it rejects,
for example, `for`, function pointers, pointer–integer casts and pointer
subtraction). The semantics is deliberately the larger of the two, so
that widening the compiler's slice does not change the trusted
definitions.

TODO (later slices): structs and unions, bit-fields, `switch`/`goto`,
floating point, varargs, volatile, string literals, compound literals,
statement expressions, builtins, TLS, atomics.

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
* `void`: the value of an expression of type `void`.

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
  never a candidate of an integer-to-pointer conversion (*Restrictions*).
* **Owners** (`Owner`). A block belongs to the units, to the environment
  (an external object or function, static storage), or to the environment
  as an object it allocated (`envHeap`), which only the environment may
  free.

### Lazy addresses, exposure, placements

Unchanged from the spike (MEMORY-SPIKE.md, *Addresses are revealed
lazily*, *Pointer equality never reveals*): an address is chosen only when
observed (pointer-to-integer conversion, reading a pointer's bytes as
integers, passing it to the environment), nondeterministically, aligned,
nonzero, not wrapping (one past the end representable), disjoint from
every revealed block with an overlapping lifetime, and consistent with
every comparison observed so far. An address that is never observed never
constrains the layout, which is what lets the compiler keep objects in
registers, merge slots, or remove allocations. An object that no
placement can hold is undefined at its allocation, as an explicit
restriction ("object too large to place"; the standard has no clause for
it, 5.2.4.1 only bounds what an implementation must support).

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
and the environment boundary treat indeterminate values alike.

The semantics does **not** make reading an uninitialised automatic object
whose address is never taken undefined (6.3.2.1p2 does): it yields an
indeterminate value as for any object. This is more defined than C, so it
only restricts the compiler, which must not exploit 6.3.2.1p2.

`_Bool` (`Chunk.bool`): a byte other than 0 or 1 read as `_Bool` is a
non-value representation (6.2.6.1p5, 6.2.5p2), and the read is undefined
(no `Decode.bool` rule). An indeterminate `_Bool` byte reads as `undef`.

### Pointers through bytes

Unchanged from the spike (*Pointers through bytes*): a whole-pointer copy
keeps provenance; reading a pointer's bytes as integers exposes its block;
bytes that are not one pointer's eight fragments in order, read as a
pointer, get the provenance of an integer-to-pointer conversion of the
integer they spell, and the load itself exposes nothing.

### Effective types

Not enforced (the spike's decision): an object may be accessed through an
lvalue of any type. The compiler must therefore never use type-based
alias analysis.

### Alignment

An access of `n` bytes through an lvalue whose type has alignment `al`
needs `al` to divide the address in **every** placement consistent with
what has been observed (`Mem.Aligned`). C makes the conversion that
produces a misaligned pointer undefined (6.3.2.3p7); the pointer value
here carries no type, so the check is made at the access, which only a
pointer produced by such a conversion (or by an integer) can fail. Since
the placement is unspecified, a program whose access is aligned in one
placement and misaligned in another has an execution with undefined
behaviour; the semantics makes the access undefined in that case. For a
pointer into an object whose alignment is a multiple of `al`, the
condition is just that `al` divides the offset (`misaligned_int_ub`,
`byte_access_unaligned_ok`).

### Accesses (`Mem.Load`, `Mem.Store`, `Mem.Resolve`)

An access is defined only through a pointer into a live object, in
bounds, aligned (above): otherwise undefined (6.5.3.2p4: invalid pointer;
6.2.4p2: object outside its lifetime; TS 6010: empty provenance). A store
also needs a writable object: modifying an object defined with a
`const`-qualified type is undefined (6.7.3p6). Objects with static
storage are read-only when the frontend marks them so (`GlobalVar.readOnly`);
automatic objects are always writable here (a store into a `const`
automatic object is defined in the semantics: more defined than C).

### Pointer operations

* **Arithmetic** (`Mem.PtrAdd`, `Red.ptrAdd`): the result must point into
  the same object or one past its end (6.5.6p8); a non-array object is an
  array of one element (6.5.6p7); the scaling by the element size is the
  frontend's (`elemSize`). The null pointer plus anything, zero included,
  is undefined (it points to no object). On an unresolved ambiguous
  pointer a nonzero offset picks a candidate.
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
| left shift of a negative signed value, or not representable | 6.5.7p4 |
| pointer converted to an integer type that cannot represent it | 6.3.2.3p6 |

Unsigned arithmetic is modulo `2^w` (6.2.5p9). Signed division truncates
toward zero (6.5.5p6). Bitwise operators act on two's-complement
representations (6.2.6.2p2). Comparisons compare the values (6.5.8p6,
6.5.9p3) and yield `int` 0 or 1.

### Implementation-defined behaviour

| Behaviour | Clause | Choice |
|---|---|---|
| conversion of an out-of-range value to a signed integer type | 6.3.1.3p3 | reduction modulo `2^N` into the type's range (no signal) |
| right shift of a negative signed value | 6.5.7p5 | arithmetic shift (floor division by `2^n`) |
| integer to pointer | 6.3.2.3p5 | the integer's 64-bit pattern is the address, with TS 6010 provenance |
| pointer to integer | 6.3.2.3p6 | the address |
| representation of the null pointer | 6.3.2.3p3 | all-zero bits (psABI) |
| sizes, alignments, signedness of `char` | 6.2.5, 6.2.8 | the frontend's `Target.x86_64_linux` (docs/PROFILE.md, *Data model*) |

TODO: record these choices in `docs/PROFILE.md`.

## Conversions (`Conv`)

Each tagged conversion node of the frontend has one meaning:

* integer to integer (`intPromotion`, `usualArith`, `defaultArgPromotion`,
  `assign`, `cast`): `convInt` (6.3.1.1–6.3.1.3; to `_Bool`, 6.3.1.2);
* `toBool`: 0 if the scalar compares equal to 0, else 1 (6.3.1.2);
* `nullToPointer`: the null pointer (6.3.2.3p3);
* `pointerToInt`: the address, exposing the block (6.3.2.3p6, TS 6010);
  undefined for a dead pointer (6.2.4p2) or if not representable;
* `intToPointer`: `Mem.IntToPtr` (6.3.2.3p5, TS 6010 PNVI-ae-udi);
* `pointerToPointer`: the same value (6.3.2.3p1, p2, p7); alignment is
  checked at the access;
* `toVoid`: the value is discarded (6.3.2.2);
* `lvalue`: reading the object (6.3.2.1p2), `Red.load`;
* `arrayDecay`: a pointer to the initial element, which has the array's
  address (6.3.2.1p3); `functionDecay`: the function's pointer
  (6.3.2.1p4).

A conversion in the slice with no result (an indeterminate operand, the
undefined cases above) is undefined.

## Expressions (`Expr.lean`)

### Evaluation positions and order

A full expression is evaluated by small steps. A runtime expression
(`RExpr`) is the frontend's expression as far as evaluated: `src e`
(untouched), `val v fp` (an rvalue), `loc p fp` (an lvalue or function
designator), `op n ty kids` (the frontend's node `n`, with its operands
as runtime expressions), `seqd` (a sequenced operator past its first
operand), or `hole fp` (a call in progress).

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
  6.5.2.4p2).

### Unsequenced accesses (6.5p2)

Each value carries the footprint of its evaluation since the last
sequence point: the reads and writes it made (`Touch`). When a node with
unsequenced operands reduces, a write in one operand's footprint and a
read or write of the same scalar object in another's makes it undefined
(`NoConflict`, a premise of every such rule). An assignment's store is
sequenced only after its operands' value computations, not their side
effects, so a write among its operands' footprints to the object it
stores is undefined too (`WriteClash`: `i = i++`). The footprints of a
callee are not included: they are indeterminately sequenced, not
unsequenced (6.5.2.2p10). At the end of a full expression the footprint
is dropped (6.8p4: a sequence point).

"The same scalar object" is read literally: the same bytes of the same
object accessed with the same size. Overlapping accesses of different
sizes (an `int` and one of its bytes through a character type) are not
in conflict; this is more defined than a byte-overlap reading.

The conflict is detected when the node combining the operands reduces.
An execution in which the conflicting accesses happen and the node is
never reached (an operand's call diverges) is defined here, which is more
defined than C.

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
access (6.5.3.2p4; `&*e` is therefore defined, 6.5.3.2p3).

## Statements (`Step.lean`)

Statements run with an explicit continuation `Cont`: the remaining
statements of a compound statement, the blocks to free on leaving a
block, the enclosing loops, and the remaining initialisation steps of an
object.

* **Blocks.** Entering a block allocates its automatic objects (6.2.4p6:
  their lifetime starts on entry to the block, a new instance each time,
  with indeterminate value, 6.7.9p10). Leaving it by any route (falling
  through, `break`, `continue`, `return`) frees them (6.2.4p6).
* **Initialisations** (`init`): the frontend's steps in layout order:
  storing a converted value into the object or an array element
  (6.7.9p11, p17), or zeroing a subobject (6.7.9p10, p21: all bytes zero,
  which is arithmetic zero and, on this target, the null pointer). Each
  initialiser is a full expression (6.8p4). The values of an initialiser
  list are indeterminately sequenced (6.7.9p23); the semantics takes them
  in layout order only (TODO: every order).
* **Selection and iteration** (6.8.4, 6.8.5): the controlling expression
  is a full expression compared with 0 (`truth`); branching on an
  indeterminate value or a dead pointer is undefined (`Step.condUB`). An
  omitted `for` condition is true (6.8.5.3p2). `break` and `continue`
  leave the innermost loop (6.8.6.2, 6.8.6.3).
* **`return`** (6.8.6.4): the value (already converted by the frontend)
  is returned after the activation's objects are freed. Reaching the `}`
  of a function returns (6.9.1p12); for a non-`void` function the value is
  indeterminate, so returning it is undefined here (an explicit
  restriction: C makes only the caller's use undefined). `main` gets an
  explicit `return 0` from the frontend (5.1.2.2.3).

## Calls (`CallStep`)

A call node whose operands are all evaluated is either:

* **internal**: the callee pointer is a live function block defined by
  one of the units. The call's function type must be the definition's
  (6.5.2.2p9 requires compatible types; the slice requires identical
  ones). Parameters are allocated and assigned the argument values
  (6.9.1p10, 6.5.2.2p4); the caller's expression waits with a `hole`.
  No event.
* **external**: the callee is a function block of the environment. The
  contract's precondition must hold. The arguments become ABI values
  (`ToAbi`; pointers become addresses, exposing their blocks), everything
  reachable from them is shared (`ExposeClosure`), and the event `extCall
  f args` hands control to the environment.

Otherwise the call is undefined (`Step.callUB`): calling through a
pointer that is not to a live function (6.5.2.2p1, 6.3.2.3p8), with the
wrong type or number of arguments (6.5.2.2p6, p9), with an indeterminate
argument (restriction), violating the callee's contract precondition (the
library's clause), or with parameters that cannot be placed
(restriction).

Returning into a caller of the units fills its hole (`retInternal`).
Returning to the environment converts the value to an ABI value while
the activation's objects are alive, then frees them, then takes the
sharing closure (`retOut`, as the spike's `retTop`/`retOut`): returning
the address of a local is defined, and the environment receives a
dangling address.

## The environment (open semantics)

The units are open from the start (PLAN.md, *Open semantics*). While the
environment has control (`State.wait`), it may:

* return from the innermost pending external call (`extRet v ops`);
* call any function shared with it (`callIn f args ops`): an exported
  function (external linkage), or one whose address has escaped, at the
  top level or as a callback during an external call;
* terminate the process (`exit status`, `abort`);
* compute silently for ever during an external call (`envIdle`), so that
  a call that never returns is a divergence.

Its memory operations (`EnvOp`) are part of its responses, in order, so
what it observes and changes is in the trace: reads and writes of live
shared objects (writes to writable ones only), allocations of objects of
its own (shared and exposed from the start; the units reach them only
through the addresses they are given), and frees of objects it allocated
(`Mem.EnvOps`). The first operation that is not permitted, after
operations that were, is a contract violation (`Mem.EnvBadOps`); a read
that disagrees with memory before any violation makes the response
impossible (the spike's rule).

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
parameter's type (`OfAbi`); a pointer gets the provenance of an
integer-to-pointer conversion (only exposed objects are found); a
`_Bool` other than 0 or 1, or a value of the wrong width, is a contract
violation.

A contract violation of the environment leads to `envWrong`, behaviour
`Beh.envBad`: permitted like undefined behaviour in refinement, but not
counted against safety (`Sem.Safe`), as in the spike.

## External contracts (`Env.lean`, `Contract`)

Each external function is specified by a `Contract`:

* `pre : List Val → Mem → Prop`, the units' obligation, on the arguments
  with their provenance and the memory at the call. A call violating it is
  undefined behaviour of the units; each contract cites the library clause
  that makes it so (for example 7.22.3.3p2 for `free` of a pointer not
  from an allocation function).
* `allowed : List AbiVal → List Event → Event → Prop`, the environment's
  obligation: which response (`extRet`, `callIn`, `exit`, `abort`) it may
  give, given the arguments and everything that has happened during the
  call (`hist`: its earlier responses, and the units' returns from its
  callbacks). A response that is not allowed is a contract violation.

This covers what PLAN.md asks a contract to state: memory effects,
including on exported objects the function was never given a pointer to
(the response's `EnvOp`s on any shared memory); callbacks (`callIn`
responses); allocation and deallocation (`EnvOp.alloc`, `EnvOp.free`);
observable I/O (the response events themselves); non-return (a contract
allowing no `extRet`, `exit`/`abort`, or silent divergence). A function
with no specific contract has `Contract.any`.

TODO (cross-repository): PLAN.md asks that the contract format be shared
with the frontend interpreter's libc model, which does not exist at the
pinned frontend commit. This format is the proposal to offer.

## Linking (`Program.lean`, `Closed.lean`)

The semantics is defined for a list of translation units (`Linked`); one
unit is the list of length one. Every symbol (`Sym`) with external
linkage is one entity in the whole program (6.2.2p2) and has one block;
one with internal or no linkage is its unit's own (6.2.2p3, p6), so two
units' `static int s` are two blocks (`resolve_static_distinct`). Block
`i` of the startup memory is symbol `i` of `Linked.syms`.

**How calls become internal.** A call through a pointer to a function
block that one of the units defines runs that definition
(`CallStep.internal`), with no event and nothing shared. Linking two sets
of units (`Linked.link`) therefore turns each `extCall` of a function the
other set defines into an internal call, and each `callIn` that the other
set would have made into an internal call too: the events disappear from
the trace exactly for the functions that become defined
(`call_add_silent`).

**Symbol compatibility** (`Linked.WF`): at most one definition of each
symbol in the program (6.9p5); a symbol is an object or a function, not
both; all declarations of a symbol have the same type (6.2.7p2 asks for
compatible types; the slice asks for identical ones, a restriction); the
units were elaborated for the same target.

**Tentative definitions.** The frontend merges the tentative definitions
of one unit into one zero-initialised definition (6.9.2p2). Two units
that each have a tentative (or any) definition of the same symbol do not
link (6.9p5: undefined in ISO C; GCC's default `-fno-common` rejects it
too), so they have no semantics.

**Visibility and interposition.** For the slice, all symbols have default
visibility and no attributes (weak, alias, section, visibility are
rejected by `Linked.WF`), and the link is a non-PIC executable, in which a
definition in the executable binds every reference from the executable:
no other component can interpose it. TODO (code-model slices): shared
libraries, where a default-visibility definition can be interposed, so a
call to it is not known to be internal.

## The startup state (`InitMem`)

The startup memory has one live block per symbol (5.1.2p1: objects with
static storage duration are initialised before program startup):

* a function defined by a unit, or a function of the environment;
* an object defined by a unit, holding its initialiser (the frontend's
  flattened `DataItem`s: zero runs, little-endian integers, addresses of
  symbols plus offsets, resolved through the unit's symbols), or zeros for
  a tentative definition (6.9.2p2, 6.7.9p10); read-only if the frontend
  marks it so;
* an object no unit defines (`extern`), owned by the environment, holding
  integer bytes the environment chose.

The blocks the environment can reach (`ExportReach`: symbols with
external linkage, and everything reachable from them through pointers
stored whole) are shared, exposed and at their load addresses; the others
are unrevealed and unexposed. Some placement of all of them is
consistent. The open semantics starts in `wait []` with the environment
in control.

## Closing: the whole-program semantics (`closedLTS`)

The whole program is linking plus closing. The closing environment is the
rest of the process:

* the C runtime calls `main` once at startup (5.1.2.2.1; the slice
  supports `int main(void)`; TODO: `argc`/`argv`), and returning `v` from
  `main` is the event `exit v` and termination (5.1.2.2.3);
* the remaining external functions (the C library) behave as their
  contracts allow, and never violate them; nothing else calls into the
  units.

`exit` and returning from `main` are the termination events; `abort`,
`atexit` handlers and stdio flushing are specified by the contracts of
the library functions involved (PLAN.md, *Behaviours*).

## Restrictions of the supported domain

Each is undefined behaviour in the semantics without a clause of the
standard, listed here as PLAN.md requires (*Undefined behaviour must be
justified*):

1. An object (block-scope, parameter) that no placement can hold:
   "object too large to place" (the spike's rule).
2. Passing an indeterminate value to a function, or returning one (to
   the units or the environment), including falling off the end of a
   non-`void` function. C passes the indeterminate value on.
3. Calling a function through a type that is compatible with, but not
   identical to, its definition's type.
4. A relational comparison or subtraction of two different unresolved
   ambiguous pointers.

And restrictions that make programs stuck or unlinkable rather than
undefined: integer-to-pointer conversions never yield function pointers;
declarations of one symbol must have identical types; no attributes, TLS
or inline-only definitions; constructs outside the slice.

## Known imprecisions (TODO)

* The environment calls back a function by symbol name (`callIn f`); two
  units' static functions of the same name, both escaped, are
  indistinguishable. Callbacks should be identified by address once the
  target lifting identifies them.
* The target lifting (`docs/TARGET-SEMANTICS.md`) must carry the new
  `EnvOp.alloc`/`EnvOp.free` annotations and the silent environment step,
  and the ABI-width events.
* Indeterminately sequenced initialiser values are taken in one order.
* The decidable slice predicate of the theorems (`InSlice1`) lives with
  the compiler; the semantics does not depend on it.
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
making calls internal; array layout.
