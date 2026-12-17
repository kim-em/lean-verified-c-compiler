# The choice oracle: C17's freedom and lvcc's choices

Status: **design; specifies the work for decisions 72(d) and 72(e) (the
choice oracle and placement pinning) and 70(b) (the per-unit edition).
This PR changes no code: the changes are staged in the PRs of section 10.
Section 6's change to `VerifiedCCSpec/Correctness.lean` is a change of
statement text. It is a draft here, and goes to Kim for review with PR 4.**

## 1. The problem

C17 leaves some behaviour unspecified (3.4.4: "two or more possibilities
… with no further requirements on which is chosen in any instance"). The
C semantics (docs/C-SEMANTICS.md) handles that freedom in one of two
ways:

* it keeps the freedom as nondeterminism, as for the evaluation orders of
  #229 (`Red.defer`, `Red.compoundRead`); or
* it fixes one possibility, usually GCC's, as for the volatile
  read-modify-write order (decision 26).

Where it fixes one, the choice is recorded in prose and in a rule's
premises. It has no name, so a reader cannot tell lvcc's choices from
C17's requirements. A later widening to C17's full behaviour set would
also have to find the choices first.

Decision 72(b) gives each choice a name. The one semantics is
parametrised by a choice record σ:

* `Allowed stdOf σ` says that σ stays within the freedom that each
  unit's edition allows (soundness), and that σ keeps a step wherever
  the semantics with every outcome permitted has one (whole-step
  liveness, section 4); `Allowed std σ` is the single-edition shorthand;
* lvcc implements the semantics at one record, `σ_gcc`;
* "some allowed σ" is meant to be C17's behaviour set, within the
  modelled domain (section 9: single-threaded hosted programs, the
  constructs the semantics covers). That is the goal of the completed
  S_std. Today some allowed outcomes have no rules yet, and S_std also
  needs the C17 undefined behaviour that lvcc defines.

Decision 72(d) adopts this now and keeps the theorems at σ_gcc. Their
widening to every allowed σ is a later milestone (section 9).

## 2. What σ is, and what it is not

σ covers **unspecified behaviour** only: the choices C17 leaves to every
execution, with no documentation required. The other kinds of freedom
already have a home and stay there.

| Freedom | C17 | Where it lives |
|---|---|---|
| unspecified behaviour | 3.4.4 | **σ** (`C.Choice`) |
| implementation-defined behaviour: sizes, layouts, representations, the integer–pointer mapping | 3.4.1 | the C-level `Target` the frontend elaborates for, and the ABI facts it records |
| dialect decisions of the profile, which GCC makes selectable by flags: contraction (6.5p8, implementation-defined) and loop termination (6.8.5p6) are C17 latitude; effective types (6.5p7), `restrict` (6.7.3.1) and signed overflow (6.5p5) are relaxations of rules C17 makes undefined (a `-fwrapv`-style profile gives `INT_MAX + 1` a result), so they are dialect extensions, not 3.4.1 behaviour; and now the edition | 6.5p8, 6.8.5p6; dialect: 6.5p5, 6.5p7, 6.7.3.1 | the per-unit `C.Profile` (decision 51; `Profile.std` added by decision 70(b)) |
| undefined behaviour | 3.4.3 | the rules (`RedUB`, `Step.*UB`), each citing its clause; edition-gated UB reads `std` (section 4) |
| the environment's results (library calls, the top-level caller) | 7, 5.1.2.2 | `C.EnvSpec` and its contracts; σ restricts only the placement of blocks they allocate, and liveness keeps a permitted response (section 4) |
| TS 6010's ambiguous provenance | TS 6010 | `Mem.ambChoice`: TS 6010 resolves it by the program's next use, not by the implementation |

The table holds two rules:

* σ never decides whether something is undefined;
* undefined behaviour never depends on σ, except through the outcome σ
  chose. For example, an access that is misaligned under the chosen
  placement is undefined.

In particular, σ never appears in a premise that an undefined-behaviour
rule negates. `Step.exprUB` makes a redex undefined when no `Red` rule
applies to it, so `Red` stays σ-free: it says which operations are
defined. σ restricts only which transition `Step` takes (section 7):
which redex steps, and in which order. That includes the
undefined-behaviour transitions and the events they make first. In `v++
+ w`, a σ that reads `w` first must also keep an overflowing volatile
`v++` from making the read of `v` and going wrong before `w` is read.
What stays σ-free is the test of whether the selected operation is
defined. An oracle that rejects every transition at some point therefore
makes the source stuck, not undefined. `Allowed`'s liveness excludes
that (section 4).

There is one exception: a definedness test that quantifies over
placements. `Mem.Aligned` asks for alignment in every consistent
placement. It ranges over the placements σ permits, so it reads σ only
antitonically. Restricting σ makes it hold more often, so a restriction
can never add undefined behaviour through `Step.exprUB`'s negation. At
σ_gcc, which permits every placement, it is today's test (section 6).
Both facts are lemmas in PR 4, not prose (section 10). Any future test
that reads σ needs the same antitonicity lemma, or it cannot read σ at
all.

**Places where the semantics is more defined than C17** are not σ fields
either. An example is 6.3.2.1p2's uninitialised automatic objects whose
address is never taken. Defining what C17 leaves undefined only restricts
the compiler, and S(σ) refines C17 there for every σ. The widening's
S_std states those cases as undefined (section 9). Until then they stay
where they are recorded today: in the rules' documentation and in
docs/C-SEMANTICS.md, *Known imprecisions*.

## 3. The choice record σ (`C.Choice`)

Each field is a choice point where C17 allows several outcomes. For
every field the docstring:

* cites the clause whose freedom it resolves;
* names every outcome that clause allows;
* names the rules that consult it;
* says what σ_gcc picks.

The fields below come from a survey of today's semantics: every place
docs/C-SEMANTICS.md calls a choice unspecified or a model choice within
C17's freedom.

| Field | C17 freedom | Outcomes C17 allows | Today's semantics (σ_gcc) | Rules |
|---|---|---|---|---|
| `order.interleave` | 6.5p2, p3 (unsequenced subexpressions), 5.1.2.3p3, with 6.5.2.2p10 (a called function's body is indeterminately sequenced with the caller's other evaluations) | any interleaving of unsequenced operands' steps, except that a called function's body runs as a whole: caller evaluations go before or after it, never between its steps (if `f()` reads volatile `x` then `y`, `g(f(), z)` with volatile `z` reads `z` before `x` or after `y`, never between) | all of them: any position steps | `Step.exprStep` and the other `Step` rules that select a position (the expression UB, volatile, atomic and call rules); `Plug` and `PlugRed` are structural helpers (section 7) |
| `order.store` | 6.5.16p3, 6.5.2.4p2, 6.5.3.1p2 (a side effect after its operands' value computations), 5.1.2.3p3 | the store made at once or deferred, as long as it comes before every evaluation that the assignment is sequenced before (at the latest, the next full expression); for a simple assignment, an indeterminately sequenced call in a sibling operand is not one of those, so in `(x = 1) + f()` the store may come after `f` returns (`order_call_reads_old`); a read-modify-write (`++`, `--`, compound assignment) is a single evaluation with respect to such a call (6.5.2.4p2, 6.5.16.2p3), so the call never comes between its read and its store (in `x++ + f()` from 0, where `f` sets `x` to 10, the final value is 10 or 11, never 1; `RExpr.rmwOpen`) | **partly fixed**: a scalar non-volatile store may be deferred (#229); an aggregate assignment, a simple volatile store, and a store that resolves an ambiguous pointer (`Red.defer` asks `m.commit p true = m`) are made at once | `Red.defer`, `Red.pendFire`, `Red.pendLift`, `Red.pendLiftSeqd` |
| `order.compoundRead` | 6.5.16.2p3, 6.5.2.2p10 (the read after the left operand's evaluation and after any call in the right operand) | the read made early, at its operation, or given up before a call | **partly fixed**: the early reads `Red.compoundRead` allows (#229); the others are made at the operation. Among them is a read that reinterprets integer bytes as a pointer or exposes a pointer fragment. A whole stored pointer's ordered fragments may be held early (`heldBytes`, as in `p += rhs`) (docs/C-SEMANTICS.md, *Known imprecisions*) | `Red.compoundRead`, `Red.compoundHeld`, `Red.compoundDrop`, `RedUB.earlyRead` |
| `order.volRMW` | 6.5p2, 6.5.16.2p3, 6.5.2.4p2 with 5.1.2.3p6 (the volatile accesses observable) | the volatile read at any point of the right operand's evaluation, between its sequenced subexpressions too (in `v += (a, b)` the read of `v` may come between those of `a` and `b`), except that a call in the right operand comes before the read (6.5.16.2p3, 6.5.2.2p10: the call does not split the operation, whose value needs its result); an unsequenced sibling's access before, between or after the read and the write | **fixed to GCC's** (decision 26): right operand first; read and write consecutive | `Step.volRMW`, `Step.volRMWUB`, `Step.volRMWReadConflictUB` |
| `assignReread` | the footnote to 6.5.16p3 (an implementation may read the object back to compute an assignment's value, even for a volatile object) | the assignment's value taken from the stored value, or from a read after the write (for `return v = 1;` with a volatile `v`, the trace is write-only or write-then-read); this covers simple and compound assignment and prefix `++`/`--`, which is compound assignment (6.5.3.1p2), but not postfix `++`/`--`, whose value is the old one, computed before the write (6.5.2.4p2), so the footnote licenses no post-write read there: `return v++;` has exactly one read, before the write, and a negative test rejects a trace with a second read ; the footnote covers ordinary objects too, where the reread is observable when a call runs between the store and the reread: in `(x = 1) + f()` with `f` setting an ordinary `x` to 2 and returning 0, the result may be 2, and a widening test requires both 1 and 2; for a compound assignment the reread stays inside its single evaluation (6.5.16.2p3), so no call runs between its store and its reread: with `x` initially 0 and `f()` setting it to 2 and returning 0, `(x += 1) + f()` gives 1 or 3, never 2, and a widening test excludes 2 | **fixed**: the stored value, not reread (GCC's; *Volatile read-modify-write*), for volatile and ordinary objects alike | the volatile assignment and RMW rules, and the ordinary assignment rules |
| `order.bitField` | 6.5p2, 6.5.16p3, 6.5.16.2p3 (a bit-field store's side effect and a compound assignment's read, like any other) | the store deferred as an ordinary store is; a compound assignment's read early or late, as `order.compoundRead` allows (so `u.a += (u.c = 1, 1)` on an overlapping union may give 1 or 2) | **fixed**: made at once, and a compound assignment reads last | `Red.bfAssign`, `Red.bfIncDec`, `Red.bfCompound`, and the floating paths `Red.bfFCompound` and `RedUB.bfFcompoundBack`; a test with a floating right operand (`u.a += (u.c = 1, 1.0)`), where an early or late read can change the stored result or whether the conversion back fits, so that the integer fixture cannot mask a missing guard |
| `order.init` | 6.7.9p23 (the initialiser expressions' evaluations indeterminately sequenced), with the footnote to p19 (an overridden initialiser need not be evaluated) | any order of the expressions' evaluations; an overridden initialiser evaluated or not, but its value never stored (6.7.9p19 and its footnote: evaluated, it does not initialise the subobject; a widening test, `volatile int a[1] = { [0] = v, [0] = 42 };` with volatile `v`, allows the optional read of `v` and requires exactly one initialisation write, of `42`); only a fully replaced initialiser is optional: one that a nested designator overrides only in part still supplies the other members and must be evaluated (in `{ .t = makeT(), .t.l = 41 }`, `makeT()` supplies `t.k`; 6.7.9 Example 12), and a regression checks both the call and the surviving `t.k`; when an omitted subobject is zeroed relative to those evaluations (6.7.9p21, p10 do not order it), so an explicit expression reading an omitted element on reinitialisation may see its old value or zero | **fixed** for a declared object: each expression evaluated just before its store, in the frontend's step order, zero steps included (`Step.initZero` among the stores, in layout order); an overridden initialiser not evaluated (the frontend drops it, `Elab.Body.initList`, so the widening needs the frontend to keep it) | `Step.initV` and the initialiser walk. As for compound literals (`order.litInit`), the widening splits `Step.initZero`'s write of a whole omitted subobject into one write per scalar it initialises (for a union, recursively through its first named member only, 6.7.9p10, with the other members' bytes under 6.2.6.1p7, not zeroed), and `Step.initString`'s explicit characters from its zero tail, since moving the bulk step cannot give the split observation: on a backward jump to the declaration of an object with an omitted `int a[2]` member, an explicit initialiser can see one element zeroed and the other still old (6.7.9p10, p21; docs/C-SEMANTICS.md, `c17-11`, `c17-42`); a regression exhibits it for a declared object |
| `order.litInit` | 6.7.9p23 and the footnote to p19, for a compound literal's initialiser (6.5.2.5: 6.7.9's initialiser-list rules apply) | any order of the expressions' evaluations, each before its store; when an omitted subobject is zeroed relative to the evaluations; the last initialiser's pending side effect stored before or after the literal's value is used (6.7.9p23, 6.8p4: in `(int){i++}`, the increment may come after the use; `Red.litEval` stores it first, a **fixed** restriction that the widening lifts, including any unsequenced conflict it exposes); an overridden initialiser evaluated or not (in `(int[1]){[0] = ++i, [0] = 42}`, `i` may or may not change; the widening needs the frontend to keep it here too) | **partly fixed**: any pending initialiser that the frontend keeps may be evaluated and held before its write (`Red.litPick`, `lit_both_picks`); an overridden one, which the frontend drops, is never evaluated | `Red.litPick`, `Red.litEval`, `Red.litHold`. The widening also splits today's indivisible writes, since C17 does not tie them together (docs/C-SEMANTICS.md, `c17-42`): a zero step over a structure, union or array of scalars becomes one write per scalar it initialises (a union through its first named member only, 6.7.9p10), so another initialiser can run between them (on a re-evaluation, an initialiser reading the earlier instance through a saved pointer sees one element of an omitted `int a[2]` zeroed and the other still old), and a string initialiser's explicit characters and its zero-filled tail become separate writes, the tail itself one write per element (`Red.litString`, and `Step.initString` for a declared array, 6.7.9p14, p21); tests exhibit both observations, and a mixed-tail trace: on re-entry to a declaration with `char text[5]` initialised by `"a"`, a sibling initialiser sees one omitted element zeroed and another still old |
| `order.paramWrites` | 6.9.1p10, p11 (every parameter is assigned before the body executes, in no stated order) | any order of the parameters' writes; for volatile parameters, `void f(volatile int a, volatile int b)`, the two orders give different traces | **fixed**: declaration order (`volEntry`) | `Step` entry, `volEntry` |
| `padding.store` | 6.2.6.1p6 (padding bytes take unspecified values when a structure or union is stored); actual padding only (`PadAt`), so a whole-union copy keeps a byte that some member covers, and p7's freedom stays in `padding.member`; also the bytes `PadAt.fam` counts as padding, from a flexible array member's offset to the end of the structure, which C17 6.7.2.1 (Example 2) lets an element occupy, so a copy may also keep them as they are, pointer provenance included; also the padding bits of a byte shared with a named bit-field (the footnote to p6: a structure assignment need not copy padding bits) | any value for the padding bits: any byte for a whole padding byte, or the source's byte copied as it is, a pointer fragment included, as a copy of the whole representation would leave it (6.2.6.1p4, p6; ordinary padding can hold fragments that a `memcpy` put there, 7.24.2.1p2); in a byte shared with a named bit-field, the field's value bits kept and only the padding bits free; for the `PadAt.fam` bytes, also a copy of the source's bytes, as fragments, so the source elements that fit within the structure's `sizeof` keep their provenance (a pointer element copied this way stays a pointer, `Mem.Decode.ptrWhole`, where integer bytes give only `ptrInts`), or the destination's own bytes left as they were, fragments included, since 6.7.2.1p18 lets the assignment ignore the flexible member and Example 2's indeterminate values include the old ones, or those bytes made indeterminate (Example 2: "overwritten with indeterminate values"), so that a later character read of a previously written element takes an unspecified value that repeated reads need not keep (DR 260, DR 451, as for `indet.charRead`); that outcome is listed apart from ordinary padding, and σ_gcc keeps its concrete-byte choice | **partly fixed** for whole padding bytes: any integer byte, so the fragment-preserving copy of ordinary padding is excluded (`PadStore` keeps a padding byte only if it is an integer byte); and three `PadAt.fam` outcomes are excluded, which C17 allows and σ_gcc excludes (it overwrites those bytes with concrete integer bytes): the source copy and the destination left intact, which keep fragments, and the indeterminate overwrite, under which repeated character reads with no write between may disagree; PR 3 tests that σ_gcc's reads of those bytes agree, and tests the two fragment outcomes separately, with distinct unexposed pointers in `src->p[0]` and `dst->p[0]` within `sizeof *dst`: the relation admits `dst->p[0]` as the source's pointer and, in the other test, as the destination's original pointer, and σ_gcc rejects both; **partly fixed** for padding bits in a byte shared with a bit-field, which are kept (`PadAt` excludes the byte) | `PadStore` |
| `padding.member` | 6.2.6.1p7 (a store to a union member: the bytes that are outside that member and correspond to another member take unspecified values) | any byte value for those bytes only, or the bytes left as they were, pointer fragments included, so that an intact pointer in another member keeps its provenance (`Mem.Decode.ptrWhole`), which the same numeric bytes as integers (`ptrInts`) need not; PR 3 adds a relation test that admits both and tells them apart; the union's tail bytes that no member covers are not freed by p7; they are padding, and may change on the same store through `padding.memberEnclosing` (6.2.6.1p6 covers a store into a member object too) | **fixed**: unchanged | every operation that commits a store to a member, inventoried by that operation (assignments, initialisation steps of declarations and literals, register and memory `asm` outputs, byte copies, compare-exchange write-backs, foreign writes; the full inventory is the implementing PR's, section 11). Examples: `Mem.Store`, `Mem.BFWrite` (`Red.bfAssign`) and `Mem.StoreAgg` (assignment to an aggregate member), a failed compare-exchange's write-back into a member (`Mem.CasWriteBack`, which takes a block and offset and calls `Mem.setBytes` directly; a widening test zeroes the wider member of a union, forces a mismatch through `expected = &u.c`, and requires an outcome that changes a trailing byte), an inline `asm` memory output into a member (`"=m"(u.c)`, through `AsmArgs.outMem` and `AsmOps.write`, where `AsmRegion` drops the member identity today, so the output carries it through the asm write path; a regression uses `u.i` in arithmetic afterwards), and a byte copy into a member (`Red.memcpy`, which writes through `Mem.setBytes`: in a fresh `union { unsigned char c; unsigned int i; } u`, copying one initialised byte into `&u.c` stores a value in that member, so p7 applies to the remaining bytes, and a regression reads `u.i` with its own type afterwards), including a store through a saved member pointer (a helper writing through `&u->c` for a heap-allocated `union U *u` still stores into a union member). `Red.member` and `Mem.Store` carry a block and offset, not the enclosing union and member, so that information has to survive into the pointer (section 11). The same holds at the boundary: a foreign helper that receives `&u->c`, writes through it and returns stores into a union member, but `Mem.EnvOps.write` records only an address and a byte, so the write effect itself carries the member path: it names the pointer it writes through, which may be one the units passed, one derived from it by an offset, or one the environment loaded from memory it can reach, such as an exported global (the open semantics permits access through exported symbols and reachable memory, PLAN.md), and the boundary applies it as a store to the member that pointer's recorded path designates. An address alone is not enough: for `union { unsigned char c; unsigned char a[2]; } u`, `&u.c` and `&u.a[0]` have the same address and type, but a write through the first frees `a[1]` (6.2.6.1p7) and a write through the second does not. Tests, separate from section 9's environment reads: such a helper stores into a never-written heap union before a typed read of `u->i`, a no-argument foreign helper loads a pointer to a fresh heap union from an exported global and stores through it to the short member, with the same typed read afterwards, and two otherwise identical foreign writes through `&u.c` and `&u.a[0]` differ in whether `a[1]` becomes unspecified; the test stores through the saved pointer into a heap union whose trailing bytes were never written, so no aggregate zeroing can mask the gap, and then reads `u->i` with its own type. For `union { unsigned b : 1; unsigned long n; } u;`, `u.b = 1` leaves the bytes of `n` outside the bit-field's write unspecified, not never-written; the pre-PR-3 fix covers these paths, and a test reads `u.n` with its own type afterwards, so the character-read rule cannot mask an omission |
| `padding.memberEnclosing` | 6.2.6.1p6 (as docs/C-SEMANTICS.md, *Padding*, reads it: a member store may change the padding of the enclosing structure or union) | any value for the enclosing object's padding bytes, except on the implicit initialisation writes of an omitted subobject, which the widening splits into scalar member writes: 6.7.9p10 and p21 make that subobject's padding zero, so in `struct S { char c; int x; } a[2] = {{1, 2}};` the stores of `a[1].c` and `a[1].x` leave `a[1]`'s padding zero, and a test checks the composed transition | **fixed**: kept (a member store writes only the member's bytes) | every operation that commits a store to a member, the same inventory as `padding.member`, for example `Mem.Store`, `Mem.BFWrite`, `Mem.StoreAgg`, a byte copy into a member (`Red.memcpy`), and stores through a saved member pointer, foreign ones included; a test makes a one-byte `memcpy` into `s.c` of a padded `struct { unsigned char c; int i; }` and copies a padding byte out before any scalar read of it, which must give an unspecified byte, not the never-written case |
| `padding.autoInit` | 6.2.6.1p6, p7 (an automatic structure or union with an initialiser list: its padding and other union members' bytes take unspecified values) | per subobject: any value for those bytes of an explicitly initialised subobject; zero for the padding of an omitted subobject, which 6.7.9p21 initialises as for static storage and p10 zeroes (in `struct S a[2] = {{1, 2}};`, `a[1]`'s padding is zero); PR 3 tests that the relation rejects nonzero padding there. Unnamed bit-fields are the exception, as in `padding.static`: 6.7.9p9 leaves unnamed members indeterminate even after initialisation, and p21 applies to omitted subobjects, so PR 3 also tests that in a partially initialised automatic array of structures with an unnamed bit-field, a character read of an omitted element may observe a nonzero unnamed bit while its named field and ordinary padding stay zero. For an omitted union subobject, p10 zeroes its first named member and its padding, but the bytes that belong only to another member stay unspecified under 6.2.6.1p7: any value, or the value they held (in docs/C-SEMANTICS.md's `c17-12` case, a byte beyond `c` keeps the 42 an initialiser stored, where `Step.initZero` clears it). PR 3 tests that outcome separately from the required zero padding | **fixed**: for a declared object, the prefill is zero (`Step.initAgg` zeroes the object first); this field fixes only that prefill, and padding a later whole-value store writes inside a member (`Step.initAggV` with `PadStore`, `struct Outer { struct S s; } o = { .s = seed };`) is `padding.store`'s, so it may be nonzero; for a compound literal, the indeterminate bytes no initialiser step covers are zeroed and determinate bytes from an earlier evaluation are kept (`Red.litStartAgg`) | `Step.initAgg`, `Red.litStartAgg` |
| `atomic.weakCas` | 7.17.7.4 (the comparison is of memory contents, p3; a weak compare-exchange may fail spuriously) | for a call whose operands and orders are valid (a null `expected` or a forbidden failure order is undefined whatever the comparison, 7.1.4p1, 7.17.7.4p2, and that check is σ-free and precedes the choice): when the representations compare equal (`AtomicSame`, bit patterns for floating types, so `+0.0` and `-0.0` differ), a weak operation succeeds or fails and a strong one succeeds; when they differ, both fail | all of them (`AtomicStep.casOk`, `AtomicStep.casFail`) | `AtomicStep.casOk`, `AtomicStep.casFail`, and the failure write-back's undefined behaviour (`AtomicUBSome.casFailBack`, through `Step.atomicUBSome`) |
| `padding.static` | 6.7.9p10 (padding of an object, or a subobject, initialised implicitly: zero), p19 and p21 (omitted subobjects initialised implicitly, as for static storage), 6.2.6.1p6 (padding of an explicitly initialised structure or union: unspecified), 6.7.9p9 (unnamed members indeterminate), 6.2.6.1p7 (the bytes of a union's other members that are not padding: in `static union { unsigned char a; unsigned char b[2]; } u = { .a = 1 };`, `b[1]`) | per subobject: zero where p10 applies, any value where the subobject is explicitly initialised; any value for the other members' bytes of an initialised union; any value for the bits of an unnamed bit-field, which 6.7.9p9 leaves indeterminate even under implicit initialisation (in an implicitly initialised static `struct { unsigned : 1; unsigned n : 1; }`, the unnamed bit may be nonzero while `n` and the padding are zero; docs/C-SEMANTICS.md, *Known imprecisions*); PR 3 tests that the relation admits a nonzero unnamed bit without changing the named field | **fixed**: zero, as the frontend's data gives it, unnamed bit-fields included | `InitBlock`, `InitMem` |
| `indet.charRead` | 3.19.3 with 6.2.6.1p4, p5 (an `unsigned char` has no trap representation, so an indeterminate one is unspecified); also 6.2.4p2 with DR 260 for a pointer object's own bytes once its pointee has died (the pointer value is indeterminate, and its bit pattern may change) | any byte value for a character read of a never-written byte (`unsigned char a[1]; return a[0];`), and repeated reads with no write between may differ (DR 260, DR 451); the same for a character read of a pointer object's own fragment bytes after the pointee dies, which is a separate choice point from the stable address bytes of a detached copy made while the pointee lived (those copies are not pointer objects and keep the address byte) | **partly fixed**, with two different outcomes. For a never-written byte: any byte, chosen at the first read and then kept, once the pre-PR-3 fix lands (today the load yields `undef`, which a copy carries and a later use such as arithmetic makes `wrong`: docs/C-SEMANTICS.md, *Bytes and the uninitialised-read rule*, *Known imprecisions*). For a dead pointer object's own fragment byte: **fixed** to that byte of the pointer's address under the run's placement (the settled address-byte rule), so it agrees with a detached copy; the other byte values, which C17 also allows for the original object (DR 260), are admitted only by the widening (section 9) | `Mem.Load` of a character type, `Mem.intByte` |
| `strings` | 6.4.5p7 (whether literals with the same elements are distinct arrays), 6.5.2.5p7 (const-qualified compound literals may share storage, with each other and with string literals: `(const char []){"abc"} == "abc"` may be true) | distinct, or storage shared by literals whose overlapping elements agree, suffixes included; each literal keeps its own array, just long enough for its elements (6.4.5p6), so sharing storage never shares bounds (`"b" - 1` stays undefined when `"b"` sits inside `"ab"`). Each literal keeps its own block and extent, and the widening relaxes `Mem.Consistent`'s disjointness for read-only literal blocks whose overlapping bytes agree, so that they can coincide in storage. Provenance recovery comes with that: with both `"ab" + 1` and `"b"` exposed at one address, `Mem.IntToPtr`'s `one` rule (a unique candidate) and `two` rule (adjacency) have no case for overlap, so the widening adds one. `Mem.Reveal.fresh` reveals through `Mem.ValidAddr`, which separately requires disjointness from every revealed block whose lifetime overlaps, so the widening applies the same literal-sharing exception there. The round-trip test starts with neither literal revealed, reveals both (`"ab" + 1` first, then `"b"` at the same address), and checks the integer round trip alongside the separate-bounds check | **fixed**: distinct (`Mem.PtrEq.unknownNe`), for string literals and const compound literals alike (docs/C-SEMANTICS.md, *Compound literals*), lvcc's choice; GCC may merge | `InitMem.strs`, `Linked.strBlock`; for block-scope const compound literals, which are automatic objects (`&(const int){n} == &(const int){n}`), `AllocLocals` and the literal's start rule. Two kinds of sharing are distinct. **Same-object sharing**: identical string literals may designate one array (6.4.5p7), so `"x" - "x"` may be 0, and two const literals with the same type and value may designate one object (6.5.2.5p7), so `&(const int){1} - &(const int){1}` is defined and 0 (6.5.6p7, p9). That needs one block for both, not two blocks at one address, since `Mem.SameObj` asks for one object. **Suffix overlap**: a string literal inside a longer one keeps its own block and bounds, and so does a const compound literal whose elements match another's tail (the tail of `(const int[]){1, 2}` may share storage with `(const int[]){2}`, 6.5.2.5p7; docs/C-SEMANTICS.md, *Compound literals*). For automatic literals the sharing rule must account for later initialisation writes. The sharing choice must stay valid for the objects' whole lifetimes: it is never split while they live (6.2.4p2, 6.5.2.5p5). So literals are shared only if no re-initialisation in their lifetimes can give them different values, and automatic literals share one block only if their lifetimes coincide (the same block, entered once): two equal const literals in nested blocks keep separate blocks, since `Step.nullEnd` frees a block on exit from its scope and the outer object is still alive (6.2.4p2, 6.5.2.5p5); a test checks that the outer pointer stays usable after the inner scope exits. Tests: the subtraction for same-object sharing, of string literals and of const compound literals, the separate-bounds check for overlap, and an address observed before a re-evaluation, with both saved pointers used after it |
| `inline` | 6.7.4p7 (for a function with external linkage and an inline definition in the unit, it is unspecified whether a call uses the inline definition or the external one) | per evaluation of a call: either definition, independently at each evaluation, so two evaluations of one call position may differ | **fixed** per call position for the whole execution (`LinkChoice.inlineAt`, docs/C-SEMANTICS.md, `c17-74`: a model restriction); a call through a pointer in the inline definition's unit is also a call of the function, so 6.7.4p7's choice covers it: C17 admits either body there, and σ_gcc fixes it to the external definition (`c17-73`); `&f` is the external definition's address either way | `LinkChoice.inlineAt`, `LinkChoice.callee`, and link resolution: `Linked.Resolves` fixes `inlineAt` and rewrites the callee before `openInitA` or `closedInitA` starts, so σ_gcc's per-position choice is a startup choice, checked there, not at `Step`. The startup predicate admits only a resolution whose `inlineAt` choices `σ.inline` permits, and startup liveness covers it; PR 4 tests that an external-only test oracle rejects the resolution that selects the inline body and admits the external one. The widening makes the choice per evaluation, so `S_std` admits mixed choices: a test has a loop store two results of one call `f()`, inline definition returning 1 and external returning 2, then evaluate `10 / (r[0] == r[1])`, and requires the undefined-behaviour run in `S_std` while σ_gcc keeps today's single answer, and a second test calls `f` through a pointer in the inline unit and requires `S_std` to admit both results while `&f` is unchanged |
| `vlaSizeof` | 6.7.6.2p5 (where a size expression is part of a `sizeof` operand and its value cannot affect the result, it is unspecified whether it is evaluated) | per such size expression: evaluated or not, with its side effects and undefined behaviour, or neither | **fixed**: the frontend's choice (docs/C-SEMANTICS.md, `c17-119`): `m++` is evaluated in `sizeof(int (*[n])[m++])` and skipped in `sizeof(int (*)[m++])` | the elaborated `sizeof` and its saved bounds; the widening needs the frontend to keep a skipped size expression in the AST, and tests both forms in both outcomes |
| `order.vlaBounds` | 6.8p4 (the size expressions of one variably modified declarator are unsequenced with respect to each other) | any interleaving of the evaluations of the bounds that are evaluated (for `int a[n][m];` with distinct positive volatile `n` and `m`, either read first), with the same exception for a called function's body (6.5.2.2p10) | **fixed**: each bound settled before the next, in the frontend's order (`Step.vlaBoundS`, `vlaBoundV`, `vlaBoundUB`; docs/C-SEMANTICS.md, *Bounds*) | `Step.vlaBoundS`, `Step.vlaBoundV`; the widening test requires both read traces for the volatile case, and an interleaving within a bound: for `int a[(x, y)][z];` with positive, distinct volatile operands, the trace `x, z, y` (the comma orders `x` before `y` but neither before `z`), which a scheduler of whole bounds cannot give; a parameter's bounds form one declarator too, but lean-c-frontend 2ea5ed2 still lowers a parameter's adjusted-away outer bound to a separate expression statement and its retained bounds to `vlaBound` statements, so the frontend must retain the parameter's bound group (a widening prerequisite), and a call-entry regression requires `int f(int n, int a[n++][n++])` to go `wrong`, with no defined continuation; the dimensions of one inline VLA type name are unsequenced too (6.8p4), so `S_std` lifts the sequencing that #294's nested bounds give (`Red.vlaBoundL` settles each bound before the rest), and a test requires the trace `x, z, y` for `sizeof(int[(x, y)][z])` with distinct positive volatile operands; the bounds of an inline VLA type name too, which the frontend evaluates in a synthetic statement expression that suspends the enclosing expression and drops the bound's access footprint (docs/C-SEMANTICS.md, lean-c-frontend#161): the frontend distinction of #161 is a widening prerequisite, met by the `vlaBoundExpr` node of lean-c-frontend 2ea5ed2 (lean-c-frontend#183) with its step rules in this repository's #294, and tests require the `f, h, g` trace for `sizeof(int[f() + g()]) + h()` and the unsequenced-read UB of `sizeof(int[i++]) + i` (6.5p2); a strict undefined-behaviour requirement: the bounds of one declarator form one implicit full expression (6.8p4), so in `int n = 1; int a[n++][n++];` the two modifications are unsequenced and undefined (6.5p2), which today's per-bound settling masks (docs/C-SEMANTICS.md, `c17-117`); `S_std` tracks conflicts across the bounds and goes `wrong` there, with no defined continuation; and a negative test: for `int a[f()][z]` with `f` reading volatile `x` then `y`, the trace `x, z, y` is excluded, while `z` before `x` and `z` after `y` are both possible |
| `placement` | 6.2.4p2 (an object's address is constant over its lifetime, nothing more), 6.5.9p6 (one past an object may equal the next object) | any consistent placement of the blocks no premise pins | all of them (`Mem.Consistent`); revealed blocks at their load addresses (`ImageMem`) | `Mem.Consistent`, `Mem.PtrEq.unknownMay`, `Mem.RevealMore`, `RedUB.placed` |
| `nan` | core C only: 5.2.4.2.2p3 (a quiet NaN propagates through arithmetic) with 6.2.6.1p1 (a value's representation unspecified beyond the stated rules), so the encoding of a propagated quiet NaN is unspecified; the format itself is the target's (implementation-defined, 5.2.4.2.2p1), and the IEEE operations are the dialect's own rules (docs/design/FLOATS.md, F7), not Annex F, which the dialect does not claim | any quiet-NaN encoding of the target's format, sign and payload, for a quiet NaN that an operation propagates from an operand; core C says no more for `fabs` and unary `-` of a NaN (7.12.7.2, 6.5.3.3p3 give only the value), so their sign and payload are choice points too | the propagation points: all of them, within the dialect's `Permitted` (docs/design/FLOATS.md, F9), which is lvcc's narrowing, not C17's freedom; `fabs`, unary `-` and copies: **fixed** to the dialect's exact operations (F9: the payload kept, the sign cleared or flipped, the bits copied), which the widening frees where core C does | the floating `Red` rules, and the atomic floating read-modify-write (`AtomicRMWNew.farith`, `AtomicStep.rmw`), and parameter binding, where a K&R function's `float` parameter narrows the promoted `double` argument (`BindParams.consFlt`), with a test that the callee receives a permitted encoding, not the excluded one; at startup, a static initialiser's NaN is **fixed**, the encoding the frontend's flattened data holds (`InitBlock.objUnit`). A static initialiser whose NaN propagates a quiet NaN (`static float x = NAN + 1.0f;`) is evaluated by the same rules as at run time (6.6p11), except that translation-time evaluation may use more range and precision (6.6p5), a startup choice point that σ_gcc fixes to the run-time format (the frontend folds in binary32 and binary64) and the widening frees with the frontend prerequisite below; `S_std` admits the other payloads there, observable through character reads of `x`; exceptional ones such as `0.0/0.0` are not widened. The pinned frontend folds static floating arithmetic to a `.floatConst` (`StaticInit.staticScalar`), so by startup only the chosen bits remain, and a propagated NaN cannot be told from an exceptional one with the same encoding: retaining the operation, or its classification, is a frontend prerequisite of the widening, and a widening test takes the two cases together. The prerequisite covers every evaluated exceptional floating operation in a static initialiser, whatever the result type, since a fold can also hide one in a non-NaN result: `static int x = (0.0 / 0.0 != 0.0);` can become `.intConst 1`, leaving `StartupOK` no division to check. The test pairs it with the same division in an unselected conditional arm, which is not evaluated and stays defined. A NaN produced by an exceptional condition is not a C17 choice at all: the dialect does not claim Annex F (docs/design/FLOATS.md, F7, F8), so `0.0/0.0` (a division by zero) is undefined by 6.5.5p5, and `inf - inf` (an invalid subtraction, an exceptional condition) is undefined by 6.5p5, not 6.5.5p5; lvcc defines them as its own rules. That is more-defined dialect behaviour (section 2; docs/C-SEMANTICS.md's inventory row `c17-30`, *Floating point*), a fixed point of the dialect, not an outcome of `S_std`, which makes those operations undefined, so the widening admits no other encodings for them, at startup (`static double x = 0.0/0.0;`) or at run time. The field's C17 freedom is the payload of a NaN from an operation C17 itself leaves to the implementation, such as a quiet NaN operand propagating through arithmetic (5.2.4.2.2p3), and the rules consult `σ.nan` only there; a NaN from an exceptional condition takes the dialect's `Permitted` set unfiltered. The same split holds for complex values (`Red.carith` through `CplxArith` and `FComp.Results`, and `Conv.cplxToCplx`, which converts the two components separately): `σ.nan` governs an observable result component that is a quiet NaN propagated from an operand component (`z + 1.0` with a NaN real part, or a conversion between complex formats, `Conv.cplxToCplx`, or between the real and complex domains, `Conv.fltToCplx` and `Conv.cplxToFlt`, which use `FltConv` and can choose an encoding when the precision changes), and not the NaNs that exceptional operations inside GCC's multiplication and division algorithms produce, which are dialect results. PR 4 adds a restricted-oracle test with a quiet-NaN component, for a complex sum, a complex-to-complex conversion, and both mixed-domain conversions (`(float)z` with a quiet NaN in the real part of a `double _Complex`, and a `double` NaN converted to `float _Complex`) |
| `vaEnd` | 7.16.1.3p2 (`va_end` may modify its argument) | the argument's bytes kept, or modified in any way: made indeterminate, or changed to concrete bytes (cleared, say), which a program may inspect through an `unsigned char` lvalue; the ended state is tracked apart from the bytes | **fixed**: made indeterminate (`Red.vaEnd`), lvcc's choice; GCC keeps them. Either way, a later unmatched varargs operation stays undefined. The widening's kept-bytes outcome needs an ended state distinct from an untracked list, since `Red.vaArgReg`, `Red.vaArgOvf` and the `VaListGet`/`VaStarted` fallback do not check `vaLive`; `Red.vaCopy` reads its source through `VaListGet` the same way, so the ended-state check covers the source of `va_copy` too, while an ended destination may still be initialised from a live source. `va_copy`'s source must have been initialised by `va_start` or `va_copy`: 7.16.1.2p2 defines the copy by the uses of `va_arg` that brought the source to its present state, which a byte copy has none of, so C17 leaves it undefined by omission (4p2). `Red.vaCopy` decodes its source's bytes through `VaListGet` and marks the destination live. A byte copy (`memcpy`, or character by character) of an ended list's kept bytes into another `va_list` object does not initialise it either (7.16.1.1p2 requires `va_start` or `va_copy`). A valid list that a foreign variadic function initialised and passed to a callback must stay accepted: the environment supplies its bytes and today sets no `Mem.vaLive`, and today's fallback accepts it (`va_copy_env_empty`, `va_copy_unit_empty`, the latter in unit-owned storage). So the widening tracks initialisation by location, recorded at the boundary as well: the environment's step declares the locations where it initialised a `va_list` and those where it ended one (an addition to its memory effect), and those locations become live, as after `va_start`, or ended, as after `va_end`. A list's lifecycle state is then live exactly when its location was initialised by `va_start`, `va_copy` or the environment and has not since been ended by `va_end`, whatever bytes any outcome left there. That state is necessary, not sufficient: `va_arg` keeps today's checks that the cursor's save and overflow areas are live, that a next argument exists and that its promoted type is compatible (6.2.4p2, 7.16.1.1p2), so a live copy kept past its variadic activation's return is still undefined to advance. A byte copy of a live or an ended list into a fresh object leaves that object untracked, so it is not a valid list (7.16.1.1p2). Copying an unchanged byte from an ended copy `q` back into a live list, local or foreign, leaves it live. A live location can also be consumed: when `ap` is passed as a `va_list` argument to a function that applies `va_arg` to it, the caller's `ap` is indeterminate and may only be passed to `va_end` (7.16p3), which today's semantics defines further (docs/C-SEMANTICS.md, `c17-54`). The widening records that third state per activation, and only when the callee actually invokes `va_arg` on the passed list (7.16p3), keyed by the callee parameter's type: a `va_list` parameter consumes the caller's list, while a pointer to a `va_list` does not (7.16p3's footnote), so the original function may go on using it. On x86-64 the helper's `va_list` parameter points to the caller's object (`c17-54`), so the state cannot sit on the location alone: the helper's `va_arg`s on it stay defined, as many as it makes, and the consumption takes effect for the caller's activation when the call returns, if the helper advanced the passed list; a helper branch that makes no `va_arg` on it leaves the caller's list live. An end effect at the boundary needs ownership evidence: it discharges only a list that the same foreign activation initialised, so each list records its initialising activation, foreign activations included (a second foreign activation that receives the list cannot discharge the first's obligation, 7.16.1p1); a foreign `va_end` of a list a unit activation started is the environment's contract violation, not a discharge, so that activation still owes its `va_end` (7.16.1p1, 7.16.1.3p2), and a test has a foreign helper end a caller-owned list. Foreign code reports consumption too, as part of the library contract and independent of cursor movement: a call that is given the caller's list and documented to use `va_arg` on it consumes it (`vfprintf`, whose `arg` is indeterminate after return, 7.21.6.8p2 and its footnote, even for a format with no conversions that leaves the cursor unchanged), and other foreign effects declare separately whether they advanced a list and whether they consumed it: a foreign helper that takes `va_list *` and calls `va_arg(*p, int)` advances the caller's list without consuming it (the footnote to 7.16p3), so the caller's next `va_arg` stays defined, while a consuming call makes the list consumed for the caller's activation; a test pairs such a pointer-taking foreign helper with the consuming `vfprintf` case. A list consumed for an activation accepts `va_end` there and nothing else, and this check is on every reference to the location, not only `VaListGet`: an ordinary byte copy (`memcpy(buf, ap, sizeof ap)`) or character read of a consumed list before its `va_end` is undefined (7.16p3), unlike inspecting a list already ended. Each live list also records the activation that started it (`va_start` or `va_copy`) and so owes its matching `va_end` (7.16.1p1: in the same function); a `va_end` in another activation, a helper's say, has no corresponding `va_start` or `va_copy` in its function and is itself undefined (7.16.1.3p2), whatever bytes it would leave, so it never discharges the caller's obligation; the starting activation's return without its own `va_end` is undefined too (7.16.1.3p2). `VaListGet`, so `Red.vaArgReg`, `Red.vaArgOvf` and `Red.vaCopy`'s source, applies that check; the two existing fixtures stay as positive tests, and the rejection tests cover both an unchanged and a modified-but-decodable ended list, directly and through a byte copy into a fresh, uninitialised `va_list`, with the live-`ap` case beside them (start `ap`, `va_copy(q, ap)`, end `q`, copy one unchanged byte of `q` into `ap`, then `va_arg(ap, …)` is defined), the same case for a foreign list received by a callback, a byte copy of a live list into a fresh object, on which `va_arg` is undefined, both branches of one `va_list`-parameter helper (one advances the list, the other does not, after which the caller's next `va_arg` stays defined), a foreign `vfprintf` call after which the caller may `va_end` its list but not read the next argument, with an advancing format and with a no-conversion format, a caller whose `ap` a `va_list`-parameter helper advanced with two successful `va_arg`s, after which the caller may `va_end` it but its next `va_arg` is undefined, and so is a `memcpy` of it before that `va_end`, a helper that calls `va_end` on its caller's list, which is undefined and leaves the caller's obligation in place, for kept and for changed bytes, and a caller that returns without its `va_end`, which is undefined, beside the same helper taking `va_list *`, after which the caller's `va_arg` stays defined, and a foreign list passed to a first callback, ended by the foreign function without changing its bytes, and passed in the same storage to a second callback, where `va_arg` is undefined; a test copies an ended list into a fresh `va_list` and requires `va_arg` on the copy to be undefined, while inspecting the copy's bytes through `unsigned char` stays defined, and a regression `va_copy`s from that byte copy and requires the `va_copy` itself to be undefined, so that no later `va_arg` on its destination is reached; a second `va_start` on a live list, and a `va_copy` into a live destination, are undefined at that operation (7.16.1.4p3, 7.16.1.2p2; today `Red.vaStart` and `Red.vaCopy` overwrite a live list and keep it live), with reinitialisation after `va_end` as the positive case; its other tests are that `va_arg`, a second `va_end` and a `va_copy` from an ended list stay undefined with the bytes kept (7.16.1.1p2, 7.16.1.3p2) | `Red.vaEnd` |

`Permitted` also lets an operation on a signalling NaN return any result.
Core C does not define such operations (5.2.4.2.2p3 says only that a
signalling NaN generally raises an exception), so that is more-defined
dialect behaviour (section 2), not a NaN-payload choice, and it is not
part of the `nan` field.

The order of the explicit stores is not a choice. 6.7.9p19 initialises
the explicitly initialised subobjects in list order, while the frontend's steps are in layout
order. The two differ only with designators, and the difference can be
observable. In `int a[2] = {[1] = (a[0] = 9, 2), [0] = 1};` C17 leaves
`a[0]` at 1, while the layout-ordered walk would leave it at 9. The
intake refuses such a list when one of its values may have a side
effect or read an object (`Slice.checkInitOrder`, `slice.init-order`,
until lean-c-frontend#166). The driver also refuses the volatile case
(`Driver/VolInit.lean`). These are restrictions of the supported
domain, not σ choices. The place of the implicit zeroing of an omitted
subobject among those stores is a choice: 6.7.9p19 gives omitted
subobjects no position in the list, so in `int a[3] = { [0] = 1, [2] =
(a[1] = 9, 2) };` `a[1]` may end as 0 or 9 (docs/C-SEMANTICS.md,
`c17-57`). That stays part of `order.init` and `order.litInit`.

The names are provisional. The implementing PR fixes the field types
(section 11).

**The shape of a field.** Each field is a relation `σ.f : P_f → O_f →
Prop` between the field's choice points `P_f` and their outcomes `O_f`,
where `σ.f p o` says that σ permits outcome `o` at point `p`. A rule that
makes the choice has the premise `σ.f p o` for the outcome it takes.
This is the only way a rule reads σ. The trusted base defines C17's
freedom at each point as `C17.f std : P_f → O_f → Prop`.

A field that σ_gcc fixes (marked **fixed** or **partly fixed** in the
table) has every outcome C17 allows in `O_f`, not only the ones σ_gcc
takes. That way `Allowed` can match C17 from the start, and σ_gcc
permits only the outcomes it has rules for. The other
outcomes have no rules yet: the runtime expressions have no form for a
volatile read kept across the right operand's evaluation. Section 9
adds those rules. Until then, the semantics at a σ that picks one of
those outcomes is incomplete, and no theorem is stated at such a σ.
Listing every C17 outcome makes each field's sound relation complete,
but not the whole `Allowed` predicate. An oracle that permits only an
alternative without rules is sound for its field, and representable
now. Whole-step liveness may still reject it: once a volatile compound
assignment's right operand is evaluated, today's only rule takes the
late read, so `Choice.top` can step and that oracle cannot. Such an
oracle need not be `Allowed` until the alternative's rules land.

A field that σ_gcc leaves free (interleaving, aggregate padding,
placement, NaN payloads) stays nondeterministic at σ_gcc. lvcc's compiler picks
one outcome, and that is a refinement, so σ_gcc need not fix more than
today's semantics does.

## 4. `Allowed std σ` and the edition

Decision 70(b) adds the edition to the per-unit profile.
`VerifiedCCSpec/C/Profile.lean` gets:

```lean
/-- The C edition a unit is read under (decision 70(b)). -/
inductive Std where
  /-- ISO/IEC 9899:1999 with its technical corrigenda (`-std=c99`, `-std=gnu99`). -/
  | c99
  /-- ISO/IEC 9899:2011, and 9899:2018, which only corrects C11 and is the
  edition docs/C-SEMANTICS.md cites (`-std=c11`, `-std=c17` and their GNU forms). -/
  | c17
```

and `Profile.std : Std`, with no default value. C23 becomes a third
constructor once the GCC pin moves, without restructuring.

`Allowed` is the trusted statement that σ stays within the editions'
freedom. One σ covers a link, and each unit has its own edition, so
`Allowed` takes the edition of each unit, `stdOf : Nat → Std`. Each
choice point `p` carries the unit it arises in, `p.unit`. A point with no
unit, such as a block's placement, has the same freedom in every
edition. `Choice.top stdOf` is the record that permits every outcome the
editions allow.

```lean
def Allowed (stdOf : Nat → Std) (σ : Choice) : Prop :=
  -- sound, for each field f of the record (written out field by field):
  -- only outcomes the point's own edition allows
  (∀ p o, σ.f p o → C17.f (stdOf p.unit) p o) ∧
  -- live, for whole steps: wherever the semantics at `top` can step, so can it at σ;
  -- `Live` counts neither `Step.envIdle` nor the environment-violation steps
  ∀ L, (∀ u, (L.profile u).std = stdOf u) → ∀ E tr c, Reach L σ E (c, tr) →
    (∃ l c', Live L (Choice.top stdOf) E tr c l c') → ∃ l c', Live L σ E tr c l c'
```

The sound conjunct is the direction principle: σ may narrow the freedom
but never add an outcome. It is checked per point against that point's
own unit's edition, so a C17 unit in the link does not narrow the
freedom at a C99 unit's points.

The live conjunct makes sure σ cannot make the source stuck where C17
lets it go on. Without it, an `Allowed` σ could permit nothing and hide
every behaviour, and "some allowed σ" would gain spurious stuck
behaviours. It is stated for whole steps, not field by field, because
one step can need several fields' permissions at once. With a pending
store in an operand, for example, `order.interleave` may permit only
stepping that operand while `order.store` permits only lifting the
store past the enclosing operator. Each field then permits something,
but together they permit no step.

`Live` is `Step` without `Step.envIdle` and the environment-violation
transitions (`Step.envBad`, the steps to `.envWrong`). Those exist
whatever σ permits, so counting them would let an oracle suppress every
response a contract permits (by excluding the only allocation address
the contract allows, say) and still pass while the call idles forever.
With them left out, wherever `Choice.top` has a response to a pending
external call, σ has a response too. The environment's results still
live in `EnvSpec`: σ restricts only the placements of the blocks they
allocate, and liveness keeps some permitted response. PR 4 tests a
contract with one required return under an oracle that excludes its
address: `Allowed` rejects it, although `Step.envIdle` still steps.

The check covers only states reachable under σ (`Reach L σ E`: from an
initial state, by steps at σ). Some states cannot arise under a given
oracle, and those are not checked. For example, an oracle that keeps two
blocks apart never reaches a state whose recorded comparison says they
are adjacent. There, `Choice.top` could reveal an address while σ could
not, and checking that state would wrongly reject a valid placement
policy.

The guarantee is local. Liveness keeps a next step at each state the
semantics at σ reaches. It does not keep every state reachable, and it
does not keep every undefined behaviour reachable. A fixed order drops
the executions of the other orders, and with them any undefined
behaviour only those executions reach. One example is the early
bit-field read under which `x[(u.a += (u.c = 1, 1)) - 1]++ + x[0]` reaches
an unsequenced conflict, which the fixed late read avoids
(docs/C-SEMANTICS.md, *Known imprecisions*). Dropping those executions
is the safe direction for S(σ_gcc). C17's all-orders reading of 6.5p2,
under which an expression is undefined if some order reaches the
conflict, is S_std's: it is the union over allowed σ once the widening
adds the missing outcomes' rules (section 9).

**Startup.** Once a startup choice reads σ, the live conjunct also
covers initial states: wherever an initial state exists at
`Choice.top`, one exists at σ. The first such choice is the inline
resolution (the `inline` row), which PR 4 makes `openInitA` and
`closedInitA` consult, so PR 4 adds startup liveness over the original,
unresolved link and the same `LinkEnv` (`openInitA` and `closedInitA`
take it, and `closedInitA` refuses an environment override of `main`):
wherever some resolution starts at `Choice.top` for that link and
`LinkEnv`, one starts at σ for the same link and `LinkEnv`, with the same
host arguments for closed startup. A test oracle that excludes both bodies of an inline
function is rejected by `Allowed`. `InitMem`'s reading of σ follows (the
#29 PR, section 6). Otherwise an oracle could permit no
startup padding outcome, pass the step check, and leave a valid link
with no initial state.

The closed semantics needs the same checks. `closedLTS` starts with
`CStep.boot`, which also places the argument strings and `argv`
(`ArgsMem`). Its wrapper also leaves out some open steps
(`VerifiedCCSpec/C/Closed.lean`). The live conjunct therefore covers
`closedInit` with the same host arguments: wherever `Choice.top` has a
startup extended by `ArgsMem`, σ has one. It also covers `CStep` from
states reachable under σ, as it does `Step`. Each boot transition is
guarded too. `CStep.boot`, `CStep.bootUB` and `CStep.bootParamsUB` each
select their own `ArgsMem` witness, with concrete addresses for `argv`
and its strings. Each witness must be permitted. Otherwise one permitted
layout could satisfy liveness while a forbidden one still boots or
yields startup undefined behaviour. The test uses the same host
arguments with an allowed layout and with an excluded one. A second
test checks closed startup liveness per argument list: an oracle that
permits open startup and a closed startup with shorter arguments, but
excludes every `ArgsMem` layout for another argument list that fits at
`Choice.top`, is rejected by `Allowed`.

`Allowed std σ` for one edition is `Allowed (fun _ => std) σ`. A link's σ
is allowed when `Allowed (fun u => (L.profile u).std) σ`.

**C99 and C11/17 have the same freedom today.** Every `C17.f` is the
same function of `std` at both editions. The citation mapping table that
decision 70(b) asks for (docs/C-SEMANTICS.md) gives each field's C99
clause. Where C99's sequencing words differ from C11's (C99 has sequence
points, while C11 has "sequenced before" and indeterminate sequencing in
5.1.2.3p3, 6.5.2.2p10 and 6.7.9p23), the mapping records which reading
the semantics takes. `C17.f .c99` may grow only where C99 provably
leaves more freedom, and σ_gcc must stay within it (section 11). Some
fields have no ISO C99 counterpart, such as `atomic.weakCas`, since C99
has no atomics. The table marks them as such. In a C99 unit the points
of such fields arise only from extensions that the frontend's C99
dialect accepts, and those extensions keep the C11 freedom. The mapping
also records
a known difference in implicit initialisation: C99 (N1256 6.7.8p10)
initialises the members of an implicitly initialised aggregate or union
but does not require its padding to be zero, which C11/17 6.7.9p10 adds,
and this also covers omitted subobjects initialised as for static
storage. The two editions keep the same behaviour now, but the
zero-padding rejection tests of `padding.autoInit`, `padding.static` and
`padding.memberEnclosing` are C11/17 requirements, not carried over to
C99 when the relation is widened; these padding choice points arise in
ordinary ISO C99 initialisation.

**Edition-gated undefined behaviour reads `std` directly, not σ.**

| Rule | C99 | C11/17 | Today |
|---|---|---|---|
| `INT_MIN % -1` (and `/`) | undefined, by decision 70(b) (C99's 6.5.5p6 states its identity only when the quotient is representable; C11 made the case explicit) | undefined, 6.5.5p6 | undefined in both (`intArith`): no change |
| uninitialised automatic object whose address is never taken | no such clause | undefined, 6.3.2.1p2 | only the immediate lvalue conversion is not undefined, in either edition (more defined than C, docs/C-SEMANTICS.md): a copy such as `unsigned char y = x;` copies the indeterminate value, while other uses, such as `return x + 1;`, are already `wrong` (section 9); no change; the strict rule, `S_std`'s, reads `std` |
| loops assumed to terminate | no such clause | 6.8.5p6 | not assumed (`Profile.loops = .preserved`); a later `assumed` value is C11/17-only and reads `std` |
| `realloc(p, 0)` | with `p` a valid nonnull allocation, implementation-defined (7.20.3p1: a null pointer or a unique pointer); with `p` null, `malloc(0)`; with `p` invalid (an interior or already-freed pointer), undefined whatever the size (7.20.3.4p3) | the same cases (7.22.3p1, 7.22.3.5p3, which add that whether the old object is deallocated when no new one is allocated is implementation-defined) | the contract's implementation-defined choice for a valid nonnull `p`, the same in both editions, and undefined for an invalid `p` in both; `realloc(p, 0)` with valid nonnull `p` becomes undefined only in C23, which comes with C23 |

A rule reads the edition of the unit it runs in as `(X.L.profile
u).std`. Besides the edition-gated undefined behaviour, the external-call
rules read it to select an edition-indexed contract (section 7). Decision 70(b) also asks for the `-std=c99` and `-std=gnu99`
dialects, edition-indexed library contracts, and `<threads.h>` refused
in C99 units. Those belong to the edition PRs (section 10, PRs 2 and
2a), not to σ.

Two inputs have a ruling for that PR:

* **C23 modes.** The driver accepts `-std=c2x`, `c23`, `gnu2x` and `gnu23`
  today and passes them to the frontend (`Driver/Args.lean`,
  `knownStd`). PR 2 refuses them at the driver. Reading them as C17
  would quietly give C23-only constructs C17's meaning, and C23 is
  deferred (decision 70's option d).
* **C99 modes.** The driver accepts `c99`, `gnu99` and `iso9899:1999`
  on main and passes them to the pinned frontend, which accepts them
  (the frontend's dialects are accepted, PLAN.md), and they stay
  accepted: nothing in this design depends on refusing them. A
  `-std=c99` unit gets the C17 semantics with its own edition: PR 2 maps
  those spellings to `Profile.std = .c99`, and since every `C17.f` is the
  same at both editions today, only the edition-indexed contracts and
  the edition-gated rules can tell the editions apart.

## 5. σ_gcc and its lemma

`C.Choice.gcc` is the record of the table's σ_gcc column:

* every free field permits all of the outcomes the rules have today;
* every fixed or partly fixed field permits exactly the outcomes lvcc's
  rules take today. These are GCC's for the evaluation orders; for
  `strings` the outcome is lvcc's own, since GCC may merge literals.

The refactor preserves behaviour: S(std, σ_gcc) has exactly today's
steps. The implementing PR checks this mechanically, in both
directions. Today's `Step`, `CStep` and initial-state definitions are
copied into a test module (not the trusted base), and PR 4 proves that
each new relation at σ_gcc is equivalent to its copy. The copies freeze
their helpers too: every definition in their dependency closure that
PR 4 changes (`Red`, `Mem.Load`, `Mem.Aligned`, the decoders, `PadStore`,
`VaListGet`, and any other) is copied with them, so that a change below
`Step` (an unstable read added to `Red` and filtered at the transition,
say) cannot reach both sides. The copied module's remaining
dependencies are checked mechanically against a base-revision manifest:
fingerprints, computed at PR 4's base, of the whole closure rooted at
every frozen relation (`Step`, `CStep`, `openInitA`, `closedInitA`,
`InitMem`, `ArgsMem`), constructors included. The statement-dependency
tool's `depsOf` takes a theorem or definition root and rejects an
inductive, so PR 4 either roots the manifest at wrapper propositions
or extends the tool with an inductive root walker (section 11). The committed
`tests/statement-deps/` goldens cover only the tracked theorem roots, so
they are not enough. A dependency of the copy whose fingerprint differs
from the manifest's fails the check. The copied roots and helpers are
checked against the base too: the test module is generated from PR 4's
base revision by a script that extracts the named definitions and
renames them into the test namespace, and a check regenerates it and
compares. The fingerprints compare after undoing that renaming, since
`StatementDeps.lean` fingerprints constant references by name
(docs/design/HYGIENE.md), so a copied body that was edited before being
copied fails. The equivalence relates states through a projection: any bookkeeping
PR 4 adds (block origin keys, the unstable-read cache, a ghost
placement) is erased, and memories, histories and startup states are
compared after erasure. It is a bisimulation on related states: from
related states, each labelled transition on either side has a
transition with the same label on the other, to related states. The
equivalence
is stated on reachable states, those reached from a startup state by
steps. On an arbitrary state it would fail. Today's `Step.volUB` can
use `Mem.RevealMore.refl` on an inconsistent memory, while the guarded
rule has no consistent placement there even at σ_gcc. And a consistent
placement alone is not preserved by every step: `Step.nullEnd`'s
`freeAll` can reset a dead block's death time in an `.endBlock`
continuation. If PR 4 states the equivalence under an explicit
invariant instead, the invariant includes the live-scope and lifetime
facts that reachability gives. Tests alone would
pass if a guard dropped an untested transition or a rewrite added one.
The existing semantics tests (`VerifiedCC/C/SemTests*.lean`) must still
hold unchanged at σ_gcc, as regression coverage.

The lemma is trusted in its statement. It covers every assignment of
editions to units, which includes every single edition:

```lean
theorem Choice.gcc_allowed : ∀ stdOf, Allowed stdOf Choice.gcc
```

Its sound conjunct is by construction. For a free field, `σ_gcc.f` is the
rules' own side conditions, which `C17.f` states. For a fixed field it
is the outcomes that `C17.f` lists and the rules take.

For most fields, the live conjunct holds because no rule exists yet for
an outcome σ_gcc excludes. A step at `Choice.top` therefore takes only
outcomes that σ_gcc permits, and it is a step at σ_gcc.

The unstable character read is the exception: PR 4 adds its rule
(section 9). There the proof shows something weaker. Wherever
`Choice.top` can take an unstable read, a stable successor exists at
σ_gcc. It does not show that the same step survives. When the widening
adds the other rules (section 9), liveness is proved again with them. Section 6 makes it a main statement,
so a reader sees that the semantics the theorems use is one that C17
allows, for both editions.

## 6. The change to `Correctness.lean` (waits for Kim)

The semantics takes σ as an argument, `C.openLTS (L : Linked) (σ :
Choice) (E : EnvSpec)`, and so do `C.closedLTS` and `C.Step`. The
statements take σ as a parameter next to the C-level target `T` and are
instantiated at `C.Choice.gcc`. The proposed text follows, with
docstrings abbreviated where they do not change, and with a new
paragraph in the module documentation.

The new paragraph, after *Reading the refinement statement*:

```lean
/-
## The choice record

The source semantics is read at the choice record `C.Choice.gcc`
(`C.openLTS (srcOf T units) σ E` with `σ = C.Choice.gcc`;
docs/design/CHOICE-ORACLE.md): the choices lvcc makes within C17's
unspecified behaviour (3.4.4), one field per choice, each citing the
clause whose freedom it resolves. `GccChoiceStatement` states that the
record stays within that freedom for every assignment of editions to
units (`C.Allowed`, `C.Std`). The statements say nothing about the other
allowed records; widening them to every allowed record is a later
milestone (docs/design/CHOICE-ORACLE.md, section 9).
-/
```

The statements:

```lean
/-- **The choice record lvcc implements stays within C17's freedom**, for
every assignment of editions to units (`C.Allowed`). Each choice it
permits at a point is one that the point's unit's edition allows. From
every state reachable at it, it has a successor wherever the semantics
with every implemented outcome permitted (`C.Choice.top`) can step, at
startup too. That successor need not be the same transition, and C17
alternatives that have no rules yet are not covered. -/
def GccChoiceStatement : Prop := ∀ stdOf : Nat → C.Std, C.Allowed stdOf C.Choice.gcc

/-- **Theorem 2 (refinement, …), for a C-level target and a choice
record.** … The source semantics is read at the choice record `σ`
(module documentation, *The choice record*); the main theorem is about
`Target.x86_64_linux` and `C.Choice.gcc` (`RefinesStatement`). -/
def RefinesAt (T : Target) (σ : C.Choice) (compile : Compiler) : Prop :=
  ∀ (E : C.EnvSpec) (units : List (Opts × Ast.Program)) (bases : List (List Nat)) (foreign : List Link.Component)
    (envRet : Label) (L : Link.Linked) (st : Link.Linked.Stack) (s₀ : MachineState),
    LinkedFrom compile units bases foreign envRet L → (srcOf T units).WF → Open.LinkLoaded L st (ifaceOf T units) s₀ →
    (∀ x, Open.footprint L st (ifaceOf T units) x → E.imageArea x) →
    ∃ c₀, ImageStart T σ units L s₀ c₀ ∧
      Refines (Open.lts (Open.image L st (ifaceOf T units))) (Open.init s₀) (C.openLTS (srcOf T units) σ E) c₀

/-- **Theorem 2, its statement for x86-64 Linux**: `RefinesAt` at the
C-level target of the x86-64 instance and the choice record lvcc
implements. -/
def RefinesStatement (compile : Compiler) : Prop := RefinesAt Target.x86_64_linux C.Choice.gcc compile

/-- **Theorem 2' (no unexpected stuck states), its statement.** … The
source semantics is read at `C.Choice.gcc`. -/
def NoStuckStatement (compile : Compiler) : Prop :=
  ∀ (E : C.EnvSpec) (units : List (Opts × Ast.Program)) (bases : List (List Nat)) (foreign : List Link.Component)
    (envRet : Label) (L : Link.Linked) (st : Link.Linked.Stack) (s₀ : MachineState),
    LinkedFrom compile units bases foreign envRet L → (srcOf Target.x86_64_linux units).WF →
    Open.LinkLoaded L st (ifaceOf Target.x86_64_linux units) s₀ →
    (∀ x, Open.footprint L st (ifaceOf Target.x86_64_linux units) x → E.imageArea x) →
    (∀ u ∈ units, Intake u.2) →
    ∃ c₀, ImageStart Target.x86_64_linux C.Choice.gcc units L s₀ c₀ ∧
      ∀ bt, Behaves (Open.lts (Open.image L st (ifaceOf Target.x86_64_linux units))) (Open.init s₀) bt →
        ∃ bs, Behaves (C.openLTS (srcOf Target.x86_64_linux units) C.Choice.gcc E) c₀ bs ∧ bt.Improves bs ∧
          ∀ tr, bs ≠ .stuck tr

/-- **The safe-program corollary, for a C-level target and a choice
record.** … Safety is of the source read at `σ`, as is the behaviour
it yields. -/
def SafeAt (T : Target) (σ : C.Choice) (compile : Compiler) : Prop :=
  ∀ (E : C.EnvSpec) (units : List (Opts × Ast.Program)) (bases : List (List Nat)) (foreign : List Link.Component)
    (envRet : Label) (L : Link.Linked) (st : Link.Linked.Stack) (s₀ : MachineState),
    LinkedFrom compile units bases foreign envRet L → (srcOf T units).WF → Open.LinkLoaded L st (ifaceOf T units) s₀ →
    (∀ x, Open.footprint L st (ifaceOf T units) x → E.imageArea x) →
    (∀ c₀, ImageStart T σ units L s₀ c₀ → Safe (C.openLTS (srcOf T units) σ E) c₀) →
    ∃ c₀, ImageStart T σ units L s₀ c₀ ∧
      ∀ bt, Behaves (Open.lts (Open.image L st (ifaceOf T units))) (Open.init s₀) bt →
        ∃ bs, Behaves (C.openLTS (srcOf T units) σ E) c₀ bs ∧
          (bt = bs ∨ (∃ tr, bs = .envBad tr ∧ bt.HasPrefix tr) ∨ ∃ tr, bt = .fault tr ∧ bs.HasPrefix tr)

/-- **The safe-program corollary, its statement for x86-64 Linux**:
`SafeAt` at `Target.x86_64_linux` and `C.Choice.gcc`. -/
def SafeStatement (compile : Compiler) : Prop := SafeAt Target.x86_64_linux C.Choice.gcc compile
```

The other definitions:

* `srcOf` is unchanged. Its profile now carries `std` through
  `Opts.profile`, and its docstring names it.
* `C.StartsAt S σ m` (new, in `VerifiedCCSpec/C/Step.lean`) is the
  oracle-aware startup check of section 6: the memory `m` of the linked
  program `S` has a placement σ permits for that link (placement
  policies are keyed by link and block origin, section 6, so two links
  with the same startup memory may get different answers) that is consistent with its recorded constraints,
  already-revealed addresses included, without pinning unrevealed
  statics. `ImageStart` takes σ and checks it on its own memory
  witness, the one it matches against the image, so the check also
  covers the undefined-startup branch, where that memory is otherwise
  discarded (an oracle that rejects a revealed address of the loaded
  image cannot reach `.wrong` through another abstract startup memory):

  ```lean
  def ImageStart (T : Target) (σ : C.Choice) (units : List (Opts × Ast.Program)) (L : Link.Linked)
      (s₀ : MachineState) (c : C.State × List C.Event) : Prop :=
    (srcOf T units).WF ∧ c.2 = [] ∧ ∃ m, C.InitMem (srcOf T units) m ∧ C.StartsAt (srcOf T units) σ m ∧
      ImageMem T units L s₀ m ∧
      ((C.StartupOK (srcOf T units) σ m ∧ c.1 = .wait [] m) ∨ (¬ C.StartupOK (srcOf T units) σ m ∧ c.1 = .wrong))
  ```

  `C.StartupOK` takes σ too, in both branches: its placement-quantified
  tests range over the placements σ permits, so an aligned-only oracle
  cannot select `.wrong` through an excluded misaligned placement of a
  static `(int *)a` initialiser; the aligned-only regression includes
  `ImageStart`. At σ_gcc `C.StartsAt` holds of every startup memory (σ_gcc permits
  every placement), so the GCC instances lose nothing; PR 4 proves that
  lemma, and tests the rejected-address case with a normal start and
  with an undefined static initialiser.
* `ImageMem` is unchanged. `C.InitMem` takes no σ
  until placement pinning (section 9). The startup fields (`strings`,
  `padding.static`, and `placement`'s startup constraints) are
  therefore consulted by no rule in PR 4, apart from `C.StartsAt`'s
  compatibility check of the startup memory with `placement`. `placement`'s runtime choices
  are gated in PR 4. These are every rule, in `Red`, `RedUB` or `Step`,
  whose outcome depends on a placement or that picks a `Mem.RevealMore`
  witness. They include:
  * the outcome of an unspecified pointer comparison
    (`Mem.PtrEq.unknownMay`);
  * a revealed address (`Mem.RevealMore`) and a pointer's integer value
    (`PtrToInt`);
  * the undefined-behaviour rules `RedUB.ptrToIntRange` and
    `RedUB.placed`;
  * the direct `Step` rules `Step.volUB`, `Step.atomicUB`,
    `Step.atomicVolUB`, `Step.volRMWUB`, `Step.exprAggUB` (which chooses
    its own `RevealMore`), `Step.asmVolRMWConflictUB` (which keeps only
    the first event of its `VolRMW` witness), `Step.asmVolUB`,
    `Step.asmRetVolUB`, `Step.asmUB`, and `Step.asmS0UB`, which chooses its
    own complete placement with `RevealMore` and discards it on the way
    to `.wrong`, not through `Step.asmUB`; an operandless `asm` fixture
    whose precondition fails only at a forbidden address requires the
    allowed start and rejects the forbidden UB transition.

  Each such rule carries its placement witness to a guard that σ
  permits that placement. The rule is general: every rule that selects
  a placement-dependent witness and then discards it, on the way to
  `.wrong`, a terminal state or a violation, guards each witness it
  selects, so the list above is not the inventory. The terminal and
  boundary paths are among them: `Step.callInUB`, `Step.exit`,
  `Step.abort`, `Step.asmStoreUB`, `Step.extRetNoreturnUB`, and the
  valid prefixes of environment and asm violation events, including
  `callInUncovered` (the `EnvOps` and ABI witnesses are guarded; the
  negated checks stay σ-free). So is startup's `StaticExprUB`, which
  searches a `RedStar` prefix and then a `RedWrong` witness: each step of
  the prefix and the terminal witness are guarded, outside the negated
  definedness tests.

  `placement` is a predicate on whole placements, fixed for the run, not
  a choice made afresh at each point. Block identifiers are local to a
  run, while `Allowed` checks one oracle against every link with the
  given editions, so a placement policy is keyed by its context, not by
  bare block identifiers: its point names the link and each block's
  origin (the static object or literal it holds, or the allocation's
  site, activation path and occurrence: two loop iterations executing
  one `__builtin_alloca` site in one invocation give two blocks live
  together, so each allocation occurrence has its own key, the count of
  earlier allocations at that site in that activation; a test keeps two
  such blocks live at once at σ_gcc and under a restricted oracle). An oracle that aligns one link's block
  for a cast test then says nothing about another link's block with the
  same identifier, and cannot exclude that link's startup witnesses. The
  `Allowed stdOf σ` signature is unchanged. Every guard asks for a placement
  that σ permits and that is consistent with the memory's recorded
  constraints. When a step relied on σ, a later step stays consistent
  with it. For example, a cast succeeds because every placement σ
  permits is aligned. A later conversion to an integer can then only
  reveal an address from those placements.

  A fresh witness at each step does not by itself give one placement for
  an infinite run. For example, a policy "some block is at address 0"
  has a witness for every finite prefix, using a block not yet
  allocated, but none for a run that allocates every block. `Allowed`
  therefore requires the placement predicate to be closed: a placement
  is permitted if each of its restrictions to finitely many blocks
  extends to a permitted placement. Closedness alone is not enough:
  a run that dropped an observation's constraint could take
  incompatible witnesses, each permitted. So the obligation has two
  parts. First, finite-prefix compatibility: the constraints a run
  records only grow along it (persistent dead-block constraints
  included), block origin keys are stable (foreign and startup
  allocations included), and every subwitness of a fused step joins
  them, so each finite prefix has one permitted placement consistent
  with all its witnesses. Second, each block's address ranges over a
  finite set, so a closed predicate turns those prefix witnesses into
  one global witness, consistent with 6.2.4p2 over the whole run (by
  König's lemma). σ_gcc permits every placement, so its predicate is
  closed. Committing one ghost placement per run at startup is the
  alternative (section 11). Closedness needs one fixed policy for the
  run: `σ.placement` is a single predicate on whole placements of the
  link (keyed by block origin), and every guard uses its projection onto
  the blocks present at that step. Its choice point is not the current
  block set, since an oracle that chose afresh per block set could make
  an unrevealed `char` array aligned for a cast and then admit misaligned
  addresses for the same array after another allocation, with a
  permitted witness at every step. A test casts such an array to `int *`
  under an aligned-only oracle, allocates another block, then reveals
  the array's address, which must be aligned.

  An allocation keeps a permitted placement. The guard sits on the
  positive transitions that allocate: the `Step` rules that use
  `AllocLocals` or `Enter`, and those that bind parameters
  (`BindParams`, on internal calls, callbacks and `CStep.boot`) or
  allocate a variadic call's two blocks (a `CallStep.internalVa`
  witness), and those that allocate directly: `Step.vlaAllocV` and
  `Step.alloca`. For these two, a test has the unrestricted allocation
  succeed, and excluding its placements removes that success without
  enabling `vlaAllocUB` or `allocaUB`, which stay σ-free. Each checks that the successor memory has a permitted
  placement. For calls the guard is a premise of `Step.call` on the
  witness it selects, not a premise inside `CallStep`: `CallStep` is the
  relation `Step.callUB` negates, so a guard there would turn an excluded
  placement into undefined behaviour instead of an unavailable choice.
  `AllocLocals`, `BindParams` and `CallStep` themselves are unchanged,
  since the UB checks (`blockUB`, the jump checks, `callUB`, `callInUB`,
  `bootParamsUB`) negate them. A call-entry test under an oracle that
  forbids the parameter block's placement has neither the forbidden
  success nor spurious undefined behaviour. A variadic call-entry test
  under an oracle that forbids the save-area block's placement while
  permitting the ordinary parameter blocks has the same two properties,
  and a second oracle permitting both still has the successful call. Otherwise
  an oracle could require the new block to overlap a live static, and
  the run would continue with no permitted placement, making the
  quantified tests vacuously true. `Step.blockUB`'s negated allocation
  check stays σ-free, so excluding a placement makes an allocation stuck,
  not undefined. So do the other negated uses of the allocation check:
  `Enter.block`, which `Step.gotoUB` and `Step.switchEnterUB` negate.
  A jump into a block that fits at an unrestricted placement is not
  undefined because σ forbids that placement. PR 4 adds a regression for
  a plain allocation, one for a `goto` into a block, and one for a
  `switch` that enters a block at a case label (`Step.switchV`,
  `Step.switchEnterUB`): it succeeds at a permitted placement and, when
  the oracle excludes that placement, has neither the forbidden
  successor nor spurious undefined behaviour. The
  environment's validity check stays σ-free too. `Mem.EnvBadOps.allocBad`
  negates `ValidAddr`, so if it read σ, an otherwise valid environment
  allocation at an excluded address would become `Step.envBad`, a false
  contract violation that `Beh.Improves` would then excuse. The
  placement chosen by a valid environment allocation, or by any valid
  prefix of a violation event, is guarded instead. A test checks that
  excluding a valid environment allocation's address makes it
  unavailable, not a violation. A second test covers a terminal
  response: `Step.extRetNoreturnUB` accepts valid `EnvOps` and then drops
  their memory when it steps to `.wrong`, so a permitted `_Noreturn`
  return whose effects allocate has its UB transition at an allowed
  address and none at an excluded one.

  Alignment and the other quantified tests read σ only antitonically
  (section 2). At σ_gcc they are today's tests, so the steps are
  unchanged. A σ therefore cannot forbid a placement and still observe
  its equality or address result, or reach undefined behaviour through
  it. Every successful placement-dependent transition needs a permitted
  witness, so a quantified test that holds vacuously never makes an
  operation succeed. Take a σ that is incompatible with the startup
  memory, for example one that forbids the recorded address of a
  revealed static. Whole-step liveness alone does not catch it, since
  `openInit` can already give a final `.wait [] m` state and a run can
  end without a guarded transition. So the startup predicate at σ
  checks it directly: it admits a startup memory only if some placement
  σ permits is consistent with that memory's recorded constraints,
  without pinning unrevealed statics. A σ that conflicts with every startup
  memory of a link is then not `Allowed`, by startup liveness (section
  4). PR 4 tests a test oracle that conflicts with a revealed address:
  it has no initial state for that memory, and when that is the link's
  only startup memory, `Allowed` rejects it. That needs no image pinning. `InitMem` gives today's
  outcomes, which are σ_gcc's. A σ that
  picks a different startup outcome is one at which no theorem is
  stated. The #29 PR, which changes `InitMem` in any case, makes
  `InitMem` and `Linked.strBlock` read these fields. The typed static
  initialisers' checks (`StartupOK`, `StaticExprUB`) see the restricted
  placements earlier, in PR 4, together with the `C.StartsAt` guard:
  otherwise an aligned-only oracle passes `StartsAt` and still starts in
  `.wrong` because `StartupOK` considers an excluded misaligned address.
  That needs neither image pinning nor a change to `InitMem`. Their placement-quantified tests range
  over the placements σ permits, antitonically, as at run time. For
  example, a static `(int *)a` initialiser for a `char` array is not
  undefined when the startup policy permits only aligned addresses for
  `a`. PR 4 tests both open startup (`openInit`) and closed startup
  (`CStep.bootUB`).
* `TotalStatement`, `TotalIntakeStatement` and `TotalWTStatement` are
  unchanged.

`scripts/main-statements.txt` gains `VerifiedCCSpec.Correctness
VerifiedCC.Main.GccChoiceStatement`. It is proved by `theorem
gcc_choice : GccChoiceStatement` in `Main/Theorems.lean`, listed in
`scripts/main-proved.txt`. `scripts/check-axioms.sh` checks that a proved
row's type is the statement applied to the compiler, so it learns that
this statement takes no compiler (section 11). Its self-test keeps
the rejection of an ordinary compiler theorem whose statement is a bare
`Prop` (`scripts/check-axioms.sh`), and it adds a positive test for the
one designated compiler-free statement.

The statement dependencies change in the expected way. Each refinement
statement gains `C.Choice`, `C.Choice.gcc` and the σ argument of
`C.openLTS`, and `GccChoiceStatement` brings `C.Allowed`, `C.Std` and the
`C17.*` freedoms into the trusted base.

## 7. One semantics, one interpreter, one progress proof

Decision 72(b) says: "There is still one set of rules, one interpreter
and one progress proof."

* **One set of rules** (until the widening, whose S_std is a separate
  trusted definition by decision 72(d), section 9). σ is an argument of the existing rules, consulted
  through the premises `σ.f p o` of section 3. These premises sit on the
  `Step` rules that take a transition, never on `Red`, on `Plug`, or on a
  relation that an undefined-behaviour rule negates (section 2). `Plug`
  stays structural and unfiltered. `ExprConflict` uses it to find
  conflicts that have already occurred, and `CallReadyIn` uses it under
  `Red.compoundRead`'s negated premise. Filtering it could hide a
  conflict and admit a volatile event before the undefined behaviour.
  The oracle is checked only when `Step` selects the position it steps. No rule is duplicated
  per field or per outcome, and there is no separate "lvcc semantics"
  beside a "C17 semantics". `Std` is read by the edition-gated UB rules
  and by the external-call rules. Call admission and return select the
  contract by symbol alone today (`E.contract`). With edition-indexed
  library contracts (PR 2), they select it by the calling unit's
  edition, and the response keeps that selection. Every reader of a
  contract's library clauses (`.pre`, `.allowed`) is indexed, not only
  the call and return rules: `FltCallOut` and `CallReady`, which
  `Step.callUB` reads, `CallStep.external`, `ContractOK` (so
  `EnvViolation` and `Step.exit`), `Step.extRet`, `Step.envStep`,
  `Step.extRetNoreturnUB`, and `CStep.mainRet` and `CStep.mainRetUB`.
  Only the library
  clauses are indexed. The definition metadata (`Contract.type`, and the
  home unit and type recorded in `Mem.extDefs` and checked by
  `ExtDefAgrees`) stays symbol-wide, shared by both editions, so a
  mixed-edition link cannot record conflicting metadata for one
  definition and take `Step.callUB` on a compatible call. PR 2 tests a
  call from one edition followed by a call from the other to the same
  definition, with no undefined-behaviour transition.
* **One interpreter.** The reference interpreter is the frontend's
  `CFrontend.Interp` (PLAN.md, *The reference interpreter is the
  frontend's*). This repository has no executable C semantics, and the
  refactor adds none. The interpreter's planned soundness result is
  stated against the semantics as "permitted at some allowed σ".
  * If every choice the interpreter makes (orders, literal sharing,
    placements, startup state) is one σ_gcc permits, the result holds
    at σ_gcc. An order σ_gcc permits is not enough: an interpreter that
    merges `"x"` literals still disagrees with σ_gcc (6.4.5p7).
  * If it explores an order that σ_gcc excludes, such as a volatile
    right operand read after the RMW's read, its witness is C17's, and
    the soundness result takes that σ: one oracle, `Allowed`, that
    permits every choice of the whole run, not a pointwise permitted
    trace. Its rules come with section 9.
* **One progress proof.** `C.progress_units` is proved once, at σ_gcc,
  by the existing proof with σ threaded through. The liveness conjunct of
  `Allowed` makes a σ-generic progress proof possible later (section 9),
  without a second proof. Liveness alone does not give it: the conjunct
  transfers a successor only where `Choice.top` steps from the same
  state, and an allowed σ can reach states that `Choice.top` does not
  (the aligned-only cast test of section 10 succeeds where `Choice.top`
  has the undefined-behaviour transition). So the progress proof is
  stated over an invariant `Inv L E`, the well-formedness a progress proof
  carries (typed and scoped code, a consistent memory, a
  well-formed continuation and stack), not over reachability at one σ. It
  has two parts: every transition of `Step L σ E` at any σ preserves
  `Inv`, and `Choice.top` has a step from every nonterminal state
  satisfying `Inv`. The claim keeps `C.progress_units`' domain
  hypotheses: it is about the open semantics (`C.openLTS`), for
  `L.target = Target.x86_64_linux`, and each unit is `Typed` and
  `Scoped`. A closed-semantics progress claim would need the hosted
  `main` and boot hypotheses as well, since a typed link without `main`
  has no boot step. `Reach` alone starts
  from any startup state `openInit` admits, which asks only for linkage
  well-formedness, and there a state may have no step by design (`Typed`
  excludes, for instance, the `#pragma STDC FENV_ACCESS ON` that
  `pragma_fenv_stuck` shows has no step; `Allowed` does not ask
  `Choice.top` to step there). For links meeting the hypotheses, `Reach L
  σ E` implies `Inv`, and liveness then gives a step at σ from every
  nonterminal σ-reachable state. Proving the first
  part for every σ, not only σ_gcc, is the milestone's (section 9); PR 4
  proves both parts at σ_gcc and `Choice.top`, which is what keeps one
  proof.

**No proof may rely on determinism** (decision 72(a)). No simulation
proof may use the uniqueness of a σ-consulting transition at σ_gcc to
justify a match or to drop a case. Positive facts about σ_gcc's outcome
(that it permits the stored value, that it rejects every reread) are
allowed, and the guard proofs need them, even though together they imply
uniqueness at that point. A proof picks the source step that matches
the target's, which needs existence, not uniqueness. Lemmas about
functions the semantics computes are unaffected, such as `resolve_det`
and `ptrAdd_det` (no σ choice is involved). The implementing PR adds
this to docs/design/HYGIENE.md's review checklist.

## 8. The direction principle (PLAN.md note)

This PR adds a dated note to PLAN.md, *The source semantics*, under
*Nondeterminism*:

> Direction principle (decision 72, 2026-12-17): `Allowed` must match
> C17; σ_gcc must satisfy `Allowed`; no proof may rely on determinism
> (docs/design/CHOICE-ORACLE.md).

## 9. Later work: the widening milestone (unnumbered)

Decision 72(d) and (e) schedule two pieces of work after the refactor,
alongside the external C99 bridge.

**Widening (decision 72(d), option c).** The statements' source becomes
S_std, C17's behaviour set for the unit's edition within the modelled
domain: single-threaded hosted programs (thread creation, 7.26.5.1, is
an environment violation today, `VerifiedCCSpec/C/Env.lean`) and the
constructs the semantics covers, with the theorem premises and the
bridge stated on that domain:

* the behaviours of S(std, σ) for every σ with `Allowed std σ`;
* the C17 undefined behaviour that lvcc defines, made undefined again
  (section 2).

The second item is the widening's S_std work. docs/C-SEMANTICS.md marks
each such place "more defined than C"; the full inventory is its *More
defined than C17* table (rows `c17-1` onward, `c17-123` the last at this
writing), whose entries the widening sorts into choice restrictions,
strict undefined behaviour and restrictions of the supported domain. The main groups are:

* uses of indeterminate values that C17 makes undefined and lvcc
  defines, such as the lvalue conversion of an uninitialised automatic
  object whose address is never taken (6.3.2.1p2). A character copy of
  an object's representation stays defined (6.2.6.1p4, p5), except an
  lvalue conversion that 6.3.2.1p2 covers (`unsigned char y = x;` for a
  never-address-taken uninitialised automatic `x` is undefined in
  `S_std`), and so does
  the zero that lvcc gives indeterminate padding and unnamed bit-fields
  at startup. That zero narrows the representation (`padding.static`)
  and adds no undefined behaviour. The rules are added use by use, each
  citing the clause that makes the use undefined;
* bounds that lvcc reads wider than C17 does: a character view bounded by
  the whole object, and rows of arrays of arrays;
* sequencing: the operators on `_Atomic` objects are sequenced as the
  generic functions are (6.5.2.2p10), so `x = x++` on an `_Atomic int`
  is defined, where 6.5p2 makes it undefined;
* conversions and compatibility: a `void *` that did not come from the
  destination type, converted to it misaligned (6.3.2.3p7), which lvcc
  defines including the round trip of a misaligned pointer through `void *`
  (`void_ptr_round_trip`, `c17-4`): 6.3.2.3p7 applies to the conversion
  from `void *` whatever the value's history (`void` is an incomplete
  object type, 6.2.5p19, so `void *` is a pointer to an object type;
  C99's p7 names incomplete types explicitly), so `S_std` makes it
  undefined in both editions, and the fixture records lvcc's extension, not a strict
  requirement; and structure types whose members differ only
  in an alignment specifier, which lvcc treats as compatible.

S_std gets an undefined-behaviour rule for each of them, read only by
S_std. S_lvcc keeps its definition, which is the safe direction. Some
outcomes also need finer memory state than today's bytes. Writing one
bit-field fills its byte (`Mem.BFWrite.fill`), so an unwritten named
neighbour in the same byte becomes determinate, though C17 leaves it
indeterminate (docs/C-SEMANTICS.md, `c17-26`); the never-written-byte
rule cannot recover that once the byte is written, and the neighbour is
not padding. Per-bit determinacy (the stacked design PR, #280) is then a
widening prerequisite, and a test makes two character reads of that
byte that may differ in the unwritten field while keeping the written
bits; σ_gcc is unchanged. Some
strict rules need information the frontend drops, which is then a
widening prerequisite. For example, the frontend drops `va_start`'s
second operand (docs/C-SEMANTICS.md, `c17-52`), so in `f(int a, int b,
...)` the calls `va_start(ap, a)` and `va_start(ap, b)` reach the same
AST node, though 7.16.1.4p4 requires `b`. The frontend must retain the
operand or its validation result, covering all of 7.16.1.4p4's
restrictions on the rightmost parameter, not only its name: a
`register` declaration, or a type that the default argument promotions
change, such as `short`, is undefined too (docs/C-SEMANTICS.md). A
paired test checks that the first call is undefined in `S_std` and the
second is not, and a negative case names the rightmost parameter
correctly when it is declared `register int` or `short`, or with an
array or function type (adjusted to a pointer), each beside its
explicitly pointer-typed counterpart, which is valid, so that a
validator that checks only the adjusted type fails. Likewise for
`[static n]` parameters: `int a[static 4]` and `int *a` elaborate to
the same parameter type, but passing a one-element array is undefined
only for the first (6.7.6.3p7), even if the callee never dereferences
it. The frontend must retain the minimum bound (docs/C-SEMANTICS.md,
*Known imprecisions*), on the declaration the call sees, not only on the
definition: with `void f(int a[static 4]);` visible to a caller and `void
f(int *a) {}` defined in another unit, 6.7.6.3p7 still applies to the
call, and a separate-unit regression passes short and sufficient
arguments; and on the resolved callee's definition too: a call through
`void (*)(int *)` to a function whose definition alone declares `int
a[static 4]` is a call to that function, so an inverse test passes short
and sufficient arrays through the pointer, and tests pass a short and a sufficient array at
call entry, and at closed startup, where `CStep.boot` binds `main`'s
parameters without `CallStep`: `main(int argc, char *argv[static 3])`
is undefined in `S_std` with one argument (the model supplies exactly
`argc + 1` slots) and boots normally with two, even if its body never
reads `argv`.

S_std is specified on its own, as a separate trusted definition (decision
72(d), option c). It does not use the rules of S(std, σ), and it does not
use `Allowed`, which mentions S(σ)'s `Step`. Otherwise the implementation
rules would stay among the theorems' statement dependencies
(docs/TRUST.md). The intended characterisation of S_std is the union of
S(std, σ) over allowed σ, with the strict undefined behaviour above
replacing, not joining, the continuation at its first strict UB point:
a run that reaches one goes `wrong` there and has no defined
continuation in S_std. For a never-address-taken `unsigned char x`,
`unsigned char y = x;` followed by a volatile store has the store in
lvcc's trace, but in S_std the run goes wrong at the copy, and the
store trace is not in S_std. That characterisation is a design target, not a theorem of the
milestone. The milestone proves one bridge theorem: S_lvcc = S(std,
σ_gcc) refines S_std.

The main statements are then stated end to end against S_std. The
bridge is used in their proofs and is not registered as a main
statement. Otherwise S_lvcc, `Choice.gcc` and the implementation rules
would stay in the tracked statement-dependency closure
(docs/design/HYGIENE.md). `GccChoiceStatement` stops being a tracked
main statement too.

Startup has the same issue. `ImageStart` calls `C.InitMem` and
`C.StartupOK`, and `StartupOK` reaches the implementation's `Red`
through `StaticExprUB` and `RedStar`. The widened statements therefore
get an independent startup predicate for S_std, and the bridge relates
initial states as well as steps. Only then does S_lvcc leave the trusted
base. The milestone:

* adds the rules for the outcomes σ_gcc excludes (the **fixed** and
  **partly fixed** rows of section 3, and the startup fields), so that
  S(σ) is complete at every allowed σ;
* proves progress for every allowed σ, using `Allowed`'s liveness;
* restates the theorems against S_std. Their proofs factor through
  S_lvcc ⊑ S_std, with no rewrite of the simulation proofs.

**Pinned placements (decision 72(e), issue #29).** Today `ImageStart`
fixes the addresses of the revealed blocks only. A block of an
internal-linkage object stays unrevealed, and a placement may put it
anywhere consistent, not where the image has it. The work:

* `C.InitMem` takes placement constraints, the `pins` that
  `Correctness.lean` already computes;
* the environment contracts respect them;
* `placement` gains an outcome that honours the startup pins, and
  pinning becomes σ_gcc's choice. The pins are image-specific: two
  images of the same units loaded at different bases have the same
  `srcOf T units` but different `pins T units L`, so a predicate keyed
  only by the link and block origins could not pick both images'
  addresses. The placement point therefore also takes the pins, which
  the image-specific startup predicate supplies, and σ_gcc permits
  exactly the placements that honour the pins it is given; the startup
  obligation is quantified with those pins, and a test loads two images
  of identical units at different bases.

This is a further change of statement text, so it waits for Kim in its
own PR. Placement is unspecified (6.2.4p2), so both the pinned and the
unpinned outcome satisfy `Allowed`.

**The over-approximations named in decision 72(d)** each get their own
PR, before or alongside the milestone. Each is a place where the
semantics has more undefined behaviour or more outcomes than C17:

* internal statics not pinned (#29, above);
* `rmw_builtin_outcomes`;
* the spurious distinct-member conflict UB;
* indeterminate `unsigned char` arithmetic being undefined.

**Extra behaviours are widening prerequisites.** Some entries in
docs/C-SEMANTICS.md, *Known imprecisions*, are extra behaviours: the
semantics allows an outcome that C17 excludes. Adding σ outcomes does
not remove them. The widening therefore starts by reviewing that section,
together with the *Less defined than C17* entries and docs/C-SEMANTICS.md's
*Restrictions of the supported domain*, which also record extra outcomes
(for example a frontend that drops an argument's side effect in
`atomic_is_lock_free((++side, &x))`, against 6.5.2.2p4).
Each extra behaviour it lists is fixed first, or the construct is left
out of the widening's domain explicitly. The known ones are:

* **VLA pointer updates as plain assignments.** The frontend lowers
  `p++` and `p += n` on a pointer to a VLA to an ordinary assignment of
  `vmPtrAdd`, which bypasses `order.store`'s exclusion of a call between
  an update's read and its write. In docs/C-SEMANTICS.md's example,
  `(p++, 0) + (put(&p), 0)` can leave `p == a + 1` when `put` writes
  `a + 2`, where C17 permits only `a + 2` or `a + 3`. The intake refuses
  it today, which protects the compiler. The widening needs the dedicated
  update node of lean-c-frontend#142 and a regression for this example,
  or excludes the construct from `S_std`'s domain explicitly. The node
  exists: lean-c-frontend 2ea5ed2 (lean-c-frontend#183, for #142 and
  #161) adds `vmPtrIncDec` and `vmPtrCompoundAssign`, and this
  repository's #294 repins to it and gives them step rules, so #294
  meets the prerequisite; the widening adds the regression.

* **Initialiser stores in layout order**, not list order (6.7.9p19),
  for compound literals and declared objects alike. When a literal is
  evaluated again through a pointer to its earlier instance, a member
  earlier in the layout can be observed new while one earlier in the
  list is still old (`Red.litStore`). A declared object's walk has the
  same defect (`Step.initStore`). The `a[0] = 9` example in section 3
  gives a different final value, and `frontend_designators_layout_order`
  a different volatile trace; the intake refuses both today. The fix is
  the list-order fix (lean-c-frontend#166, each step's place in the
  list), used by both walks.
* **Aggregate pre-zeroing of explicitly initialised members.** A
  structure declaration reached again by a backward `goto` is zeroed
  before its stores (`Step.initAgg`). So `struct S s = { again ? s.n + 1
  : 10 };` gives 1, not 11, the second time. The fix is for `initAgg` to
  zero only the bytes that no step stores.
* **Inspecting a `va_list` after `va_end`.** `Red.vaEnd` writes
  `.undef` to every byte. A character read of those bytes used in
  arithmetic is `wrong`, although inspecting the representation is not
  another varargs operation (7.16.1.3p2 lets `va_end` modify the list,
  and the bytes are then unspecified values). The pre-PR-3 fix covers
  never-written bytes, not these. The test is separate from the
  rejected `va_arg`, `va_copy` and `va_end` cases.
* **A compound literal's zero-step footprint.** On re-evaluation, an
  unsequenced character read of padding through a pointer to the earlier
  instance can conflict with `Red.litZeroAgg`'s write, although no
  scalar subobject at that byte is initialised. The fix is the
  documented footprint fix. Its test is that the padding read does not
  cause undefined behaviour.

Compound literals and backward jumps over initialisers are outside the
slice, so the compiler is unaffected by these initialiser examples
today.

The pre-PR-3 indeterminate-read fix (indeterminate `unsigned char`
arithmetic, the last of the named over-approximations above) also covers
a case that came out of this design's review. A member store to an uninitialised structure or union keeps the
other bytes' indeterminate state (`Mem.Store`), so its padding, and a
union's bytes beyond the stored member, stay indeterminate. A
character-typed read of them is then undefined, where 6.2.6.1p6 and p7
make them unspecified values (docs/C-SEMANTICS.md, *Padding*). This is
the same defect as indeterminate `unsigned char` arithmetic, so one fix
covers both, within this scope:

* the bytes that 6.2.6.1p6 and p7 make unspecified yield unspecified
  values for a read of any type. These are padding, and a union's
  other-member bytes after a member store. The value is unspecified
  byte-wise: each such byte is some arbitrary byte, and the read decodes
  them;
* a character read of a never-written object yields an unspecified
  value, except in the 6.3.2.1p2 case. A byte that a declaration's
  initialisation makes indeterminate again counts as never written: a backward `goto`
  that reaches an uninitialised `unsigned char a[1]` declaration again
  resets its bytes (`Step.initIndet`, 6.8p3), and a following `return
  a[0];` gets a fresh unspecified byte, neither the old cached choice nor
  `wrong`; a regression takes that reset transition. The reset
  rule is limited to declaration initialisation (`Step.initIndet`):
  clearing a `va_list` (`Red.vaEnd` writes `.undef`) does not opt its
  bytes into it, and character reads after `va_end` stay out of the fix,
  as above. The value is a σ choice
  (`indet.charRead`, section 3). σ_gcc chooses it once and then keeps it.
  C17's relation also allows repeated reads to differ (DR 260, DR 451).
  That is C17's own latitude, so it adds no outcome C17 excludes. No
  definedness test reads σ's permission for the value (the antitonic
  rule of section 2), so the oracle never turns a rejected outcome into
  undefined behaviour directly. Ordinary checks do read the values that
  permitted choices produce. So an unstable read can reach undefined
  behaviour in an execution that the stable one does not: in
  `1 / (1 + a[0] - a[0])` for a never-written `unsigned char a[1]`, reads
  of 0 and then 1 give a zero divisor. That execution is one C17 allows.
  σ_gcc's stable choice is not the only allowed one. The fix therefore
  has rules for both outcomes: a read that keeps its byte, and a read
  that chooses afresh. σ_gcc permits only the first. The pre-PR-3 fix
  adds only the stable rule, so the baseline that PR 4's equivalence
  compares against has no unstable run. PR 4 adds the unstable rule
  behind its σ guard, which σ_gcc does not pass, so the equivalence at
  σ_gcc still holds (section 5). PR 4's test
  exhibits the difference. At σ_gcc, `1 / (1 + a[0] - a[0])` evaluates
  to 1 and never reaches `wrong`. At an `Allowed` test oracle that
  permits unstable reads, some run reaches `wrong`.
  Instability also propagates through a copy: DR 451's proposed
  response says that an operation on an indeterminate value may give an
  indeterminate result, and its example is `a[0] = a[0]`. So in `S_std`
  a character copy of an indeterminate byte stores an indeterminate
  byte, not the concrete byte the read observed, and a self-assignment
  `a[0] = a[0];` before the division leaves the unstable outcome
  reachable; a widening test checks that. Arithmetic propagates it too:
  DR 451's response also considers `a[0] += 0`, so an operation on an
  indeterminate value gives an indeterminate result in `S_std`, and a
  second test puts `a[0] += 0;` before the division and requires the
  unstable outcome to stay reachable. σ_gcc's behaviour is unchanged:
  its read is stable, so the copy and the compound assignment store that
  byte.

  The 6.3.2.1p2 case is not covered. An automatic object whose address
  is never taken still yields an indeterminate value, and any use of it
  other than a copy stays undefined (`wrong`). A copy (`unsigned char y
  = x;`) stays defined today. That is more defined than C17, which makes
  the lvalue conversion itself undefined. It is the safe direction
  (section 2), and S_std's strict rule makes the copy undefined too, in
  the widening milestone (section 9);
* a non-character read of a never-written object is out of scope and
  stays as it is (section 11).

The unspecified bytes are chosen once and then kept. The store chooses
them, as `PadStore` does, or a lazy representation keeps the first
choice. That way two reads with no write between them agree (6.2.6.1p7
makes the bytes unspecified at the store, not afresh at each read).

A byte that holds a pointer fragment stays a fragment in memory. So
σ_gcc's "kept" outcome matches what GCC's code leaves there, and a later
read of the pointer member while its object is alive still sees the
pointer, as long as its fragments are intact. If the shorter store
overwrote one of them, `Mem.wholePtr` fails and the read decodes the
surviving bytes as integers (`ptrInts`), as today. The fix preserves the
surviving bytes, not a partially overwritten pointer value. The fix is on the read side, and it applies everywhere, not
only after a union member store. A character-typed read of a
pointer-fragment byte whose object is dead yields an unspecified byte.
That is C17's answer: 6.2.4p2 makes the pointer value indeterminate, and
an indeterminate `unsigned char` is unspecified. Today `Mem.intByte`
treats a dead fragment as indeterminate.

The byte must also be stable across the lifetime boundary. A fragment
that `memcpy` copied into an `unsigned char` array while the pointer was
live is an independent byte copy. C17 does not change its values when
the pointee dies, so a read before and a read after must agree. The
proposed reading is that a character read of a fragment byte, live or
dead, yields that byte of the pointer's address under the run's
placement. The placement covers every block ever allocated, dead ones
included (`Mem.constraints`). That byte is one of the unspecified values
C17 allows for the indeterminate pointer's representation, and it is
the value of the copied bytes. It is the same before and after death,
and it is what GCC's memory holds. Memory keeps the fragments.

That is σ_gcc's outcome. C17 allows more for the original pointer
object's own representation, though not for a detached copy: once the
pointee dies the pointer value is indeterminate (6.2.4p2), and DR 260
lets its bit pattern change, so a character read of the original
object's bytes may yield other values, and repeated reads need not
agree. The widening admits those outcomes for the original
representation only. A test reads the original's bytes after the
pointee dies under an oracle that picks a different byte, and checks
that a detached `unsigned char` copy made while the pointee lived still
reads the address byte. A copy made after the pointee dies is the other
case: `Red.memcpy` moves pointer fragments without decoding them, but
C17 7.24.2.1p2 copies the characters observed at the copy, so in the
widening `memcpy(buf, &p, sizeof p)` after the pointee dies observes the
original's bytes through the same choice point, and `buf` keeps what was
observed. A widening test has the oracle pick a non-address byte at that
copy and requires repeated reads of `buf` to return it.

Two conditions hold:

* **Live pointees.** For a live pointee, the rule gives exactly today's
  result, including the reveal and the exposure that today's live read
  records.
* **Dead pointees.** Reading a dead block's address bytes legitimises
  nothing about the dead block itself. An access to the dead block
  through that address stays undefined. A pointer made from the integer gets no provenance for
  the dead block: it may still have empty provenance
  (`Mem.IntToPtr.none`), or recover an independently exposed live object
  that reuses the address (`Mem.IntToPtr.one`), as before the read; the
  numeric address itself stays valid. The placement constraints the read
  records may make tests about live blocks defined (below).
* **Dead pointees never revealed.** If a block dies before its address
  is revealed, the first read of its address bytes records a placement
  constraint, like `Mem.observe`'s, without exposing the block. Later
  reads then agree. The committed-placement alternative (section 11)
  gives the same result. Such a constraint can teach facts about other,
  live blocks. If an earlier comparison recorded `dead + 1 == live` for
  two character arrays, then a low address byte of `dead` equal to 3
  modulo 4 makes `live` 4-byte aligned. `dead`'s address
  legitimises nothing about `dead` itself: the read exposes nothing,
  makes no provenance candidate for `dead`, and confers no provenance
  for `dead` on a pointer made from that integer: with no independently
  exposed live object at that address, an access through such a pointer
  stays undefined (a live object that reuses the address and was exposed
  independently may still be recovered, `Mem.IntToPtr.one`). The
  constraint does join the run's placement constraints, and the
  placement-quantified tests about live objects read it. So the cast of
  `live` to `int *` is defined exactly when every consistent placement
  aligns `live`, which is C17's answer (6.3.2.3p7): on the branch where
  the byte is 3 modulo 4 it is defined, and elsewhere it stays undefined
  as today. Adding a constraint only shrinks the consistent set, so the
  quantified tests stay antitone, and PR 4's antitonicity lemma covers
  these constraints too. The test checks both sides: the cast of `live`
  is defined on that branch, and an access through `dead`'s address
  stays undefined. A pointer made from that integer may itself be formed
  (`Mem.IntToPtr.none` gives empty provenance when no live candidate is
  exposed); an access through it is what stays undefined. It also checks that
  repeated reads of `dead`'s address bytes agree.

Its tests are:

* `u.c = 1;` followed by a read of `u.i` (for `union { char c; int i;
  }`);
* a read of a padding byte;
* a character read of a never-written array;
* a negative case: an uninitialised automatic `unsigned char` scalar
  whose address is never taken gains no concrete-byte read. That is the
  6.3.2.1p2 case. This fix does not add its strict rule, and it does not
  extend `indet.charRead` to it. The test covers a copy (`unsigned char
  y = x;` copies the indeterminate value, as today) and a use (`return x
  + 1;` is `wrong`), so a later check cannot hide the absence of a
  concrete byte;
* two reads of `u.a[1]` after `u.c = 1` (for `union { unsigned char c;
  unsigned char a[2]; }`), which must agree;
* a byte copy after a stable read: in `unsigned char a[1], b[1];
  unsigned char x = a[0]; memcpy(b, a, 1);`, a later `b[0]` must agree
  with `x`. `Red.memcpy` copies the raw `.undef` byte, so the chosen value
  must travel with the copy, or the copy must read through the same
  cache, rather than letting `b[0]` choose again or go `wrong`; the
  source stays never-written for a non-character read;
* a byte copy before any read: after `u.c = 1` in the same union, a
  `memcpy` of `u` into an `unsigned char` array, then reads of byte 1 of
  both copies, which must agree (6.2.6.1p7 makes the choice at the member
  store, and `memcpy` copies that representation), so that a lazy
  representation cannot turn one unresolved byte into two independent
  choices on the raw-byte copy path;
* a non-character use after character reads: every byte of a
  never-written `unsigned int` is read through `unsigned char *`, which
  succeeds, and the `unsigned int` is then used in arithmetic, which stays
  `wrong` (non-character reads of never-written objects are out of
  scope), so a character read cannot memoise its choice by turning the
  object's indeterminate bytes into ordinary integer bytes;
* a fused volatile operation whose chosen byte fails it after its read:
  `u.c = 0; u.a[1] *= INT_MAX;` with `c` an `unsigned char` and `a` an
  overlapping `volatile unsigned char[2]`. p7 permits byte 1 to be 0, and
  the read and the write succeed, or 2, and the read succeeds and the
  promoted `int` multiplication overflows. `Step.volRMWUB` negates the
  existence of any complete `VolRMW` step, so its check uses the byte the
  read event selected, and the test requires both traces, the read of 2
  followed by `wrong` included;
* the same for an ordinary compound assignment, which `Red.compound`
  fuses with its arithmetic: in `unsigned char a[1]; a[0] *= limit();`
  with `limit()` returning `INT_MAX`, the first read may choose 0 and
  succeed or choose 2 and overflow after the call. The successful choice
  defeats `Step.exprUB`'s no-`Red` premise, and `RedUB.placed` commits no
  byte choice, so the failure path checks the selected byte, and the
  test requires both outcomes from the ready compound assignment;
* the same for an atomic compound assignment, through `Step.atomicUB`,
  which negates a complete `AtomicStep` after revealing addresses: on
  x86-64, after `u.c = 255` in `union { unsigned char c; _Atomic int i;
  } u`, the trailing bytes can make `u.i` 255 or `INT_MAX`, so `u.i += 1`
  has both a successful run and an overflow run, and the atomic failure
  rule checks the selected bytes;
* a trap representation. A non-character read is undefined only when
  the chosen representation is a trap (6.2.6.1p5), not whenever its type
  has trap representations. If an unspecified byte under a `_Bool`
  member is chosen as 2, a character read is defined and the `_Bool`
  read is undefined (`Mem.Decode.bool`). If it is chosen as 0 or 1, the
  `_Bool` read is defined. The test checks both choices and both reads.
  With a lazy choice, it checks that the trapping branch stays
  reachable. A byte whose value comes from an unrevealed dead block's
  placement needs the same: after storing a pointer in a union,
  overwriting byte 0 through a smaller member and ending the pointee's
  lifetime, a `_Bool` read of byte 1 is a valid representation at some
  placements and a trap at others. `RedUB.placed` fixes addresses
  through `Mem.RevealMore`, which reveals only live blocks, so the
  undefined-behaviour path carries the dead-byte placement witness as a
  recorded constraint, without exposing the block, and the test requires
  both the defined read and the trap to stay reachable;
* a union that first holds `&x`, then gets a store to a shorter
  character member. After `x` dies, a character read of the remaining
  bytes is defined, and yields unspecified bytes;
* plain `char` reads of a stored pointer's bytes after its object dies,
  which are defined, and yield unspecified bytes;
* an `unsigned char` copy of a live pointer (by `memcpy`), read before
  and after the pointee dies, with no write between: the reads agree;
* the any-type rule for 6.2.6.1p7 bytes that hold dead fragments. For a
  union of a pointer, a `char` and an `unsigned long` on x86-64, store
  `&x`, overwrite the `char`, let `x` die, and read the `unsigned long`.
  The read decodes the remaining bytes as their address bytes under the
  run's placement, which is defined, since every `unsigned long`
  representation is valid. A second fixture reads an unsigned bit-field
  of the same union that spans the surviving bytes. It reads through
  `Mem.BFRead`, which calls `intBytes` directly, not `Mem.Decode`, so the
  fix covers that path too: the read gives a concrete value consistent
  with the placement, without exposing the dead block;
* the environment boundary: a `memcpy` copy of a live pointer in a
  shared `unsigned char` array, read by C and then by the environment
  after the pointee dies, gives the same bytes. `Mem.ReadOK` today
  accepts any byte where `Mem.intByte` returns `none`, so the
  environment's reads go through the same stable byte interpretation.
  A second case has the environment make the first observation: the
  pointee dies unrevealed, the environment reads its copied address byte
  first, and a later C read must agree with it without exposing the dead
  block, which checks that `Mem.ReadOK` records the constraint, not only
  that it respects one already recorded. A third case uses an ordinary
  unspecified union byte, not a fragment: after `u.c = 1`, the
  environment reads a trailing byte first, and a later C read of it with
  no write between must agree, so `Mem.ReadOK`'s arbitrary-byte fallback
  cannot survive for unresolved union bytes. A fourth case uses
  never-written storage: a foreign helper observes every byte of a
  shared never-written `unsigned int` through a character pointer, and
  later C character reads of the same bytes with no write between must
  agree, through the same cached choice (`indet.charRead`), while C's use
  of the `unsigned int` itself in arithmetic stays `wrong` (a scalar,
  so that no array decay or incompatible-type access masks a cache
  bug).
  So do inline assembly's memory reads (`AsmOps.read`,
  `AsmBadOps.read`), which repeat the fallback; a test checks that an
  asm memory operand rejects a mismatched byte, and a first-observation
  case has an asm memory read of an unrevealed dead address byte first
  and a C read of the same byte afterwards, which must agree without
  exposing the block. So does a structure
  passed by value to the environment (`ToAbi.agg`, `AbiBytes.cons`).
  The test copies a live pointer into a structure's `unsigned char` array
  by `memcpy`, passes the structure after the pointee dies, and checks the
  argument's bytes. Since `AbiBytes` has no successor memory, a second
  case makes the by-value call the first observation of an unrevealed
  dead address and reads the same byte in C after the call: the read
  must agree with the event's byte, without exposing the dead block, so
  the call must commit the constraint it observes;
* two reads of a dead pointer's bytes, both after its block dies, with
  no earlier reveal: they agree;
* an equivalence test at σ_gcc: a character read of a live pointer's
  bytes has the same result, reveal and exposure as today's read;
* after a character read of a dead pointer's address bytes, the dead
  block is not exposed and no new provenance candidate is created. With
  no live object at that address, an access through an
  integer-to-pointer conversion of it stays undefined. The fixture rules
  out a live candidate, since a live object that reused the address and
  was exposed independently could make the access valid
  (`Mem.Cand`, `Mem.IntToPtr.one`);
* an uninitialised `unsigned char` scalar whose address is taken (`&x`
  is evaluated, though not exposed to the environment) and is then used
  in arithmetic. The use is defined: the 6.3.2.1p2 exception depends on
  whether the address was taken, not on the object being a scalar or on
  its address escaping.

With the fix, σ_gcc's "kept" outcome for `padding.member` and `padding.memberEnclosing` reads as an
unspecified value, which C17 allows. The fix comes before PR 3, whose
sound-half proof for σ_gcc needs it.

The direction principle makes each of these a bug to fix, not a choice
to keep.

## 10. The PR sequence

1. **This design PR.** It adds this document, the PLAN.md note
   (section 8), and two docs/SOURCES.md rows (WG14 N1256, and DR 260 and
   DR 451). No code changes.
2. **TRUSTED: the edition** (decision 70(b)). It adds:
   * `C.Std` and `Profile.std`;
   * the driver's `-std=c99`, `gnu99` and `iso9899:1999`, which main
     already accepts, mapped to `.c99`; `-std=c11`, `gnu11`, `c17` and
     `gnu17` (with their ISO spellings) mapped to `.c17`;
   * the C23 modes (`c2x`, `c23`, `gnu2x`, `gnu23`) refused for C inputs
     (section 4), on every path that reads a dialect: compilation
     (`frontendOptions`, which the separate-link replay shares, so a
     replayed record whose `std` is `c2x` is refused too), the
     preprocessing-only modes `-E`, `-M` and `-MM`, which
     `Driver/Main.lean` dispatches before `frontendOptions`, and a
     dialect forwarded through `-Wp,` or `-Xpreprocessor`, as
     `parseCppForwarded` parses it (an operand of a forwarded option is
     not a dialect). An assembler-with-cpp input stays a host passthrough,
     so the `c2x` case of `tests/driver/flags.sh`'s `macros_as_gcc` is
     kept. The tests assert lean-cc's own diagnostic, so that a host
     failure cannot pass for the refusal, and the exact handling of
     conflicting direct and forwarded options is PR 2's;
   * the driver's stale texts corrected: the early rejection of `-ansi`,
     `-traditional` and `-traditional-cpp` in `Driver/Args.lean`, and the
     dialect list in `Driver/Frontend.lean`, and docs/DRIVER.md's
     description of the accepted dialects and of preprocessing-only C23;
   * an inventory of every test that runs a C23 mode on C input. Each
     test's coverage of the scanner, preprocessing or intake is kept at
     the helper level, rewritten in GNU17, or explicitly deferred to the
     C23 edition. Issue #62's intake regression in `tests/run.sh` (a
     pointer converted to `typeof(true)`) is rewritten in GNU17 with
     `_Bool b;` and `(__typeof__(b))((int *)0 + 1)`, asserting the `_Bool`
     intake diagnostic at the `__typeof__` token;
   * the C99 citation mapping table in docs/C-SEMANTICS.md;
   * edition-indexed library contracts;
   * tests that the profile receives `.c99` or `.c17` for each accepted
     spelling, the aliases `c18`, `gnu18` and the ISO forms included, and for an
     invocation without `-std` (the frontend's GNU17 default). A
     successful compile would not catch a propagation error (in PR 2 only
     the external-call rules read `std`, and most programs do not reach
     an edition-dependent contract), so the tests inspect the profile
     itself;
   * the profile threaded through the separate-link replay.
     `compileRecorded` (`Driver/CUnit.lean`) passes `C.Profile.base` today,
     so the replay reads the unit's edition from its record. A test checks
     the profile passed to compilation, and a mixed C99/C17 replay checks
     each unit's `Linked.profile`. The standalone image check
     (`--check-image=FILE --c-unit=FILE.c`), whose `CUnit.compileCSrc`
     hard-codes `C.Profile.base` today, gets the edition too, with a C99
     test;
   * `C.progress_units` (`VerifiedCC/Proof/Progress/Main.lean`)
     generalised from `fun _ => Profile.base` to the units' own profiles,
     since the external-call rules now read each unit's edition, so that
     `compile_no_stuck` keeps proving its unchanged statement for a link
     of mixed editions (`progressUnits`, `Main/Theorems.lean`, applies it
     at `srcOf`, whose profiles are the units' own);

   No undefined-behaviour rule reads `std` yet. The external-call rules
   do: they select an edition-indexed contract by the calling unit's
   edition (section 7). A semantic test has units of two editions call
   the same symbol under distinguishable contracts. It includes a
   response after a callback into a unit of the other edition, which
   must keep the original caller's contract. A closed-semantics test
   also has distinguishable `exit` contracts, for the implicit call to
   `exit` on return from `main` (`CStep.mainRet`, `CStep.mainRetUB` look
   up `exit` themselves). The contract-violation path uses the pending
   call's contract too. `EnvViolation` checks `ContractOK` separately from
   `Step.extRet`, so the test asserts that a valid response returns
   normally and cannot be classified as a violation (`.envWrong`).
   The implicit `exit` test goes on past admission: `exitFrame` builds
   the pending call separately and `Step.exit` consults it through
   `ContractOK`, so both editions admit the call and permit different
   termination events, which catches a frame that takes the wrong
   edition.
   For the call-side helpers, a paired test makes the same compatible
   call taking `long double` in both editions, with an allowed
   precondition in one edition and a rejected one in the other: the
   first leaves the call outside the modelled domain (`FltCallOut`, no
   rule) and the second makes it `wrong` (`Step.callUB`), which catches a
   `FltCallOut` or `CallReady` still reading the symbol-only contract.
   `Step.extRetNoreturnUB` and `Step.envStep` (an external function's
   I/O or memory effect while it keeps control) look up `E.contract` on
   their own too, so they are indexed by the pending caller's edition the
   same way. A test has an `.envStep` event that the caller's edition
   permits and the other rejects, and its converse, so neither a
   forbidden effect is admitted nor a valid one dropped. For
   `Step.extRetNoreturnUB`, a `_Noreturn` case has a response that the
   caller's edition rejects and the other edition permits: it must be
   `.envWrong`, not `.wrong`. `INT_MIN % -1` is undefined in both
   editions already. The statements' text is unchanged, since `srcOf`
   takes the profile from `Opts.profile`. Their dependencies do change:
   `Profile.mk` and `Profile.base` are fingerprinted in the
   statement-dependency goldens. PR 2 therefore regenerates its own
   goldens and updates the trusted documentation under the existing
   review gate (docs/design/HYGIENE.md).
2a. **`<threads.h>` in C99 units** (separately). Decision 70(b) refuses
   `<threads.h>` in C99 units. PR 2a adds that refusal, with driver tests
   under `-std=c99` and `-std=gnu99` on a host that provides the header,
   so that a missing header cannot pass for the rule; how the gate sees
   the resolved include (a computed `#include`, a transitive include,
   `-include`) is PR 2a's.
3. **TRUSTED: the choice record.** It adds `C.Choice` with the fields of
   section 3, the `C17.*` freedoms, `C.Choice.gcc`, and the sound half of
   `Allowed` (`C.Allowed.Sound`) with its proof for σ_gcc. The live half
   mentions `Step` at an oracle, which only PR 4 has, so it comes with
   PR 4. No rule reads σ yet, and the statements are unchanged. Since no execution reads the relations yet, the PR tests
   them directly. For each fixed or partly fixed field, σ_gcc permits its outcome, and
   `C17.f` permits the alternatives. For example, the volatile RMW's
   right-operand-first order is in σ_gcc, and the other order is in the
   C17 relation. Each such field also gets negative tests: σ_gcc
   rejects an excluded alternative for each distinct exclusion its row
   states, such as the volatile RMW's read before the right operand. Without it, a σ_gcc that permitted every
   outcome would pass. Each field's `C17.f` also gets direct negative
   tests, one per distinct exclusion its row states, so that an
   over-permissive trusted relation is caught at those points: for
   `C17.order.store`, both splitting a read-modify-write around a
   sibling call (`x++ + f()`) and a store after the sequence point that
   bounds it (a first comma operand's store, 5.1.2.3p3, 6.5.17p2). Point
   tests do not catch every added outcome; where a row's claim is
   universal, the test is a characterisation of the relation or an
   exhaustive check over a finite domain. For example, `C17.atomic.weakCas` rejects
   success for unequal representations, which the PR 4 fixtures cannot
   detect because `AtomicStep.casOk` requires equality on its own.
   These tests are the mutation targets of the new trusted
   definitions.
4. **TRUSTED: the semantics at σ** (waits for Kim). It does the
   following:
   * threads σ through `Ctx`, `Step`, `C.openLTS` and `C.closedLTS`;
   * gives each choosing rule its `σ.f p o` premise;
   * updates every proof at σ_gcc, `C.progress_units` included;
   * adds the live half of `Allowed`, and `C.Allowed` as sound ∧ live,
     with the proof of `gcc_allowed` (section 5). A direct test shows
     that `Allowed` rejects a field-sound oracle that has no startup:
     the startup-incompatible test oracle, against startup liveness,
     since its conflicting startup memory is rejected before `Reach`
     begins and step liveness would pass vacuously. Step liveness is
     tested with the pending-store case of section 4, with an explicit
     reachability witness under the combined restriction: under the `order.interleave`
     restriction alone and under the `order.store` restriction alone the
     state has a transition, and under both together it has none, so
     `Allowed` rejects the combination; a field-by-field liveness check
     would accept it;
   * proves two lemmas for each placement-quantified test that reads σ
     (section 2). The first is antitonicity: if σ ⊆ σ' and the test
     holds at σ', it holds at σ, so restricting σ never adds a
     `Step.exprUB` step. The lemma's statement covers the placement
     constraints that dead-byte reads record: with more
     constraints the test still holds, since the consistent set only
     shrinks. The second is that at σ_gcc the test is exactly
     today's (`Mem.Aligned`);
   * adds a transition test of the guards with a test oracle, beside
     the unchanged σ_gcc tests. For `v++ + w` with `v` overflowing and
     an oracle that requires the volatile `w` to be read first, the `w`
     step remains possible, the early read-of-`v` UB transition is
     absent, and after `w` is read the read of `v` followed by undefined
     behaviour is possible. The last check catches a guard that
     suppresses the overflow for ever. A non-overflowing variant under the
     same oracle has no early read of `v`, and has its read and write
     after `w` is read;
   * a placement test with an aligned-only test oracle: a `char *` to
     `int *` conversion whose unrevealed address may be aligned or
     misaligned succeeds under that oracle and has no undefined-behaviour
     transition (at σ_gcc it is undefined, as today);
   * a placement test on ordinary pointer equality (`Red.ptrEq`): `a + 1
     == b` for two unrevealed character arrays that could be adjacent,
     under an oracle that forbids adjacency. The unequal successor is
     required and the equal one ruled out, which catches both a missing
     guard and a guard that suppresses the comparison;
   * a volatile RMW event-address test: an overflowing volatile increment
     of an unrevealed object, under an oracle that allows one address and
     forbids another. The read-then-UB trace is required at the allowed
     address and rejected at the forbidden one. This catches a
     `Step.volRMWUB` guard that checks only `RevealMore`, since
     `VolRMWReadEvs` reveals the address it puts in the event itself;
   * a test of a direct `Step` path: a volatile `_Bool` read whose
     revealed byte is 2 only under a placement the test oracle forbids.
     Under that oracle it has no `Step.volUB` transition, and it has a
     successful read at a permitted placement. A volatile atomic `_Bool`
     variant does the same for `Step.atomicVolUB`, which selects and
     discards its own `RevealMore` witness;
   * weak compare-exchange tests under a success-only test oracle. The
     existing `cas_weak_readonly_ub` fixture (equal representations,
     read-only `*expected`) has no `casFailBack` undefined behaviour and
     a successful exchange. A variant with a writable `*expected` has
     no ordinary failure transition, which the read-only fixture cannot
     show. A writable mismatch case under the same oracle still has the
     mandatory failure transition and its write-back;
   * a placement test of the compare-exchange write-back UB: a strong
     pointer compare-exchange with read-only `*expected`, whose
     comparison is equal only at adjacent placements. Under an
     adjacency-only test oracle it has the successful exchange and no
     `casFailBack` UB (`Step.atomicUBSome`). `AtomicUBSome.casFailBack`
     records the comparison in an intermediate memory and drops that
     witness from its conclusion, so the guard must check the comparing
     placement, not merely that the input memory has some permitted
     placement. The read-only `*expected` fixtures in this and the
     previous item are dialect tests: they check σ_gcc's transition
     guards on lvcc's more-defined rule (docs/C-SEMANTICS.md, `c17-65`).
     For the ISO generic functions, C17 7.1.4p1 makes a pointer to
     nonmodifiable storage an invalid argument for the non-const `C
     *expected` (7.17.7.4p1), so `S_std` makes such a call undefined on
     every branch, the equal-placement branch included. The frontend
     gives the ISO function and GNU `__atomic_compare_exchange` the same
     node (`c17-65`), so retaining that distinction is a frontend
     prerequisite of the widening, and a paired test checks that the ISO
     call is undefined and the GNU builtin's success is not;
   * an atomic NaN test on an operation C17 itself defines: `_Atomic
     double a = NAN; a += 1.0;`, a quiet NaN propagating through the
     addition (5.2.4.2.2p3), under a test oracle that forbids one NaN
     encoding, produces a permitted one and still performs the
     operation, and no transition produces the excluded encoding. Zero
     division (`a /= 0.0` with `a` zero) is tested separately, as
     dialect behaviour that the oracle does not filter: under the same
     oracle both NaN results today's rules permit (`zero_div_zero`:
     either sign, through the `FltArith` relation that
     `AtomicRMWNew.farith` shares) stay possible, including the encoding
     the oracle forbids for the propagating case. Since `FltArith`
     permits every quiet NaN there, the forbidden encoding is a
     noncanonical quiet payload, so an implementation that kept both
     signs but canonicalised the payload would fail;
   * makes the change to `Correctness.lean` in section 6 and adds
     `GccChoiceStatement`;
   * regenerates the statement-dependency goldens and updates the
     trusted-base documentation in the same PR (docs/design/HYGIENE.md),
     since `Allowed`, `Choice.gcc` and the choice-dependent rules enter
     the tracked closure.

   The two-way equivalence with a test-only copy of today's relations
   (section 5) is the check that the refactor preserves behaviour. The
   semantics tests stay unchanged at σ_gcc, as regression coverage.
5. **The over-approximation fixes** (section 9), one PR each. The
   indeterminate-character-read fix, which covers the member-store
   bytes, comes before PR 3.
6. **The planned milestone** (section 9): placement pinning (#29, a
   statement change), then the widening.

## 11. Open for implementing PRs

* How a store through a saved member pointer learns the enclosing union
  and member, for the 6.2.6.1p7 fix (`padding.member`): decision 52's
  designated subobject carried in the pointer, or a union-member path
  that `Red.member` records on the pointer value. Either way the path
  must also come from a conversion: a suitably converted pointer to a
  union points to each of its members (6.7.2.1p16), so for `union {
  unsigned int i; unsigned long l; } u = { .l = 0 };` the store
  `*(unsigned int *)&u = 1` writes `i` without `Red.member` (and
  `Conv.ptrToPtr` returns the pointer unchanged today); a test reads
  `u.l` afterwards and gets unspecified trailing bytes. A character view
  of the whole union is not a member designation: in `union { unsigned
  char c; unsigned char a[2]; } u`, `((unsigned char *)&u)[1] = 7`
  accesses the union's representation (6.3.2.3p7), so the recovery
  distinguishes character views of the aggregate from member
  designators, and keeps a member designation across valid pointer
  copies and round trips.
* The inventory of member-store writers for `padding.member` and
  `padding.memberEnclosing`, by the operation that commits each store
  (section 3), declarations' and literals' initialisation steps and
  register `asm` outputs included.
* How PR 4's frozen-relation manifest is computed (section 5): wrapper
  propositions rooted at each frozen inductive, or a `StatementDeps`
  root walker for inductives that fingerprints constructor types, with
  a self-test that changes a constructor premise and a helper body.
* The placement predicate's closedness (section 6): whether `Allowed`
  states it directly and proves that the per-step witnesses extend to a
  global one, or whether the state instead carries one ghost placement
  committed at startup.

* Non-character reads of never-written objects, which the
  indeterminate-read fix (section 9) leaves as they are. This is the
  separate queued item about indeterminate values and 6.3.2.1p2, which
  gets its own design note. That note points back to this one.

* C99 units use the frontend's native `c99` and `gnu99` dialects, which
  main accepts today. Whether their predefined macros match GCC 11's
  native `-std=c99` and `-std=gnu99` baseline is compared before the
  driver's documented overlays (which deliberately drop
  `__STDC_IEC_559__` and add feature-refusal macros), and a mismatch is
  a frontend issue, not this design's.

* The exact Lean types of `P_f` and `O_f` for each field. Examples are
  the position and the redex for `order.interleave`, a pending store's
  target for `order.store`, and, for `placement`, the link and its blocks' origins, with one
  predicate on whole placements per run (section 6). Also whether
  a free field is stated as a relation, or as `True` at σ_gcc with
  `C17.f` carrying the side conditions. Either way `True` can only mean
  no further filtering of outcomes that are already legal: legality is
  enforced by the field's domain (`P_f`, `O_f` admitting only C17's
  pairs) or by normalising: the field stored in `Choice` is then the relation
  `σ.f p o ∧ C17.f (stdOf p.unit) p o` itself, which needs the edition at
  construction. `Choice.top stdOf` takes it as an argument. `Choice.gcc`
  takes none: it is one record for every link, normalised against the
  intersection of the editions' freedoms (equal today, section 4), so
  `gcc_allowed` stays universal in `stdOf`. Each point carrying its
  unit's verified edition is the alternative, so that `Allowed`'s soundness half
  checks the stored field, not a filtered view of it (checking `σ.f ∧
  C17.f` against `C17.f` would be a tautology that a field permitting
  every illegal pair passes). A literal `True` over unrestricted pairs
  fails `Choice.gcc_allowed`'s soundness half.
* How σ reaches the rules that choose transitions (`Step` and the
  placement-selecting rules; `Plug` stays structural) and the placement-quantified tests: as
  an argument, or through a context. `Red`, and every relation an
  undefined-behaviour rule negates, stay σ-free whatever the plumbing.
  The one exception is the placement-quantified definedness tests inside
  them, such as `Mem.Aligned`. These range over the placements σ
  permits, so the check that `Step.exprUB` negates sees only those
  placements. They read σ antitonically, with PR 4's lemmas (section 2).
  This exception is about definedness, which is distinct from the
  transition-selection guards, which no UB rule negates.
* The representation of the `padding.static` field. It is a fixed
  choice: 6.2.6.1p6 leaves the padding of an explicitly initialised
  aggregate unspecified, so zero selects one allowed representation and
  defines no undefined operation.
* What constitutes a volatile access (6.7.3p7, implementation-defined)
  belongs to the `Target`, separately from the `assignReread` field.
* Whether bit-field storage-unit alignment (6.7.2.1p11, unspecified)
  belongs in σ. Layouts come from the frontend's elaborated AST for its
  `Target`, so a σ field there would have to agree with the frontend's
  recorded layout.
* The exact `C17.f .c99` for each field, from the C99 citation table.
  It equals `C17.f .c17` unless C99 provably leaves more freedom.
* `scripts/check-axioms.sh` and `scripts/CheckStatementType.lean`
  support a main statement that takes no compiler (`GccChoiceStatement`).
* The HYGIENE.md checklist item for "no proof relies on determinism"
  (section 7): no simulation proof uses transition uniqueness to justify
  a match or drop a case; positive lemmas about σ_gcc's outcomes stay
  allowed. Also whether a lint can find such uses.
* Mutation targets for the new trusted definitions: a mutant that adds
  one of the excluded outcomes the tests name to `C17.f`, or drops
  σ_gcc's only outcome, must be killed by a test in
  `VerifiedCC/C/SemTests*.lean`.
* The widening milestone's number and its place beside the external C99
  bridge in PLAN.md's *Milestones*, which are Kim's. These are raised
  with Kim when PR 4 goes for review; until then the milestone is
  unnumbered.
