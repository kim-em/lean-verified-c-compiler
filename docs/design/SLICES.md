# Language slices

PLAN.md (milestone 4) adds the C language one slice at a time: all the
integer types, structs and unions, bit-fields, `switch`/`goto`, floats,
varargs, volatile, the builtins. This note records how a slice extends
the compiler, so that each slice keeps the main theorems' structure and
later slices follow the same route.

## One cumulative intake

The intake, `InSlice p ∧ Typed p ∧ Scoped p` (`Main.Intake`,
`VerifiedCCSpec/Correctness.lean`), is the premise on the units of
Theorem 2' (`NoStuckStatement`), and, with `Bounds` and `Names`, the
source-unit predicate of totality in its intake form,
`TotalIntakeStatement` (which also asks a valid tag, `TagOk`); its
other form, `TotalWTStatement`, takes the frontend's `WellTyped` with
`InSlice`, `Bounds` and `Names`, and derives the typing and scoping
facts. The refinement and safe-program statements (`RefinesAt`,
`SafeAt`) have no intake premise; they keep their other premises (the
link and load premises, and for `SafeAt` the source's safety). A slice **widens these predicates
in place**; it does not add a parallel `InSlice2`. The names stay those
of the first slice: `InSlice` is "the slice this compiler accepts", not
"milestone 3's slice".

Why in place rather than a new predicate per slice:

* the four theorem statements do not change shape, only the meaning of
  the intake grows, so `scripts/statement-deps.sh` shows exactly the
  trusted definitions a slice touched;
* every proof about the intake (the lowering's simulation, the
  progress facts, totality) is proved once, for the whole intake; a
  disjunction `InSlice p ∨ InSlice2 p` would need every lemma twice or a
  common generalisation anyway;
* slices developed at the same time (milestone 4's lanes) each add new
  cases to the same predicates, which merge as additions rather than as
  competing predicates.

The cost is that a slice's change to `Slice.lean` and `Typed.lean` is a
trusted change (docs/TRUST.md): the commit is marked `TRUSTED`, kept
small, and the statement-dependency goldens are regenerated with it.

## What a slice changes

In order, each step checked before the next:

1. **Semantics** (`VerifiedCC/C/`, `docs/C-SEMANTICS.md`). The semantics
   is deliberately larger than the intake, so a slice often needs no
   change here. Each new rule gets its C17 clause in `C-SEMANTICS.md`,
   each new implementation-defined choice a row in its table and in
   `docs/PROFILE.md`, and each rule a semantics test.
2. **Intake** (`Frontend/Slice.lean`, `Frontend/Typed.lean`). Add
   new cases (a type constructor, an expression node, a conversion kind)
   rather than reorganising existing ones. `Slice` says which
   constructs are in; `Typed` states the typing facts the proofs need
   that the frontend's `WellTyped` does not give. Keep each `Typed`
   clause's conjunct shape where possible: proofs project conjuncts by
   position.
3. **Compiler.** The IR and the back end are already width- and
   type-general where they can be (the lowering's `Sty`, the selector's
   extensions); a slice adds lowering cases.
4. **Proofs.** Repair the simulation and the progress and totality facts
   for the new cases; the main theorems must stay proved with only the
   standard axioms.
5. **Tests.** Accept and reject fixtures (`tests/intake/accept`,
   `tests/intake/reject`: `tests/run.sh` compiles the top-level accept
   fixtures and compares them with gcc, and checks the top-level reject
   fixtures' expected driver diagnostics; `SliceCorpusTests` reads every
   fixture without a preprocessor, but for its exclusions, and checks
   that an accepted one lowers and that a rejected one fails in the
   frontend or the lowering), mutations for the new intake rules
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

* `Slice.Ty.int` carries the frontend's `IntKind`; `Slice.intKindOk`
  excludes `__int128` and `unsigned __int128`.
* Integer-to-integer conversions (`intPromotion`, `usualArith`,
  `assign`, `cast`) between any two of these types whose target is not
  `_Bool` are in the intake; their meaning is the semantics' `convInt`
  (C17 6.3.1.3). A named argument of a prototyped call is converted as if
  by assignment to its parameter's type (C17 6.5.2.2p7; a trailing one,
  past the ellipsis, has the default argument promotions instead), and the frontend
  tags it `assign` (`convertAssign`). A conversion to `_Bool` (by
  assignment, cast, a prototyped call's argument or a return) is tagged
  `toBool` instead and means C17 6.3.1.2 (0 or 1), not `convInt`; an
  integer conversion tagged otherwise with target `_Bool` is refused
  (`Slice.intToIntConv`; see *`_Bool`* below). The intake also accepts the tag
  `defaultArgPromotion` between integer types (`Slice.checkConv`, with
  the same meaning, `convInt`), which the frontend makes for the
  arguments of a call without a prototype (in the slice for a
  definition of the unit, and without arguments through a declaration
  `T f();`: *Functions without a prototype*, below) and the
  trailing arguments of a variadic call (6.5.2.2p6, p7; in the slice
  since *Calls of variadic functions*, below).
* Arithmetic, comparisons, compound assignment and `++`/`--` are in the
  intake at the frontend's `ArithKind` (`signed`/`unsigned` 32 and 64):
  `Typed.arithOk` states that the operation's kind is the one of its
  (promoted, converted) operands' type. A shift's right operand may have
  any integer type (C17 6.5.7p3: the promotions apply to each operand
  separately).
* An integer constant has any of the types, and `Typed.constOk` states
  that its value is in that type's range (C17 6.4.4.1p5).
* Pointer arithmetic takes an index of any integer type; `Typed` asks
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
  slice (`Slice.QualType.slice?`: an integer type of the supported
  kinds above, `const` or not but not `volatile` (`Slice.sliceQuals`),
  `_Bool` included (`Slice.intKindOk`: not `__int128` or
  `unsigned __int128`), or such a pointer to a slice type, a structure
  or union, or `void` (since *`void *`*, below; `const void *` too), or
  an array of slice types (since *Arrays of arrays and pointers to
  arrays*, below: `int (*)[3]`); so
  not from an enumerated type, which C17 counts among the integer types
  but the slice does not take, a floating type, a structure, or a
  `volatile void *`; issues #54, #62)
  (`Slice.toBoolConv`,
  `Typed`'s `.conv .toBool` clause) and is lowered as the truth of its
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

## Qualifiers: `const` and `restrict` (milestone 4)

The intake now accepts `const`- and `restrict`-qualified types at any
level: `const int` objects and parameters, `const char *` and
`char *const`, arrays of `const` elements, `const` structures and unions
(whole objects; not a structure or union with a `const` member, below),
pointers to `const` structures, and `restrict` pointers. `volatile`
stays refused, and so does the alignment of an aligned typedef.

* `Slice.sliceQuals`: no `volatile` and no alignment. `QualType.slice?`,
  `object?` and `compObject?` admit these qualifiers at every level and
  forget them: a `Slice.Ty` has none. The floating types (behind their
  flag) stay unqualified (`QualType.flt?`), and so does `void` as a
  type of its own (`isVoidTy`); as a pointer's target `void` takes the
  slice's qualifiers too (`CType.slice?`, since *`void *`* below):
  `const void *` is a slice type, `volatile void *` is not.
  `__builtin_memcpy`'s result is an unqualified `void *`
  (`isPlainVoidPtrTy`), and its source operand is the frontend's
  conversion to `const void *` (C17 7.24.2.1p1; `Typed.qIsVoidPtr`, *the
  pointers* in *`__builtin_memcpy`* below). The error messages say
  "const or not, not volatile".
* `const` changes no value, size, alignment or access (C17 6.2.5p26),
  and the semantics already reads it from the declared type: an object
  defined with a `const` type is read-only (its block's declared type,
  `C.Block.ConstAt`, `Block.WritableAt`), a store to it is undefined (6.7.3p6, `Mem.Store`), and
  its initialiser is an initialisation (`Mem.Initialise`), which a
  read-only object admits (docs/C-SEMANTICS.md, *Accesses*). The
  lowering already followed it: a `const` global is a read-only object
  of the lowered unit (`Lower.global`: `C.constObj` and the frontend's
  placement), placed in `.rodata` unless its initialiser holds an
  address, which the loader relocates, so in `.data` (`Emit.globalKind`;
  `int *const p = &x;`): C's non-writability does not promise a
  read-only section. One link this refuses: a `const` pointer whose
  initialiser is the only reference to a shared library's object
  (`extern int optind; int *const p = &optind;`) leaves `ld` a symbolic
  relocation in `.data` instead of a copy relocation, and the checked
  link fails with `LinkError.undefinedRef` (docs/design/CODE-MODELS.md,
  section 1). A `const`
  local's slot is read-only by its declared type (`SlotDecl.type`) and
  its initialiser an `init`, not a `store`. Writing through a cast to a `const` object is
  undefined; the compiler does not detect it.
* `restrict` is ignored by the semantics (docs/C-SEMANTICS.md: a
  violation is undefined, 6.7.3.1p4, so running the program as if the
  qualifier were absent is one of the behaviours C allows), and so by the
  lowering.
* Two pointer conversions change only the pointee's qualifiers, and
  both are the frontend's `pointerToPointer` between types with one
  slice type, which `checkConv` already admitted (`identityConv`); the
  value is unchanged:
  * adding `const` to the pointee, the qualification conversion of
    6.3.2.3p2 (`char *` to `const char *`): implicit, as an argument,
    by assignment and in `?:`, or by a cast (`Conv.ptrToPtr`);
  * removing it, by an explicit cast (`(char *)p` for a
    `const char *p`; 6.5.4p3 with 6.3.2.3p7; `Conv.ptrToPtr`), or
    implicitly only as a comparison's operand conversion (`p == q` for
    `char *p` and `const char *q`; `Red.convQualImplicit`, with no
    alignment check). Assignment, initialisation and argument
    passing cannot discard a qualifier (6.5.16.1p1; 6.7.9p11,
    6.5.2.2p2): the frontend refuses `char *q = p;`
    (`[conv.discards-qualifiers]`). A write
    through the cast pointer is defined when the object was not
    defined `const` (6.7.3p6; `accept/const.c`). An identity `cast` (to the same type, qualifiers
  included) of an object pointer is admitted since #808 (*`void *`*).
* `Typed` compares slice types, so it is unchanged: the operands of an
  assignment, the arguments of a call and the parameters of a definition
  have one slice type whatever their qualifiers. The totality proof from
  the frontend's `WellTyped` (`Proof/WellTyped`) now relates types with
  the slice's qualifiers (`slice_eq_of_erase`, `quals_eq_of_cvr`). Two
  compatible function types are the same up to typedef names and their
  parameters' qualifiers (`sigErase`: 6.7.6.3p15 compares the
  unqualified parameter types, so `int f(const int)` and `int f(int)`
  are compatible), from which `C.funCompat` follows.

Still refused: a structure or union with a `const` member at any depth
(`Slice.memberOk`, through `compOk`) where the slice checks its layout:
a member access (`checkMember`), an object of it or an array of them
(`checkCompObj`), and pointer arithmetic on a pointer to it
(`checkPtrComp`; `tests/intake/reject/struct-const-member.c`). Other
uses are in: a pointer to one carried, passed and compared, and
`sizeof`, whose value the frontend folds (`struct S { const int x; };
int f(const struct S *p) { return p != 0; }`, or `sizeof *p`). The
semantics does not yet track `const` per member (docs/C-SEMANTICS.md,
*Writability*): a store through a pointer to a `const` member would be
defined there, though C17 6.7.3p6 makes it undefined. A semantics PR
for per-member `const` lifts the refusal. Also `volatile` at any level,
but for the volatile objects of static storage c-2c admits
(docs/C-SEMANTICS.md, *Volatile accesses*, *What the intake admits*;
tests/intake/accept/volatile-objects.c) and, since #1190 (a), pointers
to volatile objects of those shapes and to `volatile void`, at any depth
(`Slice.volPtrTy`; `volatile void *` and `const volatile void *`:
VoidPtrTests `voidptr_qualified`); `volatile` floating types stay out
(#1004). The completeness limits of the volatile flips, each a refusal
(`slice.volatile`, but `slice.align` for an alignment, `slice.type`
for a pointer to volatile outside `volPtrTy`, `slice.conv` for its
conversion to or from an integer, and a `Typed` refusal under `vla`;
lifting tracked by #1370;
those of pointers to volatile are listed in docs/C-SEMANTICS.md,
`volatile-pointers`): automatic volatile
objects and volatile parameters, and their initialisers
(`Slice.checkLocal`, `Slice.compInitStep`); volatile objects of pointer
type (`Slice.volObjTy`: one read after its pointee died, or assigned a
dangling pointer, has no volatile access in the semantics, where C17
completes it); volatile `_Bool` objects (`Slice.volObjTy`: C17 lets one
be assigned an indeterminate `_Bool` read through an address, and the
semantics has no volatile store for it); a member access rooted at a
global with a volatile part (`Slice.checkVolMembers`); a
read-modify-write (compound assignment, `++`, `--`) of an object with a
volatile part. (Until #1190 (a) every use of a volatile array's decay
but indexing it and a few statement positions was refused too; it is now
a pointer operand, `Slice.ExprNode.volForbidden?`.) Since #870 `const` and `restrict` floating types are
in, as the integer ones are (`Slice.QualType.flt?`, `elem?` and
`object?` take `sliceQuals`); a `const` floating member is refused as
every `const` member is.

Tests: `tests/intake/accept/const.c` (replacing the rejection fixture
`const.c`; with calls through prototypes whose parameters' qualifiers
differ from the definition's), run end to end against gcc; the intake
check in `tests/run.sh` of calls of glibc's `<string.h>`, `<stdio.h>`
and `<stdlib.h>` functions (hosted, so checked, not linked); `tests/lean/IntakeTests.lean`
(`memcpy_size_const_type`); difftest feature `+const`
(`tests/difftest/`).

The glibc declarations of `<string.h>`, `<stdio.h>` and `<stdlib.h>`
with `const` and `restrict` parameters are now in the intake when called
(`strlen`, `strcpy`, `strcmp`, `strchr`, `strtol`, `puts`, `fputs`,
`fopen`, `getenv`, ...). Since the `void *` slice (*`void *`*, below)
the host headers' `NULL`, `((void *)0)`, a null pointer constant (C17 6.3.2.3p3), is
in too, so `strtol(s, NULL, 10)` is (`tests/run.sh`'s qualifiers header
test; it was refused, `slice.type`, before
that slice), and so are the functions with `void *` and `const void *`
parameters or results (`memcpy`, `memset`, `memcmp`, `malloc`, `free`,
`fread`, `fwrite`). Those still refused fail for other reasons:
`double` results (`atof`, `strtod`); `abort` and `exit`, refused as
`_Noreturn` before, are in since *`_Noreturn` functions*, below; the variadic ones (`printf`, `sprintf`, `snprintf`)
are in since *Calls of variadic functions*, below.

## `do`, `for`, `break` and `continue` (milestone 4, lane B)

The intake now accepts `do body while (c);`, `for (init; c; step) body`
(each part may be omitted; a declaration in `init` is the frontend's
block around the loop), `break` and `continue` (C17 6.8.5, 6.8.6.2,
6.8.6.3). The semantics had their rules already (*Statements* in
`docs/C-SEMANTICS.md`), and the lowering its cases (`Lower.stmt`:
`loop`, `block` and `exit`); only the intake and the proofs changed.

* `Slice.checkStmt` checks the condition, the step and the body.
* `Typed.stmt`: the condition of `do` and of `for` is typed and scalar
  (6.8.5p2), as `while`'s is; the step of a `for` is a typed expression
  of any type, its value discarded; the bodies are typed.
  `Typed.stmtScoped` and `Scoped` (`scS`) scope the condition, the
  step and the body.
* `Typed.jumps`, a new conjunct of `Typed.func`: every `break` and
  `continue` of a function body is inside a loop of it (6.8.6.2p1,
  6.8.6.3p1). The frontend already rejects one outside a loop (as gcc
  does: `tests/run.sh`), but the proofs need it of the AST: in such a
  state the C semantics' `Cont.breakOut` and `Cont.continueAt` find the
  loop (`Proof/Progress/Jumps.lean`, `JInv`, the invariant of progress
  that carries it along the steps), and the lowering its exit (`X.brk`,
  `X.cont`). The `switch` slice (below) widens this: a `break` may be
  inside a loop or a `switch`.

In the proofs, the simulation of the lowering (`Proof/Lower`) relates the
end of a loop's body to the lowered code that has left the `block`
around it (`StR.ahead`, for every loop now), and the start of the body of
a `do`, or of a `for` without a condition, to the lowered code about to
enter that `block` (`StR.enter`); the continuations of the bodies
(`LowK.loopDo`, `loopForTest`, `loopForNone`) are known up to `kflat`,
as `while`'s was.
## Structures and unions (milestone 4)

The slice is done in three steps, each fully checked: layout and member
access; copies and initialisers of whole structures; passing and
returning by value under the ABI. The first step is in; of the second,
structure assignment is in (the aggregates unblocker's PR B, below,
and, for structures with padding, the nauty padding lift), and initialisation from a
structure value is not yet.

**Step 1: layout and member access.** The layout is the frontend's
composite table, read through `Linked.comps` (docs/C-SEMANTICS.md,
*Structures and unions*). The intake now accepts:

* objects (globals, locals) of structure and union type and arrays of
  them (`Slice.QualType.compObject?`), of a structure or union that is
  complete, of positive size, not packed, without a flexible array
  member, aligned to a divisor of 16, and with no `const` member and no
  member misaligned for its type, no `volatile` and no enumerated
  member, and so is every structure or union it
  holds at any depth (`Slice.compOk`, `deepAll`), with the entry's
  alignment, or 16 for an array of at least 16 bytes (global or
  automatic, `C.localAlign`), never more than 16 (`checkCompObj`,
  `checkAlign`); an automatic object of structure or union type, or an
  array of them, declared with an initialiser is zeroed first
  (`Step.initAgg`, `C.initPre`), so its padding is determinate after
  the zeroing (a byte copy from an uninitialised object, later or from
  one of the initialiser's own expressions, or a scalar store of an
  indeterminate value, can bring `.undef` bytes into it,
  docs/C-SEMANTICS.md `c17-149`; a copied pointer fragment reads as
  the byte of its pointer's address, `c17-143`); one without an initialiser,
  meeting the conditions above and the slice's other type and layout
  checks (`memberOk`: no const, volatile, `_Bool`, atomic or complex member, and no enumerated one outside the slice, `memberEnumOk`, since docs/design/ENUMS.md E3-i), is admitted unless it holds a union by
  value at any depth whose members do not each cover all of it (`Slice.unionFull`: a
  complete, nonempty union whose members are each named, not volatile, not a bit-field, of a
  standard integer type other than `_Bool`, a pointer, `float` or `double`, or, since
  docs/design/ENUMS.md E3-i, an enumerated type of the slice, each of the union's size
  at offset 0), or is `register`-like
  (`checkCompInit`; since the aggregates unblocker's PR A,
  docs/C-SEMANTICS.md `c17-13`, `c17-146`, and `c17-147` for the plain
  integer reads of its members with a byte holding `.undef`);
  no structure or union reachable from the type of a
  global or function the unit defines or uses (of a definition, the
  type it is entered at, `defType`, so a K&R parameter's type counts),
  through pointer members
  too, has an enumerated member outside the slice or a member holding a complex or
  atomic type (`checkLinkReach`, `linkFree`; of an unused
  declaration of a symbol another unit contributes, the driver's link
  check refuses it, `CLinkCheck.enumOK`);
* pointers to structures and unions (`Slice.Ty.comp`, a pointer's
  target only), as parameters, results, objects and operands of the
  pointer operators (arithmetic needs the structure or union of
  `compOk`, `Slice.checkPtrComp`);
* `.` and `->` of a member that is no bit-field, on an lvalue of a
  structure or union of `compOk`, even through a pointer
  (`Slice.checkMember`, `Typed.memberOk`: the member exists and its
  offset is below `2 ^ 62`), its value read and written as the member's
  scalar type, and decayed when it is an array; except, by the
  decision-72 refusals (`Slice.checkD72`; docs/C-SEMANTICS.md, *The
  decision-72 refusals*), the
  address of a union's member or a subobject of one reached through an
  lvalue that does not name a declared object (`&p->c`, `&f()->c`; not
  `&g.c` or `g.b`, `C.rootedLv`, since UA2′), other than where it is
  passed directly to a confined parameter (`Slice.confinedParam`) or
  dereferenced directly (`*&p->c`, `(&*p)->c`, `*(&*p->b + 1)`; not through a
  conditional's arms, `*(flag ? &p->c : &p->c)`) (`slice.union-addr`; under pointer arithmetic,
  only an array's elements are exempt, also through `&*`, so
  `*(&p->c + (1 - 1))` is refused), a comparison or difference of a
  pointer whose value comes from a union member's address within the
  expression, even from a declared object (`&g.a.x == &g.b.y`,
  `g.a.x + 2 == g.b.y + 1`, `slice.union-addr`, #1506),
  and, in a full expression with a
  write not at its root, union member accesses selecting at least two
  distinct `(composite, member index)` pairs with the write through a union member, or a member
  access to a union that is not rooted (`C.rootedLv`), a dereference and a character or `_Bool` access through a union member
  or a dereference with the write through either (`slice.union-unseq`);
* `sizeof`, `_Alignof` and `offsetof` (the frontend folds them);
* initialisers: the frontend's store and zero steps at any path of
  elements and members (`C.subobject`, recursive, `Typed.fits`), and
  static initialisers checked member by member (`checkStaticInit`); the
  padding of a static object is zero.

The semantics gained `Red.member` (pointer arithmetic by the member's
offset within the object), `objSize`/`objAlign` over the table (the old
`sizeOf` is kept for scalars), and `Linked.WF.sameSize` (linking asks the
sizes of an object's declarations to agree). Structure and union types
are compared across units member by member (`Linked.CompatTy`,
`CompMatch`), which the link check checks soundly, not completely
(`Driver.CLinkCheck.compatB`: a union's correspondence of members is
found greedily). Effective types stay unenforced, so
union type punning is defined by the byte semantics.

The lowering computes a member's designator as a `ptrAdd` of the
structure's address by the offset (`Lower.lvalueNode`), and zeroes a
structure or union by a loop over its elements (`Lower.zeroShape`:
element-wise for scalars and their arrays, byte by byte otherwise;
`Lower.zeroLoop`, one store for one element), so that its code does not
grow with the object; the proof runs the loop after C's one zeroing step
(`StR.zeroS`, `ZeroRunS`, the fuel of the loop as the index). Zero steps
of adjacent subobjects with elements of one size, such as the frontend's
step for each omitted element of a partly initialised array member
(`{ .a = { 1 } }`), are lowered as one loop (`Lower.initGroups`,
`LowIs.zrun`): C takes its zeroing steps first, one each, which zero the
bytes of the run (`zrun_cstar`), and the loop then reaches the same
memory. A `char a[16384]` member initialised so is 2.7 KB of object
code, not 1.9 MB. The proof's
expression match gained `MLAt.member` and a third kind of decomposition
head, a designator with code of its own (`OwnL`, `ownL_step`).

Still rejected, with fixtures in `tests/intake/reject`: assignment and
lvalue conversion of a whole structure or union (`struct-assign.c`,
`struct-copyinit.c`; Step 2 below admits a structure assignment, with
the lvalue conversion of its right operand, since the aggregates
unblocker's PR B), structure parameters and results
(`struct-param.c`, `struct-return.c`), bit-field accesses
(`bitfield.c`), flexible array members (`flexarray.c`), packed
structures (`packed.c`), alignments above 16 (`struct-align.c`),
member alignment specifiers (`struct-member-alignas.c`, refused by the
driver on the syntax tree, `Driver.alignedMemberAt`, since the frontend
keeps only the effective alignment), uninitialised automatic unions, structures holding one (unless
the union is complete and nonempty and every member is named, not volatile, not a
bit-field, and covers all of it, `Slice.unionFull`, an enumerated member
of the slice among them since docs/design/ENUMS.md E3-i), and
`register`-like structures (`struct-union-uninit.c`,
`struct-holds-union-uninit.c`, `struct-uninit-reglike.c`), `volatile` members (`struct-volatile-member.c`),
and compound literals. (Enumerated members of the slice, also reached
through a pointer member or a K&R parameter's type, are in since
docs/design/ENUMS.md E3-i: `tests/intake/accept/enums-objects.c`.)

**Step 2: copies.** The C semantics is in: assignment (a byte copy of
`objSize` bytes, 6.5.16.1p2, with the overlap rule of 6.5.16.1p3),
initialisation from a structure value, structure parameters and
results, and the boundary's bytes (`Red.loadAgg`, `Red.assignAgg`,
`Step.initAggV`, `BindParams.consAgg`, `ToAbi.agg`, `OfAbi.agg`;
docs/C-SEMANTICS.md, *Structures and unions as values*), ahead of the
compiler (PLAN.md, *Milestones*).

Since the aggregates unblocker's PR B the intake admits structure
assignment (`tests/intake/accept/struct-assign.c`): `x = y` where both
operands are lvalues of one structure type, `y` under its lvalue
conversion (`Slice.aggAssignShape`), and the value is discarded (an
expression statement, a `for` loop's third clause, the left operand of
a comma, or under a cast to `void`), in its place (the whole full
expression, or on a path from its root through successive comma
operands and casts to `void`, as in `(0, (void)(x = y));`, where
a comma whose right operand is a structure assignment has the structure's type (6.5.17p2) and is refused by its type, `slice.type`, so `(0, x = y);` and `(void)(0, x = y);` are refused; with
operands holding no store, call (whatever its body does), builtin (even
a pure one) or `volatile` read (a check on elaborated AST nodes: `__builtin_expect` and `__builtin_constant_p` are elaborated away before it, so `a[__builtin_expect(i, 0)] = a[0]` is admitted, and one with a store in its hint is a statement expression, refused, #358): `Slice.checkAggPlaced`,
so that no access is unsequenced with its whole store and no write with
its whole read; other reads of its operands may be unsequenced with that
read, as in C17 without conflict), of a
structure the slice copies (`Slice.copyOk`, `checkAggAssign`;
`Typed.aggAssignOk`): of the slice (`compOk`), of 1 to 4096 bytes
(`maxCopySize`), padding bytes allowed (since the nauty padding lift), and whose members at any depth
are only of integer, pointer, `float` and `double` (since #949), enumerated with a kind of the
slice (since docs/design/ENUMS.md E4: `enumSliceKind?`, so not `bool`-backed (one-byte kinds since E5a), bit-precise,
128-bit or incomplete; a GNU enumeration with a constant outside `int` whose compatible kind is of the slice is one since E3b), array (of a nonzero
length) or such structure types, none a bit-field or `volatile` (so no union, `long double`,
atomic or complex member, no other enumerated one, and no flexible array member;
`copyTyOk`, whose recursion through the composite table is bounded by
its size plus one, the depth a well-formed table nests to; a table that
nests deeper is refused). Neither operand is `volatile`.
The lowering takes both addresses and emits the IR's `copy` of the
structure's size (`Lower.rvalueNode`), the instruction
`__builtin_memcpy` uses, which now also runs on an exact overlap (`x =
x`, defined by 6.5.16.1p3, where `Red.memcpy` has none), with the
structure's padding offsets (`Compile.aggPad`; `__builtin_memcpy`
passes none), at which the same instruction then writes 0 (the
instruction selector's zeroing tail of byte stores); the proof is
`ExprAggCopy.lean` (C's `Red.loadAgg` then `Red.assignAgg`, the
padding rule `PadStore` keeping every member byte and letting each
padding byte be 0, `Frontend.padB_iff` proving the offsets are the
padding bytes, `C.PadAt`; tests/intake/accept/struct-assign-pad.c).
These rules are gates in addition to the slice's other refusals, which
still apply. Each refusal (`tests/intake/reject/struct-assign.c`,
`tests/lean/StructsTests.lean`) is an obscure corner or a later step:

* a union, at any depth (a slice restriction: whole-union assignment is
  defined, 6.5.16.1p2, and its padding is where the member last stored
  does not reach, 6.2.6.1p7, which the zeroing does not model), a
  bit-field member, a `long double`, enumerated, atomic or complex member, a
  `volatile` member or operand (the copy would access volatile objects,
  events), a flexible array member or an array of no element, or more
  than 4096 bytes (`slice.type`);
* a used value (`(x = y).a`, `slice.expr`; `x = y = z`, whose right
  operand is no lvalue, `slice.type`, and whose inner assignment is out
  of place, `slice.expr`);
* an assignment out of place or with an operand holding a store, a
  call or builtin (whatever it does) or a `volatile` read (`(x = y, 0) +
  x.a`, `i = (x = y, 1)`, `a[g()] = a[0]`, `a[__builtin_popcount(0u)] =
  a[0]`, `*p = a[(*q = 1) - 1]`: `slice.expr`, `Slice.checkAggPlaced`; docs/C-SEMANTICS.md,
  *The decision-72 refusals*), a check on elaborated AST nodes, which
  `__builtin_expect` and `__builtin_constant_p` are gone from (#358);
* an assignment the slice's other checks refuse: with `union U { struct
  S s; int a; } g;`, `(g.s = src, g.a = 2);` (`slice.union-unseq`, which
  counts the two union members' accesses although the comma sequences
  them, 6.5.17p2);
* a right operand that is not an lvalue: a comma or conditional of
  structure type, or a call's result (`slice.type`);
* a compound literal (an lvalue, 6.5.2.5p4), `x = (struct s){1}`, which
  the slice refuses wherever its node reaches the slice's checks
  (`slice.expr`; `sizeof((struct s){1})`, unevaluated, 6.5.3.4p2, is
  elaborated to a `sizeofType` node and admitted); and
  initialisation from a structure value
  (`struct-copyinit.c`, `slice.init` and `slice.type`).

Still refused, for Step 3 and later: structure and union arguments and
results (`struct-param.c`, `struct-return.c`).

**Step 3 (next): the ABI.** Structure and union arguments and results by
value, classified by `X86Asm.Call.classify`: INTEGER-class aggregates of
at most 16 bytes in one or two general registers first, then MEMORY
class (on the stack for arguments, by the hidden pointer in `%rdi` for
results); mixed SSE classes with the floats slice. Interop tests against
gcc in both directions (`tests/abi`).

## `switch`, `case` and `default` (milestone 4, lane B)

The intake now accepts `switch (e) body` with `case` and `default`
labels in its body (C17 6.8.4.2), and `break` inside a `switch`. Labels
and `goto` came next (below). The intake and the proofs cover the GNU
ranges `case lo ... hi` too, but the driver refuses every one before
elaboration (`Driver/CaseRange.lean`, `[slice.case-range]`): the pinned
frontend drops a range that is empty before its endpoints are converted
to the controlling type (kim-em/lean-c-frontend#92).

* `Slice.checkStmt` checks the controlling expression and the body,
  and rejects (`[slice.jump-init]`) a `switch` one of whose `case` or
  `default` labels is reached past the initialiser of an object in
  scope there (`casePastInit`): such a jump would leave the object
  indeterminate, and every initialised local aggregate must have its
  padding zeroed (the structs slice relies on it). A declaration without
  an initialiser before a label, as in `switch (n) { int t; case 1: ... }`,
  is accepted: the jump enters its scope with the object indeterminate
  (6.8.4.2p7's example), which the semantics models (`Enter`).
* `Typed.stmt`: the controlling expression is typed and of an integer
  type (it is promoted, 6.8.4.2p5), and every `case` value of the
  `switch` (`caseRanges`, the labels not inside a nested `switch`) is a
  value of that type (`constOk`), so the lowering's comparisons see the
  same integers. `Typed.stmtScoped` and `Scoped` scope the parts.
* `Typed.jumps brk cont`: `break` needs a loop or a `switch` around it,
  `continue` a loop (`Typed.func` asks `jumps false false`).
* The semantics' `switchUB` now covers every value that is not an
  integer (a pointer too, which 6.8.4.2p1 excludes from well-typed
  programs), as the `Lc` rule does; the progress invariant carries no
  value types.

The lowering (`Lower.stmt`) gives the controlling expression's code and
then `Lc.switch` over the lowered body, in `X.switchBody` (`break` is
`exit 0`, out of the `block` the switch enters; `continue` one deeper),
and each `case` and `default` label a label number (`SCtx.lb`, counted
by `nlabels`), so that `Lc.Ok`'s labels are `0, ..., n - 1`. The
relational lowering (`LowS.case`, `LowS.dflt`) does not track the
numbers, which only `Lc.Ok` needs (`Lower.stmt_succ`).

In the proofs, the jump of a `switch` follows the path `C.seek` finds in
the body; the progress invariant, the jump invariant and the typing
invariant hold along it (`Progress.PathGood`, `JPath`, `TPath`), and
the simulation relates it to the path `Lc.seek` finds in the lowered
body.

## Labels and `goto` (milestone 4, lane B)

The intake now accepts labelled statements and `goto` (C17 6.8.6.1).

* `Slice.checkGotos` (over the function body's `sites`, its labels
  and `goto`s in source order) rejects a `goto` whose label is not in
  the function (`[slice.goto]`), one that jumps into the scope of an
  object past its initialiser (`[slice.jump-init]`, as for a `case`
  label: every initialised object is initialised before it is used), and
  one that goes back (its label at or before it) to before the
  declaration of an object declared without an initialiser in a block
  it stays in, or inside a block with an object that has no declaration
  among its items (`[slice.goto-back]`: C17 6.8p3 makes the object
  indeterminate again when its declaration is reached again;
  docs/C-SEMANTICS.md, *A declaration reached again*), or over the
  initialisation of a structure, union or array whose block it stays in
  (`[slice.goto-reinit]`, PR 76's first review: the initialiser would
  run again on the object it may read, and the semantics zeroes or
  orders it unlike gcc; `tests/intake/reject/goto-reinit.c`). Jumps into a
  block past a declaration without an initialiser, into a loop body and
  into a `switch` body are accepted.
* `Typed.labelsOk`: the labels of a function are distinct and every
  `goto` names one (`Typed.func`); `Typed.stmt` and `stmtScoped` type
  and scope the labelled statement.

The lowering numbers each label among the function's labels, `case` and
`default` labels in source order (`labs`, `ECtx.lab`), and gives `goto`
the path of scopes to its label in the lowered body (`setPaths`), which
`Lc.Func.check` checks.

In the proofs, `C.seek` and `Lc.seek` find related targets
(`lowS_seek` with `swJ_label`). The progress invariant knows that the
base of every continuation is the parameters' block (`GoodK` has no
`.stop`; `GoodK.base`), that the activation is a definition of its unit
whose objects' blocks are distinct (`ActOK.defn`, `ActOK.inj`), and that
every `goto` names a label of the body (`GoodS`); so what `C.keptPart`
keeps is good (`keptPart_good`, `goto_kept`), and `gotoLeave`, `gotoS`
and `gotoUB` cover every `goto`. The simulation relates `Lc.keptPart` to
`C.keptPart` along related paths (`keptR`: a scope's instances are its
block's objects' blocks, `keptOf_eq`), from related bases (`lowK_base`).
For that, `Lc.Cont.base` takes the outermost `scope` with whatever runs
after it dropped (nothing does: the function returns), so that
continuations equal up to `kflat` have the same base.

## Builtins (milestone 4, lane B)

The intake now accepts GCC's byte swaps and bit counts
(`__builtin_bswap16/32/64`, `__builtin_clz`, `ctz`, `popcount` and their
`l` and `ll` forms), `__builtin_unreachable()` and (B-2)
`__builtin_trap()`; `__builtin_expect`,
`__builtin_constant_p` and `offsetof` were accepted already, since the
frontend elaborates them away. The semantics is new (`C.bitBuiltin`,
`Red.builtin`, `NodeInSlice`; *Builtins* in `docs/C-SEMANTICS.md`).

* `Slice.ExprNode.forbidden?` refuses the other builtins by name
  (`slice.expr`); `checkNode` checks a builtin's operands.
* `Typed.node'`: a byte swap or bit count has one operand of an
  unsigned type of its width (not `_Bool`), and its result type is the
  operand's for a byte swap and `int` for a count (`bitBuiltinOk`). The
  frontend supplies exact types, such as `unsigned long` for
  `__builtin_bswap64`; `Typed` checks only the width and the
  unsignedness (*Builtins* in `docs/C-SEMANTICS.md`).
  `__builtin_unreachable()` and `__builtin_trap()` have no operand and
  type `void`. `__builtin_trap()` lowers to `Lc.Stmt.trap`, which ends
  its block with the terminator `trap` and is emitted as `ud2`; its
  semantics is the observable `Beh.trap` (*Builtins* in
  `docs/C-SEMANTICS.md`). `Scoped` (`scN`) scopes the operands, and
  `C.kidsOf` evaluates them.
* The lowering (`Compile/BitOps.lean`) gives a byte swap or bit count
  one `set` of a tree of existing `unsigned long` operations of the
  operand's bits (`lowBits`): a count is a sum of comparisons (`clz`:
  the `k < w` with `x < 2 ^ k`; `ctz`: the `j < w` whose `j + 1` low bits
  are zero) or of the bits (`popcount`), a byte swap a sum of shifted
  bytes. No instruction is new, so the backend and its proofs are
  unchanged. `__builtin_unreachable()` lowers to no code: the C side is
  undefined there, which the catch-up of an operand with no code covers
  (`LowRAt.catchUp`).

In the proofs, `Proof/Lower/BitOps.lean` (`eval_bitExpr`) shows the
tree's value is `C.bitBuiltin`'s wherever that is defined, and of the
result type; where it is not (`clz` or `ctz` of zero) the C side has no
step and is undefined (`step_builtin`, `CUm.wrong`). The difftest
generator has the opt-in feature `bits` (gen_slice.py; check_slice.py
`--allow bits`).

A byte swap or bit count returns like a call: its operand's accesses are
settled when it returns (`Red.builtin`, C17 6.5.2.2p10), so
`x = __builtin_popcount(x++)` is defined.

lean-c-frontend folds a byte swap or bit count of a constant into a
constant expression, as GCC does, so one is accepted where a constant
expression is required: in an enumeration constant
(`enum { M = __builtin_bswap32(1u) };`) or a case label
(`tests/intake/accept/builtin-const.c`). In the static initialiser of an
integer object it is refused by lean-cc's token scan of the initialiser
(which admits there as identifiers only enumeration constants,
typedef names of integer types other than `_Bool` or an enumerated
type, tags and `offsetof` members, outside the operand of `sizeof` or an
alignof, which it skips; a `_Generic` controlling expression is not
skipped; in a unit with a scope hazard, `BoolInit.scopeHazard`, whose
conditions docs/C-SEMANTICS.md lists, no identifier at all, in those
operands too), before the intake. Elsewhere, an operand that is not
evaluated (of `sizeof`, or a `_Generic` controlling expression) is
accepted (`sizeof(__builtin_clz(0))`, tests/intake/accept/builtins.c;
in an integer object's static initialiser only a `sizeof` or alignof
operand is: `int x = _Generic(__builtin_clz(1), default: 1);` is refused
at the builtin's name), unless it contains a `%`: the driver refuses a `%` or `%=` whose node
elaboration folded or discarded (`Driver/FoldedRem.lean`), which an
operand of `sizeof` or a controlling expression is. A `%` kept but not
evaluated (`0 && __builtin_popcount(7 % 3)`) is accepted.

### The overflow-checking builtins (B-3)

`__builtin_add_overflow(a, b, p)`, `__builtin_sub_overflow` and
`__builtin_mul_overflow` are in the slice, and so are the typed forms
(`__builtin_sadd_overflow`, `__builtin_umull_overflow`, ...), which the
frontend elaborates to these at the operand types GCC gives them. An
overflow predicate (`__builtin_add_overflow_p` and the others) in a
constant expression is folded by the frontend and never reaches the
slice; one that survives elaboration, evaluated at run time, is refused
(`slice.builtin`, `Slice.ExprNode.forbidden?`). Fixtures:
tests/intake/accept/overflow-forms.c, tests/intake/reject/overflow-p.c.
Their semantics is `Red.overflow` (*Builtins* in `docs/C-SEMANTICS.md`).

* `Typed.node'`: two integer operands, a pointer whose pointee is an
  integer type of the slice other than `_Bool`, not `volatile`
  (`ovfTargetOk`, so the store is not volatile), and type `_Bool`.
  `ovfTargetOk` does not itself refuse a `const` pointee: the frontend
  does, as GCC does (argument 3 must point to a non-`const` integer
  type, `[expr.builtin-args]`), and a store through a converted
  pointer to a `const` object has no behaviour in the semantics
  (`Mem.Store`'s `isWritable`).
* The decision-72 refusals (`Slice.checkD72`; docs/C-SEMANTICS.md, *The
  decision-72 refusals*): a full expression with the builtin and a `++`,
  `--` or compound assignment not at its root that the builtin may reach
  is refused (`slice.builtin-rmw`: `i++ + __builtin_add_overflow(5, 0,
  &i)`), and the builtin counts as a call for `slice.call-order`.
* The lowering (`Compile/Overflow.lean`) reads each operand, of 64 bits
  at most, as a 128-bit two's-complement pair `(hi, lo)` of
  `unsigned long` words, adds or subtracts the pairs with a carry or
  borrow, or multiplies them modulo `2 ^ 128`, converts `lo` to the type
  of `*p` for the store, and compares `(hi, lo)` with that value's own
  pair: the result fits exactly when they are equal, since the exact
  result is within `(-2 ^ 127, 2 ^ 128 - 2 ^ 64)` and the stored value
  within `[-2 ^ 63, 2 ^ 64)`, so they differ by less than `2 ^ 128`. A
  product's low word is the wrapping product of the low words; its high
  word is the high word of that 128-bit product, from the four products
  of the words' 32-bit halves (each below `2 ^ 64`) and the carry out of
  their middle column, plus each operand's high word times the other's
  low word. Each intermediate is one `set` of its own temporary (eleven
  for an addition or subtraction, fifteen for a multiplication), then the
  store, so the code is linear in size; no instruction is new.
* In the proofs, `Proof/Lower/OverflowVals.lean` gives each temporary's
  value (`ovf_eval`), the stored value (`ovfVal_store`) and the result
  (`ovfVal_flag`), by `omega`; for a product, `hi_word` and `mul_words`
  give its words (with `grind` for the ring identities of the 32-bit
  split) and `mul_range` its range. The match has two new states: the
  operands' code running (`MRAt.overflow`, with `MArgsAt`) and the `set`s
  running on values (`MRAt.ovfTail`, `OvfTail`), and C steps at the store
  (`OvfHeadAt`; `Proof/Lower/ExprOverflow.lean`, `ovf_headsAt`, at either
  flag). Operands that are not
  two integers and a pointer, or whose accesses conflict, and a store
  with no lowered step, make C go wrong.

### `__builtin_memcpy` (B-4b)

`__builtin_memcpy(d, s, n)` is in the slice when `n` is, as the frontend
gives it, an integer literal (possibly converted or cast to `size_t`) or an
unmarked `sizeof` (not `erasedVM`), from 0 to 4096; `d` and `s` are pointers of slice types,
converted to `void *` and `const void *`; and its value is discarded.
Its semantics is `Red.memcpy` and, for 0 bytes,
`Red.memcpyZero` (*Builtins* in `docs/C-SEMANTICS.md`).

* The size (`Slice.memcpyLen?`, `memcpySize?`): an `intConst` or an
  unmarked `sizeofType` (`erasedVM` false; a marked one is `slice.vla`)
  of type `size_t` (`unsigned long`: `16UL`, `sizeof x`), or
  an `intConst` under an assignment conversion or a cast to `size_t`, as
  the frontend gives a literal `16` (an `int`) or `(size_t)16`. This is a
  pattern on the builtin's third operand as the frontend elaborates it,
  not constant folding, so the limit is syntactic: an operand the frontend
  gives as an `intConst` is accepted (a C17 enumeration constant `N` is
  one, of type `int`), if the constant under the conversion has an
  integer type of the slice, `const` or not but not `volatile` (issue #28; an
  enumeration constant of the enumerated type, C23 or GNU, is in when
  that type has a slice kind, since docs/design/ENUMS.md E3-i and E3b, docs/C-SEMANTICS.md,
  *Restrictions of the supported domain*), but other integer constant expressions, even of a value from 0
  to 4096 (`1 + 1`, `_Alignof(int)`, `(unsigned)4`, a cast under the
  argument's conversion), and a `const` variable are refused
  (`slice.expr`, *the size of __builtin_memcpy must be an integer literal
  (possibly cast) or a sizeof, from 0 to 4096, ...*), and so is a negative
  constant or one above 4096 (`4097`, `4096 + 1`). A call of the
  library's `memcpy` stays a call, of an external function (under
  `Contract.any` by default), whose source parameter is a `const void *`: in the
  slice since `const void *` is (*`void *`*, below;
  `tests/intake/accept-libc/memcpy.c`).
* The pointers: for the required shape and type, see
  `Slice.checkMemcpyPtr` and `Typed.memcpyPtrOk`. A bare `void *` destination, and a bare
  `const void *` source, are refused
  (`slice.expr`), although `void *` is now a slice type (*`void *`*,
  below), while a cast to `void *` from another pointer type
  (`__builtin_memcpy((void *)&dst, s, sizeof dst)`) is accepted; a `void *`
  source is converted to `const void *` and is accepted
  (VoidPtrTests `voidptr_conversions`). `Typed`'s `pointerToPointer` rule admits
  an unqualified `void *` or `const void *` result for this.
* The decision-72 refusals (`Slice.checkD72`; docs/C-SEMANTICS.md, *The
  decision-72 refusals*): the copy's operands are checked as any
  expression's (`slice.union-addr`). Since #440 PR 3, which lifted
  `slice.ptr-bytes` (docs/C-SEMANTICS.md, *Lifted by #440 PR 3*), a copy
  to or from an object holding a pointer meets no condition on the
  pointer contents of its operands' types beyond the operand and length
  checks above (`__builtin_memcpy(&q, &n, 8)` with `int *q` and `long
  n`, or `__builtin_memcpy(&s.tag, words, sizeof s)` past a member, are
  admitted): such copies were already admitted where the old guard's
  type and range checks could not see the pointer storage or the member
  (through a pointer read from an object or returned by a call), and
  their former gap, a later relational comparison of
  distinct unresolved ambiguous pointers that share a candidate (the
  condition taken after `Mem.norm` at the comparison;
  docs/C-SEMANTICS.md restriction 3 gives the supported shapes), is
  defined as TS 6010 does since #440 PR 2, at the model's block
  granularity (`Mem.SameObj.ambLink`, `ambUpLow`, `ambLowUp`); a full expression with the copy and a `++`,
  `--` or compound assignment not at its root that the copy may reach is
  refused (`slice.builtin-rmw`); and the copy counts as a call for
  `slice.call-order`, which refuses a write not at the root and another
  access unsequenced with it that may be to the same object when a call
  may run between them (conservatively, `Slice.NestedWrite`; a pair across the operands of a sequenced operator is exempt
  anywhere, so `return (x = 1, x) + h(1);` stays in; a pair a call
  orders, a write in its arguments against the update around it, is
  exempt only for the root's store and read, so a nested `x +=
  ten(x = 4)` is refused, conservatively),
  and any call with a write not at the root in a full expression past
  its cap of more than 64 distinct accesses or 64 such writes at any
  merge of two summaries (a nested operator's operands and its own
  access, or a call's arguments as they are joined in turn; the root's
  store and read do not count; counted before the sets are merged, so
  conservatively).
* The value (a `void *`): `Slice.checkExpr` admits the builtin only where
  its value is discarded (its `discarded` flag): as an expression
  statement, the third clause of a `for`, the operand of a cast to `void`
  or the left operand of a comma. The first clause of a `for`, which the
  frontend gives as an expression statement before the loop, is one too:
  `for (__builtin_memcpy(p, q, 4); 0;) ;` copies once, before the first
  test of the condition, though the body never runs. Any other use (`if
  (__builtin_memcpy(d, s, 4))`, one copy's value as another's source, a
  `return` of it, a comma whose right operand is the copy) is refused
  (`slice.expr`, *the value of __builtin_memcpy is used*). The rule is
  on the copy's immediate position in the tree: a comma whose right
  operand is the copy is refused even when the comma's own value is
  discarded (`(0, __builtin_memcpy(d, s, 4));`), though C17 6.5.17p2
  and 6.8.3p2 discard the copy's value there too.
* The lowering gives the pointers' code, then one `copy pd ps n`
  (`IR.Instr.copy`, `InstrStep.copy` and `copyZero`, the pointer checks
  and picks of `Red.memcpy` and `Red.memcpyZero`; the IR has no
  footprints, and a C copy whose operands conflict is undefined, which
  the lowering proof handles). Selection copies `n / 8`
  8-byte pieces, then `n % 8` 1-byte pieces, each through a fresh scratch
  register (`Rules.copyTile`); a copy of 0 bytes is one `mov`, so no tile
  is empty.
* In the proofs, `MRAt.memcpy` (with `MArgsAt`) matches the operands' code
  running, and `CopyHeadAt` the `copy` (`Proof/Lower/ExprMemcpy.lean`,
  `copy_headsAt`, at either flag): C catches up on the operands, and the `copy`'s step is
  C's `Red.memcpy` or `Red.memcpyZero` (`copyLen_eq`: the lowered size is
  the C one), or, for a positive length on an exact overlap, which the
  `copy` steps on since the aggregates unblocker's PR B, C going wrong
  (C17 7.24.2.1p2; `copy_vals`). Operands that are not two pointers, or whose accesses
  conflict, and a `copy` with no step, make C go wrong. `Bridge/Instr.lean`
  shows the flat pieces (`Cfg.copyPieces`) are the copy.
* Tests: `IR/Lc/LowerTests.lean` (the forms accepted and refused, and
  the `copy` tags), `tests/lean/IntakeTests.lean` (`memcpy_sizes`),
  `tests/intake/accept/memcpy.c` (end to end, against gcc) and
  `tests/intake/reject/memcpy-large.c`, `memcpy-value.c` and
  `builtin.c`. The difftest generator has the opt-in feature `memcpy`
  (gen_slice.py; check_slice.py `--allow memcpy`).

Missing: a size that is not a constant (a loop of byte copies, or a call
to the C library), sizes above 4096, other constant expressions as the
size, and uses of the value.

## `void *` (milestone 4, decision 46)

The intake now accepts `void *` and the conversions between it and the
slice's object pointer types (C17 6.3.2.3p1; a function pointer's, J.5.7's
extension, is refused, below), so that programs using
the C library's allocation and memory functions compile. The conversion
rule needed no change: `Conv.ptrToPtr` keeps a pointer value (its
premises: see `Conv.ptrToPtr` and docs/C-SEMANTICS.md, *Alignment*), and `nullToPointer` gives the null pointer for
`0` and keeps `(void *)0`. The semantics did change in one trusted rule,
the access footprints (`VerifiedCCSpec/C/Expr.lean`): a chain of pointer
conversions is judged by where it starts (`C.ptrConvQualOnly`, below),
which changes which unsequenced accesses are undefined.

* `Slice.Ty.void`, `void` as a pointer's target only (as `Ty.comp`):
  `CType.slice?` gives `.ptr .void` for a pointer to `void` of the
  slice's qualifiers (`sliceQuals`: `const` or not, not `volatile`), so
  `void *` and `const void *` objects, parameters and results, `void **`,
  calls passing and returning them, comparisons, truth values and
  `toBool` are in through the existing rules, and so are calls of the
  library's `malloc`, `free`, `memset` and `memcpy` (the frontend drops
  the top-level `restrict` of their parameters). A pointer to `volatile
  void` is not (the qualifiers slice refuses `volatile`).
* `Slice.ptrToPtrConv`: a `pointerToPointer` conversion between any two
  object or `void` pointer types of the slice (a `pointerToPointer`
  conversion to or from a pointer to a function is refused, *Function
  pointers* below; a null pointer constant converted to a function pointer
  by `nullToPointer`, `F p = (void *)0;`, is in, C17 6.3.2.3p3), implicit (assignment, initialisation,
  argument passing, return, the result type of `?:` (C17 6.5.15p6), and
  the operands of a comparison) or cast (lean-c-frontend `docs/AST.md`, *Conversions*: a
  cast between different pointer types is `pointerToPointer` with
  `fromCast`). For an equality between `int *ip` and `void *vp`, C17
  6.5.9p5 converts `ip` to `void *`, while the frontend (`comparison`)
  converts the right operand to the left operand's type, so `vp == ip`
  compares two `void *` and `ip == vp` two `int *`. In this model the
  result is the same either way: a conversion keeps the pointer's value,
  and one from `void *` checks no alignment (`fromVoidPtr`). For a
  structure or union pointer `p` the order matters to the intake:
  `p == (0, v)` converts `v` to the structure pointer, while `(0, v) == p`
  converts `p`; both are in (since #361's P2, which removed
  `Slice.checkBackCast`, below), as is a null pointer constant (`p ==
  NULL` with the host headers' `((void *)0)`) in either order. This is the slice's rule on the frontend's elaborated
node: an implicit conversion still has to satisfy C's constraints, which
the frontend checks first (`int *f(long *p) { return p; }`
violates C17 6.8.6.4p3 and 6.5.16.1p1 and is refused
there; the cast `int *f(long *p) { return (int *)p; }` is admitted, and
so is `(long *)` of an `int *`, below). So `struct node *n = malloc(sizeof *n);`, `free(n)`,
  `(int *)v` and `(unsigned char *)&x` are in. A conversion between
  two pointer types of the slice whose source pointee is not `void` and
  whose destination pointee is an integer or pointer type of a larger
  `Ty.size` (`(int *)cp` for a `char *cp`, `(long *)ip`, and `(int *)`
  of a `struct S { long x; } *`, a structure source counting 1) is no
  longer refused by `Slice.checkBackCast` since #755 PR 2 (#221's round
  17 refused it by that size comparison); the other intake checks still
  apply (`(int *)g.bytes` of a union's byte array member stays
  `slice.union-addr`), and a structure or union destination is refused
  for no form (`Slice.checkCompCast` is gone since #755 PR 3,
  `Slice.checkBackCast` since #361's P2, both below): `Conv.ptrToPtr` checks the
  destination's alignment in every placement the memory permits, so a
  value aligned in all of them converts and one misaligned in all of
  them is undefined, as in C17 (6.3.2.3p7); a value that some permitted
  placement misaligns (`(int *)buf` of an unrevealed `unsigned char
  buf[8]`, recorded alignment 1, unless a placement or a comparison has
  fixed its alignment) has no step, where C17 defines the placements
  that align it: less defined than C17, docs/C-SEMANTICS.md `c17-129`
  (blocking, issue #925), a class already admitted through a checked
  conversion from an equal-alignment source. Through `void *`
  (`(int *)(void *)cp`, unchecked, `c17-4`) the loss comes only at a
  later operation that needs the alignment (an `int` load), not at a
  null comparison or a one-byte copy, so the direct spelling is less
  defined than that one. A cast of a pointer to its
  own type, the frontend's identity `cast`, is admitted since #808
  (`Slice.identityPtrCast`, `C.Conv.castPtr`: the value unchanged;
  `tests/intake/accept/ptrcast.c`); `pointerToInt` and `intToPointer`
  are admitted since #440 PR 3b (*Pointers and integers (#440 PR 3b)*).
* `Slice.checkCondArms` (interim, Codex rounds 5 to 8 on #221): an
  access through `q` is refused (`slice.expr`,
  `tests/intake/reject/voidptr-cond.c`) when `q` goes through a pointer
  conversion whose starts, through the arms of the conditionals of its
  chain, the semantics classifies differently (see `Slice.checkCondArms`): `*(char *)(k ? (void *)&g.c : (void
  *)&g.i)` (`Slice.mixedConv`), or past a start, below a conversion,
  through a conditional whose arms differ
  (`*(unsigned char *)(void *)((k ? g.b : (unsigned char *)&g.i) + 1)`), or through a
  conditional above every conversion, its arms differing, one of them
  going through a conversion between different slice types, qualifiers
  erased (`Slice.convIn`: `*(k ? (const char *)&g.c : q)` has none;
  `*(k ? &g.c : (char *)&g.i)`, and `*(k ? &g.c : (void *)0)`, the null
  pointer constant `(void *)0` converted to `char *`; not `*(k ? &g.c :
  0)`). The semantics classifies the access
  before the arm is chosen, so it would flag it for either choice, while
  C17 6.5.15p4 evaluates only one arm. A chain of conversions is judged
  as a whole, against its final destination, as the semantics judges it
  (`C.ptrConvQualOnly` follows the chain to its starts):
  `*(unsigned char *)(void *)(char *)(k ? (void *)&g.c : (void *)&g.i)`
  passes this check, both starts being flagged against `unsigned char *`
  (a `char` member is no `unsigned char`), though `*(char *)` of the
  inner chain alone would be refused (the access is still refused, as a
  type-changing conversion used inline, `slice.pun`, below, unless it is
  read in place). A separate conversion reached below a chain's
  start (through pointer arithmetic or the address or decay of a member;
  the classifier looks through `&*q`, C17 6.5.3.2p3, and through a
  literal `q + 0` or `q - 0`, whose evaluation still needs `q` to point
  into an object or one past it, 6.5.6p8, as part of the chain) is judged on its own, so a sibling arm cannot mask it, and the
  check is polynomial, not one classification per combination of arms. `*q` is
  judged as `C.elemRepr` judges it (`C.arrRepr` below an index other
  than the literal 0; `(&g.c)[0]` stays with `C.elemRepr`) and a
  member of `*q` as `C.ptrCast` does (`checkMemberCondArms`). Because
  the intake does not see the context of `*q`, it checks `*q` with
  `C.elemRepr` also as a member's operand, which is conservative:
  `((union u *)(k ? (void *)p : (void *)&g))->c` is refused, though both
  arms are member bases. Starts classified alike
  (`*(char *)(k ? (void *)&g.c : (void *)&g.c)`) and a conditional that
  no conversion is applied to and whose arms go through none between
  different types (`*(k ? &g.c : q)`, in before the void-pointer intake)
  pass this check; the access may still be refused by `slice.pun`
  (below: a store `*(char *)(k ? (void *)&g.i : (void *)&h.i) = 0`, both
  arms representations, is a conditional outside its recognised forms;
  the lvalue-converted read of the same designation passes `slice.pun`). Subobject
  provenance (ledger decision 52) lifts the refusal.
* `Slice.checkBackCast` (interim, Codex rounds 13 to 16 on #221;
  removed by #361's P2) refused a conversion to a pointer to a structure
  or union outside recognised forms (a null pointer constant, a round
  trip, a pointer read from an object or returned by a call), for fear
  that a member access through it, which C17 6.7.2.1p15 and p16 can make
  designate a declared member, is classified by syntax as a possible
  representation access (`C.ptrCast`). It was redundant: the classifiers
  feed only `Touch.repr`, `C.Conv.ptrToPtr` reads only the types, value
  and memory, never the operand's syntax, and every access through such a
  pointer is judged at its own node (`slice.pun`, `checkCondArms`; P1's
  exemptions, `wideChunk` and `varView`, where the classification cannot
  matter or is the model's), so the conversion alone adds no execution an
  admitted spelling (the same value through a pointer variable) lacks.
  Its removal admits, with no access, comparisons such as `p == (0, v)`,
  conversions from an integer such as `(struct S *)(int *)n`, and the
  bare decay `(struct S *)buf` of an `unsigned char buf[8]`, an added
  spelling of `c17-129` (below; already reached through `unsigned char
  *b = buf; (struct S *)b`).
* `Slice.checkCompCast` (issue #418; decision 72; removed by #755 PR 3)
  refused a conversion to a pointer to a structure or union, or to an
  array (of arrays) of them, from a pointer to an object type other than
  (possibly qualified) `void` whose pointee it estimated less aligned
  than the structure or union (`(struct S *)(char *)sp`, `(struct hdr
  *)bytes` for an `unsigned char *bytes`), comparing the pointee types'
  alignments, not the value's, so it refused also a suitably aligned
  value, whose round trip C17 6.3.2.3p7 defines (issue #361). The two
  conversions shown are in now (tests/intake/accept/struct-from-bytes.c),
  a pointer to an array of structures staying `slice.type` until the
  arrays-of-structures unblocker's PR 1 (`(struct S
  *)(void *)&x` for an `int x`, and the bare decay `(struct S *)buf` of
  an `unsigned char buf[8]`, are in too since #361's P2): `Conv.ptrToPtr` checks the value's alignment for
  the destination (`C.ptrAlign`) in every placement the memory permits,
  so a value some permitted placement misaligns has no step where C17
  defines the placements that align it (C-SEMANTICS `c17-129`, a class
  already admitted through a checked conversion from a source of equal
  alignment; through `void *`, unchecked, a member access checks only
  the member's alignment, `c17-4`). `(struct base *)dp` for a `struct
  derived *dp` whose first member is a `struct base` is in
  (tests/intake/accept/struct-base-cast.c).
* `slice.pun` (interim, Codex rounds 14 to 16 on #221; decision 72;
  `Slice.tcIn`, `Slice.goodPun`, checked with `Slice.checkCondArms`): an
  access (`*q`, `q[i]`, a member of `*q`) through a pointer conversion
  that is not a round trip (`tcIn`) is accepted only in a recognised
  form, and refused ("a type-changing pointer conversion used inline for
  an access") otherwise. Recognised: `*q` or `q[i]` (not a member of
  `*q`) with `q` a chain of conversions applied directly to a pointer
  read from an object or returned by a call (`*(int *)p`,
  `((unsigned char *)p)[i]`, `*((int *)v + 1)`), which the semantics
  classifies as it does `*p`, or (since #440 PR 3b) to a conversion from
  an integer (`*(int *)n`, `Slice.punBase`; *Pointers and integers*
  below); since #361 P1 with pointer arithmetic and `&*` anywhere in the
  chain (`((const unsigned char *)src + 8)[1]`, `*&*(unsigned char *)n`;
  `VerifiedCC/Frontend/PunFacts.lean`'s `punBase_repr`: still classified
  as `*p`), or applied to the address of a variable of an integer type
  (`*(unsigned char *)&endian`, `Slice.varView`; a byte view of the
  variable is an access to it, the model choice of `Touch.Same`, and no
  other declared object overlaps a variable). Since #361 P1 an access
  whose type has a chunk other than a byte (`Slice.wideChunk`: an
  integer wider than a character, a pointer, a floating value) is not
  refused in any spelling: `Touch.Same` reads the classification only
  for a byte access (`PunFacts`: `C.Touch.same_repr_left`,
  `same_repr_right`, `wideChunk_size`), so `((struct s *)v)->a` for an
  `int a`, `*(u64 *)&aData[i]` and `*(int *)&g` are in. Round trips through `void *` alone
  (`*(int *)(void *)p`, `((union u *)(void *)&g)->c`) and qualifier-only
  conversions (`*(int *const *)&p`, as main admitted) are no type
  change. Conservative: may refuse a round trip through an intermediate
  object pointer type and a byte access whose `*` an `&` cancels (C17
  6.5.3.2p3) (see `Slice.goodPun`); both are listed in #361.
  Since #599's C2 a member path the semantics recognises is in
  (`Slice.memberPun`). Since the `slice.pun` read lift every other
  access is in when it is read in place (`Slice.checkExpr`'s `rd`: the
  operand of an lvalue conversion, through member accesses and through
  `*` of an array's decay or of that decay plus an index) as far as
  `slice.pun` goes, under `slice.pun-unseq` (`Slice.pun2`): the
  type-punned reads written inline (`*(unsigned char *)&s.i` for a
  structure `s`, `((unsigned char *)&s)[1]`,
  `((unsigned char *)&p)[0]` for a pointer `p`, docs/C-SEMANTICS.md
  `c17-144`), a byte member through a conversion of pointer arithmetic
  or of a call's result (`((union u *)((unsigned char *)&g + 1 -
  1))->c`, `((MemPage *)getExtra(p))->isInit`), and conditionals (a
  view of a union member, `*(unsigned char *)&g.i`, stays
  `slice.union-addr`'s); the
  soundness argument is docs/C-SEMANTICS.md's *Accesses read in place*.
  Refused: every other such access, a store, a read-modify-write, the
  operand of `&` (`&*` included), an array's decay used as a value, and
  the operand of a structure assignment, since an address formed inline
  may leave the expression (#455) and a byte store or copy into pointer
  storage is `c17-143`'s and `c17-152`'s. C17 makes many of these
  designate a declared member, which the syntactic classification cannot
  tell from a representation access, so an unsequenced store to an
  overlapping member would be a spurious conflict. The list is
  conservative; subobject provenance (ledger decision 52) widens it.
* `Slice.checkNoVoidArith`: `p + i`, `p - i`, `++p`, `p += i` on a
  `void *` are refused (`slice.expr`, `VoidPtrTests` `voidptr_outside`;
  `tests/intake/reject/voidptr.c` for `p + i`):
  C17 6.5.6p2 (`p + i`) and p3 (`p - i`), 6.5.3.1p2 (`++p`) and
  6.5.16.2p1, p3 (`p += i`) ask a pointer to a complete object type; GCC's arithmetic
  on `void *` is an extension. In the default GNU dialect the check sees
  the elaborated program, so arithmetic in an unevaluated operand the
  frontend folds away is not seen: `sizeof(p + 1)` is accepted, with
  GCC's value 8 (the size of a `void *`). It is a constant, and no
  arithmetic is evaluated. Under `-std=c17` the frontend refuses the
  arithmetic itself, `sizeof` or not (`expr.pointer-arith`). `*p` of a `void *` has type `void`, no
  object type of the slice (`slice.type`), and so is refused also as the
  operand of `&`: `&*p`, which C17 6.5.3.2p3 makes `p` with neither
  operator evaluated, is outside the slice (write `p`).
* `Typed` needed no change: its `pointerToPointer` rule already asked a
  pointer operand of the slice and a pointer or `void *` result (for
  `__builtin_memcpy`), and `isPtr` and `qIsPtr` now include `void *`.
* The lowering needed no change: a pointer conversion emits no code
  (`Lower`'s `pointerToPointer` case, `cu_ptrPtr`), and `void *` lowers
  to the pointer type. The proofs gained the `Ty.void` cases (`sty`,
  `ptr_slice`, `slice_compat`: `void *` is compatible with no other slice
  pointer type, `tyCompat`), and `voidPtr_slice` now says that a pointer
  to `void` of the slice is `void *` (so the value of `__builtin_memcpy`,
  the destination pointer, is a pointer value, `valOk_voidPtr`).
* The library functions are external calls under their contracts
  (docs/C-SEMANTICS.md, *External contracts*). None of `malloc`, `free`,
  `memset` or `memcpy` has a specific contract in the repository: an
  environment that gives none has the default `Contract.any`
  (`EnvSpec.contract`); what refinement then covers, under its image and
  environment premises: see `RefinesStatement` and *What the traces cover*
  in `VerifiedCCSpec/Correctness.lean`. The safety corollary (`SafeStatement`) applies, as always, to
  a program that is safe in the given environment; the repository
  supplies no libc-specific environment whose contracts guarantee what
  a caller relies on to be safe (for `malloc(n)` with `n > 0`, a
  non-null result is a fresh, writable object of `n` bytes, while a
  non-null result of `malloc(0)` may be copied, compared and passed to
  `free` but not used to access an object, C17 7.22.3p1; `memset` writes only its range), and the default
  `Contract.any` does not guarantee a dereferenceable result, even after
  a null check.
  A user may supply such an environment; the repository's libc
  contracts are queued as their own item.
* Tests: `tests/lean/VoidPtrTests.lean` (the forms accepted and refused,
  and that a conversion lowers to no code; the named tests of the intake
  mutations `vp-*`), `VerifiedCC/C/SemTestsCharMember.lean`
  `void_roundtrip_lvalues` and `load_roundtrip_touch` (the footprint
  flags of the chains; `void_roundtrip_lvalues` is the named test of the
  `vp-*` mutations of `C/Expr.lean`), `tests/intake/accept/voidptr.c` (`void *` across
  the ABI to a foreign allocator, end to end against gcc, linked with the
  C library and freestanding), and `tests/intake/accept-libc/list.c` (a
  linked list of `malloc`'d nodes, `memset` and `__builtin_memcpy` of a
  structure, with the real headers, linked with the C library only:
  `tests/run.sh`'s *accept-libc*), `tests/intake/accept-libc/memcpy.c`
  (the library's `memcpy` of a structure, an array and a member, called
  through the C library), the difftest generator's opt-in
  feature `voidptr` (an `int` reached through `void *` and back,
  implicitly and by casts; check_slice.py `--allow voidptr`), and the
  Cerberus probe `p40_void_roundtrip` (outside the spike's overlap,
  `Specified(7)`).
* In the semantics, a chain of pointer conversions is now judged by the
  pointer it starts from when deciding whether an access may be to a
  representation (`C.ptrConvQualOnly`; docs/C-SEMANTICS.md, *Byte accesses
  through a member*; Codex round 2 on #221): `((union U *)(void *)&u)->c`
  is a member access, as `u.c` is, where before every conversion to
  another type, the round trip's included, was taken as a cast. The chain
  is followed through comma expressions' right operands, assignments'
  right operands (6.5.16p3) and both arms of a conditional (Codex rounds
  3 to 5).

## Pointers and integers (#440 PR 3b)

The intake accepts the conversions between object pointers and integer
types, both ways (C17 6.3.2.3p5, p6): `Slice.ptrToIntConv`, from a
pointer to an object type of the slice (`void *` included) to an integer
type of the slice other than `_Bool`, and `Slice.intToPtrConv`, from an
integer type of the slice to such a pointer, with `Typed.node'`'s
matching rules (`pointerToInt`, `intToPointer`). The lowering already
had both (`IR.Instr.ptrToInt`, `IR.Instr.intToPtr`). Function pointers
stay out both ways (`slice.conv`; fn-ptr F5). A member
access through an inline conversion from an integer
(`((struct S *)n)->c`, a byte member `c`) is refused by `slice.pun`
unless it is read in place (the `slice.pun` read lift), as one through a
type-changing pointer conversion is (`Slice.tcIn`; `slice.expr` first
where `Slice.mixedConv` applies); an element access through one
(`*(int *)n`, `((unsigned char *)n)[i]`, `*((int *)n + 1)`, `*((int *)n - 1)`: a direct
chain of conversions with at most one pointer offset outside it, as in
`*(q + i)` and `*(q - i)`; since #361 P1 any pointer arithmetic in the chain, `*(const unsigned char *)((unsigned char *)n + 1)`) is admitted (`Slice.punBase`;
`*(k ? p : (unsigned char *)n)` stays refused; any access wider than a byte is admitted since #361 P1, `Slice.wideChunk`), and since #361's P2
(`Slice.checkBackCast` removed) `(struct S *)(int *)n` is in too. A
pointer-to-integer conversion the frontend retains in a static
initializer is refused (`slice.init`, `Slice.checkStaticInit`, when
`checkExpr` finds no reason in the whole scalar, else every reason it
finds, such as `slice.conv`; a numeric
value it folds is an integer constant), and neither conversion is pure
for an automatic object's initialiser checks (`Expr.readsNothing`).
Three cases follow. Retained stores out of layout order, with a
conversion in any retained value, are `slice.init-order`'s. So is an
integer-to-pointer conversion in a retained value beside another
retained value that may read an object or have a side effect, in layout
order too (`Slice.intToPtrSiblingAt?`). The self-reference rule applies
as for any impure value: `unsigned long v[2] = { (unsigned long)&v[0]
};` names `v` beside an implicit zero step and is refused
(`slice.init-order`). A retained replicated GNU range
value with a conversion is `slice.range`'s. A static object's
initializer is checked as its values (`checkStaticInit`). Through lean-cc, the driver's
`Driver.BoolInit` refuses a scalar or integer-array static `unsigned
long t = (unsigned long)&x;` (an object's name) and `long t = (long)(int
*)0;` (a pointer declarator) before the slice check, and a structure or
union's member initialisers by the rule of `Driver.BoolInit.compInitBad`'s
docstring (RC-1b, issue #807) (docs/C-SEMANTICS.md, *Restrictions
of the supported domain*). The
semantics and what the lift reaches are in docs/C-SEMANTICS.md, *Lifted
by #440 PR 3b*. Tests: tests/intake/accept/ptr-int.c and the #440 PR 3b
guards of tests/lean/IntakeTests.lean.

## Arrays initialised from string literals (decision 46, first part)

An array initialised from a string literal, optionally in braces, is in
the slice (C17 6.7.9p14 and p15), with automatic or static storage
duration. C17 requires the element type to match the literal's prefix
(for the frontend's check see `LeanCFrontend.Elab.stringInitFor?`): a character type (`char`, `signed char`, `unsigned
char`) for a character string literal (`"ab"`, not a character
constant such as `'a'`) or a UTF-8 string literal (`u8"ab"`, p14), and a type compatible
with a qualified or unqualified version of `wchar_t` (`int` on the
x86-64 Linux target),
`char16_t` (`unsigned short`) or `char32_t` (`unsigned int`) for an `L`,
`u` or `U` literal (p15; `const unsigned short gcw[3] = u"\x4321"` say); `int
a[] = "ab"` is rejected by the frontend, and so is `unsigned int w[] =
L"ab"`, of `wchar_t`'s width but not compatible with it
(`init.string-type`, tests/intake/reject/string-init-wide-type.c).
Adjacent literals concatenate (6.4.5p5): an unprefixed token takes the
prefix of a wide neighbour (`"A" u"B"` is a `u` literal), and the frontend
refuses two different nonempty prefixes (`parse.string-prefix-mismatch`):
`u8` with a wide prefix (`u8"a" L"b"`), which C17 forbids (6.4.5p2), and
two different wide prefixes (`u"a" U"b"`), which C17 leaves
implementation-defined, both whether they concatenate and, if so, how
the result is treated (6.4.5p5). So `char a[] = "ok";`, `char
a[8] = "ab";` (zero fill, 6.7.9p21), `char a[2] = "ab";` (the null
dropped), `unsigned char s[] = {u8"\u00e9"};`, `wchar_t w[4] = L"ab"`,
`unsigned short u[] = u"..."`, `unsigned int U[2] = U"\x10ffff"` and the member
of a structure (`struct S { char s[4]; } x = { "ab" };`) are in. The
intake's admission: see `Slice.strArrOk` and `Slice.compInitStep`; the
rule: see `C.Step.initString`. Since the qualifiers slice (#222), `const` arrays are
in too: `const char s[] = "ok";` automatic (see `Slice.strArrOk`;
initialisation is no modification, 6.7.3p6) and at file scope
(in `.rodata`, *Qualifiers*). The slice's other restrictions still
apply: a structure with a `const` member is refused, its type at the
definition (`slice.type`) and each access to the member as well
(`slice.member`). A block-scope `static` array is in with block-scope
statics (`static char text[] = "ok";`, below), but for one named `str`
or with an identifier `Names.nameOk` refuses. The pinned frontend
rejects a definition whose bound comes from an earlier declaration
with a different fixed bound from the literal's,
`extern char a[8]; char a[] = "ab";` (`decl.conflicting-types`; with
`extern char a[3];` the bounds agree and it is accepted), where
C17 gives `a` the composite type `char[8]` (6.2.7p3), the type at the
later declaration (6.2.7p4), and zero-fills it. A later designator
overriding an element (`{ .a = "ab", .a[2] = 'x' }`, 6.7.9p19; the
fixture's `so` and `gso`, with ASCII units; for a code unit above 127
in an override see `LeanCFrontend.Elab.ITree.setAt`) is in the
slice:
the frontend's expansion gives element initialisers, scalar ones and
implicit zeros (6.7.9p21; automatic: stores and `InitStep.zero`;
static: a typed array of scalar and `StaticInit.zero` entries), not the
string nodes below.

For an automatic `InitStep.string`, see `C.Step.initString`; for a
static `StaticInit.string`, the startup memory's flattened bytes; both in
*String literals*, `docs/C-SEMANTICS.md`. The literal is here only the
initialiser's source of values: the frontend gives the step with no
`StringData`. C17 6.4.5p6 still gives the literal an array of static
storage duration, but a direct initialisation does not observe its
identity (6.3.2.1p3, 6.7.9p14), so it cannot be observed and the elaborated program leaves it out (an
omission of the representation, as *String literals* in
`docs/C-SEMANTICS.md` says). The frontend may still record a
`StringData` that no initialiser references: with brace elision through
a nested structure (`struct S { struct { char a[2]; } inner; } s = {
"a" };`) it records one while probing whether the literal initialises
the enclosing structure, then uses only the code units for the member.
`prune`, not the elaboration, removes such an entry, as it removes the
literal of `sizeof "abc"`.

A literal as an expression in a function body (`puts("hi")`, `const
char *p = "hi";`, `"xyz"[2]`) is in the slice: `Slice.checkExpr` admits
`stringLit` as an lvalue (converted to a pointer to its first element;
the frontend folds `sizeof "abc"` to a constant before the check, and
`prune` removes its unused entry), and the compiler emits each entry of the
unit's `strings` that survives `prune` as a read-only object of the unit
(`Lower.strGlobal`: its code units as `.int` items, of the element
type's size and alignment), in `.rodata` at the label `tag..str.N`,
where the main statements' initial memory places the literal's block
(`ImageStart`'s `pin`; `ImageMem` checks the address of a block
revealed at startup; ledger decision 49:d); `stringLit` lowers to the object's address.
`InSlice.strings` (`slice.string`, `Slice.stringsOk`) checks that the
entries are as the compiler emits them (no symbol a declaration of the
unit or an earlier literal has, nonempty, fewer than `2 ^ 32` code
units, 1, 2 or 4 bytes wide with every code unit in range, named
`.str.N` with `N` decimal); the frontend gives every literal such an
entry, except that when a declaration's assembler name is a literal's
(`extern int x __asm__(".str.0");`) it renames the literal (`.str.0.1`),
which `Slice.litName` refuses. tests/intake/accept/string-expr.c and
tests/intake/accept-libc/strings.c are in the slice. So is a literal's
address in a static initialiser (`const char *s = "hi";` at file scope,
tests/intake/accept/string-static-init.c): `Names.check` leaves the
unit's literals' symbols to `Slice.stringsOk` (`Names.isLit`), and the
compiler emits the address word as a relocation against the unit's
internal object of the literal, `tag..str.N` (`Emit.refLabel`); the
proof's `NamesOk'.dataNames` takes such a name as a literal's
(`RefOk`), and `refLabel_addr` identifies the literal's block as the one
the semantics resolves the name to and equates its address with the
relocation label's (that the label has an address is the loaded image's,
`addr_items_sym`). A pointer-to-array type (`char (*p)[2] = &"x";`, of type
`char (*)[2]`) stays outside the slice's types.

* The intake: for a static array's typed `StaticInit.string` see
  `Slice.checkStaticInit` and `Slice.checkGlobal`; for an automatic
  `InitStep.string` see `Slice.compInitStep`, `Slice.strArrOk`,
  `Slice.initFits`, `Slice.rowsOnPath` and `Slice.strWhy` (its
  `slice.init` message); for the rule see `C.Step.initString`, and for
  its run-time premises `Proof.Progress.fits_bound` and the progress
  invariant; for the frontend's own check see `StringStepOK`; for the
  facts the proofs take see `Typed.initStep` and `Typed.strStep_facts`.
  For a `volatile char s[3] = "ab"` see `Slice.compInitStep`
  (automatic) and `Slice.checkGlobal` (file scope); for a designated
  initialiser of an automatic volatile object see `Driver.frontendSlice`
  and `Driver.VolInit.volDesignators` (`slice.volatile-designator`,
  tests/intake/reject/string-init-volatile-designator.c).
* The lowering (`Lower.initStep`, `strStores`): the copied units' bytes
  (`strData`, each unit little-endian at the element's width), stored
  in pieces of 8, 4, 2 and 1 bytes (`pieceLen`: the largest that fits),
  each one `init` of a constant at its offset in the object, then, when
  `count < n`, the zero fill of the remaining `n - count` elements by
  `Lower.zeroLoop` (as for `Step.initZero`): one `init` of a zero
  element when one remains, otherwise a loop of `init` stores of zero
  elements (`zeroBody`), whose code does not grow with the array. The IR and the back end are unchanged: a long string
  initialiser has an address temporary per piece at a nonzero offset
  from the slot (`offsetAddr` reuses the slot's address at offset zero,
  so a piece of a member at offset 1 has one too), none live at the function's
  entry, so entry zeroing (`Select.zeroTemps`, over `entryTemps`, #250)
  adds nothing for them. With the SSA pass (#210) and live-only entry
  zeroing, a 512 KiB automatic literal compiled in 6.1 s to assembly
  (`-S`) and in 6.3 s to an object (`-c`), in one measurement on a
  development host.
* In the proofs, `LowIAt.string` (with `StrSt` and `StrFill`) is the
  relational form. In `Proof/Lower/InitString.lean`, `zgood_strSt`
  shows that the stores write the copied units' bytes; for the zero
  fill's proof see `strH` and `zgood_zero_u`. Together they
  write the bytes `strInitBytes` gives (`strInitBytes_split`: the copied
  units, then `(n - count) * w` zero bytes), so the step simulates
  `initString` as the zero steps do (`StrH` in `ZeroH`). Progress (`Progress/Step.lean`)
  takes `initString` from `Typed.strStep_facts`.
* Tests: `tests/intake/accept/string-init.c` and
  `tests/intake/accept-env/string-init.c` (end to end, against gcc: the
  forms above, without the `extern` redeclaration examples, and `sizeof "abc"`, a 23-byte copy and a 298-byte zero fill in a 300-byte array,
  re-initialisation in a loop, arrays passed as `char *` and `unsigned
  char *` to functions compiled by gcc, one of which writes a copied and
  a zero-filled byte through the pointer, `sizeof` of ordinary and wide
  literals, and every element of the string-initialised arrays outside
  the loop printed and compared (the static rows through the six bytes
  copied from `grw`), the loop's checked in place on each pass),
  `tests/intake/reject/string-init-volatile.c`
  and `string-init-order.c` (an initialiser writing into string members
  designated out of layout order, refused as a value naming a structure,
  `Slice.compSelfUseAt?`, whose writes are to character elements that
  earlier string steps write but no earlier `.store` step stores (a
  string step adds no path to `selfReadAt?`'s stored list) and no later
  step stores a nonzero constant into,
  and beside string steps, see
  `Slice.checkInitOrder`, `slice.init-order`), `tests/lean/IntakeTests.lean`
  (`string_init_accepted`, `string_init_counts`, `string_arr_volatile`,
  `string_arr_kind`, `static_string_init_accepted`, with their
  mutations), `IR/Lc/LowerTests.lean` (`typed_string_step`,
  `string_step_bytes`, and the lowered stores' widths and values, the
  zero loop and the one-element tail, with exact fits that store no
  terminator), and the difftest generator's opt-in feature
  `strinit` (gen_slice.py; check_slice.py `--allow strinit`).

A parenthesised literal (`char s[] = ("foo");`) is accepted with the
literal's meaning, as GCC accepts it (an extension it diagnoses only
in pedantic mode): the frontend's elaboration drops the parentheses, so
the intake cannot tell it from `"foo"`. C17 makes it undefined, not a
constraint violation (6.7.9p16: the initialiser of an aggregate "shall
be" a brace-enclosed list, outside a constraint), so no diagnostic is
required and the meaning given is one C allows.

Missing: automatic initialisation of the rows of an array of
arrays from literals (`rowsOnPath`, also through a member: `struct S {
char a[2][4]; } x = {{"ab", "cd"}};` in a function, or `char a[2][4] =
{"ab", "cd"};`; the definition of a static such object, a structure or,
since aggregates PR C, a standalone `static char a[2][4] = {"ab",
"cd"};`, is accepted, its bytes flattened like any static initialiser,
and its rows may be indexed, `a[1][0]`).
A block-scope `static` array is in the slice with block-scope statics
(`Names.blockStatic`: its identifier passes `Names.nameOk` and is not
`str`; `str` is refused, `names.symbol`).

## Calls of variadic functions (decision 50 PR D, issue #687)

The intake accepts direct calls of variadic functions (`printf`, `fprintf`,
`snprintf`, and variadic functions of separately compiled foreign
units) and, since varargs-defs PR 1a, variadic definitions (*Variadic
definitions*, below), not definitions with a `va_list` parameter
(`va_start` and `va_end` are in since PR 1b, `va_arg` since PR 2, at the
operands and types *`va_arg`*, below, lists, and `va_copy` since PR 3,
*`va_copy`*, below); a
`va_list` object itself is accepted, and so are ordinary accesses to
its members and bytes (reading or assigning `ap[0].gp_offset`, copying
its bytes through the decayed pointer, tests/intake/accept/va-list-bytes.c),
within the limits above: a `va_list` parameter is refused (`slice.abi`),
and so is `&ap`, a pointer to an array of structures, by its type
(an array operand of `&` does not decay, C17 6.3.2.1p3; `slice.va-list-ptr`
where the refusal reaches `Slice.typeReject`, also for `va_list *`, since the arrays-of-structures unblocker admitted
the pointers to arrays of other structures: `Slice.vaEntry`), besides the cursor
builtins. The design is ABI-MATCH.md 9: a
variadic call is lowered as an ordinary call at its own signature,
`Slice.callType fty args`, the fixed parameters followed by the
trailing arguments' types (the frontend has already promoted them,
`defaultArgPromotion`, C17 6.5.2.2p7), a type that is not itself
variadic; the lowered signature still records that the call is through
a variadic prototype (`Sig.va`, with the trailing types `Sig.vaTys`).
A call of a variadic definition of the linked units is entered by
`CallStep.internalVa` (*Variadic definitions*, below). For a foreign
callee the C semantics' `CallStep.external` emits the call's event at
those types,
which AbiMatch's `callOut` relates to the argument registers and, from
the seventh INTEGER argument on (and the ninth SSE one, which the slice
never passes), to the stack (psABI 3.2.3: the emitted code
stores them at the bottom of its frame, the outgoing argument area,
before the call); the emitted code sets `%al` before every call to its
number of SSE arguments (`Frame.alSet`, psABI 3.5.7): since #692's S3b
the shipped C intake admits floating named parameters of a variadic
call, so `v(2.5, 1)` against `int v(double, ...)` sets it to exactly 1
(`Frame.alSet`), and with none it is 0; tests/abi/s3-22int-double
checks the psABI's bound, from 1 to 8, at the callee. Since #868 a
`double` trailing argument is in too (`printf("%f", x)`; a `float` one
reaches the call promoted to `double`), counted with the named ones
against the eight SSE ones and passed, as they are, in the next vector
register, `%al` counting it.

* `Slice.checkVaArgs` refuses a variadic call passing more than 22
  INTEGER or more than eight SSE arguments (`Slice.intCount` counts every
  argument but a floating scalar as INTEGER, one of a type outside the
  slice, such as a structure, included; `slice.call`, counted per
  class since floats S2b2b: six INTEGER ones go in registers and the
  rest on the stack, in the 128-byte outgoing argument area, which is
  the target's argument window, ABI-MATCH.md 4, so at most 16 there;
  a floating named parameter takes a vector register and counts
  against the eight SSE ones, the shipped intake admitting them since
  #692's S3b), and a trailing argument whose type is not an integer or
  pointer type of the slice nor, since #868, `double` (`slice.type`,
  `Slice.checkVaArgTy`: a `long double` or structure one, say). `Typed.callArity` states the count, which the
  emission proof needs (for a call through a variadic prototype,
  `Bounds` bounds only its fixed parameters; a call without a prototype
  it bounds at its arguments, `Slice.callType`, *Functions without a
  prototype* below. `Bounds` bounds the definitions, the used
  declarations and the calls' function types at
  22 INTEGER and eight SSE ones, so a call through a variadic prototype
  of 23 INTEGER parameters also gets `bounds.params`; one through a
  prototype of seven INTEGER parameters is in the intake, its foreign
  callee refused by the link's arity gate, `LinkError.arity`, six fixed
  INTEGER parameters, until abi-match PR C3; the SSE cap, eight, is
  `Bounds`' and, for a foreign callee, the image check's `sseProblems`,
  so seven fixed SSE parameters fit both, and the C intake admits them
  since #692's S3b).
* A variadic definition is in the slice since varargs-defs PR 1a
  (*Variadic definitions*, below); one without a prototype is refused
  (`slice.function`, "is a variadic definition without a prototype").
* The declarations (`Lc.FuncDecl.variadic`) of variadic functions match
  a call whose parameters extend theirs and whose result is theirs
  (`Lc.DeclSigOK` by types; `Mx.declFits` and `Emit.callDeclared` by
  widths and register classes), and the linked-image check gives a variadic
  prototype the arity of its fixed parameters (`ImageCheck.protosOf`,
  `CUnit.foreignOf`).

Tests: `tests/intake/accept-libc/printf.c` (`printf`, `fprintf` and
`snprintf` with the integer types and pointers, up to 22 arguments,
its output and its library calls compared with gcc's), the Lean tests
`variadic_call_checked` and `variadic_callType`
(tests/lean/IntakeTests.lean) and
`typed_callArity` (IR/Lc/LowerTests), with their mutations,
`variadic-many.c` (23 arguments), `variadic-sse-nine.c`
(nine SSE arguments), `variadic-long-double.c` and
`variadic-struct.c`, `tests/intake/accept-libc/printf-double.c`
(`double` and promoted `float` trailing arguments: one, two and eight,
and two after integer stack arguments), and the ABI test's varargs calls
(`tests/abi/varargs/`, TESTING.md, with stack arguments, a callee
that overwrites them, and `double` trailing arguments read back by
GCC's `va_arg` with `%al` checked, #868). Outside the compiler slice: calls passing more than 22 INTEGER or
eight SSE arguments (`unclassified` on the tracker since `bounds` was
retired, #755), `long double` and aggregate trailing arguments, and the
varargs builtins (`varargs-defs`).

### Variadic definitions (varargs-defs PR 1a)

`Slice.checkFunction` admits a prototyped variadic definition, and
`Slice.checkCovered` asks `C.DefCovered` of its named-parameter type,
`Slice.namedType`; `Typed.func` types the definition at that type
(`Typed.funTypeOk`, and `Typed.funTypeOkV` in its variable-length arm):
`variadic_definition_accepted` (tests/lean/IntakeTests.lean) checks the
intake's verdict, and `intake_admits_variadic`
(C/SemTestsVarargsFrontend.lean) `Typed.func`'s, in each of its arms. The C
semantics enters it by `C.CallStep.internalVa`, which binds the named
parameters as `C.CallStep.internal` does and lays out the trailing
arguments in the psABI's register save area R and overflow area O
(ABI-MATCH.md 9). The builtins stay refused (`slice.expr`), so in PR 1a
the callee's body reads no trailing argument (its prologue still loads
any named stack parameters from the front of O's area, as any
function's); the layout is what the C semantics,
every IR and the emitted code agree on, for PR 1b's `va_start`.

* Block and flat IR: the function records its fixed offsets,
  `fn.va = some (fvaFixed fn.params)` (`ProgOk.vaFix`). The flat entry
  `FVaEntry`, applied before `bindParams`, writes the trailing arguments
  by `fvaLayout`: INTEGER ones past the named ones to R's GP slots, then
  to O from the fixed overflow cursor `o` (past any named stack
  parameters: `.ovf 0` with none, `.ovf 8` after one), each advancing
  the cursor by 8 bytes and constraining only the value's own `w / 8`
  bytes;
  `double` ones to R's FP slots past
  the named ones (`.reg 48`, `.reg 64`, ... after none). `fvaSize` is
  O's size.
* Mx: `Cfg.AVaEntry` (`avaLayout`, `avaSize`) does the same over
  `C.AbiVal`, and `aVaEntry_abi` and `avaLayout_abi` relate it to the
  flat entry. A call of a variadic callee takes `AVaEntry` and records
  `vaOut := avaSize` for the caller; `callVaBad` makes a direct call
  wrong when the caller is not marked `callsVa` (a direct call through a
  variadic prototype). The mark is one sufficient condition for the
  outgoing area O lives in (an indirect call, a call out or one passing
  more than six arguments also gives it, `Frame.callsOut`). The rule
  adds a `.wrong` outcome and no premise to `callInt` (ruling B):
  selection guarantees the mark for selected direct calls, and the
  emission proof may choose `.wrong` where it is missing.
* Frame and emission: a variadic function's R is 176 bytes at a
  16-aligned offset of its frame (`Frame.vaEnd`); the prologue spills
  `%rdi`..`%r9` and `%xmm0`..`%xmm7` there (`Frame.vaSpill`, after the
  frame grows and the callee-saved registers are saved, before the
  parameter moves), the vector registers by `movaps`, which needs the
  alignment. O is at the caller's stack pointer, in its 128-byte
  outgoing argument area: `Cfg.Func.callsVa` (a direct call through a
  variadic prototype) implies `callsOut` (by the definitions of
  `Cfg.Func.callsOut` and `Frame.callsOut`; `Cfg.Func.callsVa_of_call`
  gives the mark from the call),
  and `callArgsOk`'s caps (22 INTEGER, 8 SSE arguments) keep O within 16
  eightbytes (`va_osz_le`). Emission checks the recorded offsets
  (`vaFixedOk`, Backend/X64/Emit.lean, discharged in `total_intake`).

Tests: `variadic_definition_accepted` (IntakeTests), the flat layout's
`va_overflow_layout`, `va_overflow_after_named_stack`,
`va_overflow_bytes`, `va_overflow_caps`, `va_entry_example`,
`va_entry_every`, `va_ovf_env_read_unreserved` and
`va_ovf_env_read_run` (Bridge/FlatTests.lean), `callArgsOk_int_caps`,
`callArgsOk_sse_caps` and `unitChecks_vaFixed`
(Backend/X64/EmitTests.lean), `tests/intake/accept/va-overflow.c`
(named `int`, `double`, `int` parameters and calls passing twelve more
INTEGER arguments, eight in O, and seven more `double`s, compared with
gcc), `tests/intake/accept/va-end-bytes.c`, and
`tests/intake/accept/va-arg-sum.c`, a variadic definition reading its
arguments with `va_arg` (*`va_arg`*, below).

### `va_arg` (varargs-defs PR 2)

`Slice.checkVaUses` admits `va_arg(ap, T)` anywhere in an otherwise
admitted expression (the enclosing expression's checks still apply)
when its operand is a pointer to the `va_list` structure
(`C.isVaListParam`) neither `const` nor `volatile`
(`Slice.vaArgOperandOk`) that is the decay of an automatic `va_list`
object of the function, named directly, which is used nowhere but as an
operand of `va_start`, `va_end`, `va_copy` and `va_arg` (`Expr.vaObj?`,
`Stmt.vaEsc`) and into which `va_copy` copies only such objects,
transitively (`Slice.vaTainted`; `slice.va-arg-list`, at the `va_arg` or
at the object's declaration), and `T` is `int`, `unsigned int`, `long`,
`unsigned long`, `long long`, `unsigned long long`, a pointer type of the
slice, `double`, or an enumerated type of the slice compatible with one
of these integer types (`Slice.vaArgTyMsgIn?`, docs/design/ENUMS.md E5),
naming no structure or union
(`CType.namesComp`, `slice.va-arg-comp`, decision 72:
docs/C-SEMANTICS.md, the flexible-member compatibility entry).
`Typed`'s `vaArg` arms type it (`node'` for the integer and pointer
types, `nodeF` for `double`). Every other operand and type is a
completeness limit with its own message (tests/intake/reject/va-arg-*.c).
An automatic `va_list` object declared with an initialiser is refused
at its declaration, whether or not `va_arg` reads it (`slice.va-list-init`,
tests/intake/reject/va-list-init-*.c): an initialiser can write a list
the semantics' `va_arg` accepts (`VaEnvArea`, decision 72).
The list restriction keeps out every list another function could have
written, a completeness limit: such a list may hold its addresses as
integer bytes; the register checks then accept any decoding of
`overflow_arg_area`, with the reading's `reg_save_area` fixed
(`C.VaArgRead`; docs/C-SEMANTICS.md, *Variadic functions*, and its
caveat). Each admission is deferred on its own: `va_list` parameters,
`va_arg` through pointers, and shared or static lists. A file-scope or static list,
or one reached through a pointer or a member, could have been written
by a foreign function that `va_copy`s into it and calls back before its
`va_end` (C17 7.16.1.2p2, 7.16.1.3p2 only ask the `va_end` in that
function); a list whose address or decay is passed on could have been
read by `va_arg` through it (7.16p3 and its footnote), and a copy of
such a list holds what that function wrote. A `va_list`
parameter is refused by `slice.abi`. The any-reading rule is in place
(#1491); admitting such lists needs their own designs, and the caveat
of docs/C-SEMANTICS.md, *Variadic functions*, still applies to them.

The lowering emits one IR instruction, `Instr.vaArg x p fn`, whose rules
(`InstrStep.vaArgReg` ... `vaArgSseOvf`) are the memory operations of
the C rules without the slot record or the type and shape checks, which
need the linked program and the activation: where those fail, C is
undefined. The branch depends on `gp_offset` (`fp_offset` for `double`)
as decoded, and a decode can place a block, so the IR has an undefined
rule of its own for the case where the reads at some placement have no
step (`vaArgPlacedUB`, as `C.RedUB.placed`). The flat step
(`Cfg.fvaArgStep`) and the selected code follow the psABI's algorithm
(3.5.7): read the offset, read at `reg_save_area + offset` and add
8 (16) while it is at most 40 (160), else read at `overflow_arg_area` and
add 8 to it. GCC compares a `double`'s `fp_offset` with 175 instead of
160; the two agree on every offset a list's layout produces. The
selected code is branch-free and stores both cursor fields.

### `va_copy` (varargs-defs PR 3)

`Slice.checkVaUses` admits `va_copy(dest, src)` where it admits
`va_start` and `va_end`: as an expression statement of its own, each
operand the decay of an automatic `va_list` object of the function, named
directly, neither `const` nor `volatile` (`vaPlaceMsg`, `vaOperandMsg`;
tests/intake/reject/va-copy-env.c). Its operands are no escapes
(`Stmt.vaEsc`), so a list copied from is still read by `va_arg`; a
`va_arg` of a list into which `va_copy` copies, transitively, a list that
escapes is refused at that list's declaration (`Slice.vaTainted`,
`slice.va-arg-list`; tests/intake/reject/va-arg-list-copy.c), as the copy
holds what another function may have written. `Typed` types it at every
flag, `vol := true` included (`OrdAccess.vaCopy` covers its accesses).

`C.Red.vaCopy` copies the 24 bytes of `src` to `dest` without decoding a
member, as GCC's expansion does, and records `dest` as initialised: a copy
of a list not initialised is undefined in C17 (7.16.1.2p2) and steps here,
a refinement (docs/C-SEMANTICS.md, c17-56). The lowering emits one IR
instruction, `Instr.vaCopy d s`, whose rule (`InstrStep.vaCopy`) is the C
rule's memory operation; the flat step loads the 24 bytes, then stores
them. The selected code (`Rules.vaCopyRule`, `vaCopyCode`) loads the
three eightbytes of `src` into three scratch registers before it stores
any to `dest`, so it is right however the two lists overlap
(`Mx/SelectTests.vaCopy_slot_temp`).

Tests: `va_copy_*` (C/SemTestsVarargs.lean), `va_arg_list_copy` and the
`va_copy` guards (IR/Lc/LowerTests.lean), the `va_copy` guards of
IR/Lc/LowerTestsVolatile.lean, `vaCopy_accepted`
(Proof/Select/OkTests.lean), and `tests/intake/accept/va-copy.c`
(copies read alongside the original, a copy onto
itself and a copy of a copy, compared with gcc).

## Function pointers (fn-ptr F3a, F3b-i, F3b-ii, F3c, F3d)

The intake accepts pointers to function types (`Slice.Ty.fn`, with its
parameter list `Slice.TyList`): a pointer, unqualified or `const`, to a
prototyped function type (variadic too since F3d, below) with plain qualifiers whose
result is `void` or a type of `Slice.Ty`'s integer-and-pointer family
and whose parameters are unqualified types of that family: the integer
types other than `__int128`, and pointers of the slice, through pointers
and arrays, to an integer type, `float` or `double` (a
pointer value: `double *`, `float (*)[4]`; with the slice's pointee
qualifiers, `sliceQuals`: `const double *`) or `void`, pointers to
arrays among them (`int (*)[3]`; `Slice.plainQuals`; the frontend removes a parameter's
qualifiers from its function type, C17 6.7.6.3p15), a pointer to such a
function type included (since F3b-i), and pointers to structures and
unions at any depth (since F3b-ii: `void (*)(struct point *)`), the
function types naming an entry with a twin refused below.
Since F3c a parameter or result may also be `float` or `double` itself
(`Slice.sigPart?`, recorded as `Ty.flt`: `float (*BigFloat)(float)`,
`double (*)(double, int)`), unqualified as a parameter, at any nesting
level; `long double` stays out. Such a pointer is a pointer value of the
integer slice too. A call through it whose immediate pointee has a
floating parameter or result passes a floating argument or returns a
floating result (or both), so the call is checked at the floats slice's
flag (`Slice.checkCallee`, `checkFunType`) and the integer slice refuses
it; a floating type deeper down (`int (*g)(F)` with `F` a `float
(*)(float)`) is a pointer argument, and the integer slice admits the
call.
A function type's result is the
unqualified version of the declared one (C17 6.7.6.3p5), so `const int
(*)(void)` and `int (*)(void)` are one type: assigning, passing or
comparing one as the other needs no conversion, and a cast from one to
the other is an identity cast.
Since F3d the function type may be variadic (C17 6.7.6.3p9): its
parameter list ends in `TyList.va` in place of `nil` (`TyList.vaEnd`),
so `int (*)(int, ...)` and `int (*)(int)` are different types of the
slice, as they are not compatible (6.7.6.3p15); `TyList` is the type of
parameter lists only. A conversion between the two is C17's (6.3.2.3p8)
and admitted, as between any two function pointer types of the slice; a
call through the converted pointer is undefined (6.5.2.2p9). For a
definition of the units the semantics has it so: `CallStep.internal`
asks a non-variadic definition and a compatible call type, `internalVa`
a variadic definition and a call type compatible with it
(`SemTestsFnPtr.va_def_nonva_call_no_step`, `nonva_def_va_call_no_step`).
For a function of the environment, once the callee resolves to its
block (`CallStep.external`), the call type and every declaration of the
function in the units are each checked against one definition type `t`
(`ExtCallOK`; compatibility is not transitive, so not against each
other): the type its contract gives, or else the environment's choice,
made again at each call and matching every earlier call too
(`ExtDefAgrees` over `Mem.extCalls`). So a mismatched call to a
foreign function with no contract type, no declaration and no earlier
call is not caught, as for any call through a converted function
pointer. A foreign function the units do not refer to has no block at
all, a call through a pointer to it goes `wrong`, and a variadic one is
no exception: that is c17-151's restriction (docs/C-SEMANTICS.md,
[#236](https://github.com/kim-em/lean-verified-c-compiler/issues/236)),
whose disposition covers the variadic spelling F3d admits (a foreign
`get` returning its private `static int target(int, ...)`, called as
`get()(1, 2)`). A call through a pointer to
a variadic function passes its trailing arguments as a direct variadic
call does (`Slice.checkVaArgs`, for "a pointer to a variadic function":
after the default argument promotions, 6.5.2.2p7, each of a scalar type
of the slice or, with the floats flag, `double`, no structure or union,
and at most 22 INTEGER and 8 SSE arguments counted apart over the call
type, `Slice.callType`), besides the call's own bounds on its named
parameters, below; the call's type and its signature are the direct
call's (`Typed.callArity`, `Lower.sigOf?` of `Slice.callType`, `Sig.vaTys`,
`%al` the exact number of vector registers used, where psABI §3.5.7
asks an upper bound on it, of at most 8). The C
semantics was already the direct call's: every call resolves its callee
by its block, not its name (`CallStep.internalVa`). The environment
calling a variadic definition of the units through a pointer the units
passed out is the environment's violation, as calling it by name is
(TRUST.md, *variadic-call-in*). Quake's `host_cmd.c` (`void
(*print)(char *fmt, ...)`, chosen between `Con_Printf` and
`SV_ClientPrintf` and called) needs it.
A call through one passes at most `Slice.maxCallArgs` (22) arguments in
all, whatever their classes, at most `Slice.maxSseArgs` (8) of them of
class SSE (since F3c, all in `%xmm0`-`%xmm7`); through a variadic one
(since F3d) these bound its named parameters, and the call as a whole
has at most 22 INTEGER and 8 SSE arguments, counted apart; `Bounds` caps every
call's type at 22 INTEGER parameters (`Bounds.maxParams`, stack
arguments since #776) and 8 SSE ones, counted apart, so 22 `int`s and a
`double`, all named, pass `Bounds` and are refused for a call through a
pointer, while through a pointer to a variadic function whose 22
parameters are named `int`s, a call passing 22 `int`s and one trailing
`double` passes (`IntakeTests.fnptr_callee_va_classes`; a variadic
prototype has a named parameter before its `...`, 6.7.6.3p9).
Admitted:

* a function designator decaying to its address, as a value (C17
  6.3.2.1p4): `int (*f)(int) = inc;`, `g = inc;`, `ops[i] = add;`, and a
  static initialiser naming a function (`DataItem.addr`), such as rpn's
  `static long (*const ops[4])(long, long) = {add, sub, mul, mod};`;
* local, global and array objects of function-pointer type, loaded and
  stored at `C.Chunk.fnPtr`: the lowering's load carries the
  `LoadKind.fnPtr` marker, and its store is a pointer store, whose
  encoding agrees with the C chunk's (`encode_fnPtr`);
* a call through a function pointer (6.5.2.2p1): `fp(x)`, `ops[i](a,
  b)`, `(*fp)(x)`, lowered to `Callee.indirect`; its type is the
  pointee's (`Typed.calleeCompat`, `Typed.fnPtrTo`: equal as slice types,
  which project away some pointed-to qualifiers; the frontend's `CallOK`,
  through `WellTyped`, gives the exact type);
* `==` and `!=` between function pointers (6.5.9p6), a null pointer
  constant converted to a function pointer (6.3.2.3p3), a function
  pointer as a condition (`toBool`) and as an operand of `?:`;
* a function-pointer member reached through an object pointer, with no
  `.member` node: a pointer to the structure or union converted to a
  pointer to the member's type (C17 6.7.2.1p15, p16: `F *p = (F *)s;
  (*p)(41)`, for `struct S { F cb; }` or a union holding an `F`), or a
  character pointer to it advanced by the member's offset and converted
  (6.3.2.3p7, 7.19p3: `(F *)((unsigned char *)s + offsetof(struct S,
  cb))`). The first-member conversion may be applied inline to a
  pointer read from an object or returned by a call (`(*(F *)s)(41)`,
  `(*(F *)get_s())(41)`: `Slice.goodPun`); the offset form is held in an
  `F *` object first (`F *q = (F *)(b + 8); *q = inc;`), since an
  inline conversion of an arithmetic result (`*(F *)(b + 8)`) is
  `slice.pun`, as any such type-changing access. Loads and stores through it alike are ordinary
  F3a object accesses at `C.Chunk.fnPtr`, which the proofs cover
  (tests/intake/accept/fnptr-member-cast.c, with the objects defined by
  its foreign component). The aggregate itself is in the slice, as
  before F3a: its objects, zero-initialised or with null members, its
  other members' accesses (`p->tag`, `state->strm.avail_in`), its
  assignment (`*p = *q`) and pointer arithmetic on a pointer to it
  (tests/intake/accept/fnptr-member-held.c).
* since F3b-i: a function-pointer parameter or result of a function
  (`Slice.checkFunType`, `Typed.sigTyOk`; qsort's comparator, `void
  (*signal(int, void (*)(int)))(int)`), passed and returned across the
  ABI boundary marked (`Sig.fnParams`, `Sig.fnRet`); a variadic
  argument holding one (`Slice.checkVaArgs`, passed as any pointer); a
  structure or union member holding one, read, assigned, called
  through, addressed and initialised (so a structure or union can hold a
  callback or an array of them, subject to the other member checks; a
  member of a type outside the slice, such as a pointer to a function
  with a `long double` parameter (a variadic one until F3d), leaves its structure or union in the slice, as F3a has it,
  and is refused by type wherever it is used, at the node using it: the
  lvalue conversion of a read, the called pointer, the assignment, the
  `&`, an initialiser's value, `slice.type`; a
  structure holding one is assigned whole, `*d = *s` (C17 6.5.16.1p2),
  under the structure-assignment rule, `Slice.copyOk`, which assigns no
  union and no structure holding one, callback or not; it
  lifts the function-pointer restriction only, so the member must also
  meet the other member rules, `Slice.memberOk`: not `const`, say, so
  `struct S { const F cb; }` stays refused); a conversion between two
  distinct function pointer types (6.3.2.3p8, `Slice.ptrToPtrConv`; a
  call through the result at a type incompatible with the function's
  definition is undefined, 6.5.2.2p9; `C.CallStep` checks it against the
  unit's definition or a contract's type, and for a foreign function with
  neither the model may choose a definition compatible with the call,
  more defined than C17, docs/C-SEMANTICS.md c17-46: `int f(int (*)[2]);`
  called through `int (*)(int (*)[3])` may step with `int f(int (*)[])`
  chosen; an identity cast,
  `(F)p` of an `F p`, is refused as every identity pointer cast is,
  #808, `(G)p` with `G` a pointer to a function returning `const int`
  among them, the same type by 6.7.6.3p5);
  and `&f`, a pointer to the function `f` designates, the value its
  decay has (6.5.3.2p3, 6.3.2.1p4), and `&*fp`, which is `fp` (6.5.3.2p3:
  `&` and `*` cancel, so `&*z` of a null `z` is `z`; the model evaluates
  the `*` rather than cancel it, which gives the same value for a pointer,
  but no step for a `mixed` value, `Mem.Decode.fnIndet`, where C17's
  `(void)&*p` is `(void)p`; since #839 the lvalue read of a pointer with
  a `.undef` byte picks it, except in a block the model marks
  `register`-like (`Block.regLike`; docs/C-SEMANTICS.md, c17-155, c17-146
  for how that approximates C17 6.3.2.1p2); and
  `&*` of a call, or of a comma or conditional whose value may be one's,
  is refused, `slice.expr`, whatever the pointer type, an object
  pointer's included (`Slice.derefCallCheck`), since a call reaching its
  closing brace, defined when its value is discarded, 6.9.1p12, gives
  the `*` no value: c17-162, #908, tests/intake/reject/fnptr-addr-deref-call.c
  and addr-deref-call-*.c):
  `Slice.checkNode`, and `Typed.node'` in its function-pointer-result
  arm, check its slice type (`Slice.Ty`, which forgets the qualifiers of
  pointees) against the decay's, and the frontend's typing (`WellTyped`)
  its C type (`Typed.node'`'s object-pointer arm alone would take a
  fabricated `&f` at `int *`, which the slice check and the typing
  refuse on the shipped path).

Refused since fn-ptr F3b-ii (decision-72 case 2, `slice.fnptr-twin`):
a type holding a function type that names a structure or union with a
twin (`Slice.compTwin`): another entry of one tag and kind, or, untagged,
of the same member names and bit-field widths, sizes, member types
and (since #1404, as GNU layout attributes can change them) offsets
aside, which another unit's single type may be compatible
with as well (docs/C-SEMANTICS.md, *The decision-72 refusals*). The
intake refuses twins of one unit (`Slice.checkTwins`); the link check,
an entry with a twin in another unit of the link that it does not find
compatible (`CLinkCheck.twinUnitsOK`), at the same sites
(`Slice.twinHits`). The sites are the types of every expression but a
direct call's callee and of every object, parameter and signature the
unit defines or uses, so a cast, a union member access and the objects
of a byte copy between the two function types are each refused where
they are typed; a union type holding both is not, by itself. A unit
without twins admits the function-pointer types naming its structures
and unions that the signature rules above admit; a named function taking
a twinned entry's pointer is still declared, defined and called
directly.
In the strict C17 slice, a conversion between a function pointer and an
object pointer or `void *`, whatever the value (`slice.conv`: C17
defines a cast of a null pointer value alone, 6.3.2.3p4, 6.5.4, as of
`F p = 0; (void *)p`, an implicit one, `void *v = fp;` or `return p;`
from a function returning `void *`, violating 6.5.16.1p1 whatever the
value, a null one included, which reaches the check under `-std=gnu17`
only, the frontend rejecting it first under `-std=c17`,
`[conv.incompatible-pointer]`; and of any other value it is no C17
conversion, 6.3.2.3p1, p8, but J.5.7's common extension, which GCC gives, and POSIX
guarantees for `void *`, as `dlsym` needs; the tracker
routes it to gnu-ext, and PLAN.md's milestone 14 needs `(void *)fn` for
Lean's emitted C, a later slice's), and so a `__builtin_memcpy` operand
converted from one (`Slice.checkMemcpyPtr`, whose message suggests
`&fp` when the operand's outermost conversion, implicit or explicit, is
from the function pointer: `__builtin_memcpy(b, fp, 8)`,
`__builtin_memcpy((void *)fp, b, 8)`, `__builtin_memcpy(b, (const void
*)fp, 8)`; in `__builtin_memcpy(b, (void *)fp, 8)` the frontend converts
the cast again, to `const void *`, and the inner cast gets its own J.5.7
message, without the suggestion).
The null pointer constant `(void *)0` compared with a function pointer,
in either order, or cast to one (`p == (void *)0`, `(void *)0 == p`, so
`p == NULL` with `<stddef.h>`'s `NULL` as the host's GCC defines it,
`((void *)0)`, and `(F)(void *)0`; C17 6.3.2.3p3) is
admitted since the lean-c-frontend pin of #887, which converts it as a
null pointer constant (`nullToPointer`; tests/intake/accept/funptr.c). An
earlier frontend gave it as `pointerToPointer` between `void *` and the
function pointer type, which F3a refused with its own message
(`checkConv`'s `nullSrc`, `checkCmpR`); F3b-i removes those, and such a
frontend's output is refused as every conversion between a function
pointer and `void *` is. `F q = (void *)0;`, `q = 0` and `q == 0` are
admitted. A known gap: the frontend folds a static initialiser's
constant condition and keeps only the selected arm. The slice walks the
retained typed initialiser, so a condition it retains is checked: a
function the condition designates is still used, so `static F p =
missing ? impl : 0;` with `missing` static and never defined is refused
(`slice.static`, C17 6.9p3, tests/intake/reject/fnptr-static-cond.c;
behind an arithmetic condition, `(missing != 0) ? impl : 0`, which the
frontend folds first, it is not, the same gap), and `static F p = &f ?
f : 0;`, which F3a refused (`slice.expr`), is admitted since F3b-i admits
`&f` (tests/intake/accept/fnptr-addr-cond.c).
A condition the frontend folds to arithmetic before the slice sees it
reaches no check: `static F p = ((void *)f != 0) ? f : 0;` is admitted,
its value correct, while the same initialiser on an automatic `p` is
refused, `slice.conv` (#862, the frontend's kim-em/lean-c-frontend#367).
The same folding (the frontend's `foldPtrConds`) gives a static
initialiser's round trip through an integer, `static G g =
(G)(unsigned long)impl;`, as one `pointerToPointer` between the two
function pointer types, which F3b-i admits (6.3.2.3p8). The value the
semantics gives, the same as `(G)impl`'s, is our implementation-defined
choice for both steps (6.3.2.3p5, p6), a bit-preserving mapping that
agrees with GCC's: docs/C-SEMANTICS.md, *Integers*, *Implementation-defined
behaviour*, rows "integer to pointer" and "pointer to integer" (to a
function pointer, `Mem.IntToFunPtr`, the function exposed at that
address, here `impl`). The integer conversions are fn-ptr F5's, and the
same initialiser on an automatic `g` is refused (`slice.conv`, until
fn-ptr F5) until the frontend keeps the source's conversion kinds
(kim-em/lean-c-frontend#451, #849).
Refused for good or until
fn-ptr F5: relational comparison (a constraint violation, 6.5.8p2; the
frontend refuses it, `expr.type`), arithmetic (`slice.expr`), and
conversions between function pointers and integers (`slice.conv`). A
pointer to an unprototyped function type is refused (`slice.type`, its
message naming that, under `functions`); one to a variadic function type
was until F3d. A refused type does not hide
its operation's reason: arithmetic on, and a conversion from or to,
such a pointer also report their own (`Slice.refusedOpWhy`). `&f` is
in the slice since fn-ptr F3b-i: its own refusal is removed, and `&f`
and its designator are checked as any other expression (its type, and,
say, `slice.asm-shared` for a designator two `__asm__` labels share).
The decay of `*p` (`F q = *p;`) is admitted and gives `p` back, for a
null `p` (the null pointer) and for one holding any other address where
no function is, *more defined than C17* (6.5.3.2p4: GCC's folding, as
for a weak function's `*f`; it forbids eliminating such a path for the
invalid indirection alone, docs/C-SEMANTICS.md, c17-158;
`SemTestsFnPtr.null_deref`, `null_deref_decay`).
Through lean-cc, a PIC compile refuses the address of a function with
external linkage, by a conservative scan of the elaborated bodies and
the flattened static initialisers (it refuses `(void)ext;`, whose
address lowering drops, and does not see a static initialiser's
condition the frontend folds: `static F p = ext ? impl : 0;` and `(&ext
!= 0) ? impl : 0` are admitted under `-fPIC`, #862, and so, since F3b-i,
is `&ext ? impl : 0`: the slice admits `&ext` in the retained condition,
and the scan sees only `impl`) (`Driver.FnAddr`, `[driver.fn-addr-pic]`;
docs/COMPLETENESS.md, CODE-MODELS.md §10; and, in `--check-image` of a
shared object, whatever the units' code model). A non-PIE link refuses
a declared function's address (`[driver.fn-addr-nopie]`, CODE-MODELS.md
§2, #859): a dynamically linked non-PIE executable's check (the
delivery link's and `--check-image`'s), and the driver's own `-z lazy`
link, which skips the linked-image comparison (over the units compiled
there and the recorded units it replays, a definition counting only
from a unit known to be in the image, where the image binds the name in
the executable), refuse, in its C units, the
address of a function no kept lean-cc unit of the link defines with
external linkage (`FnAddr.linkNoPieRefusal`; another compiler's object
does not count, nor does an inline definition alone), whatever the
units' code model. Neither a `-fno-pie` nor a `-fPIE` compile refuses
it (the PIC refusal above is another): for the same elaborated unit a
`-fno-pie` compile emits the code a `-fPIE` one does, and cannot know what its link defines. An
image with no dynamic segment (a static link) is not judged.

`Typed`'s `isPtr` and `qIsPtr` are object and `void` pointers only (C17 6.3.2.3p1); `isFnPtrE` and
`qIsFnPtr` are the function-pointer predicates. The semantics is
unchanged: a call through a pointer finds the function's block
(`CallStep` needs the pointer's provenance to be that function block's:
one with empty or object provenance at the function's address goes
`wrong`, `c17-157`), and one through a pointer the environment supplies to a
function the units neither refer to nor were given has no block and is
undefined, `c17-151` in docs/C-SEMANTICS.md (not yet kept out,
`SemTestsFnPtr.anon_call_wrong`). A function pointer rebuilt from a
partly overwritten representation whose function was never exposed has
empty provenance too, `c17-152` (not yet kept out, fn-ptr F5, #754).

Tests: `tests/intake/accept/funptr.c` (an rpn-like table, globals, `==`,
`!=`, `?:`, a local array, `(*fp)(6)`), `indirectcall.c`, `fnptr-sig.c`
(F3b-i: parameters, results, structure and union members, conversions,
`&f`, `&*fp`), `fnptr-env.c` (a callback passed to and from the
environment, also as a variadic argument), `tests/intake/accept-libc/qsort.c`, the reject fixtures
`tests/intake/reject/fnptr-*.c`, the IntakeTests theorems
`fnptr_slice_types`, `fnptr_conv`, `fnptr_sig`, `fnptr_addr_type` and
`fnptr_member_ok`, LowerTests `typed_fnptr_conv_addr`, the driver's PIC
refusal tests and the default-PIE `apply(&inc)` (tests/run.sh,
*shared*), and the difftest's `+fnptr` (TESTING.md). F3c's: `fnptr-float.c`
and `fnptr-float-env.c` (with its gcc component, both also at -O1),
the IntakeTests theorems `fnptr_float_parts`, `fnptr_callee_sse` and `fnptr_callee_sse_mixed`
(the SSE bound, the total bound across classes, and the integer slice's
refusal of the call) and LowerTests `typed_fnptr_callee_sse`. F3d's:
`fnptr-va.c` (variadic definitions of the unit through pointers, the
callees reading their named parameters only, the varargs builtins being
outside the slice) and `fnptr-va-env.c` (gcc's variadic functions,
reading their trailing arguments with `va_arg`, through pointers the
foreign side returns, chosen at run time and called with a format and
its values, a `void` one too, Quake's `print`'s calling shape; the unit also calls
each target directly, so that the linked model has its block,
c17-151), both also at -O1; the IntakeTests
theorems `fnptr_va_types`, `fnptr_va_vm` (the variably modified view),
`fnptr_callee_va`, `fnptr_callee_va_more`, `fnptr_callee_va_classes`
(the per-class bounds, named against trailing) and `fnptr_callee_va_msg`,
LowerTests `typed_fnptr_callee_va` and the `callVaF` guards (`Sig.va` and
`Sig.vaTys` of an indirect variadic call), and
`SemTestsFnPtr.va_def_nonva_call_no_step` and `nonva_def_va_call_no_step`
(no call step for the mismatch either way; that `Step.callUB` fires is
#1386); the fixtures that used a variadic function type as the type
outside the slice now use one with a `long double` parameter
(`fnptr-member*.c`, `fnptr-sig-ldouble.c`, and the accept fixture
`fnptr-member-out.c`).

### Pointers to function types without a prototype (fn-ptr F3e)

Since fn-ptr F3e the intake also takes a pointer to a function type
without a prototype that lists no parameter types, `T (*)()` (C17
6.7.6.3p14), whose result is the slice's. `Slice.Ty.fn` forgets the
prototype: `T (*)()` has the slice type of `T (*)(void)`. A function type
without a prototype whose `FunType.params` is not empty is refused as
before: a synthetic form the checker refuses, which the frontend does not
produce (it keeps an old-style definition's parameter declarations in
its body, its type's list empty; C17 6.7.6.3p14-p15 distinguish an
identifier list from a prototype's parameter type list). Such pointers convert to and from compatible prototyped ones
(6.7.6.3p15, 6.3.2.3p8), and a call through one (6.5.2.2p6) is in the
slice when it passes at most `Slice.maxCallArgs` arguments, each a
pointer to an object type or to `void` (`Slice.unprotoIndirectOk`,
`slice.call`), in addition to the ordinary checks of its expressions
and their types (a `long double *` argument is still refused for its
type, `slice.type`). C's check of the arguments against the callee's
parameters then makes each parameter such a pointer too, so the IR's
signature check holds (`Proof.Lower.call_sig_ptr`,
`Proof.Common.extSigOK_of_extCallOK_ptr`). The call is also checked
for twins (`slice.fnptr-twin`, decision 72) at the function type its
arguments' types give it (`Slice.callTwin?`), by the intake and by the
link check across units (`Driver.CLinkCheck.twinUnitsOK`), since the
callee's type has no parameter types to inspect. Two completeness limits apply:

* integer, floating and function pointer arguments are refused. C17
  6.5.2.2p6 defines a call that passes an `int` for an old-style
  definition's `unsigned int`, and the reverse, when the value is
  representable in both types, and the IR's signatures record
  signedness, so lifting this means relaxing that comparison (#1341);
* a prototyped definition whose parameter's declared type has another
  slice type than its function type's, from a nested function type's
  prototype (`void g(void (*)(int)); void g(void (*cb)()) { }`,
  compatible but of different slice types), is refused
  (`Slice.checkProtoParams`, `slice.function`); `void g(void (*)(void));
  void g(void (*cb)()) { }`, of one slice type, passes this check (and is
  refused by the next one).

A definition whose type may differ from its composite type is also
refused, by decision 72 (`Slice.checkRedeclShape`, `slice.function`).
The semantics checks a call (6.5.2.2p9) against the function's type
merged over all its declarations, while C checks it against the type the
function is defined with (the composite of the declarations visible
there, 6.2.7p3-p4). Compatibility is not transitive across a type
without a prototype: a call through `void (*)(void (**)(int))` to `static
void f(void (**p)()) { }` is defined, and stays so in C after a later
`static void f(void (**p)(void));`, but not against the merged type. The
check refuses a prototyped definition whose parameter's declared type
differs from the merged parameter in having a prototype at a nested
function type, and a definition with another declaration whose result
holds a pointer to a function (the defined result is not recorded).

Quake's net_main.c keeps its poll procedures as `void (*procedure)()`.
Its call `pp->procedure(pp->arg)` to a procedure defined `(void)` is
undefined (6.5.2.2p6): C's argument check refuses it
(`SemTestsFnPtr.extra_arg_not_ok`), so no call step makes it and it
goes `wrong` (`Step.callUB`). Fixtures:
`tests/intake/accept/fnptr-unproto.c` (with its foreign component) and
`tests/intake/reject/fnptr-unproto-*.c`; IntakeTests
`unproto_indirect_checked`, `unproto_ptr_slice`,
`unproto_param_merge_checked` and `redecl_shape_checked`.

## Functions without a prototype (the `functions` unblocker, PR B and its successor)

The intake admits a function without a prototype (C17 6.7.6.3p14: a K&R
definition with an identifier list, or a definition `T f() { ... }`,
6.9.1p7: neither gives a prototype) when the unit defines it, at any
linkage (static ones since PR B, external ones since the definitions PR
that followed), and a call through a type without a prototype when it is a
direct call of such a definition, the function's type (merged over its
declarations) having no prototype (`Slice.checkFunction`,
`Slice.unprotoCallOk`, `slice.call`), or a call with no argument
through a declaration `T f();` of a function the unit does not define
(below), or, since fn-ptr F3e, a call through a pointer to a type
without a prototype with pointer arguments (above). A direct call of a
definition in the caller's unit must pass as many
arguments as the definition has parameters, each of a type (after the
default argument promotions, which the frontend applies) compatible with
its parameter's declared type (`C.funCompat` of the call's type,
`Slice.callType`, with the type the definition is entered at,
`Slice.defType`: its result and its parameters' declared types). The
definition's parameters must have types the promotions leave unchanged
(a parameter "passed with another type" is refused as before: `char`,
`short`, `float`), so the declared type is the promoted one 6.5.2.2p6
compares with, and the call is one 6.5.2.2p6 defines without its
exceptions. The call is typed at the arguments' types (`Typed.node'`,
`Typed.calleeCompat`) and lowered at their signature (the call branch of
`Lower`, `Lower.sigOf?` of `Slice.callType`), which is the signature the
definition is lowered at (`Lower.func`, `Lower.sigOf?` of
`Slice.defType`), the two types being compatible. `scripts/tracker/classics/gcdkr.c`
and `powkr.c` compile.

Another unit, or the environment, may call an external definition
without a prototype. Another unit of the program calls it through a
prototype, or with no argument through `T f();` (below; with
arguments, a declaration without a prototype is refused), the prototype converting
the arguments to its parameter types (6.5.2.2p7). C checks the call
against the definition: the converted arguments must agree with the
parameters' passed types, without the exceptions of 6.5.2.2p6, which
need a call without a prototype (`C.ArgsOK` in `C.CallStep.internal`),
and the link checks every prototype of the symbol against the promoted
parameter types (6.7.6.3p15, 6.2.7p2; `C.Linked.WF.knrProto`, the
driver's link check). The call is lowered at the prototype's signature
and the definition at its parameters' declared types, which C's check
makes the same signature (`Proof.Lower.call_sig_old`). A call with no
argument through `T f();` converts nothing (no prototype, 6.5.2.2p7
does not apply); C's `ArgsOK` asks the definition for no parameter
(6.5.2.2p6), the call is lowered at `T (void)`, and so is the
definition (`Proof.Lower.call_sig_noArg`). The environment
calls in at the parameters' passed types (`Param.incoming.ty`;
`C.Step.callIn`, and `C.Step.callInVol` for a definition with a volatile
parameter, both decoding by `InArgs`), which in the slice have the declared ones'
underlying types; since #1679 a K&R definition's volatile
parameter is received unqualified while its object keeps the declared
`volatile`. `tests/fixtures/knr-proto` calls a K&R
definition and one with an empty list from another unit, and
`tests/run.sh` refuses the links of prototypes that disagree (`int
f(int);` against `int f() { ... }`, `int g(long);` against a K&R `int`
parameter). `int main() { ... }` and a K&R `main(argc, argv)` are taken
(`tests/intake/accept/main-empty.c`, `accept-libc/main-knr.c`).

A declaration without a prototype of a function the unit does not
define is admitted when its result is `void` or a scalar the
signature checks take that is not a pointer: a supported integer type,
`float` or `double` (`Slice.unprotoDeclOk`, `checkFunType`; `void ping();
int get(); double half();`), and a direct call through it when it passes
no argument (`Slice.unprotoCallOk`). For a definition, in another unit
or the environment, compatible with the declaration (6.7.6.3p15, 6.2.7p2;
otherwise the call is undefined by 6.5.2.2p9), C17 6.5.2.2p6 defines that
call exactly when the definition has no parameter and no ellipsis, which
C checks (`C.ArgsOK`, `C.ExtTypeOK`): another
unit's `int f(int x) { ... }` is compatible with `int f()` (6.7.6.3p15),
so the units link, and the call has no `CallStep.internal` and is
undefined (`Step.callUB`); a variadic `int f(int x, ...)` is not
compatible, and the units do not link (`SemTestsCompat.compat_unproto_noarg`,
`DriverTests.link_compat_c17`). The call is
lowered at `T (void)`, the signature of its call type, and the
declaration as a variadic one with no fixed parameter
(`Lower.declVariadic`), which fixes only the result, so another unit's
prototype `T (void)` and the image check's contract (`ImageCheck.protosOf`,
arity 0) agree with it. The function's address, taken anywhere but as
a direct callee (decayed, through unary `&`, in a static initialiser),
is refused (`Slice.unprotoDeclAddr`, `slice.function`, `unproto-addr.c`
and `unproto-addr-amp.c`): since fn-ptr F3e (#1356) a pointer to a type
without a prototype is a slice type, and a call through it may pass
arguments. The declaration leaves the parameters open (C17
6.7.6.3p14), while the image check's contract asserts arity 0, which
only the unit's own direct calls bear out (with only `void ping();`,
`void (*gp)() = ping; gp(&x)` is defined for a foreign `void ping(int
*)`). The refusal covers the addresses the unit takes. A pointer to the
same function that foreign code supplies can reach it too, so the
contract is derived only when no unit has a call through a pointer that
passes an argument (`ImageCheck.argCallInd`, #1437). Otherwise `f`'s
contract must come from another unit's prototype or `--foreign`, and
a link with none is refused even where the lowered code no longer
mentions `f` (`ImageCheck.unprotoNeed`). A program in which one unit
calls an external `f` through `int f();` and another through `int
f(int)`, the environment defining `f` as `int f(int x)`, gets two
contracts and the image check refuses it, a completeness limit: C17
defines that program as long as the call through `int f();` never runs
(the prototyped call is defined, and the two declarations are
compatible with the definition, 6.7.6.3p15, 6.2.7p2). Tests: `tests/intake/accept/unproto-noarg.c`
(with its environment unit, run against gcc),
`IntakeTests.unproto_decl_result_checked` and
`ImageTests.protos_sse_checked`.

Refused, with their C17 status:

* a function without a prototype that the unit uses and does not
  define, beyond the declarations above: external
  (another unit or the environment defines it; an unused declaration,
  `int unused();`, skips this intake prototype check, though it still
  takes part in the link's compatibility check when its symbol is in
  the program, C17 6.2.7p2), whose result is a pointer, a structure or
  a union, or which is called with arguments: defined by C17 when the
  definition is compatible (6.7.6.3p15) and the promoted arguments
  match its parameters (6.5.2.2p6: the declared parameter types of a
  prototyped definition, the promoted ones of an old-style one, which
  also admits its two exceptions, as `f(1u)` for an `int x` whose value
  `1` both types represent; below), a slice restriction
  (`unproto-ptr-result.c`, `char *name();`; `unproto.c`, `f(1)` through
  `int f();`; issue #1153 for calls with arguments through such a
  declaration);
  static: not C17 (6.9p3, a constraint: the unit must define an
  internal-linkage identifier it uses), refused by `checkStaticDecl`
  too;
* a call through a type without a prototype of a function whose type
  has one (`int f(); ... f(1) ... int f(int x) { ... }`): defined by C17
  when the promoted arguments are compatible with the parameters
  (6.5.2.2p6, the definition's type including a prototype, so neither
  exception applies; `f(1L)` is undefined), refused either way, a slice
  restriction (`knr-later-proto.c`); so is a call with no argument
  through `int f();` of a function the unit only declares, whose entry
  the frontend merges with a prototype declared elsewhere: later
  (`int f(void);` after the call, `unproto-later-proto.c`; 6.2.7p4 gives
  the composite type at that declaration, the call seeing `int f()`) or
  in a disjoint block (`extern int f(void);` in another function, out of
  the call's scope, 6.2.1p4). With a compatible definition C17 defines
  the call; the slice refuses it on the merged entry, a completeness
  limit;
* a parameter the promotions change (`static int f(x) char x; { ... }`,
  `short`, `float`): a call whose promoted argument matches the
  promoted parameter type (`f(3)` for a `char` or `short` parameter,
  `f(3.0f)`, passed as a `double`, for a `float` one; subject to
  6.5.2.2p6's exceptions)
  is defined by C17 (6.9.1p10 converts the value on entry), `f(3L)` is
  not; refused either way, a slice restriction, as before
  (`knr-char-param.c`);
* a K&R definition of a function declared with a prototype (`static int
  f(int); static int f(a) int a; { ... }`): defined by C17 (6.9.1p7, the
  declarator gives no prototype; the two types are compatible by
  6.7.6.3p15 and the function has their composite type, 6.2.7p3–p4), a
  slice restriction, in either order (`knr-proto.c`, `knr-proto-after.c`:
  with the prototype after the definition, 6.2.7p4 gives the later
  declaration the composite type; the frontend records that merged
  prototype in the function's entry, so the intake refuses the K&R body
  whichever declaration comes first);
* a call with another number of arguments, including one with arguments
  of a function defined with `()`: undefined (6.5.2.2p6;
  `knr-arity.c`, `knr-empty-args.c`);
* a call whose promoted argument type is incompatible with the
  promoted type of its parameter (both after the default argument
  promotions; `f(3)` for a `char` parameter is compatible, above):
  undefined (6.5.2.2p6; `knr-long-arg.c`, `f(1L)` for an `int`, and `knr-int-zero.c`, `f(0)` for an `int *`
  parameter), except for its two exceptions, which C17
  defines and the slice refuses (a restriction: the C semantics has them,
  `C.ArgsOK`, but the proof does not cover them yet): a signed integer
  type for the corresponding unsigned one or the reverse, the value
  representable in both (`knr-sign.c`), and two pointers each to a
  character type or `void`, qualified or not, `char *` for `unsigned char
  *` (`knr-char-ptr.c`) or for `void *` (`knr-void-ptr.c`);
* a call through a pointer to a function type without a prototype, which
  is not a direct call (`knr-indirect.c`; the slice's calls are direct,
  `Typed.calleeCompat`).

The proof needs no change to a trusted definition of the C semantics or
of Lc. A direct call's callee is found by symbol in the unit
(`Typed.calleeCompat`), and the block the call reaches at run time is a
function block of that symbol: `Proof/Lower/FunBlocks.lean` states, of
every function block that exists, that it is the link's definition of
its symbol or the environment's (`FunBlocks`, an invariant of `InvAt`,
`InvAt.funs`, for every function symbol so that other callers can use
it; that the blocks exist at startup is `InitMem`'s), and
`Proof/Lower/CallTarget.lean` shows that for a definition of the
caller's unit, of any linkage, the definition the call reaches is the
unit's own (`callTarget`), at the type the intake checked. Tests:
`tests/intake/accept/knr-static.c` (K&R
and `()` definitions, an `int` passed a promoted `signed char`, an
order-sensitive `long` pair beyond 32 bits, a pointer and no parameter,
a typed null pointer, run against gcc), `tests/intake/accept/knr-ext.c`
(external K&R and `()` definitions), the reject fixtures above
(`knr-long-arg.c` with the call in an initialiser, `knr-int-zero.c` an
integer zero for a pointer parameter, `knr-proto-after.c` the prototype
after the definition), `tests/run.sh`'s parameter bounds of a K&R
definition and its call (22 `int` parameters compiled and run, the
seventh and 22nd observed, 23 refused at both), its K&R parameter
refusals (a `volatile int` for its type alone, a `float` as passed
with another type) and its admitted `double` parameter (compiled and
run, a `2.5` argument observed), the merged-prototype
diagnostic of `knr-later-proto.c`, `IntakeTests.unproto_call_checked`, `unproto_call_message` and `unproto_function_checked`,
and `VerifiedCC/Proof/Lower/SInvAtTests.lean`'s K&R `float` and `double`
cases (a direct call passing a `float` as a `double` lowers at the
flag, at `double` signatures; eight `double` parameters admitted, nine
refused at the definition and the call). `scripts/tracker/classics/fwdcall.c`, with calls
through `T f();` declarations of later prototype-form definitions, is
the functions unblocker's only-blocker demo now that `gcdkr.c` and
`powkr.c` compile.

## `_Noreturn` functions (the `functions` unblocker)

The intake accepts functions declared `_Noreturn` (C17 6.7.4p8) or with
GNU's `noreturn` attribute, which the frontend merges into
`FunctionDecl.noreturn` over a unit's declarations (the attribute in the
declaration specifiers or after the declarator, `int f(void)
__attribute__((noreturn))`; the pinned frontend drops one after a `*`,
`int *__attribute__((noreturn)) f(void);`, which GCC honours, so that
function is only more defined here): declarations without
a body (the C library's `exit` and `abort`, which glibc declares
`__attribute__((__noreturn__))`; C17 7.22.4.4p1 and 7.22.4.1p1 make them
`_Noreturn`) and definitions in the units alike. `Slice.checkFunction`
no longer refuses `f.noreturn`. (C23's `[[noreturn]]` sets the same flag
in the AST, but the driver does not accept it: it refuses `-std=c23`, and
the attribute syntax in its default GNU17 dialect.)

The return rules do not change (the restrictions below, at the intake,
the driver and the link, are new). The C semantics already makes a return from such
a function undefined: `Step.retNoreturnUB` for a function of the units,
also one only another unit declares so (`Linked.NoreturnFn`, which reads
the link's entries, `funDecls`, so a flag held only on another C name of
a symbol, in `sharedFunctions`, is not seen; the intake refuses that
case, below). `Step.extRetNoreturnUB` is for one the environment
defines: it applies to a return that `Step.extRet` would take, one that
its contract allows, whose operations succeed on memory (`EnvOps`),
whose result decodes as an ABI value of the result type (`OfAbiRet`),
and which leaves no live announcement meeting `[lo, sp)` (`¬ RetBreach`,
#645): when the trace's innermost call in progress (a call in) waits for
a call out with stack witness `sp`, from that call's `lo`; with no such
call (a closed `main` calling out, no call in before it) there is no
range and no breach. A return outside it is the
environment's violation (`envBad`, `EnvViolation`) when it has the shape
`RetShape` asks (that of the pending call's result, or, with no pending
external call at the head of the stack, any shape but `unread`) and
either its operations are bad (`EnvBadOps`) or they succeed and there is
no pending external call to return from, the contract refuses it, its
result does not decode, or it leaves such an announcement (`RetBreach`). An
allowed, well-shaped return whose result decodes in the memory before
its operations, and whose operations fail only at placement with no
successful outcome, is `Step.envPlaceUB` (`EnvRespOK`). A return of the
wrong shape has no step. So has one whose operations read a byte other
than memory's before any environment violation (neither `EnvOps` nor
`EnvBadOps`; `EnvBadOps` takes the first bad operation, so a write to an
unshared address before such a read makes the return the environment's
violation), unless a placement fails before that read
(`Mem.EnvPlaceFail` stops at the first operation whose placement fails):
then it is `Step.envPlaceUB` when the contract allows it and its result
decodes in the memory before its operations, and otherwise has a step
only when `envBad`'s own premises hold. A return whose operations fail
only at placement, but which the contract refuses or whose result does
not decode before them, likewise has no `envPlaceUB` step, and is
`envBad` only under that rule's premises.
See docs/C-SEMANTICS.md, *Returning from a `_Noreturn` function*. The
proofs already cover those steps (`Proof/Lower/Progress.lean`, and the
preservation proofs), and the lowering compiles the calls and returns of
a `_Noreturn` function as any function's: it does not use the promise.

Refused (`Slice.checkNoreturn`), for every function of the unit given
to `Slice.check` (the driver checks the unit after pruning: it drops an
unused internal definition of a system header, with the declarations
merged into its entry and its shared names, `Slice.prune`, so those are
not seen; an entry without a body is never pruned, so a standalone
`_Noreturn int main(void);` is checked even if nothing uses it, though a
bodyless other C name of a pruned definition's symbol, `static void
g(void) __asm__("f");` beside an unused `static void f(void) {}` in a
system header, is pruned with it), its
entries and the other C names of their symbols (`sharedFunctions`), used
or not:

* `main` declared `_Noreturn` (or with GNU's attribute), by its C name
  (`slice.function`, "is _Noreturn; C17 6.7.4p4 forbids a function
  specifier on main"). 6.7.4p4 is a constraint in a hosted environment.
  The closed start `closedInitA` gives such a program none
  (`Linked.noInlineMain`) when the marked `main` is an entry of its unit;
  `noInlineMain` does not read `sharedFunctions`, where the frontend
  keeps a marked `main` whose symbol another name also has
  (`int main(void) __asm__("foo"); _Noreturn int main(void); int
  foo(void) { return 0; }`), and the
  intake refuses that one too. The intake also refuses a `_Noreturn`
  function whose symbol is `main` under another C name
  (`int entry(void) __asm__("main")`, "is _Noreturn and has the symbol
  'main'", an intake restriction, not 6.7.4p4; `closedInitA`
  refuses it too, `main_asm_refused`), even an internal helper
  `closedInitA` would allow beside another unit's `main`.
* A `_Noreturn` function whose symbol is not its C name, or whose symbol
  another C name of the unit shares (`__asm__` labels;
  `slice.asm-shared`), whatever its linkage: a static one is refused too.
  The semantics finds the promise by symbol (`Linked.NoreturnFn`), while
  GCC keeps it on the declarations of the name, so a return from a call
  through another name of the symbol would be undefined in the model and
  not in GNU C.

Refused by the driver when it reads C source, an additional source
check whose refusals the driver lists after the intake's
(`Driver.NoreturnAttr`, `[slice.noreturn-attribute]`; a frozen unit's
AST, `Driver.FrozenIntake`, is taken as given), conservatively, until
the frontend records only the effective promise (lean-c-frontend #379;
the rules are then deleted; temporary until the frontend pin reaches
lean-c-frontend d2e1ee74 (#379)): a `noreturn` that GCC can ignore, and then
compile the function's return. Five checks. The first two are over the
preprocessed tokens cut into pieces at `;`, `{` and `}` at depth zero: outside
parentheses and brackets (a statement expression, or a compound literal
under `sizeof` or `__typeof__` or in an array bound), a structure,
union or enumeration body, and, for a `{`, after an `=` in the piece
(an initialiser, compound literals in it included); a declaration, or a
prototype-form definition's part before its body, is in one piece (an
old-style definition's parameter declarations, C17 6.9.1, are cut at
their `;`, the first sharing a piece with the function's header), which may hold more, as a `for` header does, so adding only
refusals:

* a possibly conflicting attribute (`pure`, `const`, `returns_twice`,
  `malloc`, `warn_unused_result`, `alloc_size`, `alloc_align`; and
  `copy`) in a piece with a `noreturn` attribute, a `_Noreturn` or the
  name of a function with the flag (which of the two GCC ignores depends
  on their order and positions; a member, or a parameter of a
  declaration that is not a definition, of that name counts too);
* a GNU `noreturn` in a piece with `typedef` or a parenthesised pointer
  declarator, where it can be in a type position;
* (over the elaborated unit's names) a function with the flag whose name
  GCC declares as a built-in with a conflicting attribute, with nothing in the source to say so
  (`__attribute__((noreturn)) int abs(int);`, `abs` being `const`; the
  explicit spelling `__builtin_abs` too), the
  union of the names probed from GCC 11.5 and 14
  (`scripts/probe-noreturn-builtins.sh`, which writes
  `scripts/noreturn-builtins.txt` and the table
  `Driver/NoreturnBuiltins.lean`; `tests/run.sh` checks the table is the
  list's rendering), whatever the promise's spelling; the probe counts
  GCC's warning in its built-in form and, for the built-in candidates,
  its plain conflict form (`realloc` and `__builtin_realloc`, with
  `alloc_size` and `warn_unused_result`), and fails, writing nothing,
  on a compile exit status above 1 under `-pass-exit-codes`, a fatal
  diagnostic, a pass that stops before its end marker, a missing
  control or a compiler that is not its slot's release (GCC 11 and GCC
  14, by `-dumpfullversion`), staging both files beside their
  destinations under unique names before renaming them, one run at a
  time;
* (over the tokens) the name of a function with the flag not followed
  by `(`, anywhere:
  its type can come from a typedef name or `__typeof__` carrying a
  conflicting attribute the pieces do not show (`typedef int Fn(void)
  __attribute__((warn_unused_result)); Fn f __attribute__((noreturn));`,
  or `__typeof__(realloc) f`), so a declaration through a typedef name or
  `__typeof__`, `__typeof__(f)`, a parenthesised declarator `(f)` and
  the name used as a value are all refused, conservatively, the scan
  not telling these forms apart;
* in the conflict check and the bare-name check (not the built-in
  table, which is over the elaborated unit's names), an identifier that
  the elaborated unit resolves to a parameter or automatic object of a
  function definition, shadowing the function (`void g(int *abort) { *abort = 1;
  }`, as nauty's `naugroup.c` writes), is not the function's name
  (`NoreturnAttr.blockObjectPositions`): its file and offset
  (`SrcPos.offset`, which identify a token occurrence in the unit) are
  those of the object's declarator or of an expression naming it, the
  offset is not 0, and no other identifier of that spelling has them.
  Every other identifier of the name still counts, whatever it denotes
  (the scan classifies conservatively; it does not resolve names): a name in the specifiers before
  the shadowing declarator (`__typeof__(abort) *abort`), one after the
  object's scope ends, a member, a block-scope `static` or `extern`
  declaration, a use the elaborated unit does not keep, and an
  identifier at offset 0 (the first token of a file, `#line` included);
* (over the built-in preprocessor's feature queries) a query whose
  answer can differ from GCC's and select a promise or a conflict GCC
  does not see the same way: every `__has_attribute`,
  `__has_c_attribute` or `__has_cpp_attribute` query on `noreturn` (or
  `_Noreturn`), and a scoped (`gnu::`, `__gnu__::`) or
  `__has_cpp_attribute` query on a conflicting attribute
  (`NoreturnAttr.queryRefused`). A plain `__has_attribute` on a
  conflicting attribute, which GCC 11.5 and 14 answer 1 in every
  dialect and the frontend 0, is answered 1 by the driver
  (`NoreturnAttr.queryAnswer?`), so the unit (glibc's `<sys/cdefs.h>`
  among them) selects GCC's declarations and the piece check sees their
  attributes; a plain `__has_c_attribute` on one is 0 for both.

Tests: `tests/run.sh` (each attribute but `copy`, which the pinned
frontend refuses first, in both orders, a redeclaration, a
type position, a structure body in the declaration, `abs`, `strlen`,
`realloc` and `__builtin_realloc`, a typedef name and `__typeof__`
carrying a conflict, feature queries selecting a conflict or a promise,
GCC's returning compilation of the structure, built-in, `realloc`,
typedef and query cases, and the controls, `exit` among them) and `DriverTests.noreturn_attrs` (`copy`
in both orders, an initialiser's braces and a compound literal in one,
compound literals and a statement expression inside parentheses) and
`noreturn_builtins` (the refused names, `__builtin_abs` and `realloc`
among them) and `noreturn_bare_name` (the name without a `(`: typedef
and `__typeof__` declarations, `__typeof__(g)`, `(h)`, a value use; and
calls, which are not refused) and `noreturn_queries` (which queries are
refused and which answered). The driver is untrusted, so these rules have no
mutations.

Refused at the link, which no unit's intake can see when the marked
declaration and the other C name are in different units: a symbol that any
declaration in the units declares `_Noreturn` with more than one C name
there, over the external-linkage entries and the `sharedFunctions` of
every unit (a `static f` and another unit's external `r` with assembler
name `f` are separate functions, C17 6.2.2p2–3, and pass)
(`Linked.noreturnNamesOK`, the field `Linked.WF.noreturnNames`: the
refinement theorem's premise `(srcOf T units).WF` and the source
semantics' start, `openInit`, exclude such a link, and the driver's link
check, `CLinkCheck.wfCore`, refuses it on a checked link (one the driver
checks; a hosted link it reports as unchecked, such as one with
`-Wl,-z,lazy`, skips it, and `-fvcc-require-image-check` makes such a
link fail instead) and when replaying an image of C units only (a replay
mixing a registry unit skips the C well-formedness check), `tests/run.sh`; **model restriction**, issue #875 would admit it
by matching the promise by identifier). An
example is `__attribute__((noreturn)) int f(int);` in one unit and
`int r(int) __asm__("f"); int r(int n) { ... }` in another, in either
order and with the attribute on either name, and with the mark only on a
`sharedFunctions` entry (`SemTestsLinkAttrs.noreturn_two_names_refused`,
`noreturn_two_names_shared_refused`; mutations
`la-noreturn-names-any`, `la-noreturn-names-shared`). The same pair
without the attribute, and a `_Noreturn` `f` with another unit's
definition of `f`, are admitted (`noreturn_names_admitted`). Two of the refused
examples (the promise on the assembler-named `r`, and a mark only on a
`sharedFunctions` entry) are also refused by that unit's intake
(`checkNoreturn`); they test the link guard on its own. A foreign
object's definition has no C name and is not checked.

An alias is not a second C name: resolution redirects an alias's
declarations to its target (`Linked.resolveFun`): every entry
(`functions`) of the identifier of an alias definition of the symbol
(`Linked.aliasCName`), in any unit and under any assembler name
(`void stop_alias(void);` in another unit, C17 6.2.2p2), takes the C
name of the target's definition (`Linked.defCName`, which is not its
symbol for `_Noreturn void stop(void) __asm__("t")` with an alias of
`"t"`). So `_Noreturn void stop(void)` with `void stop_alias(void)
__attribute__((alias("stop")));` links, also with a prototype of
`stop_alias` in another unit, and with `void a(void) __asm__("b")
__attribute__((alias("stop")));` and another unit's `void a(void)
__asm__("b");` (`SemTestsLinkAttrs.noreturn_alias_resolved`,
`noreturn_alias_decls_resolved`, `noreturn_alias_identifier`; mutations
`la-alias-name`, `la-alias-decls`, `la-alias-identifier`,
`la-alias-defname`). Any other declaration with the alias's symbol keeps
its own C name, which is a second C name of the target's symbol: one
with it as its assembler name (`void r(void) __asm__("stop_alias");`,
or `void b(void) __asm__("b");` beside the alias `a` above), the C name
of a second alias definition of the symbol (a weak one another
overrides, `noreturn_alias_overridden`), and the unit's other C names of
the symbol (`sharedFunctions`, the alias's identifier among them), whose
symbols resolution redirects too (`Linked.resolveShared`,
`noreturn_alias_shared`, `la-alias-shared`). An identifier spelled as
the target's own (`void stop(void) __asm__("b");` beside the alias `a`)
is no second C name: it is the target's identifier, the same function
by 6.2.2p2, whose promise is its own. In the other order of the units,
`aliasCName` can pick such a declaration if it is itself an alias
definition, and then the link is refused, conservatively
(`noreturn_alias_target_spelling`).
Unchanged, at the link: a `_Noreturn` alias of a target its own unit does
not declare `_Noreturn` (`ResolveOK.aliasNoreturn`; the intake refuses
the alias attribute itself, `tests/intake/reject/noreturn-alias.c`), and
an inline-only entry declared `_Noreturn` or reached by such a
declaration (`ResolveOK.inlineNoreturn`, which reads the link's entries).
The intake refuses an inline-only entry of the unit (`checkFunction`) and
calls through another name of a shared symbol (`checkCallee`,
`slice.asm-shared`). An inline-only body in `sharedFunctions` that no
call reaches (`int g(void) __asm__("f"); int g(void) { return 2; }
inline int f(void) { return 1; }`) is checked by neither: no
inline-specific link rule reads it (`inlineNoreturn` and
`Linked.WF.noInlineOnly` read only the entries), and no execution
reaches it. The `_Noreturn` rules still read it: marked (`inline
_Noreturn int f(void)`), it is refused by the intake (`checkNoreturn`,
its symbol having another C name) and by the link
(`Linked.WF.noreturnNames`), whether a call reaches it or not.

Tests: `tests/intake/accept-libc/noreturn.c` (replacing the rejection
fixture `noreturn.c`: `exit` and `abort` called, a `_Noreturn`
declaration of a definition without the specifier, and a static
function with GNU's attribute; run against gcc, with its library calls:
execution coverage for `exit`, compile coverage only for `abort`, whose
call is on a path the run does not take),
`tests/intake/reject/noreturn-main.c` and the GNU-attribute form of it
in `tests/run.sh`, each checked by its message, and
`tests/lean/IntakeTests.lean` (`noreturn_checked`,
`noreturn_checked_names`, with the mutations `nr-main-accepted`,
`nr-main-symbol`, `nr-main-name`, `nr-asm-accepted`,
`nr-shared-accepted` and `nr-unused-decls`).

## Arrays of arrays and pointers to arrays (aggregates PR C, #709)

The intake accepts objects whose type is an array of arrays of an
integer or pointer type of the slice (and since #869 of an unqualified
`float` or `double`, docs/design/FLOATS.md section 17), to any depth (`int m[2][3]`,
`unsigned char s[4][4]`, `int *t[2][2]`), and pointers to such arrays
(`int (*p)[3]`, `state_t *` for tiny-AES-c's `typedef uint8_t
state_t[4][4]`), with what C17 does with them: the decay of an array of
arrays to a pointer to its first row (6.3.2.1p3), `p[i][j]`, `(*p)[j]`,
row-pointer arithmetic, differences and comparisons (6.5.6, 6.5.8,
6.5.9), `&m`, `sizeof`, and conversions between such pointers and
`void *` or other object pointers, under the conversion guards of any
pointer (`slice.pun`: `(*(unsigned char (*)[3])v)[0] = 1` for a `void *v` is refused,
and the read was until the `slice.pun` read lift, while `unsigned char (*p)[3] = v; return (*p)[0];` is in, and since #361
P1 so is the `int` read `(*(int (*)[3])v)[0]`, `Slice.wideChunk`). The semantics is unchanged: it had
arrays of arrays already (docs/C-SEMANTICS.md, *Arrays of arrays*).

* `Slice.Ty.arr t n`, an array of `n` elements of `t`, is a pointer's
  target only, never a value's type (as `Slice.Ty.flt` is, since #869,
  for an unqualified `float` or `double` element or target). `Slice.QualType.elem?` gives it: a
  slice type, or an array, with the slice's qualifiers, of a positive,
  fixed number of such elements; `CType.slice?` of a pointer is the
  pointer to `elem?` of its target (beside structures, unions and
  `void`, as before). Not an array of structures or unions (until the
  arrays-of-structures unblocker, below), of unknown
  or variable length, or of length 0.
* `Slice.QualType.object?` flattens an array of arrays to its scalar
  element and the number of scalar elements in all dimensions (`int
  [2][3]` is `(int, 6)`), the layout of `int [6]` (6.2.5p20), so the
  object checks that read it (`checkAlign`) treat it as the one-dimensional array of the same
  bytes.
* The decay (`Slice.checkConv`, `.arrayDecay`) asks the destination's
  target to be `elem?` of the array's element: `int [2][3]` decays to
  `int (*)[3]` only.
* A conversion to a pointer to an array (`(state_t *)buf` from an
  `unsigned char *`, `(int (*)[3])cp` from a `char *`) is not refused
  (`Slice.checkBackCast` refused no stricter scalar alignment since #755
  PR 2, and is gone since #361's P2): `C.Conv.ptrToPtr` checks the element's alignment
  (`C.ptrAlign`, `rowAlign`) in every placement the memory permits, and
  a value some placement misaligns is `c17-129`'s case, as for a scalar
  destination.
* The lowering is unchanged: it was type-generic. The frontend's
  `ptrAdd` and `ptrDiff` scales are a row's size, a decay is the row's
  address, and an object's slot or block is `C.objSize` bytes. The
  proofs follow (`SliceCheck.object_size`, now through any depth;
  `sty` of `arr` is a pointer, never reached as a value).
* An automatic initialisation step whose path meets an array of arrays
  stays refused, the object's own (`int a[2][3] = {{1}};`) or a
  structure member's (`Slice.rowsOnPath`, `slice.init`); a zero step that
  ends at an enclosing aggregate is not such a step (`struct T t = {.x =
  1};` for a `struct T { struct S s; int x; }` whose `struct S` has a
  member `int m[2][3]` zeroes `t.s` whole). A static one is the
  frontend's flattened data, as before.
* An array of arrays of structures or unions as an object's own type, and
  a pointer to an array of them, stayed outside (`slice.type`) until the
  arrays-of-structures unblocker (below, PR 1 the pointers, PR 2 the
  objects); as a member
  of an admitted structure or union, it is carried by its enclosing
  aggregate as before (a global `struct S { struct Leaf m[2][3]; int n; }
  g = {.n = 3};` is in; an automatic one with that initialiser
  is refused, `slice.init`: MultidimTests `multidim_programs`).

Decision 72: the departures from C17 that the decay and row rules
admit here are all more defined. The decay of `*p` for a pointer to an array asks no bytes (c17-160, since
#783): a row one past the end of its object, or only partly in it,
decays, as an empty flexible array member's as-if element may be there
(C17 6.7.2.1p18; `SemTestsMultidim.flex_row_decay`, a pointer to such a
member from foreign code); row bounds are the whole object's (c17-17,
c17-104), and the decay of `*p` through an ambiguous pointer commits
nothing (c17-108); a `register` array of arrays and an `int a[static
2][3]` parameter reach the compiler as their one-dimensional forms did
(c17-19, c17-20). The entries the slice already admitted apply to these
objects as to any other (c17-147: a plain read of an uninitialised
`unsigned a[2][2]` element gives `mixed`).

Tests: tests/lean/MultidimTests.lean (`object_multidim`,
`ptr_to_array_types` and `decay_row`, with their mutations, and the
regressions `backcast_array`, `multidim_programs` and
`multidim_outside`), VerifiedCC/C/SemTestsMultidim.lean
(`frontend_row_stride`, `flex_row_decay`, `row_decay_one_past`) and
`tests/intake/accept/arrays2d.c` (its output compared with gcc's). Two
reject tests, `ptr-to-array.c` and `matrix.c`, are accepted now and
removed. Missing: automatic initialisers of arrays of arrays, arrays of
arrays of structures and unions (the latter since in, the
arrays-of-structures unblocker's PR 2, below).

## Arrays of structures (the arrays-of-structures unblocker)

WinQuake's `r_aclip.c` and `r_draw.c` declare two-dimensional arrays
of structures (`static finalvert_t fv[2][8];`, an automatic `mvertex_t
verts[2][100];`). In `fv[i][j]` (C17 6.5.2.1p2, p3, 6.3.2.1p3), `fv`
decays to a `finalvert_t (*)[8]` and `fv + i` moves `i` rows of eight
structures; the row `fv[i]` decays to a `finalvert_t *` and the second
addition moves `j` structures.
Aggregates PR C left both out. The unblocker admits them in two PRs.

**PR 1: pointers to arrays of structures and unions.**

* `Slice.QualType.elem?` (and `elemV?`, `vmElem?`, which follow it)
  gives `Ty.arr (Ty.comp c) n` for an array of a positive, fixed number
  of structures or unions, with the slice's qualifiers on the array and
  on its element, at any depth through the arrays around it: `struct S
  (*)[8]` (the type C17 gives the decay of `struct S a[2][8]`, an object
  PR 1 still refused) and `struct S (*)[2][8]` are slice types (the decay
  of the latter's `*p`, an array of arrays of structures, and `&*p`,
  whose operand is that array's designator, are PR 2's). A structure or
  union itself is still no element type (`QualType.compObject?` has the
  objects), so `QualType.vlaArr?`, and with it the variable length arrays
  of structures as objects, are unchanged; the variably modified view
  `vmElem?` recognises a fixed row of structures under a variable
  dimension (`struct S (*p)[n][3]`), which the VLA holdback refuses
  (`slice.vla`) as any such type.
* `Slice.checkPtrComp` checks the structure or union of a row pointer's
  rows (`QualType.heldComp?`) as it checks a structure pointer's
  pointee: `compOk`, so the row's size, the arithmetic's scale, is
  positive.
* A pointer to a `va_list` object stays out: `&ap` and `va_list *` are
  `struct __va_list_tag (*)[1]`, a pointer to an array of the
  frontend's built-in structure, which the frontend creates at entry 0
  of the unit's table (`Slice.vaEntry`; `LeanCFrontend.Elab.initState`).
  `elem?` gives no row type for it; where the refusal reaches
  `typeReject` it has its own code, `slice.va-list-ptr` (a signature
  holding one, refused through the function type's messages, may say
  `slice.type`). A unit whose table holds a structure shaped as the
  built-in (its tag and members, `Slice.vaShaped`) at another entry (a
  decoded AST whose table was renumbered, or a structure the program
  declares with that reserved tag, C17 7.1.3, and those members) is
  refused whole (`Slice.checkVaTag`, `slice.va-list-entry`), so the index
  test cannot miss the built-in; a structure of that tag with other
  members is ordinary, as for `C.isVaListParam`. Access to a `va_list` through a pointer is a
  later varargs item; a `va_list` held by value in a row's structure is
  ordinary bytes, as through a pointer to that structure (*Calls of
  variadic functions*, above).
* The semantics and the lowering are unchanged: the C semantics is over
  `CType` (`objSize`, `ptrAlign` with a structure at the innermost depth,
  `Red.ptrAdd` with the frontend's scale, the row decay), and the
  lowering was type-generic. The proofs follow (`ElemFacts`: the array
  case of the element types as two equations; `elem_size_pos` asks the
  row structure's size positive, which `checkPtrComp` gives).

Decision 72: the rows are bounded by the whole object (c17-17) and
decay without asking bytes (c17-160), as for arrays of scalars, both
more defined than C17; the union entries apply to a union row's members
as to any union's (`slice.union-addr`, `slice.union-unseq`). One entry
is less defined: a checked conversion to a row pointer from a less
aligned source (`(struct S (*)[2])raw` for an `unsigned char raw[8]`
whose recorded alignment is 1) has no step where some permitted
placement misaligns it, also in a static initialiser, where C17 defines
the placements that align it: docs/C-SEMANTICS.md `c17-129` (blocking,
#925), the class already admitted for every checked conversion
(structure, union and array pointees; ledger 159 A:a).

Tests: tests/intake/accept/struct-rows.c with its gcc-built companion
tests/intake/accept-env/struct-rows.c, which defines the two-dimensional
array (its output compared with gcc's), tests/intake/reject/va-list-ptr.c,
MultidimTests `ptr_to_array_types`, `multidim_programs` and
`multidim_outside`, and VoidPtrTests (conversions to row pointers).

**PR 2: arrays of arrays of structures and unions as objects.**

* `Slice.QualType.compObject?` admits an array of a positive, fixed
  number of `compObject?`s, to any depth, with the slice's qualifiers on
  every array (`struct S a[2][3]`, `union U a[2][3][4]`), and gives the
  entry and the number of structures or unions in all dimensions (`(c,
  6)` for `struct S [2][3]`, whose layout is that of `struct S [6]`, C17
  6.2.5p20), as `QualType.object?` gives the scalar elements of an array
  of arrays of scalars. One reader uses the count, `checkCompObj` (the
  entry's alignment, or 16 for an array of 16 bytes or more in all, the
  frontend's for a global array and `C.localAlign`'s for a local one);
  the others use only whether the type is one: `checkObjTy` (so the
  designators `a`, `a[i]` and `*p` of a `struct S (*p)[2][3]` are in),
  `compInitStepNV`, `checkConv`'s decay and `Typed.vlaBoundExpr` (behind
  the VLA holdback).
* `Slice.checkConv`'s decay of an array of structures or unions has a
  third branch: an array of arrays decays to a pointer to its row,
  `QualType.elem?` of its element (`struct S [2][3]` to `struct S
  (*)[3]`, C17 6.3.2.1p3), as an array of arrays of scalars does; the
  branch to `struct S *` now asks a one-dimensional array, so `struct S
  [2][3]` does not decay to `struct S *`. An array of `va_list` objects
  (`va_list aps[2]`, `struct __va_list_tag [2][1]`) is an object, but its
  evaluated decay is to a pointer to a `va_list` object, which stays
  refused (`slice.va-list-ptr`, PR 1), as taking such a pointer directly
  is, so no `va_list` in it can be passed to the varargs builtins;
  `sizeof aps[1]` (no evaluated decay, C17 6.5.3.4p2) and a structure
  holding a `va_list` by value, in rows and assigned whole, are ordinary
  storage.
* Initialisers: a static one is the frontend's flattened data, as for
  any static object; an automatic one stays refused by its rows
  (`Slice.rowsOnPath`, `slice.init`), as for arrays of arrays of scalars.
  An automatic one without an initialiser has two behaviours in the
  semantics, as `struct S a[2]` has: `Step.initAgg` zeroes it, the path
  the compiler takes, and `Step.initIndet` leaves its bytes as they are
  (docs/C-SEMANTICS.md, *Automatic arrays of arrays of structures without
  an initialiser*, `c17-18`, more defined than C17 and forbidding no
  optimisation).
* The semantics and the lowering are unchanged (`C.objSize`,
  `C.objAlign`, `holdsComp` and `Step.initAgg` are at any depth). The
  proofs follow through `ElemFacts`' inversion of `compObject?`
  (`compObject_cases`) and its size (`compObject_objSize`), volatility
  and held structure.

Decision 72: no new departure. The rows of an array of arrays of
structures are bounded by the whole object (c17-17) and their decay asks
no bytes (c17-160), as for arrays of arrays of scalars; the zeroing of
an automatic one without an initialiser is c17-18's, more defined. With
PR 2, `&*p` and `&p[0]` of a `struct S (*p)[2][3]` (PR 1's settled
completeness limit) are in. WinQuake's `r_aclip.c` and `r_draw.c` compile.
#1233 (arrays of unknown size of structures, `extern struct S a[];`) is
a separate item.

Tests: MultidimTests `comp_rows` (the objects and their decay),
`multidim_programs` (WinQuake's two patterns, `*p`, `&*p` and `&p[0]`,
a member's rows, a static initialiser, a union case) and
`multidim_outside` (an automatic initialiser, volatile and packed rows,
an array of `va_list` objects).
