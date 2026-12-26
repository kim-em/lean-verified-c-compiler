/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontend.Ast.Program
import VerifiedCCSpec.C.Step
import VerifiedCCSpec.Frontend.StmtExpr
import VerifiedCCSpec.Frontend.MemberRoots

/-!
# Frontend intake: the first slice

The first language slice (PLAN.md, milestone 3) is `int`, pointers,
functions, `if`/`while`, globals and calls to external functions;
milestone 4 adds `do`, `for`, `switch`, `break` and `continue`. This
module decides whether an elaborated translation unit of
`lean-c-frontend` (`LeanCFrontend.Ast.Program`, `docs/AST.md` of that
repository) lies in the slice, and otherwise says precisely why not.

The adapter is kept thin on purpose: the frontend's AST is not yet stable,
so this module only inspects it and builds nothing of its own beyond the
slice's types (`Ty`). `check` is a total, structurally recursive function,
and `InSlice` is its decidable predicate: it is one of the named source
predicates of the totality theorem (PLAN.md, *The correctness theorems*),
and it can be checked independently of the compiler.

## The slice

The intake is cumulative (docs/design/SLICES.md): this predicate is the
first slice of milestone 3 widened by each language slice of milestone 4
in place, so that the main theorems keep one intake. The slices so far:
the first slice (milestone 3), *all the integer types* and the first
step of *structures and unions* (milestone 4: layout and member access,
docs/design/SLICES.md). The bullets up to *Decision 72* describe the
integer slice, `checkAt false`; the last bullet gives what the floats
slice adds, and `check`, the shipped intake, is `checkAt true`.

* **Types.** The integer types `_Bool`, `char`, `signed char`, `unsigned char`,
  `short`, `unsigned short`, `int`, `unsigned int`, `long`, `unsigned
  long`, `long long` and `unsigned long long` (`intKindOk`, with the LP64
  sizes of the frontend's `Target.x86_64_linux`), and pointers to slice
  types (`int *`, `char **`, ...), qualified by `const` and `restrict` or
  not, at any level (`sliceQuals`), but not `volatile`. Objects (globals and locals) may also be
  arrays of a fixed, positive number of elements of a slice type, as in
  the shared two-unit fixture's `int table[4]`, and, since aggregates PR
  C, arrays of such arrays, to any depth (`int m[2][3]`,
  `QualType.object?`); pointers may point to those arrays (`Ty.arr`:
  `int (*)[3]`, the type `m` decays to, `QualType.elem?`). Since #869,
  with or without the floats flag, objects may be arrays, to any depth,
  of `float` and `double`, and pointers may point to those and to
  `float` and `double` (`Ty.flt`, never a value's
  type: `QualType.slice?` gives no floating type), as storage and
  addresses; their floating values, and a floating element's
  designator, need the flag. A structure's or a union's floating array
  member is initialised by stores at its elements' offsets (an
  automatic initialisation through an array of arrays is refused for
  every element type, `rowsOnPath`) and, with the flag, subscripted.
  Objects may also be structures and unions, and fixed, positive arrays
  of them at any depth (`QualType.compObject?`; arrays of arrays since
  the arrays-of-structures unblocker's PR 2), complete, of positive size, not
  packed and without a flexible array member (`compOk`), with their
  table entry's alignment (or 16, at most: `checkCompObj`), and pointers
  may point to structures and unions (`Ty.comp`), since the
  arrays-of-structures unblocker to arrays (of arrays) of them
  (`Ty.arr (Ty.comp c) n`, `QualType.elem?`; not to a `va_list` object,
  `slice.va-list-ptr`, nor in a unit whose table holds a structure
  shaped as the built-in `va_list` one at another entry,
  `slice.va-list-entry`, `checkVaTag`), and to `void`
  (`Ty.void`: `void *` and `const void *`, qualified as the others are).
  Function types are prototyped (but for a function the unit
  defines, of any linkage, whose parameters the default argument promotions leave
  unchanged, called directly when called without a prototype:
  `checkFunction`, `unprotoCallOk`), take
  slice types and return a slice type or `void`; they may be variadic, and a variadic function may be
  declared, called and defined (`checkFunction`; the varargs builtins stay
  refused, `checkExpr`). Nothing else: not `__int128`
  or `unsigned __int128`, no
  pointer to `volatile void`, no
  structure or union parameters or results, no enums, floating values
  or scalar objects (without the flag),
  no function pointers but those of `Ty.fn` (fn-ptr F3a: prototyped,
  variadic too since fn-ptr F3d, with integer, pointer and function-pointer signatures,
  and since fn-ptr F3c `float` and `double` parts, which only a call at
  the floats flag passes or returns, as
  parameters, results and members since fn-ptr F3b-i (a member reached
  through an object pointer is an F3a object load or store: by a
  first-member conversion, C17 6.7.2.1p15 (p16 for a union), held in an
  `F *` or applied inline to a pointer read from an object or returned
  by a call (`(*(F *)s)(41)`, `goodPun`), or by a byte offset held in an
  `F *` (`F *q = (F *)(b + 8); *q = inc;`; inline, `*(F *)(b + 8)` is
  `slice.pun`)), and with pointers to structures and unions in their
  signatures since fn-ptr F3b-ii, the entries a call through a
  converted pointer could confuse kept out by `slice.fnptr-twin`), no complex or atomic types, no variable length
  arrays or variably modified types, no bit-field width types, and no
  `volatile` or alignment (an aligned typedef, `Quals.align`); no
  structure or union with a `const` member (`memberOk`).
* **Globals.** Objects of slice object type with their natural alignment, any
  linkage and definition status, without thread storage, not a common
  definition of a `const` type (`slice.const-common`; other common
  definitions are admitted), and without symbol attributes (`section`, `alias`, `weak`,
  `used`) but a visibility, the default or hidden (`protected` and
  `internal` are outside). An initialiser's folding evaluated no floating
  operation whose result C does not fix (`GlobalInit.freeFloat`), and
  gives no element of a flexible array member (`GlobalInit.flexCount`, a
  GNU extension). Their
  flattened initialisers consist of zero runs, 1-, 2-, 4- and 8-byte integers and
  addresses. The flattened items alone are the initial bytes: the scalar
  types have no padding, and the padding of a structure or union is zero
  in them (docs/C-SEMANTICS.md, *Structures and unions*). A 16-byte
  integer flattens to two 8-byte items; it is rejected by its type.
* **Functions.** Declared or defined with a slice function type, without
  symbol attributes other than a `default` or `hidden` visibility alone
  (`checkAttrs`);
  `_Noreturn` (or GNU `noreturn`) only on a function
  whose C name is its symbol, neither being `main`, and whose symbol no
  other C name of the unit shares (`checkNoreturn`). A definition is external or
  internal (not an inline definition only, which emits no symbol), not in
  the K&R style unless it is declared without a prototype (of any linkage),
  without GNU `aligned(N)` on any of its declarations (the
  slice does not place code at a requested alignment), and its parameters
  and locals have slice types and their natural alignment, and none is an
  explicit register variable. No file-scope `asm`; a file-scope `#pragma`
  has no effect on the unit's code and is ignored (with floats, a
  file-scope `#pragma STDC FENV_ACCESS` is refused, below).
* **Statements.** Expression statements, initialisations of locals
  (stores, zero initialisation and string steps, an array initialised
  from a literal's code units, `strArrOk`; of the whole object or of a subobject,
  an array element or a member at any depth, not a bit-field, on no path
  through an array of arrays, the object itself or inside a structure
  member, so no row of `char m[2][4]` from a literal and no automatic
  `int a[2][3] = {{1}}`: `rowsOnPath`; not a GNU range designator of more than one
  element whose value has side effects or reads an object, by the
  frontend's syntactic test (over the operands its traversal keeps: both
  arms of a conditional, not a fixed-size `sizeof` operand), which it
  holds in a `__range.N` temporary, nor one whose replicated
  value computes with floating values or has an integer-to-pointer or
  pointer-to-integer conversion (`.intToPointer`, `.pointerToInt`; a null
  pointer constant `0` and a `_Bool` conversion are accepted), with no
  temporary:
  see `checkLocal` and `checkReplicated`;
  nor one whose designators put it out of layout order when a value has
  a side effect or reads an object, nor one with an integer-to-pointer
  conversion in a value and another value that may read an object or have
  a side effect, nor one with a value naming the object that may read or
  modify an object beyond what `compSelfUseAt?` and `selfReadAt?` allow
  (`int a[2] = {1, a[0]};`, in layout order and with no zero step), nor
  one with such a value naming the object beside a zero or string step
  (`int a[3] = {1, (a[0] = 9, 2)};`, whose `a[2]` gets a zero step): see
  `checkInitOrder`),
  blocks, `if`,
  `while`, `do`, `for` (its clause-1 declaration is a block around it, in
  the frontend's AST), `switch` with its `case` (also GNU ranges) and
  `default` labels, where no label is past the initialisation of an
  object in whose scope it is (`casePastInit`), `break`, `continue`,
  `return` (not of a `void` expression), the null statement, labels and `goto` (`checkGotos`: its
  label is defined, the jump enters no object's scope past its
  initialisation, a jump back stays out of no block with an object
  declared without an initialiser, and does not run the initialisation
  of a structure, union or array again, `gotoProblems`).
* **Expressions.** Locals and globals; integer constants of the slice's
  integer types (with any suffix), and `sizeof` and `_Alignof` of a type
  (`sizeofType`, `alignofType`, unmarked: a node marked `erasedVM` is
  refused, `slice.vla`), which the frontend folds to an `unsigned long`
  constant; lvalue
  conversion, array-to-pointer decay, null pointer constants, `(void)`
  casts, conversions between integer types other than to `_Bool` (the
  integer promotions, the usual arithmetic conversions, conversion as if
  by assignment and casts, C17 6.3.1), conversion of an integer or a
  pointer to `_Bool` (`toBool`, 6.3.1.2) and conversions
  between pointer types of the slice, `void *` included, implicit or cast
  (`ptrToPtrConv`, 6.3.2.3p1, p7, the type check; `checkCondArms`
  restricts which accesses through them are in); the integer operators in a promoted
  type, signed or unsigned, of 32 or 64 bits (all arithmetic,
  bitwise and shift operators, negation, `~`, `!`, comparisons), pointer
  comparison, pointer plus or minus an integer (scaled by the element
  size), pointer subtraction (C17 6.5.6p9, of type `ptrdiff_t`),
  `&&`, `||`, `?:`, the
  comma operator (its left operand an rvalue, as an expression statement
  and a `for` loop's third clause are: `checkDiscarded`), `*` and `&`, simple and compound
  assignment (converting as C17 6.5.16.2p3 does, `compoundConvOk`), `++` and
  `--` on integers other than `_Bool` and on pointers; `.` and `->` of a member that is no
  bit-field (`checkMember`); string literals, as lvalues (their
  objects checked by `checkStrings`); calls through a pointer to a
  function type of the slice (fn-ptr F3a, `checkCallee`); and direct calls of a named function
  (the callee is the decayed designator of a function the unit declares),
  a variadic one included, whose trailing arguments are of the slice's
  scalar types after the default argument promotions, function pointers
  included since fn-ptr F3b-i (C17 6.5.2.2p7;
  `defaultArgPromotion` between integer types is in `checkConv`);
  the byte swap (of its operand's type, `checkBuiltinTy`) and bit-count builtins, `__builtin_unreachable`,
  `__builtin_trap`, and the overflow-checking builtins
  `__builtin_add_overflow`, `__builtin_sub_overflow` and
  `__builtin_mul_overflow`; and structure assignment `l = r`
  (`aggAssignShape`), where its value is discarded, in its place (the
  whole full expression, or on a path from its root through successive
  comma operands and casts to `void`, a comma whose right operand is a
  structure assignment having the structure's type and so being refused
  by its type, `(0, x = y)` and `(void)(0, x = y)`, with operands of
  the elaborated node forms `ExprNode.noEffect` allows: no store, call
  (whatever its body does), builtin (even a pure one) or `volatile` read,
  `__builtin_expect` and `__builtin_constant_p` being elaborated away
  before, #358; `checkAggPlaced`), of a structure
  of 1 to `maxCopySize` bytes whose members at any
  depth are only of integer, pointer, `float`, `double`, enumerated
  (with a kind of the slice, `enumSliceKind?`, since ENUMS.md E4),
  nonempty array or such structure
  types, none a bit-field or volatile (`copyOk`), from the lvalue
  conversion of a designator of the same type.
  Not: another assignment or lvalue conversion of a structure or union
  (a copy: a structure's value used, passed, returned or initialising an
  object), floating or compound literals, bit-fields, a pointer-to-integer
  conversion retained in a static initializer (`checkStaticInit`; the
  conversions between pointers and integers are in since #440 PR 3b,
  `ptrToIntConv`, `intToPtrConv`),
  arithmetic on `void *` and subtraction of `void *` operands
  (`checkNoVoidArith`, a GNU extension), pointer subtraction of an
  element size of `2 ^ 63` or more (`ptrDiffScaleOk`), pointer
  arithmetic or subtraction on a pointer whose immediate pointee is a
  structure or union outside the slice's layouts, or an array (of
  arrays) of them (`checkPtrComp`),
  compound assignment or `++`/`--` of a `_Bool` (whose conversion back
  is to `_Bool`, not by `convInt` truncation; a later step), the other
  builtins, `va_arg`, statement expressions, complex constants,
  `__real__` and `__imag__`, atomic operations (with the calls of the
  generic `libatomic` helpers that the frontend's lowering of one
  generates, `generated`), `sizeof` of a variable
  length array, arithmetic on pointers to one, a cast of a function
  pointer to its own type (an object pointer's is admitted since #808,
  `identityPtrCast`), and a floating operation in the scope of
  `#pragma STDC FENV_ACCESS ON` (its `fenvAccess` flag, also a
  parameter's conversion at entry). No `asm` statements, `#pragma`s in a
  function body, or the variable length array statements (`vlaBound`,
  `vlaAlloc`, `vlaFree`, `vlaExit`, `vmDecl`, `vmStatic`).

* **Decision 72.** Programs on which the semantics is less defined
  than C17 are kept out, apart from the open cases docs/C-SEMANTICS.md
  lists, by this check together with the driver's frontend profile
  (`Driver/Frontend.lean`, `frontendProfile`), which refuses some
  sources before they are elaborated to a tree this check accepts (a
  folded `__atomic_is_lock_free` drops a call argument's evaluation); for
  a client of the tree alone, those cases stay open (`checkD72`;
  docs/C-SEMANTICS.md, *The decision-72 refusals*, *Not yet kept out*):
  - `slice.union-addr`: the address of a union's member or a subobject
    of one, unless dereferenced directly (under pointer arithmetic, only
    an array's elements, also through `&*`; not through a conditional);
  - `slice.union-unseq`: a full expression writing through a union
    member, not at its root, with union member accesses that select at
    least two distinct `(composite, member index)` pairs; or with a
    union member access whose union is not rooted (`C.rootedLv`), a
    dereference, a write not at its root through a union member or a
    dereference, and a character, `_Bool` or one-byte enumerated access
    through either;
  - `slice.builtin-rmw`: a callee-like builtin with a read-modify-write,
    not at the root, that it may reach;
  - `slice.call-order`: a write not at the root with another access
    unsequenced with it that may be to the same object, and a call or
    builtin whose body may run between them (conservatively: some
    sequenced pairs are counted too); also any call with a write not at the root once two
    summaries being merged (at every merge: a nested operator's operands
    and its own access, a call's arguments joined in turn; the root's
    store and read are kept apart and do not count) have more than 64
    distinct accesses or 64 such writes between them (counted before
    their sets are merged, so conservatively).
  - `slice.va-arg-comp`: a `va_arg` type naming a structure or union
    (`CType.namesComp`), which `C.VaArgOK` compares with the argument's
    across units by `C.CompMatch`'s layout (`checkVaUses`);
  - `slice.fnptr-twin`: a type, of an expression (not a direct call's
    callee) or of an object, parameter or signature the unit defines or
    uses, holding a function type that names a structure or union with a
    twin in the unit (`compTwin`: one tag and kind, or untagged
    with one layout and member names), which a call through a converted
    pointer could confuse (`checkTwins`).

* **The floats slice, behind a flag** (`checkAt true`, floats PR 3b-1;
  docs/design/FLOATS.md). Also the floating scalars: `float` and
  `double` objects (since #870 with the slice's qualifiers, `sliceQuals`:
  `const` or not, never `volatile`), parameters and results, floating constants, their
  arithmetic, comparisons, negation, truth values and conversions (to and
  from the integer types, to `_Bool` by the truth value, and between the
  formats), assignment, compound assignment and `++`/`--` at a
  floating computation type, and the element reads and writes of the
  floating arrays below. Not: qualified ones, the floating builtins, a file-scope
  `#pragma STDC FENV_ACCESS` (`fenvPragmas`). A structure assignment the
  slice admits copies a fixed, nonempty array member of `float` or
  `double` whole, whatever the flag (`copyTyOk`, since #949; not of
  `long double`). `check`, the intake of the
  language the compiler accepts, is `checkAt true`: floats are in it
  since #692's S3b.

Only what the unit defines, and the declarations it uses, must be in the
slice: an unused declaration from a header (`printf`, say) is ignored, and
so is an unused definition with internal linkage from a system header
(`prune`, *Unused header definitions*).
-/

namespace VerifiedCC.Frontend.Slice

open LeanCFrontend LeanCFrontend.Ast

/-! ## Diagnostics -/

/-- Why a translation unit is outside the slice. `id` is a stable
identifier (tests match it, never the text). -/
structure Rejection where
  id : String
  message : String
  loc : Option SrcPos := none
  deriving Repr, BEq, DecidableEq

/-- `file:line:col: error: message [id]`, the frontend's format. -/
def Rejection.render (r : Rejection) : String :=
  let at_ := match r.loc with
    | some p => toString p ++ ": "
    | none => ""
  s!"{at_}error: {r.message} [{r.id}]"

/-- The result of checking part of a program: rejections, and the global
symbols it refers to (whose declarations must then be in the slice too). -/
structure Result where
  rejections : Array Rejection := #[]
  refs : Array String := #[]

instance : Append Result := ⟨fun a b => ⟨a.rejections ++ b.rejections, a.refs ++ b.refs⟩⟩

def ok : Result := {}

def reject (id : String) (loc : SrcPos) (msg : String) : Result :=
  { rejections := #[{ id, message := msg, loc := some loc }] }

def refer (sym : String) : Result := { refs := #[sym] }

/-! ## Types -/

/-- The integer types of the slice (milestone 4, *all the integer
types*): every standard integer type of C17 6.2.5p4–p6, `_Bool`
included, and `char` (6.2.5p15), with their LP64 sizes
(docs/PROFILE.md, *Data model*). Not the extended types `__int128` and
`unsigned __int128`, nor GCC's types of bit-field widths (`IntKind.bits`). A `_Bool` holds 0 or 1 (6.2.5p2); loading one whose
byte is another is undefined (6.2.6.1p5, the semantics' `.bool` chunk),
and a conversion to it is `toBool` (6.3.1.2), never a truncation
(`intToIntConv`). -/
def intKindOk : IntKind → Bool
  | .int128 | .uint128 | .bits .. => false
  | _ => true

mutual
/-- The slice's object types: the integer types of `intKindOk`, and
pointers to slice types, to structures and unions and to `void`. `comp c`, the
structure or union at entry `c` of the unit's composite table, of any
qualifiers of the slice (`sliceQuals`),
is only ever the type a pointer points to or the element of an `arr` (`CType.slice?` gives no
structure or union type: a structure or union is no scalar, and its
objects are `QualType.compObject?`). So is `void`, of any qualifiers of
the slice: `ptr void` is `void *` or `const void *` (C17 6.2.5p28), whose
conversions to and from every pointer to an object type of the slice
pass the type check (`checkConv`, 6.3.2.3p1; not to or from a pointer to a function, which the slice refuses
by type, whatever the value: C17 defines a cast of a null pointer alone,
6.3.2.3p4, 6.5.4, an implicit one violating 6.5.16.1p1, and of any other
value it is no C17 conversion, J.5.7's extension). `void` is an
incomplete object type that cannot be completed (6.2.5p19): the slice has
no objects, values or lvalues of type `void`, and `CType.slice?` never
gives it. -/
inductive Ty where
  | int (k : IntKind)
  | ptr (t : Ty)
  | comp (c : Nat)
  -- `void *` (the void-pointer slice): `void` as a pointer's target only.
  | void
  /-- A function type, as a pointer's target only (fn-ptr F3a): a
  prototyped function type (C17 6.7.6.3; since fn-ptr F3d a variadic one
  too, its `params` ending in `TyList.va`) returning `ret`
  (`.void` for a `void` result) and taking `params`, or, since fn-ptr
  F3e, a function type without a prototype (6.7.6.3p14, `T ()`, which
  lists no parameter types) returning `ret`, as `fn ret nil`: the slice
  type forgets whether a function type has a prototype, as it forgets
  qualifiers (`void (*)()` and `void (*)(void)` are compatible,
  6.7.6.3p15, and converting one to the other changes no value); a call
  is checked for compatibility (C17 6.5.2.2p9) at the frontend's
  function type `fty`, and its argument list typed and lowered at
  `callType fty args` (for a type without a prototype, the arguments'
  types), never at its `Ty`. Each parameter, as the result, is an integer
  type or a pointer, at any depth through pointers and arrays of fixed
  lengths (`int (*)[3]`), to an integer type, `float` or `double` with
  the slice's pointee qualifiers (`Ty.flt`, `sliceQuals`, #869, #870: `double *(*)(double *)`), `void`, a structure or union (fn-ptr
  F3b-ii: `void (*)(struct point *)`; the unit's structure and union
  entries that a call through a converted pointer could confuse are kept
  out by `slice.fnptr-twin`, `checkD72`) or a function type of the
  slice; or, since fn-ptr F3c, `float` or `double` itself (`Ty.flt`,
  `sigPart?`: `float (*)(float)`), whose values a call through it passes
  and returns only with the floats slice's flag (`checkCallee`). The slice has no objects, values or lvalues of a
  function type: `ptr (fn ..)` is a pointer to a function (a null one,
  6.3.2.3p3, one received as a parameter or a result, or one read from an
  object among its values), and a pointer to a named function is formed
  by the decay of its designator (6.3.2.1p4) or by `&f` (6.5.3.2p3); a
  function designator is only a callee, such a decay's operand or the
  operand of `&` (`checkCallee`, `checkFnDesignator`, `checkNode`). -/
  | fn (ret : Ty) (params : TyList)
  -- Arrays of arrays (aggregates PR C): an array of `n` elements of `t`
  -- (`QualType.elem?`), as a pointer's target only (`int (*)[3]`, the
  -- type `int a[2][3]` decays to), never a value's type; since the
  -- arrays-of-structures unblocker `t` may be a structure or union
  -- (`comp c`: `struct S (*)[8]`).
  | arr (t : Ty) (n : Nat)
  -- `float` or `double` (#869), with the slice's qualifiers (`sliceQuals`,
  -- since #870, which it forgets): as a
  -- pointer's target (`double *`), an array's element (`double a[4]`,
  -- `QualType.object?`) or, since fn-ptr F3c, a parameter or result of a
  -- function type (`Ty.fn`, `sigPart?`) only, never a value's type. The
  -- type of a floating scalar expression is `QualType.flt?`'s, and
  -- `CType.slice?` never gives a bare `flt`.
  | flt (k : FloatKind)
  -- An array whose length is known only at run time (a variable length
  -- array, `[n]`, or its unspecified view, `[*]`; the bound erased, C17
  -- 6.7.6.2p4, p6), of elements `t`: as a pointer's target (`int (*)[n]`)
  -- or an array's element only, never a value's type. Only the variably
  -- modified views give it (`QualType.vmSlice?`, `QualType.vlaObject?`,
  -- `QualType.liftedSlice?`), never `QualType.slice?`, and the intake
  -- refuses every type that has one (`slice.vla`) until the VLA lift
  -- (docs/design/VLA.md, section 3.1, *Types*).
  | vla (t : Ty)
  deriving DecidableEq, Repr

/-- The parameter types of a function type of the slice (`Ty.fn`), a
list of its own so that `Ty` derives its equality. It ends in `nil`, or,
for a variadic function type (since fn-ptr F3d), in `va`, its `, ...`
(C17 6.7.6.3p9): `int (*)(char *, ...)` is `fn (.int .int) (cons (ptr
(.int .char)) va)`, so a variadic function type and a non-variadic one
are different types of the slice, as they are not compatible
(6.7.6.3p15). `TyList` is the type of parameter lists only. -/
inductive TyList where
  | nil
  | cons (t : Ty) (ts : TyList)
  | va
  deriving DecidableEq, Repr
end

/-- The parameter list `ts` with a `, ...` after it (fn-ptr F3d): its
`nil` replaced by `va`. -/
def TyList.vaEnd : TyList → TyList
  | .nil => .va
  | .cons t ts => .cons t ts.vaEnd
  | .va => .va

/-- A pointer to a function type (`Ty.fn`). -/
def Ty.isFnPtr : Ty → Bool
  | .ptr (.fn _ _) => true
  | _ => false

/-- Size, and alignment, in bytes on x86-64 (the frontend's
`Target.x86_64_linux.intLayout`, never recomputed). A structure or union
is never a scalar of the slice (`comp` is only a pointer's target or an `arr`'s element), so
its entry here is a placeholder, and so are `void`'s and an array's
(`arr`, also only a pointer's target).
An `arr`'s value is never read: the readers of `Ty.size` are
`checkAlign` (of `QualType.object?`'s element, a slice type or, since
#869, `flt`, whose size is its type's) and
`accessSize` (of `QualType.sliceV?`, never an `arr`: `Lower.sliceAt_ne_arr`), nor is `QualType.slice?`
(`VerifiedCC.Proof.Lower.slice_ne_arr`, which the proofs use). Strides
and `sizeof` are the frontend's, in its nodes (`ptrAdd`, `ptrDiff`,
`sizeofType`). -/
def Ty.size : Ty → Nat
  | .int k => (Target.x86_64_linux.intLayout k).size
  | .ptr _ => 8
  | .comp _ => 1
  -- A placeholder, as for `comp`: `void` has no size (C17 6.2.5p19).
  | .void => 1
  -- A placeholder too: a function type has no size (6.5.3.4p1).
  | .fn _ _ => 1
  -- A placeholder, as for `comp`: an array is only a pointer's target
  -- (its size is `C.objSize`'s, which nothing here reads).
  | .arr _ _ => 1
  -- Read by `checkAlign`, for an array of a floating type (`object?`).
  | .flt k => (Target.x86_64_linux.floatLayout k).size
  -- A placeholder, as for `arr`: its size is a run-time value.
  | .vla _ => 1

def IntKind.show : IntKind → String
  | .bool => "_Bool" | .char => "char" | .schar => "signed char" | .uchar => "unsigned char"
  | .short => "short" | .ushort => "unsigned short" | .int => "int" | .uint => "unsigned int"
  | .long => "long" | .ulong => "unsigned long" | .llong => "long long"
  | .ullong => "unsigned long long" | .int128 => "__int128" | .uint128 => "unsigned __int128"
  | .bits s w => s!"{if s then "" else "unsigned "}{w}-bit integer (of a bit-field)"

def Quals.show (q : Quals) : String :=
  (if q.const then "const " else "") ++ (if q.volatile then "volatile " else "") ++
    (if q.restrict then "restrict " else "") ++
    (if q.align == 0 then "" else s!"aligned({q.align}) ") ++ (if q.mayAlias then "may_alias " else "")

/-- No qualifier, no alignment of an aligned typedef (`Quals.align`,
GNU `__attribute__((aligned(N)))` on a typedef or at a pointer
declarator) and no GNU `may_alias` (`Quals.mayAlias`, `checkMayAlias`):
`void` is unqualified (`isVoidTy`). -/
def plainQuals (q : Quals) : Bool := q.isNone && q.align == 0 && !q.mayAlias

/-- The qualifiers of the slice's types (milestone 4, *Qualifiers*,
docs/design/SLICES.md): `const` and `restrict`, but not `volatile`, no
alignment of an aligned typedef, and no GNU `may_alias` (`Quals.mayAlias`,
refused with its own class by `checkMayAlias`). A slice type (`Ty`) does not record
them: `const` changes no value, size, alignment or access of an object
(C17 6.2.5p26: the qualified and unqualified versions of a type have the
same representation and alignment), only whether it may be modified,
which the semantics reads from the block's declared type
(`Block.ConstAt`: a modification is undefined, 6.7.3p6); `restrict` the
semantics ignores (docs/C-SEMANTICS.md: its violations are undefined,
6.7.3.1p4). -/
def sliceQuals (q : Quals) : Bool := !q.volatile && q.align == 0 && !q.mayAlias

/-- The floating type of the floats slice that `q` is: `float` or `double`
with the slice's qualifiers (`sliceQuals`, since #870: `const double` is
`double`'s kind, as `const int` is `int`'s slice type; C17 6.2.5p26, the
same representation and alignment; a modification of a `const` object
is undefined, 6.7.3p6, read by the semantics from the block's declared
type, `Block.ConstAt`). Not `long double` (PLAN.md, *Not supported*), whose values
this intake refuses (it has no slice type), though the pinned frontend
elaborates them. -/
def QualType.flt? : QualType → Option FloatKind
  | .mk (.float .float) q _ => if sliceQuals q then some .float else none
  | .mk (.float .double) q _ => if sliceQuals q then some .double else none
  | _ => none

mutual
/-- The type is or holds, through pointers, arrays, atomics and the
parameters and results of function types (not through structure or
union members), an enumerated type: `enum E`, `enum E *`, `enum E [2]`,
`void (**)(enum E)` (`enumPtrCompat`, `checkRedeclShape`). -/
def CType.enumHeld : CType → Bool
  | .enum _ => true
  | .pointer (.mk t _ _) => CType.enumHeld t
  | .array (.mk t _ _) _ => CType.enumHeld t
  | .atomic t _ _ => CType.enumHeld t
  | .function f => FunType.enumHeld f
  | _ => false
  termination_by structural t => t

def FunType.enumHeld : FunType → Bool
  | .mk (.mk r _ _) ps _ _ => CType.enumHeld r || paramsEnumHeld ps
  termination_by structural f => f

def paramsEnumHeld : List QualType → Bool
  | [] => false
  | .mk t _ _ :: qs => CType.enumHeld t || paramsEnumHeld qs
  termination_by structural qs => qs
end

/-- A parameter or result type of a function type of the slice
(`Ty.fn`), as the slice type `t?` of `q` (`QualType.slice? q`) gives
it: that type or, since fn-ptr F3c, `float` or `double` with the
slice's qualifiers (`QualType.flt?`), as `Ty.flt`: `float (*)(float)`.
A floating value is never a `Ty` (`QualType.slice?` has none); the
function type records the class of what its calls pass and return,
which a call through it checks at the floats slice's flag
(`checkCallee`, `checkFunType`). Since docs/design/ENUMS.md E3-ii an
enumerated type of the slice (`enumSliceKind?`) is one, and so is a type
holding one through pointers and arrays (`enum E *`): the typing's
callee check compares function types at the unit's enum table
(`Typed.calleeCompat`, `C.funCompatIn` at `C.EnumCmp.within`), where
`enum E` and its compatible integer type are compatible (C17
6.7.2.2p4). -/
def sigPart? (q : QualType) (t? : Option Ty) : Option Ty :=
  match t? with
  | some t => some t
  | none => (QualType.flt? q).map .flt

/-- The result of a function type of the slice (`Ty.fn`), of slice type
`t?` (`sigPart? r (QualType.slice? r)`): `void`, unqualified, or a slice type (a
pointer to a function included, fn-ptr F3b-i, and to a structure or
union, F3b-ii), or `float` or `double` (`Ty.flt`, fn-ptr F3c). -/
def fnRet? (r : QualType) (t? : Option Ty) : Option Ty :=
  match r, t? with
  | .mk .void q _, _ => if plainQuals q then some .void else none
  | _, t? => t?

/-- The entry of the frontend's built-in `va_list` structure, `struct
__va_list_tag`, in a unit's composite table: entry 0, where the frontend
creates it before any declaration (`LeanCFrontend.Elab.initState`;
`C.isVaListParam` asks both the index and the tag). A `va_list` object
is an array of one such structure (psABI §3.5.7), so a pointer to it
(`&ap`, `va_list *`) is a pointer to an array of entry 0, which the
slice refuses (`QualType.elem?`, `slice.va-list-ptr`): the semantics of
a `va_list` object reached through such a pointer is a later varargs
item. A table that holds the built-in at another entry (a decoded AST
whose table was renumbered) is refused whole (`checkVaTag`,
`slice.va-list-entry`), so no built-in structure escapes the index
test; a unit whose entry 0 is another structure only loses its pointers
to arrays of it (a completeness limit). -/
def vaEntry (c : Nat) : Bool := c == 0

/-- The type is or holds, through pointers and arrays, a pointer to an
array (of arrays) of the built-in `va_list` structure (`vaEntry`): `&ap`
and `va_list *` (`struct __va_list_tag (*)[1]`), for the messages of
`typeReject` (`slice.va-list-ptr`). -/
def CType.vaRowPtr : CType → Bool
  | .pointer (.mk t _ _) => vaRow t || CType.vaRowPtr t
  | .array (.mk t _ _) _ => CType.vaRowPtr t
  | _ => false
where
  /-- An array, to any depth, of the built-in `va_list` structure. -/
  vaRow : CType → Bool
    | .array (.mk (.composite c) _ _) _ => vaEntry c
    | .array (.mk t _ _) _ => vaRow t
    | _ => false

mutual
/-- A type, spelt for diagnostics (in the order the parts are read, so
`int *const` is `const pointer to int`). An enumerated type is spelt by
its tag in the unit's table `es` (`enum light`; docs/design/ENUMS.md
E3-i), "an anonymous enumerated type" without one, and "an enumerated
type" when the table has no such entry. -/
def CType.show (es : Array EnumInfo) : CType → String
  | .void => "void"
  | .int k => IntKind.show k
  | .enum e => match es[e]? with
    | some i => match i.tag with
      | some t => "enum " ++ t
      | none => "an anonymous enumerated type"
    | none => "an enumerated type"
  | .float .float => "float"
  | .float .double => "double"
  | .float _ => "long double"
  | .complex .float => "float _Complex"
  | .complex .double => "double _Complex"
  | .complex _ => "long double _Complex"
  | .pointer q => "pointer to " ++ QualType.show es q
  | .array q _ => "array of " ++ QualType.show es q
  | .function _ => "a function type"
  | .composite _ => "a structure or union type"
  | .nullptr => "nullptr_t"
  | .atomic t _ _ => "_Atomic " ++ CType.show es t

def QualType.show (es : Array EnumInfo) : QualType → String
  | .mk t q _ => Quals.show q ++ CType.show es t
end

/-- The integer kind of the slice that a complete enumerated type of the
unit's table `es` is (docs/design/ENUMS.md, E3-i): its compatible type
(`C.enumKind`, C17 6.7.2.2p4) when that is a kind of the slice
(`intKindOk`) other than `_Bool`, the types that have an access
(`C.chunkOf`'s enumerated arm). Since E5a that includes a one-byte one
(a GCC `packed` enum compatible with `unsigned char` or `signed char`).
An incomplete enumerated type, a C23 `enum E : bool` and one with a
bit-precise or 128-bit compatible type have none. Since E3b a GNU enumeration with a constant outside `int`
(against the constraint of C17 6.7.2.2p2) is of the slice when its
compatible type meets the same conditions (not one needing a 128-bit
type): that type is GCC 14's, and so are the types of its constants,
the enumerated type after the closing brace
(`EnumInfo.constantsHaveEnumType`; docs/C-SEMANTICS.md, `c17-845-1`). -/
def enumSliceKind? (es : Array EnumInfo) (e : Nat) : Option IntKind :=
  match VerifiedCC.C.enumKind es e with
  | some k => if intKindOk k && k != .bool then some k else none
  | none => none

mutual
/-- The slice type of a `CType` (without its own qualifiers), if it has one.
A pointer's target is a slice type, a structure or union, `void`, an
`float` or `double` (`Ty.flt`, since #869; with the slice's qualifiers
since #870), or an array of
the slice (`QualType.elem?`: `int (*)[3]`, since aggregates PR C,
`double (*)[3]`, and `struct S (*)[2]`, since the arrays-of-structures
unblocker). -/
def CType.slice? (es : Array EnumInfo) : CType → Option Ty
  | .int k => if intKindOk k then some (.int k) else none
  | .enum e => (enumSliceKind? es e).map .int
  | .pointer (.mk (.composite c) q _) => if sliceQuals q then some (.ptr (.comp c)) else none
  | .pointer (.mk .void q _) => if sliceQuals q then some (.ptr .void) else none
  -- A pointer to a function type of `Ty.fn`: prototyped (since fn-ptr
  -- F3d variadic or not), or without a prototype (fn-ptr F3e: `void
  -- (*)()`, which lists no parameters and is not variadic, as `fn ret
  -- nil`).
  | .pointer (.mk (.function (.mk r ps v p)) q _) =>
    if plainQuals q && (p || (ps.isEmpty && !v)) then
      match fnRet? r (sigPart? r (QualType.slice? es r)), QualType.sliceParams? es ps with
      | some r', some ps' => some (.ptr (.fn r' (if v then ps'.vaEnd else ps')))
      | _, _ => none
    else none
  | .pointer q => (QualType.elem? es q).map .ptr
  | _ => none

/-- The slice type of a qualified type: with the slice's qualifiers
(`sliceQuals`, which it forgets), and a slice type. -/
def QualType.slice? (es : Array EnumInfo) : QualType → Option Ty
  | .mk t q _ => if sliceQuals q then CType.slice? es t else none

/-- The parameters of a function type of the slice (`Ty.fn`): slice
types or, since fn-ptr F3c, `float` or `double` (`sigPart?`),
unqualified (`plainQuals`: the qualifiers of a
parameter are no part of its function type's compatibility, C17
6.7.6.3p15, and the slice keeps them out of the types it compares). -/
def QualType.sliceParams? (es : Array EnumInfo) : List QualType → Option TyList
  | [] => some .nil
  | q :: qs => match sigPart? q (QualType.slice? es q), QualType.sliceParams? es qs with
    | some t, some ts => if plainQuals q.quals then some (.cons t ts) else none
    | _, _ => none

/-- The type of an element of an array of the slice, or of a pointer's
target (aggregates PR C, arrays of arrays): a slice type, or an array,
with the slice's qualifiers, of a positive, fixed number of such
elements (`Ty.arr`; C17 6.7.6.2p3: `int a[2][3]` is an array of two
arrays of three `int`s, to any depth), or since #869 a `float` or
`double` (`Ty.flt`; with the slice's qualifiers since #870), though that is no `QualType.slice?`. Since
the arrays-of-structures unblocker, also an array of a positive, fixed
number of structures or unions (`Ty.arr (Ty.comp c) n`, at any depth
through the arrays around it: `struct S (*)[8]`, the type C17 gives the
decay of `struct S a[2][8]`, an object the slice still refuses), with the slice's qualifiers on the array and on
its element, of any entry but the frontend's built-in `va_list`
structure (`vaEntry`: `&ap` and `va_list *` stay refused,
`slice.va-list-ptr`). A structure or union itself is not an element
type here (`QualType.compObject?` has the objects), nor is an array of
unknown or variable length, or of length 0 (a GNU extension). The
frontend keeps an array's qualifiers on its element type, so `const int
[2][3]` is an array of arrays of `const int`. -/
def QualType.elem? (es : Array EnumInfo) : QualType → Option Ty
  -- An array of structures or unions (the arrays-of-structures
  -- unblocker): `Ty.comp` stays a pointer's target or an array's
  -- element only.
  | .mk (.array (.mk (.composite c) q' _) (.fixed n)) q _ =>
    if sliceQuals q && sliceQuals q' && n > 0 && !vaEntry c then some (.arr (.comp c) n) else none
  | .mk (.array e (.fixed n)) q _ =>
    if sliceQuals q && n > 0 then (QualType.elem? es e).map (.arr · n) else none
  -- `float` and `double`, with the slice's qualifiers (#869, #870;
  -- `QualType.flt?`), so that
  -- `CType.slice?` has `double *` and `object?`'s arrays decay.
  | .mk (.float .float) q _ => if sliceQuals q then some (.flt .float) else none
  | .mk (.float .double) q _ => if sliceQuals q then some (.flt .double) else none
  -- `QualType.slice?`, unfolded (so that the recursion is structural).
  | .mk t q _ => if sliceQuals q then CType.slice? es t else none
end

/-! ### Volatile lvalues (`vol`; volatile part (c), c-2a-iii)

The qualifiers of the slice with the flag `vol`: also `volatile`
(`sliceQualsAt true`), never an alignment or a GNU `may_alias`. With them, `CType.sliceV?`,
`QualType.sliceV?` and `QualType.elemV?` are `CType.slice?`,
`QualType.slice?` and `QualType.elem?` with `volatile` admitted at every
level (a volatile object, a pointer to one, an array of them), the
floating types (`QualType.flt?`) and the pointers to functions (a
volatile one is refused: `Lower.volOk`) excepted. `sliceAt? vol` and
`elemAt? vol` take the one the flag asks: at `vol := false`, `slice?`
and `elem?` themselves (by `rfl`), so that `Slice.check` and the
language the compiler accepts (`Typed.check`, at `vol := false`) are
unchanged. -/

/-- The slice's qualifiers, with `volatile` too when `vol`. -/
def sliceQualsAt (vol : Bool) (q : Quals) : Bool := (vol || !q.volatile) && q.align == 0 && !q.mayAlias

example : sliceQuals = sliceQualsAt false := rfl

/-- Whether `volatile` is admitted on an object of type `t` at `vol :=
true`: on any but a pointer to a function (#1370). -/
def volOkTy : CType → Bool
  | .pointer (.mk (.function _) _ _) => false
  | _ => true

/-- **A volatile object type of the slice** (c-2c): an integer type of the
slice (`intKindOk`) other than `_Bool`, or an array of a fixed, positive
length of such types, to any depth. Each level has the slice's
qualifiers with `volatile` admitted (`sliceQualsAt true`). No pointer and
no `_Bool` (completeness limits: a volatile pointer object assigned a
dangling pointer or read after its pointee died, and a volatile `_Bool`
assigned an indeterminate `_Bool` read through an address, would have no
volatile access in the semantics, `VolAbi`, where C17 allows an execution
that completes it, the value being possibly an unspecified valid one;
docs/C-SEMANTICS.md, *Restrictions of the supported domain*, 2), no
structure or union, and no enumerated, floating, complex or atomic type. Whether the type has a
volatile part is `C.hasVolatile`'s, asked separately (`checkObjTyV`). -/
def volObjTy : QualType → Bool
  | .mk (.array e (.fixed n)) q _ => sliceQualsAt true q && decide (0 < n) && volObjTy e
  | .mk (.int k) q _ => sliceQualsAt true q && intKindOk k && k != .bool
  | _ => false

/-- **A pointer to volatile of the slice** (#1190 (a)): a pointer, with the
slice's qualifiers (not itself volatile), to a volatile object of the
slice (`volObjTy`, with a volatile part), to `volatile void`, or to such
a pointer, at any depth (`volatile int **`). -/
def volPtrTy : QualType → Bool
  | .mk (.pointer (.mk .void pq _)) q _ => sliceQuals q && sliceQualsAt true pq && pq.volatile
  | .mk (.pointer p) q _ => sliceQuals q && (VerifiedCC.C.hasVolatile p && volObjTy p || volPtrTy p)
  | _ => false

mutual
/-- `CType.slice?`, with `volatile` admitted (`sliceQualsAt true`). -/
def CType.sliceV? (es : Array EnumInfo) : CType → Option Ty
  | .int k => if intKindOk k then some (.int k) else none
  | .enum e => (enumSliceKind? es e).map .int
  | .pointer (.mk (.composite c) q _) => if sliceQualsAt true q then some (.ptr (.comp c)) else none
  | .pointer (.mk .void q _) => if sliceQualsAt true q then some (.ptr .void) else none
  -- A pointer to a function (fn-ptr F3a), as `CType.slice?` has it: a
  -- function type has no `volatile` (C17 6.7.3p9), and its signature is
  -- the strict one, but for its pointers to volatile (`volPtrTy`, #1190 (a)).
  | .pointer (.mk (.function (.mk r ps v p)) q _) =>
    if plainQuals q && (p || (ps.isEmpty && !v)) then
      match fnRet? r (sigPart? r (if volPtrTy r then QualType.sliceV? es r else QualType.slice? es r)),
        QualType.sliceParamsV? es ps with
      | some r', some ps' => some (.ptr (.fn r' (if v then ps'.vaEnd else ps')))
      | _, _ => none
    else none
  | .pointer q => (QualType.elemV? es q).map .ptr
  | _ => none

/-- `QualType.slice?`, with `volatile` admitted (`sliceQualsAt true`). -/
def QualType.sliceV? (es : Array EnumInfo) : QualType → Option Ty
  -- `volatile` is not admitted on a pointer to a function: the lowering
  -- makes no volatile access of one (`Lower.volOk`, `C.Chunk.fnPtr`), a
  -- completeness limit of `vol` (#1370).
  | .mk t q _ => if sliceQualsAt (volOkTy t) q then CType.sliceV? es t else none

/-- `QualType.elem?`, with `volatile` admitted (`sliceQualsAt true`),
except on `float` and `double` (`QualType.flt?`'s qualifiers, #1004)
and on the structure or union element of an array of them (`sliceQuals`:
a volatile structure is not a row of the slice at either flag). -/
def QualType.elemV? (es : Array EnumInfo) : QualType → Option Ty
  -- An array of structures or unions, as in `QualType.elem?`, without
  -- `volatile` on the structure (a completeness limit of `vol`).
  | .mk (.array (.mk (.composite c) q' _) (.fixed n)) q _ =>
    if sliceQualsAt true q && sliceQuals q' && n > 0 && !vaEntry c then some (.arr (.comp c) n) else none
  | .mk (.array e (.fixed n)) q _ =>
    if sliceQualsAt true q && n > 0 then (QualType.elemV? es e).map (.arr · n) else none
  | .mk (.float .float) q _ => if sliceQuals q then some (.flt .float) else none
  | .mk (.float .double) q _ => if sliceQuals q then some (.flt .double) else none
  -- Not `volatile` on a pointer to a function, as in `QualType.sliceV?`.
  | .mk t q _ => if sliceQualsAt (volOkTy t) q then CType.sliceV? es t else none

/-- `QualType.sliceParams?`, with the pointers to volatile (`volPtrTy`). -/
def QualType.sliceParamsV? (es : Array EnumInfo) : List QualType → Option TyList
  | [] => some .nil
  | q :: qs => match sigPart? q (if volPtrTy q then QualType.sliceV? es q else QualType.slice? es q),
      QualType.sliceParamsV? es qs with
    | some t, some ts => if plainQuals q.quals then some (.cons t ts) else none
    | _, _ => none
end

/-- The slice type of a qualified type at the flag `vol`: `slice?`, or
with `volatile` admitted, `sliceV?`. -/
abbrev QualType.sliceAt? (es : Array EnumInfo) (vol : Bool) (q : QualType) : Option Ty :=
  match vol with
  | false => QualType.slice? es q
  | true => QualType.sliceV? es q

/-- The element type of `QualType.elem?` at the flag `vol`. -/
abbrev QualType.elemAt? (es : Array EnumInfo) (vol : Bool) (q : QualType) : Option Ty :=
  match vol with
  | false => QualType.elem? es q
  | true => QualType.elemV? es q

example  (es : Array EnumInfo): QualType.slice? es = QualType.sliceAt? es false := rfl
example (es : Array EnumInfo) : QualType.elem? es = QualType.elemAt? es false := rfl

@[simp] theorem QualType.sliceAt?_false (es : Array EnumInfo) (q : QualType) : QualType.sliceAt? es false q = QualType.slice? es q := rfl
@[simp] theorem QualType.sliceAt?_true (es : Array EnumInfo) (q : QualType) : QualType.sliceAt? es true q = QualType.sliceV? es q := rfl
@[simp] theorem QualType.elemAt?_false (es : Array EnumInfo) (q : QualType) : QualType.elemAt? es false q = QualType.elem? es q := rfl

/-! ### Variably modified types (pre-7b-4b)

The views of the variably modified types (C17 6.7.6p3) that the VLA lift
admits (docs/design/VLA.md, section 3.1, *Types*): arrays with a variable
dimension at any depth, mixed with fixed ones (`int a[2][n][3]`), pointers
to them (`int (*p)[n]`), the fixed rows of a VLA (`a[0][0]` has type
`int[3]`, `QualType.elem?`'s), and the erased types of a lifted
declaration (`static Row *p` becomes a global whose type is a pointer to
an incomplete array; a prototype may carry `[*]`). A variable length and
its unspecified view `[*]` are one slice type, the bound erased (`Ty.vla`,
C17 6.7.6.2p6, 6.7.6.3p15), so that the two views of a parameter (`int
(*)[*]` in the signature, `int (*)[n]` in the body) agree. The
element and qualifier restrictions are those of `QualType.slice?` and
`QualType.elem?`, applied through the variable dimensions. Until the lift
the intake refuses every such type (`slice.vla`, the holdback of
`checkTy` and `checkObjTy`), and `Typed` uses them only with its `vla`
flag. -/

/-- The type has a run-time length (`Ty.vla`) at some depth. -/
def Ty.hasVla : Ty → Bool
  | .vla _ => true
  | .ptr t | .arr t _ => Ty.hasVla t
  | _ => false

mutual
/-- `CType.slice?`, with the variably modified pointer targets of
`QualType.vmElem?`. -/
def CType.vmSlice? (es : Array EnumInfo) : CType → Option Ty
  | .int k => if intKindOk k then some (.int k) else none
  | .enum e => (enumSliceKind? es e).map .int
  | .pointer (.mk (.composite c) q _) => if sliceQuals q then some (.ptr (.comp c)) else none
  | .pointer (.mk .void q _) => if sliceQuals q then some (.ptr .void) else none
  -- A pointer to a function, as `CType.slice?` (fn-ptr F3a): its
  -- signature has no variably modified type.
  | .pointer (.mk (.function (.mk r ps v p)) q _) =>
    if plainQuals q && (p || (ps.isEmpty && !v)) then
      match fnRet? r (sigPart? r (QualType.slice? es r)), QualType.sliceParams? es ps with
      | some r', some ps' => some (.ptr (.fn r' (if v then ps'.vaEnd else ps')))
      | _, _ => none
    else none
  | .pointer q => (QualType.vmElem? es q).map .ptr
  | _ => none

/-- `QualType.slice?`, with the variably modified pointer targets: equal
to it on every type that is not variably modified
(`VerifiedCC.Proof.WellTyped.vmSlice_eq`). -/
def QualType.vmSlice? (es : Array EnumInfo) : QualType → Option Ty
  | .mk t q _ => if sliceQuals q then CType.vmSlice? es t else none

/-- `QualType.elem?`, with a variable dimension or its unspecified view
(`[n]`, `[*]`: `Ty.vla`) at any depth, beside the fixed ones. Not an
incomplete one (`[]`, which only a lifted declaration's erased type has,
`QualType.liftedSlice?`). -/
def QualType.vmElem? (es : Array EnumInfo) : QualType → Option Ty
  -- An array of structures or unions, as in `QualType.elem?`.
  | .mk (.array (.mk (.composite c) q' _) (.fixed n)) q _ =>
    if sliceQuals q && sliceQuals q' && n > 0 && !vaEntry c then some (.arr (.comp c) n) else none
  | .mk (.array e (.fixed n)) q _ =>
    if sliceQuals q && n > 0 then (QualType.vmElem? es e).map (.arr · n) else none
  | .mk (.array e (.variable _)) q _ | .mk (.array e .unspecified) q _ =>
    if sliceQuals q then (QualType.vmElem? es e).map .vla else none
  | .mk (.float .float) q _ => if sliceQuals q then some (.flt .float) else none
  | .mk (.float .double) q _ => if sliceQuals q then some (.flt .double) else none
  | .mk t q _ => if sliceQuals q then CType.vmSlice? es t else none
end

/-- The arrays an allocation can size: every dimension fixed and positive
or variable (`[n]`, a run-time bound), the terminal element a scalar
element of the slice (`QualType.elem?`). Not `[*]` nor an incomplete
length, which no allocation sizes (C17 6.7.6.2p4). -/
def QualType.vlaArr? (es : Array EnumInfo) : QualType → Option Ty
  | .mk (.array e (.fixed n)) q _ =>
    if sliceQuals q && n > 0 then (QualType.vlaArr? es e).map (.arr · n) else none
  | .mk (.array e (.variable _)) q _ => if sliceQuals q then (QualType.vlaArr? es e).map .vla else none
  | .mk (.array _ _) _ _ => none
  | t => QualType.elem? es t

/-- The type of a variable length array object (a `vlaAlloc`'s binder):
an array the allocation sizes (`QualType.vlaArr?`) with a variable
dimension at some depth (`int a[n]`, `int a[2][n][3]`). -/
def QualType.vlaObject? (es : Array EnumInfo) (q : QualType) : Option Ty := (QualType.vlaArr? es q).filter Ty.hasVla

/-- The value types of a lifted declaration's backing global (`vmStatic`):
`QualType.vmSlice?`, and a pointer to an incomplete array (`static Row
*p` for `typedef int Row[n]`, the erased `int (*)[]`), viewed as a
pointer to a run-time length (C17 6.7.6.2p2, p4). By type alone the
latter is also an ordinary `int (*p)[]`, so the allowance belongs with
the marker that names the global (docs/design/VLA.md, section 3.1). -/
def QualType.liftedSlice? (es : Array EnumInfo) : QualType → Option Ty
  | .mk (.pointer (.mk (.array e .incomplete) q' _)) q _ =>
    if sliceQuals q && sliceQuals q' then (QualType.vmElem? es e).map (.ptr ∘ .vla) else none
  | t => QualType.vmSlice? es t

/-- The object types of a lifted declaration's backing global: a value
type of `QualType.liftedSlice?`, or a fixed, positive array of them
(`static int (*p[2])[n];`, an array of pointers to incomplete rows), with
the number of elements. -/
def QualType.liftedObject? (es : Array EnumInfo) : QualType → Option (Ty × Nat)
  | .mk (.array e (.fixed n)) q _ =>
    if sliceQuals q && n > 0 then (QualType.liftedSlice? es e).map (·, n) else none
  | t => (QualType.liftedSlice? es t).map (·, 1)

/-- A fixed, positive array, at any depth, of values of `vmSlice?` with a
run-time length (`int (*p[2])[n]`; the erased `int (*[2])[*][*]` of
`static int (*p[2])[n][n];`): an object of a variably modified type
that is not a variable length array (C17 6.7.6p3). Not an array of
pointers to incomplete arrays, which only a marker makes a lifted view
(`liftedObject?`). -/
def QualType.vmArrHeld (es : Array EnumInfo) : QualType → Bool
  | .mk (.array e (.fixed n)) q _ =>
    sliceQuals q && n > 0 && ((QualType.vmSlice? es e).any Ty.hasVla || QualType.vmArrHeld es e)
  | _ => false

/-- The holdback of the VLA recognisers (pre-7b-4b): a variably modified
type of a value (`vmSlice?`), of a variable length array object
(`vlaObject?`) or of a fixed array of such values (`vmArrHeld`), which
the intake refuses until the VLA lift (docs/design/VLA.md, section
3.1). -/
def QualType.vmHeld (es : Array EnumInfo) (q : QualType) : Bool :=
  (QualType.vmSlice? es q).any Ty.hasVla || (QualType.vlaObject? es q).isSome || QualType.vmArrHeld es q

/-! ### The floats slice behind its flag

The floating types are checked with `floats := true` only
(docs/design/FLOATS.md, *Status (floats PR 3b-1)*): `float` and `double`
(binary32 and binary64, `C.fltFmt`), with the slice's qualifiers
(`sliceQuals`: `const` or not, never `volatile`; since #870). They are not values'
`Ty`s: `QualType.slice?` has none, so the checks with `floats := false`
are those of the integer slice for every value. The language the
compiler accepts (`check`, `InSlice`) is `floats := true` since #692's
S3b.

Since #869 the slice also has arrays of `float` and `double`
(`QualType.object?`) and pointers to them (`QualType.elem?`), through
`Ty.flt`, which is only a pointer's target, an array's element or
(since fn-ptr F3c) a parameter or result of a function type, so that
`QualType.slice?` still gives no bare floating type. The floating values
an element access reads or writes are checked with `floats` only, as a
scalar's (`Typed.nodeF`); without it these types are storage and
addresses alone. Not every address: `checkExpr` checks the type of
every designator (`var`, `deref`, `member`) with `checkObjTy`, which
refuses a floating scalar without the flag, so a floating element's
designator is refused there even under `&` (`&a[1]`, `&*p`), while
`a + 1` and `p` are not. -/

/-- The alignment of a floating type on x86-64 (the frontend's
`Target.x86_64_linux.floatLayout`, never recomputed). -/
def fltAlign (k : FloatKind) : Nat := (Target.x86_64_linux.floatLayout k).align

/-- The object types of the slice: a slice type, or an array of a
positive, fixed number of elements of a slice type, of a `float` or
`double` with the slice's qualifiers (`Ty.flt`, since #869) or, since aggregates
PR C, of such arrays, to any depth (`int a[2][3]`; the frontend keeps an
array's qualifiers on its element type). The result is the scalar
element type and the number of scalar elements, in all dimensions (`1`
for a scalar; `(int, 6)` for `int [2][3]`, whose layout is that of
`int [6]`: C17 6.2.5p20, the elements of each dimension contiguous).
An array decays to a pointer to the type `QualType.elem?` gives of its
element (`checkConv`: `int [2][3]` to `.ptr (.arr (.int .int) 3)`). -/
def QualType.object? (es : Array EnumInfo) : QualType → Option (Ty × Nat)
  -- An array of `float` or `double`, with the slice's qualifiers (#869,
  -- #870; `QualType.flt?`).
  -- A floating scalar is not an `object?` (it is `flt?`'s).
  | .mk (.array (.mk (.float .float) q' _) (.fixed n)) q _ =>
    if sliceQuals q && sliceQuals q' && n > 0 then some (.flt .float, n) else none
  | .mk (.array (.mk (.float .double) q' _) (.fixed n)) q _ =>
    if sliceQuals q && sliceQuals q' && n > 0 then some (.flt .double, n) else none
  | .mk (.array e (.fixed n)) q _ =>
    if sliceQuals q && n > 0 then (QualType.object? es e).map (fun (t, m) => (t, n * m)) else none
  | t => (QualType.slice? es t).map (·, 1)

/-- The object types of the slice that are structures or unions (of the
unit's table, by entry): a structure or union, or an array of a
positive, fixed number of them or, since the arrays-of-structures
unblocker's PR 2, of such arrays, to any depth (`struct S a[2][3]`), with
the slice's qualifiers (`sliceQuals`: `const` or not, never `volatile`)
on every array and on the structure or union.
The result is the entry and the number of structures or unions, in all
dimensions (`1` for a structure or union; `(c, 6)` for `struct S [2][3]`,
whose layout is that of `struct S [6]`: C17 6.2.5p20, as
`QualType.object?` has it for the scalar elements). Which entries are in
the slice is checked where they are used (`checkComps`). -/
def QualType.compObject? : QualType → Option (Nat × Nat)
  | .mk (.composite c) q _ => if sliceQuals q then some (c, 1) else none
  | .mk (.array e (.fixed n)) q _ =>
    if sliceQuals q && n > 0 then (QualType.compObject? e).map (fun (c, m) => (c, n * m)) else none
  | _ => none

/-- The type is `void`, unqualified. -/
def isVoidTy : QualType → Bool
  | .mk .void q _ => plainQuals q
  | _ => false

/-- The type holds a pointer to a function: it is one, or a pointer to or
an array of such a type, at any depth. -/
def CType.fnPtrHeld : CType → Bool
  | .pointer (.mk (.function _) _ _) => true
  | .pointer (.mk t _ _) => CType.fnPtrHeld t
  | .array (.mk t _ _) _ => CType.fnPtrHeld t
  | _ => false

/-- The type holds a pointer to a function type outside the slice (one
an unqualified pointer to which has no slice type, `CType.slice?`: a
qualified one, C17 6.7.3p9, one without a prototype that lists
parameter types or is variadic (a synthetic form the frontend does not
produce), or one with a parameter or result outside the slice, such as
`int (*)(int, long double)`, a nested pointer to such a function type
among them),
through pointers and arrays, at any depth; whatever the qualifiers,
alignment and shape of the objects that hold it, which have their own
reasons (for the messages). -/
def CType.fnTyOut (es : Array EnumInfo) : CType → Bool
  | .pointer (.mk (.function f) q _) => (CType.slice? es (.pointer (.mk (.function f) q none))).isNone
  | .pointer (.mk t _ _) => CType.fnTyOut es t
  | .array (.mk t _ _) _ => CType.fnTyOut es t
  | _ => false

/-- Whether `t` is a pointer to a function type, admitted or not (for
the messages and `checkMemcpyPtr`). -/
def CType.isFnPtr : CType → Bool
  | .pointer (.mk (.function _) _ _) => true
  | _ => false

/-- Whether `t` is a pointer to `void`, of any qualifiers (for the
messages). -/
def CType.isVoidPtr : CType → Bool
  | .pointer (.mk .void _ _) => true
  | _ => false

/-- The qualifiers of the function type the first pointer to a function
`t` holds points to (through pointers and arrays, as `CType.heldFun?`),
for the messages: `const FT *` of a `typedef int FT(int)`. -/
def CType.heldFunQuals? : CType → Option Quals
  | .pointer (.mk (.function _) q _) => some q
  | .pointer (.mk t _ _) => CType.heldFunQuals? t
  | .array (.mk t _ _) _ => CType.heldFunQuals? t
  | _ => none

/-- The function type of the first pointer to a function `t` holds,
through pointers and arrays (as `CType.fnPtrHeld`), for the messages. -/
def CType.heldFun? : CType → Option FunType
  | .pointer (.mk (.function f) _ _) => some f
  | .pointer (.mk t _ _) => CType.heldFun? t
  | .array (.mk t _ _) _ => CType.heldFun? t
  | _ => none

/-- The reason `w` a function type's signature gives (`fnSigWhy`), with,
first, that the function type the first pointer to a function `t` holds
is qualified (C17 6.7.3p9 leaves a qualified function type undefined;
`CType.heldFunQuals?`), `it` naming the pointer: both reasons when both
apply, for the messages. -/
def fnQualWhy (it : String) (t : CType) (w : String) : String :=
  if CType.heldFunQuals? t |>.all plainQuals then w
  else s!"{it} points to a qualified function type, outside the slice (C17 6.7.3p9 leaves a qualified function type undefined)" ++
    (if w == "outside the slice, though its function type is the slice's" then "" else "; and " ++ w)

/-- An array of unknown, variable or zero length, reached through
pointers and arrays (not into a function type), for `fnSigWhy`'s
messages: the shape `QualType.elem?` refuses. -/
def CType.arrShapeOut : CType → Bool
  | .pointer (.mk t _ _) => CType.arrShapeOut t
  | .array (.mk t _ _) n => (match n with | .fixed k => k == 0 | _ => true) || CType.arrShapeOut t
  | _ => false

/-- An array reached through pointers (not into a function type), each
pointer on the way to it, and the array itself, of the slice's
qualifiers (`sliceQuals`: not `volatile`, no alignment), for
`fnSigWhy`'s messages: then the element type is what is refused, not a
qualifier of a pointer before it (`int (*volatile *)[2]`) or of the
array (an aligned array typedef). -/
def CType.arrHeld : CType → Bool
  | .pointer (.mk (.array ..) q _) => sliceQuals q
  | .pointer (.mk t q _) => sliceQuals q && CType.arrHeld t
  | .array .. => true
  | _ => false

/-- Why the function type `f` is outside `Ty.fn`'s, for the messages
(fn-ptr F3a): without a prototype but listing parameter types or
variadic (which `Ty.fn` does not take, fn-ptr F3e), or a parameter or result
outside the slice: a qualified parameter, or one holding a pointer to a
function type outside the slice, which is followed into that type's signature (to depth `n`), so the
message names the leaf reason and its quoted type. Each parameter or
result outside names its reason, so that independent blockers are all
named. -/
def fnSigWhy (es : Array EnumInfo) : Nat → FunType → String
  -- Past the depth the message follows, the generic reason (which the
  -- tracker credits to fn-ptr, as a fallback when the detailed reason is
  -- not given; a detailed leaf reason may be another's, a qualified
  -- function type gnu-ext's, an array shape aggregates').
  | 0, _ => "its signature nests function types deeper than this message follows, and the function's signature holds a type outside the slice"
  | n + 1, .mk ret ps variadic prototyped =>
    -- The reasons `fnRet?` and `QualType.sliceParams?` refuse a part.
    let why (what : String) (param : Bool) (q : QualType) : Option String :=
      match sigPart? q (QualType.slice? es q) with
      | some _ => if param && !plainQuals q.quals then
          some s!"its {what} has type '{QualType.show es q}', which is qualified: a parameter of a function type of the slice is unqualified"
        else none
      | none =>
        if q.ty matches .void then
          if param then some s!"its {what} has type '{QualType.show es q}', outside the slice"
          else if plainQuals q.quals then none
          else some s!"its {what} has type '{QualType.show es q}', a qualified 'void', outside the slice"
        else match CType.fnTyOut es q.ty, CType.heldFun? q.ty with
          | true, some g =>
            some s!"its {what} has type '{QualType.show es q}', which holds a pointer to a function type outside the slice, where {fnQualWhy "it" q.ty (fnSigWhy es n g)}"
          | _, _ =>
            if CType.arrShapeOut q.ty then
              some s!"its {what} has type '{QualType.show es q}', an array, or a pointer to one, of a shape outside the slice (only arrays of fixed, positive lengths in every dimension)"
            else if sliceQuals q.quals && CType.arrHeld q.ty then
              some s!"its {what} has type '{QualType.show es q}', an array, or a pointer to one, whose element type is outside the slice"
            else some s!"its {what} has type '{QualType.show es q}', and the function's signature holds a type outside the slice"
    let ws := (why "result" false ret).toList ++ ps.zipIdx.filterMap (fun (p, i) => why s!"parameter {i + 1}" true p)
    let rest := if ws.isEmpty then "" else "; and " ++ String.intercalate "; and " ws
    -- A type without a prototype lists no parameter types (6.7.6.3p14;
    -- the frontend gives it none, docs/AST.md), which `Ty.fn` asks of it
    -- (fn-ptr F3e).
    if !prototyped && (!ps.isEmpty || variadic) then "it points to a function type without a prototype that lists parameter types (C17 6.7.6.3p14), outside the slice" ++ rest
    else if ws.isEmpty then "outside the slice, though its function type is the slice's"
    else String.intercalate "; and " ws

/-- Why the function type the first pointer to a function `t` holds
(`CType.heldFun?`) is outside `Ty.fn`'s, for the messages: that it is
qualified (C17 6.7.3p9), and its signature's reason (`fnSigWhy`), with
`it` naming the pointer (`fnQualWhy`). -/
def fnHeldWhy (es : Array EnumInfo) (it : String) (t : CType) : String :=
  match CType.heldFun? t with
  | some f =>
    let w := fnSigWhy es 64 f
    fnQualWhy it t (if w.startsWith "it points" then it ++ w.drop 2 else w)
  | none => "outside the slice"

/-- Why a type holding a pointer to a function is outside the slice
(fn-ptr F3a): its function type is not one of `Ty.fn`'s, for the reason
`fnHeldWhy` gives; an array of or a pointer to such a type is said to
hold one. -/
def fnPtrTyMsg (es : Array EnumInfo) (what : String) (q : QualType) : String :=
  -- A pointer to a function itself, or a type holding one (an array of
  -- them, a pointer to one).
  let direct := CType.isFnPtr q.ty
  let kind := if direct then "a pointer to a function type" else "which holds a pointer to a function type"
  let it := if direct then "it" else "the pointer it holds"
  s!"{what} has type '{QualType.show es q}', {kind}: {fnHeldWhy es it q.ty}"

/-- For the messages of a type outside the slice that holds a pointer to
a function, but none outside the slice (`CType.fnTyOut`): that the
function type is not the reason (a qualifier, an array of unknown length
is). -/
def fnOkNote (q : QualType) : String :=
  if CType.fnPtrHeld q.ty then ", though its function type is the slice's" else ""

/-- An expression whose value may be a function call's result, in the
elaborated tree: a call, a comma whose right operand is one, or a
conditional with an arm that is one. It stops at any other node, a
conversion included: in `flag ? make() : &c` with `const int c` the arm
is the call's value converted to `const int *`, a use of the value
(C17 6.9.1p12), so not this. -/
def Expr.callValued : Expr → Bool
  | .mk (.call ..) _ _ _ => true
  | .mk (.comma _ b) _ _ _ => Expr.callValued b
  | .mk (.cond _ a b) _ _ _ => Expr.callValued a || Expr.callValued b
  | _ => false

/-- The operand of `&` is not `*E` for a call `E` (`Expr.callValued`), of
any pointer type: the model evaluates the `*` that C17 6.5.3.2p3
cancels, so a call reaching its closing brace, defined when its value is
discarded (6.9.1p12), leaves the `*` no value (c17-162, #908). -/
def derefCallCheck (loc : SrcPos) (e : Expr) : Result :=
  match e.node with
  | .deref p _ =>
    if Expr.callValued p then
      reject "slice.expr" loc s!"'&*' of an operand that may be a function call's result, {if CType.isFnPtr p.ty.ty then "a pointer to a function" else "a pointer"} (a call, unconverted, as the operand, a comma's right operand or a conditional's arm, whether or not that arm is evaluated), is outside the slice until the semantics cancels '&*' before the dereference (C17 6.5.3.2p3: a call reaching its closing brace gives no value to dereference, defined when the value is discarded, 6.9.1p12; #908)"
    else ok
  | _ => ok

/-- The slice type of a value: `sliceV?`'s for a pointer to volatile
(`volPtrTy`) or a direct pointer to a function (its signature at
`sliceV?`), and `slice?`'s for every other type. -/
def QualType.sliceP? (es : Array EnumInfo) (q : QualType) : Option Ty :=
  if volPtrTy q || CType.isFnPtr q.ty then QualType.sliceV? es q else QualType.slice? es q

/-- The refusal of `q`'s type for `what` (`checkTy`, `checkObjTy`), one
rejection: `slice.va-list-ptr` for a type holding a pointer to a
`va_list` object (`CType.vaRowPtr`) that `QualType.vmHeld` does not
take as variably modified (a variably modified type that holds one, as
`va_list *(*p)[n]`, gets `slice.va-list-ptr` too, since `vmElem?`
refuses its rows);
otherwise `slice.type`, its message listing the slice's types
(`scope`) and, for a type holding a pointer to a function of the slice,
that its function type is not the reason (`fnOkNote`), or `slice.vla`
for a variably modified type the VLA recognisers admit, the holdback
until the VLA lift (`QualType.vmHeld`; docs/design/VLA.md, section 3.1). -/
abbrev typeReject (es : Array EnumInfo) (loc : SrcPos) (what : String) (q : QualType) (scope : String) : Result :=
  if CType.vaRowPtr q.ty && !QualType.vmHeld es q then
    reject "slice.va-list-ptr" loc
      s!"{what} has type '{QualType.show es q}', a pointer to a 'va_list' object (an array of the built-in 'struct __va_list_tag'), or holds one: outside the slice until the semantics gives access to a 'va_list' through a pointer (a later varargs item)"
  else
  reject (if QualType.vmHeld es q then "slice.vla" else "slice.type") loc
    (if QualType.vmHeld es q then
      s!"{what} has the variably modified type '{QualType.show es q}', outside the slice (variable length arrays and variably modified types)"
    else s!"{what} has type '{QualType.show es q}', outside the slice {scope}{fnOkNote q}")

/-- Check that `q` is a slice type, for `what`; with `floats`, also a
floating type (`QualType.flt?`). -/
def checkTy (es : Array EnumInfo) (loc : SrcPos) (what : String) (q : QualType) (floats : Bool := false) : Result :=
  match QualType.sliceP? es q with
  | some _ => ok
  | none =>
    if CType.fnTyOut es q.ty then reject "slice.type" loc (fnPtrTyMsg es what q) else
    match floats with
    | true => if (QualType.flt? q).isSome then ok else typeReject es loc what q
        "(only the integer types other than __int128, float, double, and pointers to slice types, to float and double, to void, to structures and unions and to arrays of slice types, of structures and unions and of float and double, of fixed, positive lengths in every dimension, const or not, not volatile, not realigned by a GNU aligned attribute on a typedef or pointer declarator, not GNU may_alias)"
    | false => typeReject es loc what q
      "(only the integer types other than __int128, and pointers to slice types, to float and double, to void, to structures and unions and to arrays of slice types, of structures and unions and of float and double, of fixed, positive lengths in every dimension, const or not, not volatile, not realigned by a GNU aligned attribute on a typedef or pointer declarator, not GNU may_alias)"

/-- Check that `q` is an object type of the slice, for `what`: a scalar
type, a structure or union, or an array, to any depth, of either
(`QualType.object?`, `QualType.compObject?`; arrays of arrays of
structures and unions since the arrays-of-structures unblocker's PR 2). -/
def checkObjTy (es : Array EnumInfo) (loc : SrcPos) (what : String) (q : QualType) (floats : Bool := false) : Result :=
  match QualType.object? es q, QualType.compObject? q with
  | some _, _ | _, some _ => ok
  | none, none =>
    if (QualType.sliceP? es q).isSome then ok else
    if CType.fnTyOut es q.ty then reject "slice.type" loc (fnPtrTyMsg es what q) else
    match floats with
    | true => if (QualType.flt? q).isSome then ok else typeReject es loc what q
        "(only the integer types other than __int128, float, double, pointers to slice types, to float and double, to void, to structures and unions and to arrays of slice types, of structures and unions and of float and double, of fixed, positive lengths in every dimension, structures and unions and arrays, to any depth, of them and of the integer and pointer types and of float and double, const or not, not volatile, not realigned by a GNU aligned attribute on a typedef or pointer declarator, not GNU may_alias)"
    | false => typeReject es loc what q
      "(only the integer types other than __int128, pointers to slice types, to float and double, to void, to structures and unions and to arrays of slice types, of structures and unions and of float and double, of fixed, positive lengths in every dimension, structures and unions and arrays, to any depth, of them and of the integer and pointer types and of float and double, const or not, not volatile, not realigned by a GNU aligned attribute on a typedef or pointer declarator, not GNU may_alias)"


/-! ### Volatile objects (volatile part (c), c-2c's first flip)

The objects with a volatile part the slice admits, and the pointers to
them: a volatile array's decay, and the pointers to volatile
(`volPtrTy`, #1190 (a)) as objects, parameters, results, addresses (`&`)
and operands. Any other pointer type with a volatile part, at any depth (`volatile _Bool **`), stays
refused (a completeness limit) as an object, a parameter or a result by the recursive value
view (`checkObjTy`, `checkTy`: `sliceP?`); an address and an operand by the immediate pointee
(`ExprNode.volForbidden?`, `volFreeOperand`: not `volatile _Bool **`'s, an ordinary slot). -/

/-- A type with `volatile` dropped from its qualifiers and its array
elements' (to any depth), for `checkAlign`: a volatile object of the
slice (`volObjTy`) is then an object type of the slice
(`QualType.object?`). -/
def QualType.unVol : QualType → QualType
  | .mk (.array e n) q w => .mk (.array (QualType.unVol e) n) { q with volatile := false } w
  | .mk t q w => .mk t { q with volatile := false } w

/-- The qualifiers of an array's innermost element type (to any depth),
or of any other type its own. -/
def leafQuals : QualType → Quals
  | .mk (.array e _) _ _ => leafQuals e
  | .mk _ q _ => q

/-- **An automatic volatile object of the slice** (the third volatile
flip): a volatile object of the slice (`volObjTy`), `const` at no array
level (`C.arrayQuals`) and with volatile innermost elements
(`leafQuals`), the parameters and automatic objects with a volatile part
`checkLocal` admits. -/
def autoVolTy (q : QualType) : Bool :=
  volObjTy q && !(VerifiedCC.C.arrayQuals q).const && (leafQuals q).volatile

/-- `q` is a pointer to a type with a volatile part (`C.hasVolatile`: a
volatile object, structure or union, or an array of them). -/
def volPointee : QualType → Bool
  | .mk (.pointer p) _ _ => VerifiedCC.C.hasVolatile p
  | _ => false

/-- The diagnostics `checkObjTy` gives `q` with its volatile qualifiers
removed (`QualType.unVol`), where that leaves no volatile part: appended
to a `slice.volatile` refusal, so that a reason of the type's own (a
`long double`, an enumerated or atomic type, a variadic function's
pointer) is reported as well (the tracker credits it, Codex #1387 round
4). It only adds diagnostics to a refusal. -/
def volRestTy (es : Array EnumInfo) (loc : SrcPos) (what : String) (q : QualType) (floats : Bool := false) : Result :=
  let r := QualType.unVol q
  if VerifiedCC.C.hasVolatile r then ok else checkObjTy es loc what r floats

/-- The object types of globals and designators: `checkObjTy`'s, and
the volatile objects of the slice (`volObjTy`, with a volatile part). A
type with a volatile part outside them is refused with `slice.volatile`,
and with `volRestTy`'s diagnostics. -/
def checkObjTyV (es : Array EnumInfo) (loc : SrcPos) (what : String) (q : QualType) (floats : Bool := false) : Result :=
  if VerifiedCC.C.hasVolatile q then
    if volObjTy q then ok else
      reject "slice.volatile" loc
        s!"{what} has type '{QualType.show es q}', outside the slice's volatile objects (only volatile integer types other than _Bool, __int128 and the enumerated types, not realigned by a GNU aligned attribute, and arrays of fixed, positive lengths of them)"
      ++ volRestTy es loc what q floats
  else checkObjTy es loc what q floats

/-- An enumerated type, or an atomic one (`_Atomic enum E`): the type of
a value with no variadic class (`C.vaClass`), which a trailing argument
of a variadic call may not have (`enumVaReject`). A pointer to one is
passed as any pointer. -/
def CType.enumVal : CType → Bool
  | .enum _ => true
  | .atomic t _ _ => CType.enumVal t
  | _ => false

/-- The refusal of a value of enumerated type (`CType.enumVal`) where no
prototype's parameter type receives it: a trailing argument of a variadic
call, or an argument of a call without a prototype. Such a value has no
variadic class (`C.vaClass`); the frontend applies the default argument
promotions to every such argument (C17 6.5.2.2p6, p7), which give an
enumerated one its compatible integer type or `int`, so an argument
still of enumerated type is one they did not convert. -/
def enumVaReject (es : Array EnumInfo) (loc : SrcPos) (what : String) (q : QualType) : Result :=
  reject "slice.type" loc
    s!"{what} has type '{QualType.show es q}', outside the slice: a trailing argument of a variadic call or an argument of a call without a prototype is passed after the default argument promotions (C17 6.5.2.2p6, p7), which give an enumerated value its compatible integer type or int, and an enumerated type has no variadic class"

/-- A parameter or argument type of a function without a prototype (a
K&R definition's parameters, an unprototyped call's arguments): a slice
type holding no pointer to a function. Since fn-ptr F3b-i a prototyped
function's parameters and results may hold one (`checkFunType`), but
without a prototype they stay refused. -/
def checkSigTy (es : Array EnumInfo) (loc : SrcPos) (what : String) (q : QualType) (floats : Bool := false) : Result :=
  if CType.fnPtrHeld q.ty then
    reject "slice.type" loc
      s!"{what} has type '{QualType.show es q}', which holds a pointer to a function: function-pointer parameters and arguments of a function without a prototype are outside the slice (fn-ptr F3b-i admits them with a prototype)"
  else checkTy es loc what q floats

/-- Check a function type: slice parameters and a slice or `void` result.
It may be variadic (`...`): a variadic function may be declared,
called (the varargs calls slice, docs/design/SLICES.md) and defined
(varargs-defs PR 1a; the varargs builtins stay refused, `checkExpr`). It need not be prototyped: a function without a
prototype is kept to a definition of the unit (`checkFunction`),
and a call through such a type to the definition's parameters
(`checkUnprotoCall`). With the default flag the result is checked.
`defsCheck` passes `memRes` only for a definition `retMemDefOk` admits,
whose structure result is returned in memory (Quake Q5 PR 4): that result
is not checked here. A declaration without a body is checked with the
default flag where the unit uses it (`checkAt`), so a used declaration
of such a function stays refused and an unused one passes. A call of
it is refused on its own, at the call's structure value (`checkExpr`),
which refuses the structure-typed node without reaching `checkCallee`. -/
def checkFunType (es : Array EnumInfo) (loc : SrcPos) (name : String) (f : FunType) (floats : Bool := false) (memRes : Bool := false) : Result :=
  (if isVoidTy f.ret || memRes then ok else
    let what := s!"the result of '{name}'"
    checkTy es loc what f.ret floats) ++
  f.params.foldl (fun acc q => acc ++
    let what := s!"a parameter of '{name}'"
    checkTy es loc what q floats) ok

/-- **The type a call passes its arguments as** (the varargs calls
slice): for a variadic function type `fty`, the prototype extended by the
types of the trailing arguments `args` (past the named parameters; they
have had the default argument promotions, C17 6.5.2.2p7, which the
frontend applies as `defaultArgPromotion`), and not variadic; for a type
without a prototype, which has no parameters (`unprotoCallOk`), the
same: the arguments' types (promoted, 6.5.2.2p6), which `unprotoCallOk`
asks to be compatible with the definition's (`defType`); for any other
type, `fty` itself. A call is typed at it (`Typed.funTypeOk`,
`Typed.argList`; `Typed.callArity`'s length equality holds by
construction for a type without a prototype), its arguments bounded at
it (`Bounds.checkNode`, the 22 INTEGER and 8 SSE limits, for a call
without a prototype; `checkVaArgs` and `Typed.callArity`'s per-bank cap
for a variadic one; for a type without a prototype, "its parameters"
are the arguments, its declared parameter list being empty), and
lowered to its signature (`Lower.sigOf?`), each
argument at its own type; the call's own type `fty` is what is checked
for compatibility (6.5.2.2p9): against the callee's declaration in the
unit (`Typed.calleeCompat`), and, by C, against the definition the call
reaches (`C.ExtCallOK`, `C.ExtTypeOK`, for a foreign one). -/
def callType (fty : FunType) (args : Array Expr) : FunType :=
  if fty.variadic || !fty.prototyped then
    .mk fty.ret (fty.params ++ (args.toList.drop fty.params.length).map (·.ty)) false true
  else fty

/-- **The type a definition is entered at**: its function type, or, for
a definition without a prototype (a K&R definition, or `T f() { ... }`,
C17 6.9.1p7: neither gives one), its result and the types its
parameters are declared with, as a prototype. A call without a
prototype reaches it through `callType`, at the arguments' types, which
`unprotoCallOk` asks to be compatible with these; when the call's type
and the definition's both have a prototype, `unprotoCallOk` compares no
entry types (`Typed.calleeCompat` checks the call's type against the
declaration). The lowering gives the definition its signature
(`Lower.func`). -/
def defType (f : FunctionDecl) (b : FunctionBody) : FunType :=
  if f.type.prototyped then f.type else .mk f.type.ret (b.params.toList.map (·.var.type)) f.type.variadic true

/-- **The named-parameter type** of a function type: the type without
its `...` (C17 6.7.6.3p9), the result and the named parameters a
variadic definition binds as a non-variadic one would
(`C.CallStep.internalVa` binds them by `C.BindParams`, as
`C.CallStep.internal` does). For a type that is not variadic, the type
itself (`namedType_of_not_variadic`). `Typed.func` types a definition
at it, and `checkCovered` asks `C.DefCovered` of it. -/
def namedType (f : FunType) : FunType := .mk f.ret f.params false f.prototyped

/-! ## Expressions and statements -/

/-- The conversions between identical slice types (`int` to `int`, or a
pointer type to itself): value-preserving no-ops. -/
def identityConv (es : Array EnumInfo) (src dst : QualType) : Bool :=
  match QualType.sliceP? es src, QualType.sliceP? es dst with
  | some a, some b => a == b
  | _, _ => false

/-- A cast of an object pointer of the slice to its own type (`(char *)s`
for a `char *s`; the frontend's identity `cast`, lean-c-frontend
`docs/AST.md`, *Conversions*): the value is unchanged (C17 6.5.4p5,
6.3p2; `C.Conv.castPtr`, which asks the two types to be compatible,
`C.tyCompat`). Issue #808. Not of a pointer to a function (`Ty.fn`,
fn-ptr F3a), which stays refused (`identityMsg`). -/
def identityPtrCast (es : Array EnumInfo) (k : ConvKind) (src dst : QualType) : Bool :=
  k == .cast &&
    (match QualType.sliceP? es src with
      | some (.ptr (.fn _ _)) => false
      | some (.ptr _) => true
      | _ => false) &&
    identityConv es src dst && C.tyCompat src.ty dst.ty

/-- A conversion between two integer types of the slice (C17 6.3.1.1,
6.3.1.3): the integer promotions, the usual arithmetic conversions,
conversion as if by assignment, argument conversions and casts. Not to
`_Bool`: a conversion to it compares with 0 (6.3.1.2), which the
frontend makes a `toBool` conversion (`toBoolConv`). -/
def intToIntConv (es : Array EnumInfo) (src dst : QualType) : Bool :=
  match QualType.slice? es src, QualType.slice? es dst with
  | some (.int _), some (.int k) => k != .bool
  | _, _ => false

/-- The type check of a conversion between two pointer types of the
slice (C17 6.3.2.3p1, p7), as the frontend tags an implicit one or a
cast (`pointerToPointer`; `checkCondArms` refuses some accesses
through them):
between `void *` and a pointer to an object type of the slice, either
way, between two pointers to object types of the slice, and between two
pointers to function types of the slice (6.3.2.3p8, fn-ptr F3b-i: a call
through the result at a type incompatible with the function's is
undefined, 6.5.2.2p9; `C.CallStep` checks the call against the unit's
definition or a contract's type, and for a foreign function with neither
the model may choose a compatible definition, more defined than C17,
docs/C-SEMANTICS.md c17-46). Not between a pointer to a
function and an object pointer or `void *`, refused whatever the value
(C17 defines a cast of a null pointer alone, 6.3.2.3p4, 6.5.4, an
implicit one violating a constraint of assignment, 6.5.16.1p1, of
equality, 6.5.9p2, or of a conditional's operands, 6.5.15p3; of any
other value it is no C17 conversion, J.5.7's extension), except a null
pointer constant's (`nullToPointer`). Its value is the
operand's, under the alignment premises of `C.Conv.ptrToPtr`, or with
none (`C.Red.convQualImplicit`). -/
def ptrToPtrConv (es : Array EnumInfo) (src dst : QualType) : Bool :=
  match QualType.sliceP? es src, QualType.sliceP? es dst with
  | some (.ptr (.fn _ _)), some (.ptr (.fn _ _)) => true
  | some (.ptr (.fn _ _)), _ | _, some (.ptr (.fn _ _)) => false
  | some (.ptr _), some (.ptr _) => true
  | _, _ => false

/-- An implicit pointer conversion (`cst = false`) between pointers
whose pointees differ (not `C.qualsOnly`), neither `void`, one holding
an enumerated type (`CType.enumHeld`). A structural test: it does not
itself ask for compatibility, which the frontend has checked on the
implicit paths it guards: `unsigned *q = p` for `enum E *p`, `p == q`, a
conditional's arms, an argument or a returned value, with `enum E`
compatible with `unsigned int` (C17 6.7.2.2p4). A comparison of
compatible pointers needs no conversion (6.5.9p2, p5); an assignment, an
initialisation, an argument and a return convert to the destination
type (6.5.16.1p2, 6.7.9p11, 6.5.2.2p7, 6.8.6.4p3), which between
compatible types keeps the value and representation (6.3p2). The
semantics takes the frontend's `pointerToPointer` as a conversion
between different pointer types (`C.Conv.ptrToPtr`, whose alignment
premises make a misaligned pointer's use undefined):
`C.Red.convQualImplicit` asks for the same pointee type (`CType.same`),
with no enum table. So the slice refuses it, also since
docs/design/ENUMS.md E3-ii, which admits signatures holding enumerated
types: an argument `enum E *` for a parameter `unsigned *` stays
outside. A cast (`cst = true`) is in the slice, but it is C17 6.3.2.3p7's
conversion, with that alignment requirement, so it is not a drop-in
replacement for a misaligned pointer. -/
def enumPtrCompat (src dst : QualType) : Bool :=
  match src.ty, dst.ty with
  | .pointer a, .pointer b =>
    (CType.enumHeld a.ty || CType.enumHeld b.ty) && !VerifiedCC.C.qualsOnly src.ty dst.ty &&
      !(a.ty matches .void) && !(b.ty matches .void)
  | _, _ => false

/-- A pointer-to-integer conversion (C17 6.3.2.3p6) from a pointer to
an object type of the slice (`void *` included; not from a pointer to a
function, which is fn-ptr F5's) to an integer type of the slice other than `_Bool`
(a conversion to `_Bool` compares with 0, `toBoolConv`). Its value is
the address of a live pointer (`C.Mem.LivePtr`, after `C.Mem.norm`); one
with block provenance (or ambiguous provenance) exposes that block (TS
6010; `C.Conv.ptrToInt`, `C.Mem.PtrToInt`), and a bare address, of empty
provenance (`(long)(int *)0`), converts with memory unchanged. A pointer
to a dead object (6.2.4p2) and a result the type cannot represent
(6.3.2.3p6, `C.RedUB.ptrToIntRange`) are undefined: there is no rule.
For an ambiguous pointer `Mem.norm` has not resolved, `C.Mem.PtrToInt.amb`
exposes its upper candidate (both are exposed already); a resolved one
exposes its block. Admitted since #440 PR 3b, except where the frontend
retains the conversion in a static initializer (`checkStaticInit`; a
numeric value it folds to a constant, `(unsigned char)(void *)256`, is
an integer constant there). -/
def ptrToIntConv (es : Array EnumInfo) (src dst : QualType) : Bool :=
  match QualType.slice? es src, QualType.slice? es dst with
  | some (.ptr (.fn _ _)), _ => false
  | some (.ptr _), some (.int k) => k != .bool
  | _, _ => false

/-- An integer-to-pointer conversion (C17 6.3.2.3p5,
implementation-defined) from an integer type of the slice to a pointer
to an object type of the slice (`void *` included; not to a pointer to a
function, which is fn-ptr F5's). Its value has the provenance TS 6010's PNVI-ae-udi
gives the integer's 64-bit pattern: a live, exposed object whose range,
one past the end included, covers that address, possibly ambiguous
between two, or none (`C.Conv.intToPtr`, `C.Mem.IntToPtr`). The
conversion checks no alignment; a later access, or a pointer conversion
with an alignment premise (`C.Conv.ptrToPtr` other than from `void *`
or adding qualifiers, docs/C-SEMANTICS.md `c17-4`), checks its own.
Admitted since #440 PR 3b. -/
def intToPtrConv (es : Array EnumInfo) (src dst : QualType) : Bool :=
  match QualType.slice? es src, QualType.slice? es dst with
  | _, some (.ptr (.fn _ _)) => false
  | some (.int _), some (.ptr _) => true
  | _, _ => false

/-- A conversion of a scalar of the slice, an integer or a pointer, to
`_Bool` (C17 6.3.1.2: 0 if the value compares equal to 0, else 1). -/
def toBoolConv (es : Array EnumInfo) (src dst : QualType) : Bool :=
  (QualType.sliceP? es src).isSome && QualType.slice? es dst == some (.int .bool)

/-- **The floats slice.** A conversion between an integer type of the
slice and a floating type, or between the floating types (C17 6.3.1.4,
6.3.1.5), of the kinds the C semantics gives them (`C.Conv.intToFlt`,
`fltToInt`, `fltToFlt`): an integer to a floating type by the usual
arithmetic conversions, as if by assignment or by a cast; a floating
value to an integer type other than `_Bool` (whose conversion is
`toBool`, C17 6.3.1.2) as if by assignment or by a cast; and between
the floating types by these and the default argument promotions. -/
def fltConvOk (es : Array EnumInfo) (k : ConvKind) (src dst : QualType) : Bool :=
  let srcInt := match QualType.slice? es src with | some (.int _) => true | _ => false
  let dstInt := match QualType.slice? es dst with | some (.int kd) => kd != .bool | _ => false
  let srcFlt := (QualType.flt? src).isSome
  let dstFlt := (QualType.flt? dst).isSome
  (srcInt && dstFlt && (k == .usualArith || k == .assign || k == .cast)) ||
  (srcFlt && dstInt && (k == .assign || k == .cast)) ||
  (srcFlt && dstFlt && (k == .usualArith || k == .assign || k == .cast || k == .defaultArgPromotion))

def ConvKind.show : ConvKind → String
  | .intPromotion => "integer promotion" | .usualArith => "usual arithmetic conversion"
  | .lvalue => "lvalue conversion" | .arrayDecay => "array-to-pointer decay"
  | .functionDecay => "function-to-pointer decay" | .toBool => "conversion to _Bool"
  | .nullToPointer => "null pointer constant" | .pointerToInt => "pointer-to-integer conversion"
  | .intToPointer => "integer-to-pointer conversion"
  | .pointerToPointer => "conversion between different pointer types"
  | .defaultArgPromotion => "default argument promotion" | .assign => "conversion as if by assignment"
  | .cast => "cast" | .toVoid => "cast to void"
  | .toTransparentUnion => "conversion to a transparent union"

/-- The arithmetic of the slice: integer arithmetic in a promoted type
(C17 6.3.1.1p2: `int`, `unsigned int`, or a 64-bit `long`, `unsigned
long`, `long long` or `unsigned long long`), 32 or 64 bits, signed or
unsigned. -/
def intKind : ArithKind → Bool
  | .signed 32 | .signed 64 | .unsigned 32 | .unsigned 64 => true
  | _ => false

def cmpKind : CmpKind → Bool
  | .signed 32 | .signed 64 | .unsigned 32 | .unsigned 64 | .pointer => true
  | _ => false

/-- **The floats slice.** Floating arithmetic in `float` or `double`
(not `long double`, `C.arithFltOf`). -/
def fltKind : ArithKind → Bool
  | .float | .double => true
  | _ => false

/-- The type an operation of kind `k` is computed in, spelt for a
diagnostic: the floating and complex kinds by their own names (the
frontend's `ct` of a compound assignment is what the left operand is
converted to, `double` for `x += z` with an `int x` and a `double
_Complex z`, while the operation is complex, C17 6.3.1.8p1); an integer kind by `ty`, the type
it is computed in (#1034). -/
def ArithKind.showIn (es : Array EnumInfo) (k : ArithKind) (ty : QualType) : String :=
  match k with
  | .float => "float"
  | .double => "double"
  | .longDouble => "long double"
  | .complexFloat => "float _Complex"
  | .complexDouble => "double _Complex"
  | _ => QualType.show es ty

/-- A floating comparison in `float` or `double` (`C.cmpFltOf`). -/
def fltCmpKind : CmpKind → Bool
  | .float | .double => true
  | _ => false

/-- The arithmetic operators with a floating form, `+ - * /`
(`C.fltBinOp`; the others need integer operands, C17 6.5.5p2). -/
def fltOp : ArithOp → Bool
  | .add | .sub | .mul | .div => true
  | _ => false

/-- An integer type of the slice. -/
def isIntTy (es : Array EnumInfo) (q : QualType) : Bool :=
  match QualType.slice? es q with
  | some (.int _) => true
  | _ => false

/-- Not `_Bool`, volatile or not (`sliceV?`): a refusal of `_Bool` reads a
`volatile _Bool` as `_Bool` too. -/
def notBoolTy (es : Array EnumInfo) (q : QualType) : Bool := QualType.sliceV? es q != some (.int .bool)

/-- The conversions of a compound assignment `E1 op= E2` on an integer
(computed in a promoted integer type): an allowlist of conversion tags,
the one `Typed.compoundConv` asks, which does not look at the operator.
`E1` goes to the computation type by `usualArith` or `intPromotion` and
the result back by `assign`. The frontend emits these as C17 6.5.16.2p3
makes them (the usual arithmetic conversions, or for a shift the integer
promotions); that choice by operator is the frontend's, and it does not
matter here because both tags lower to the same conversion to the
computation type. The frontend's `WellTyped` (`CompoundAssignOK`, by
`ConvPairOK`) also admits other tags for each direction, such as
`.cast` (issue #28; docs/C-SEMANTICS.md, *Restrictions of the supported
domain*). -/
def compoundConvOk (toCompute fromCompute : ConvKind) : Bool :=
  (match toCompute with
    | .usualArith | .intPromotion => true
    | _ => false) &&
  (match fromCompute with
    | .assign => true
    | _ => false)

/-- A byte swap has its operand's type (`Typed.bitBuiltinOk`), as the
frontend gives it: it converts the operand to the builtin's parameter
type, which is its result type. The frontend's `WellTyped` asks only an
unsigned type of the width of each (issue #28; docs/C-SEMANTICS.md,
*Restrictions of the supported domain*). -/
def checkBuiltinTy (es : Array EnumInfo) (loc : SrcPos) (b : Builtin) (args : Array Expr) (ty : QualType) : Result :=
  match b, args.toList with
  | .bswap _, [e] =>
    if QualType.slice? es e.ty == QualType.slice? es ty then ok else
      reject "slice.builtin" loc "a byte swap whose result type is not its operand's is outside the slice"
  -- Not through a pointer to volatile (#1190 (a): `Typed.ovfTargetOk`).
  | .overflow _, [_, _, p] =>
    if volPointee p.ty then
      reject "slice.volatile" loc "an overflow builtin whose result is stored through a pointer to volatile is outside the slice"
    else ok
  | _, _ => ok

/-- What an expression node is, for diagnostics. -/
def ExprNode.what : ExprNode → String
  | .var _ => "a variable" | .intConst _ => "an integer constant"
  | .floatConst _ => "a floating constant" | .complexConst .. => "a complex constant"
  | .stringLit _ => "a string literal"
  | .sizeofType .. => "sizeof" | .alignofType .. => "_Alignof"
  | .labelAddr .. => "the address of a label"
  | .vlaSizeof .. => "sizeof of a variable length array"
  | .conv k _ _ _ _ => s!"the {ConvKind.show k}" | .unary .. => "a unary operator" | .logNot _ => "'!'"
  | .arith .. => "an arithmetic operator" | .cmp .. => "a comparison"
  | .ptrAdd .. => "pointer arithmetic" | .ptrDiff .. => "pointer subtraction"
  | .vmPtrAdd .. => "pointer arithmetic on a variably modified type"
  | .vmPtrDiff .. => "pointer subtraction on a variably modified type"
  | .vlaBoundExpr .. => "a variable length array bound in a type name"
  | .vmPtrCompoundAssign .. => "a compound assignment on a variably modified type"
  | .vmPtrIncDec .. => "'++' or '--' on a variably modified type"
  | .logAnd _ _ => "'&&'" | .logOr _ _ => "'||'" | .cond _ _ _ => "'?:'" | .comma _ _ => "','"
  | .deref .. => "'*'" | .addrOf _ => "'&'" | .member _ _ _ => "member access"
  | .bitField _ _ _ => "a bit-field access" | .complexPart .. => "__real__ or __imag__"
  | .assign _ _ => "an assignment"
  | .compoundAssign .. => "a compound assignment" | .ptrCompoundAssign .. => "a compound assignment"
  | .intPtrAddAssign .. => "a compound assignment of a pointer to an integer"
  | .incDec .. => "'++' or '--'" | .ptrIncDec .. => "'++' or '--'" | .call _ _ _ _ => "a call"
  | .builtin .. => "a builtin" | .vaArg _ => "va_arg" | .compoundLit _ _ => "a compound literal"
  | .stmtExpr _ _ _ => "a statement expression"
  | .atomicLoad .. | .atomicStore .. | .atomicExchange .. | .atomicRMW .. | .atomicCompareExchange ..
  | .atomicFence _ | .atomicSignalFence _ => "an atomic operation"

/-- The node is a floating-point operation in the scope of `#pragma STDC
FENV_ACCESS ON` (its `fenvAccess` flag, lean-c-frontend `docs/AST.md`,
*The floating-point environment*), which rounds in the dynamic rounding
mode and raises exception flags. The flag is checked on every node that
has it, whatever its kind; the slice has no floating-point operations at
all, so every flagged node is refused. -/
def ExprNode.fenvAccess : ExprNode → Bool
  | .conv _ _ _ f _ | .arith _ _ _ _ f | .cmp _ _ _ _ f | .compoundAssign _ _ _ _ _ _ _ f
  | .incDec _ _ _ _ _ f | .builtin _ _ _ f => f
  | .atomicRMW (.arith _ _ _ _ _ f) .. => f
  | _ => false

/-- Whether `q` is a null pointer constant converted to a pointer
(`(void *)0`, C17 6.3.2.3p3), possibly through a chain of pointer
conversions and identity casts: a pointer that points to no object. -/
def nullStart : Expr → Bool
  | .mk (.conv .pointerToPointer x _ _ _) .. => nullStart x
  | .mk (.conv .cast x _ _ _) .. => nullStart x
  | .mk (.conv .nullToPointer _ _ _ _) .. => true
  | _ => false
termination_by structural q => q

/-- Whether `e` is the null pointer constant `(void *)0` (C17 6.3.2.3p3:
an integer constant expression of value 0 cast to `void *`, unqualified),
as the frontend gives it: a `nullToPointer` conversion to `void *`. -/
def nullVoidConst : Expr → Bool
  | .mk (.conv .nullToPointer _ _ _ _) (.mk (.pointer (.mk .void pq _)) q _) _ _ => plainQuals q && plainQuals pq
  | _ => false

/-- Why a cast of a pointer to its own type is refused (`checkConv`): for
a pointer to a function, which #808, admitting the identity casts of
object pointers (`identityPtrCast`), left refused, as fn-ptr F3b-i,
lifting the other conversions between function pointer types, does. A
cast between pointers to functions differing only in their results'
qualifiers is one: C17 6.7.6.3p5 gives a function type the unqualified
version of its declared result. -/
def identityMsg (es : Array EnumInfo) (src : QualType) : String :=
  if CType.isFnPtr src.ty then
    s!"a cast of '{QualType.show es src}' to its own type (an identity cast of a pointer to a function) is outside the slice (#808 admits the identity casts of object pointers only) until a later stage of fn-ptr F3b (#712)"
  else s!"a cast of '{QualType.show es src}' to its own type (an identity pointer cast) is outside the slice"

/-- The conversions of the slice, to type `dst`: lvalue conversion, null
pointer constants, casts to `void`, conversions between integer types
(not to `_Bool`), between pointer types of the slice (`ptrToPtrConv`,
`void *` included), between object pointer and integer types of the
slice, either way (`ptrToIntConv`, `intToPtrConv`), casts of an object
pointer of the slice to its own type (`identityPtrCast`, #808; not of a
pointer to a function, which stays refused, `identityMsg`), and
conversions of a scalar to `_Bool`. A function designator's decay (C17
6.3.2.1p4) is admitted to a pointer to its own function type of the
slice (`Ty.fn`, fn-ptr F3a), as a callee (`checkCallee`) or as a value.
`nullSrc` says the operand is the null pointer constant `(void *)0`
(`nullVoidConst`), for a `nullToPointer` conversion to a pointer to a
function. -/
def checkConv (es : Array EnumInfo) (loc : SrcPos) (k : ConvKind) (src dst : QualType) (floats : Bool := false)
    (nullSrc : Bool := false) : Result :=
  match k with
  | .lvalue | .nullToPointer | .toVoid => ok
  | .intPromotion | .usualArith | .assign | .cast | .defaultArgPromotion =>
    -- The default argument promotion of an enumerated value (C17 6.5.2.2p6,
    -- p7: an argument of a call without a prototype or a trailing one of a
    -- variadic call) is a conversion between integer types, to the
    -- enumerated type's compatible type or `int` (docs/design/ENUMS.md E5).
    -- An identity cast of a pointer (`identityPtrCast`, #808) is a no-op.
    if intToIntConv es src dst || identityPtrCast es k src dst then ok
    else match floats with
    | false =>
      -- The frontend makes a cast of a pointer to its own type an identity
      -- `cast` (lean-c-frontend `docs/AST.md`, *Conversions*), which the
      -- semantics' `Conv.int` does not cover.
      if identityConv es src dst then
        reject "slice.conv" loc (identityMsg es src)
      else
        reject "slice.conv" loc
          s!"a {ConvKind.show k} from '{QualType.show es src}' to '{QualType.show es dst}' is outside the slice (only conversions between integer types, not to _Bool)"
    | true =>
      if fltConvOk es k src dst then ok
      else if identityConv es src dst then
        reject "slice.conv" loc (identityMsg es src)
      else
        reject "slice.conv" loc
          s!"a {ConvKind.show k} from '{QualType.show es src}' to '{QualType.show es dst}' is outside the slice (only conversions between integer and floating types, not to _Bool)"
  | .pointerToPointer =>
    if ptrToPtrConv es src dst then ok else
    match CType.isFnPtr src.ty, CType.isFnPtr dst.ty with
    | true, true =>
      -- Defined by C17 (6.3.2.3p8), but one of the two function types is
      -- outside the slice (`CType.fnTyOut`: a qualified one, one without a
      -- prototype that lists parameter types, or one whose signature
      -- holds a type outside it).
      let side (what : String) (q : QualType) : Option String :=
        if CType.fnTyOut es q.ty then some s!"the {what} type: {fnHeldWhy es "it" q.ty}" else none
      let ws := (side "source" src).toList ++ (side "target" dst).toList
      let why := if ws.isEmpty then "" else " (" ++ String.intercalate "; and " ws ++ ")"
      reject "slice.conv" loc
        s!"a {ConvKind.show k} from '{QualType.show es src}' to '{QualType.show es dst}', between two pointers to function types, one of them a function type outside the slice{why}, is outside the slice"
    | true, _ | _, true =>
      -- The pinned frontend (since #887) converts a null pointer constant
      -- `(void *)0` compared with a function pointer, or cast to one, by
      -- `nullToPointer` (C17 6.3.2.3p3), the first arm. Any conversion
      -- between a pointer to a function and one to an object or `void`, by a cast or implicitly
      -- (a constraint violation then, 6.5.16.1p1, 6.5.9p2, 6.5.15p3), is
      -- no C17 conversion of a non-null value (6.3.2.3p1, p8; a null
      -- pointer converts to a null pointer, p4) but a common extension
      -- (J.5.7); the slice refuses it whatever the value.
      reject "slice.conv" loc
        s!"a {ConvKind.show k} from '{QualType.show es src}' to '{QualType.show es dst}', between a pointer to a function and a pointer to an object or to void (C17 defines a cast of a null pointer alone, 6.3.2.3p4, 6.5.4; an implicit one violates a constraint whatever the value, of assignment, 6.5.16.1p1, equality, 6.5.9p2, or a conditional's operands, 6.5.15p3; of any other value it is no C17 conversion, 6.3.2.3p1, p8, but a common extension, J.5.7, which GCC gives, and POSIX requires for 'void *'), is outside the slice"
    | _, _ =>
      reject "slice.conv" loc
        s!"a {ConvKind.show k} from '{QualType.show es src}' to '{QualType.show es dst}' is outside the slice (only between pointer types of the slice, 'void *' included)"
  -- The decay of a volatile array of the slice (`volObjTy`; c-2c), to a
  -- pointer to its element, `volatile` kept (`volPtrTy`, C17 6.3.2.1p3).
  | .arrayDecay =>
    if VerifiedCC.C.hasVolatile src then
      match src with
      | .mk (.array e (.fixed _)) _ _ =>
        if volObjTy src && (QualType.elemV? es e).isSome && QualType.sliceV? es dst == (QualType.elemV? es e).map .ptr then ok
        else reject "slice.conv" loc s!"an array-to-pointer decay of '{QualType.show es src}' is outside the slice"
      | _ => reject "slice.conv" loc s!"an array-to-pointer decay of '{QualType.show es src}' is outside the slice"
    else
    -- The operand is a designator of array type (`checkExpr` checks it),
    -- and the result a pointer to its element: a slice type, or since
    -- aggregates PR C an array of them (`QualType.elem?`: `int a[2][3]`
    -- decays to `int (*)[3]`, C17 6.3.2.1p3).
    match QualType.object? es  src, QualType.slice? es dst with
    | some _, some (.ptr e') => match src with
      | .mk (.array e (.fixed _)) _ _ => if QualType.elem? es e == some e' then ok else
          reject "slice.conv" loc "an array-to-pointer decay to another type"
      | _ => reject "slice.conv" loc
          s!"an array-to-pointer decay of '{QualType.show es src}' is outside the slice"
    -- An array of structures or unions decays to a pointer to its
    -- element: a structure or union, or since the arrays-of-structures
    -- unblocker's PR 2 an array of them (`struct S a[2][3]` to
    -- `struct S (*)[3]`, `QualType.elem?`).
    | _, some (.ptr (.comp c')) => match QualType.compObject? src, src with
      | some _, .mk (.array (.mk (.array ..) _ _) _) _ _ => reject "slice.conv" loc
          "an array-to-pointer decay to another type"
      | some (c, _), _ => if c == c' then ok else
          reject "slice.conv" loc "an array-to-pointer decay to another type"
      | none, _ => reject "slice.conv" loc
          s!"an array-to-pointer decay of '{QualType.show es src}' is outside the slice"
    | _, some (.ptr e') => match QualType.compObject? src, src with
      | some _, .mk (.array e (.fixed _)) _ _ => if QualType.elem? es e == some e' then ok else
          reject "slice.conv" loc "an array-to-pointer decay to another type"
      | _, _ => reject "slice.conv" loc
          s!"an array-to-pointer decay of '{QualType.show es src}' is outside the slice"
    | _, _ => reject "slice.conv" loc
        s!"an array-to-pointer decay of '{QualType.show es src}' is outside the slice"
  | .toBool =>
    if toBoolConv es src dst then ok else
    match floats with
    | false =>
      reject "slice.conv" loc
        s!"a conversion to _Bool from '{QualType.show es src}' to '{QualType.show es dst}' is outside the slice (only from an integer or pointer type of the slice to _Bool)"
    | true =>
      if (QualType.flt? src).isSome && QualType.slice? es dst == some (.int .bool) then ok else
      reject "slice.conv" loc
        s!"a conversion to _Bool from '{QualType.show es src}' to '{QualType.show es dst}' is outside the slice (only from an integer, floating or pointer type of the slice to _Bool)"
  | .pointerToInt =>
    if ptrToIntConv es src dst then ok else
      reject "slice.conv" loc (if CType.isFnPtr src.ty then
        s!"a {ConvKind.show k} from '{QualType.show es src}' to '{QualType.show es dst}', from a pointer to a function to an integer type (implementation-defined, C17 6.3.2.3p6), is outside the slice until fn-ptr F5"
      else
        s!"a {ConvKind.show k} from '{QualType.show es src}' to '{QualType.show es dst}' is outside the slice (only from a pointer to an object type of the slice to an integer type of the slice other than _Bool)")
  | .intToPointer =>
    if intToPtrConv es src dst then ok else
      reject "slice.conv" loc (if CType.isFnPtr dst.ty then
        s!"a {ConvKind.show k} from '{QualType.show es src}' to '{QualType.show es dst}', from an integer type to a pointer to a function (implementation-defined, C17 6.3.2.3p5), is outside the slice until fn-ptr F5"
      else
        s!"a {ConvKind.show k} from '{QualType.show es src}' to '{QualType.show es dst}' is outside the slice (only from an integer type of the slice to a pointer to an object type of the slice)")
  -- The operand is a function designator (`checkFnDesignator` checks it),
  -- and the result a pointer to its type (C17 6.3.2.1p4).
  | .functionDecay =>
    match QualType.sliceP? es dst with
    | some (.ptr (.fn r ps)) =>
      if CType.sliceV? es (.pointer src) == some (.ptr (.fn r ps)) then ok else
        reject "slice.conv" loc "a function-to-pointer decay to another type"
    | _ => reject "slice.type" loc (fnPtrTyMsg es "a function-to-pointer decay" dst)
  | .toTransparentUnion =>
    reject "slice.conv" loc s!"a {ConvKind.show k} is outside the slice"

/-- A size of `__builtin_memcpy` the slice admits: a `size_t` (`unsigned
long`) from 0 to 4096. -/
def memcpySize? (es : Array EnumInfo) (ty : QualType) (v : Int) : Option Int :=
  if QualType.slice? es ty == some (.int .ulong) && decide (0 ≤ v) && decide (v ≤ 4096) then some v else none

/-- The size of `__builtin_memcpy(d, s, n)` the slice admits, as a
number (`memcpySize?`): an integer constant or `sizeof` of type `size_t`
(`16UL`, `sizeof x`), or an integer constant of another integer type of
the slice, not `volatile`, converted to `size_t` as an argument or by a cast
(`16`, `(size_t)16`).
This is a pattern on the operand, not constant folding. The lowering
copies that many bytes by a fixed sequence of moves. A `sizeof` marked
`erasedVM` is not one: the size path does not reach `checkExpr`, and the
`__builtin_memcpy` arm of `checkNode` refuses a marked size node as
`slice.vla` itself. -/
def memcpyLen? (es : Array EnumInfo) : Expr → Option Int
  | .mk (.intConst v) ty _ _ => memcpySize? es ty v
  | .mk (.sizeofType _ v false) ty _ _ => memcpySize? es ty v
  -- The constant converted has an integer type of the slice, not
  -- `volatile` (issue #28: the judgement admits an enumerated, `__int128`
  -- or `volatile` one, which the frontend never gives a literal).
  | .mk (.conv k (.mk (.intConst v) ty₀ _ _) _ _ _) ty _ _ =>
    if (k == .assign || k == .cast) && isIntTy es ty₀ then memcpySize? es ty v else none
  | _ => none

/-- An unqualified pointer to `void`, `const` or not. -/
def isVoidPtrTy : QualType → Bool
  | .mk (.pointer (.mk .void _ _)) q _ => q.isNone
  | _ => false

/-- `void *`, with no qualifier or alignment on the pointer or on `void`:
the type of `__builtin_memcpy` (C17 7.24.2.1p1). -/
def isPlainVoidPtrTy : QualType → Bool
  | .mk (.pointer (.mk .void pq _)) q _ => plainQuals q && plainQuals pq
  | _ => false

mutual
/-- Does evaluating the expression read no object and have no side
effect? Built from constants (integer and floating), objects designated but not read (no
lvalue conversion; a string literal's array object among them), and the operators other than assignments, `++`,
`--` and calls, which the slice admits; every other form is taken to
read memory, and so are the conversions between pointers and integers
(since #440 PR 3b): a pointer-to-integer conversion can expose a block,
and an integer-to-pointer one gives the provenance of what is exposed
when it is evaluated (`C.Mem.IntToPtr`), so where it is evaluated matters
(in an automatic object's initialiser steps, retained stores out of
layout order with one in any retained value, and an integer-to-pointer one with
another retained value that may read an object or have a side effect, `checkInitOrder`, and a replicated GNU range value
with one, `checkReplicated`, are refused; a static object's initializer
is checked as its values, `checkStaticInit`). When it returns true, the
value does not depend on when in the initialiser it is evaluated (a
floating operation may still choose another NaN at each evaluation,
`Expr.floatValued`). -/
def Expr.readsNothing : Expr → Bool
  | .mk node _ _ _ => ExprNode.readsNothing node

def ExprNode.readsNothing : ExprNode → Bool
  | .var _ | .intConst _ | .floatConst _ | .stringLit _ | .sizeofType .. | .alignofType .. => true
  | .conv k e _ _ _ => k != .lvalue && k != .pointerToInt && k != .intToPointer && Expr.readsNothing e
  | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _ => Expr.readsNothing e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b => Expr.readsNothing a && Expr.readsNothing b
  | .cond c a b => Expr.readsNothing c && Expr.readsNothing a && Expr.readsNothing b
  -- The byte swap and the bit counts compute on their operand alone.
  | .builtin (.bswap _) args _ _ | .builtin (.clz _) args _ _ | .builtin (.ctz _) args _ _
  | .builtin (.popcount _) args _ _ => Expr.argsReadNothing args
  | _ => false

def Expr.argsReadNothing : Array Expr → Bool
  | ⟨es⟩ => Expr.listReadsNothing es

def Expr.listReadsNothing : List Expr → Bool
  | [] => true
  | e :: es => Expr.readsNothing e && Expr.listReadsNothing es
end

/-- A variably modified type (C17 6.7.6p3): a run-time length at some
depth, through arrays, pointers, `_Atomic` types and function return
types (parameter types are adjusted, and their lengths not compared,
docs/C-SEMANTICS.md). -/
def vmType : CType → Bool
  | .array (.mk t _ _) len => C.lenRuntime len || vmType t
  | .pointer (.mk t _ _) => vmType t
  | .atomic t _ _ => vmType t
  | .function (.mk (.mk t _ _) _ _ _) => vmType t
  | _ => false

/-- An ordinary pointer subtraction (`ptrDiff`, of a fixed stride) whose
pointee type is variably modified behind a pointer (`Row **p`, `Row
*(*q)[2]` for `typedef int Row[n]`): C17 asks the pointee types
compatible (6.5.6p3), and lengths that evaluate unequal make them not
(6.7.6.2p6), so the subtraction is undefined, but `Red.ptrDiff` does
not compare the lengths. Refused (`slice.vla`) until it does. -/
def ExprNode.vmPtrDiffFixed : ExprNode → Bool
  | .ptrDiff (.mk _ (.mk (.pointer (.mk t _ _)) _ _) _ _) (.mk _ (.mk (.pointer (.mk t' _ _)) _ _) _ _) _ =>
    vmType t || vmType t'
  | _ => false

mutual
/-- Some node of the expression satisfies `f`, at any depth: in its
operands, arguments, a compound literal's initialiser and the statements
of a statement expression. -/
def Expr.anyNode (f : ExprNode → Bool) : Ast.Expr → Bool
  | .mk n _ _ _ => f n || ExprNode.anyKid f n

def ExprNode.anyKid (f : ExprNode → Bool) : ExprNode → Bool
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .atomicFence _ | .atomicSignalFence _ | .labelAddr .. => false
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e
  | .atomicLoad e _ _ => Expr.anyNode f e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
      Expr.anyNode f a || Expr.anyNode f b
  | .cond a b c | .vmPtrAdd a b c _ | .vmPtrDiff a b c | .atomicCompareExchange a b c _ _ _ _ _
  | .vmPtrCompoundAssign a b c _ =>
      Expr.anyNode f a || Expr.anyNode f b || Expr.anyNode f c
  | .call g args _ _ => Expr.anyNode f g || Expr.anyArgs f args
  | .builtin _ args _ _ => Expr.anyArgs f args
  | .compoundLit _ steps => Expr.anySteps f steps
  | .stmtExpr _ body v => Stmt.anyArr f body || Expr.anyOpt f v

def Expr.anyArgs (f : ExprNode → Bool) : Array Ast.Expr → Bool
  | ⟨es⟩ => Expr.anyList f es

def Expr.anyList (f : ExprNode → Bool) : List Ast.Expr → Bool
  | [] => false
  | e :: es => Expr.anyNode f e || Expr.anyList f es

def Expr.anyOpt (f : ExprNode → Bool) : Option Ast.Expr → Bool
  | none => false
  | some e => Expr.anyNode f e

def Expr.anySteps (f : ExprNode → Bool) : Array InitStep → Bool
  | ⟨st⟩ => Expr.anyStepList f st

def Expr.anyStepList (f : ExprNode → Bool) : List InitStep → Bool
  | [] => false
  | .store _ e :: st => Expr.anyNode f e || Expr.anyStepList f st
  | _ :: st => Expr.anyStepList f st

/-- Some expression of the statement, at any depth, has a node that
satisfies `f`. -/
def Stmt.anyNode (f : ExprNode → Bool) : Stmt → Bool
  | .expr e => Expr.anyNode f e
  | .init _ steps => Expr.anySteps f steps
  | .block _ body => Stmt.anyArr f body
  | .ite c t e => Expr.anyNode f c || Stmt.anyNode f t || Stmt.anyNode f e
  | .while c b | .switch c b => Expr.anyNode f c || Stmt.anyNode f b
  | .doWhile b c => Stmt.anyNode f b || Expr.anyNode f c
  | .for c st b _ => Expr.anyOpt f c || Expr.anyOpt f st || Stmt.anyNode f b
  | .case _ _ b | .default b | .label _ b => Stmt.anyNode f b
  | .ret e => Expr.anyOpt f e
  | .vlaBound _ e | .vlaAlloc _ e _ | .computedGoto e => Expr.anyNode f e
  | .vlaExit _ j => Stmt.anyNode f j
  | .asm _ outs ins => Expr.anyArgs f outs || Expr.anyArgs f ins
  | .goto _ | .break | .continue | .null | .vlaFree _ | .vmDecl _ | .vmStatic .. | .pragma _ => false

def Stmt.anyArr (f : ExprNode → Bool) : Array Stmt → Bool
  | ⟨ss⟩ => Stmt.anyList f ss

def Stmt.anyList (f : ExprNode → Bool) : List Stmt → Bool
  | [] => false
  | st :: ss => Stmt.anyNode f st || Stmt.anyList f ss
end

/-- A statement expression (`Expr.anyNode`: at any depth, compound
literals' initialisers included; its value computation can then jump,
`({ goto out; 0; })`). -/
def ExprNode.isStmtExpr : ExprNode → Bool
  | .stmtExpr .. => true
  | _ => false

/-- A `return` in the scope of a variable length array (the frontend's
`vlaExit` around it) whose value has a statement expression: the
statement expression can jump (`goto`, `break`, `continue`) to a place
still in the scope (`int a[n]; a[0] = 42; return ({ goto out; 0; });
out: return a[0];`), but `Step.vlaExitS` has put the arrays on a block
frame before the value is evaluated, so the jump frees them, and a later
access is undefined where C17 and GCC return 42 (docs/C-SEMANTICS.md,
*Not covered, stuck*). Refused (`slice.vla`) until the pending return's
cleanup has a frame of its own. A statement expression in a compound
literal's initialiser counts (`return (int){ ({ goto out; 0; }) };`). -/
def vlaExitRetStmtExpr : Stmt → Bool
  | .vlaExit _ (.ret (some e)) => Expr.anyNode ExprNode.isStmtExpr e
  | _ => false

/-- The operands of a node (`C.kidsOf`'s, then a sequenced operator's
others: `&&`'s and `||`'s right operand, `?:`'s arms, `,`'s right
operand, and every argument of a builtin, evaluated or not), for
`ExprNode.volForbidden?`. -/
def ExprNode.volOperands (n : ExprNode) : List Expr :=
  (VerifiedCC.C.kidsOf n).getD [] ++ match n with
    | .logAnd _ b | .logOr _ b | .comma _ b => [b]
    | .cond _ t e => [t, e]
    | .builtin _ args _ _ => args.toList
    | _ => []

/-- An operand that is neither a designator with a volatile part nor a
pointer to an object with one, but for a pointer to volatile
(`volPtrTy`, #1190 (a)), which is an operand wherever a pointer is. -/
def volFreeOperand (e : Expr) : Bool :=
  !VerifiedCC.C.hasVolatile e.ty && (!volPointee e.ty || volPtrTy e.ty)

/-- The volatile operations outside c-2c's first flip (completeness
limits): a compound assignment, `++` or `--` of a volatile lvalue
(`C.VolRMW`; `Typed.node'` refuses it too), the address of an object
with a volatile part outside `volObjTy`, and any other use of an operand
that is not `volFreeOperand`. A designator with a volatile part is read
(`ConvKind.lvalue`), decayed (`arrayDecay`), assigned to (the left
operand of `assign`) or has its address taken. -/
def ExprNode.volForbidden? (n : ExprNode) : Option (String × String) :=
  let use (ok : Bool) : Option (String × String) := if ok then none else
    some ("slice.volatile", "an operand with a volatile part, or a pointer to an object with one, is outside the slice here (a volatile object is only read, assigned to or decayed, and a volatile array's decay only indexed, or used as an expression statement, a 'for' statement's third expression or a statement's controlling expression)")
  match n with
  | .compoundAssign _ _ l .. | .ptrCompoundAssign l .. | .incDec _ _ l .. | .ptrIncDec _ _ l _ =>
    if l.ty.quals.volatile then
      some ("slice.volatile", "a compound assignment, '++' or '--' of a volatile object is outside the slice (a volatile read-modify-write)")
    else use ((ExprNode.volOperands n).all volFreeOperand)
  | .addrOf e =>
    if VerifiedCC.C.hasVolatile e.ty && !volObjTy e.ty then
      some ("slice.volatile", "the address of an object with a volatile part is outside the slice (pointers to volatile objects)")
    else use (volFreeOperand e || volObjTy e.ty)
  | .conv .lvalue e .. | .conv .arrayDecay e .. => use (!volPointee e.ty || volPtrTy e.ty)
  | .deref p _ => use (!VerifiedCC.C.hasVolatile p.ty)
  | .ptrAdd p i _ _ => use (!VerifiedCC.C.hasVolatile p.ty && volFreeOperand i)
  | .assign l r => use ((!volPointee l.ty || volPtrTy l.ty) && volFreeOperand r)
  | _ => use ((ExprNode.volOperands n).all volFreeOperand)

/-- The expression forms outside the slice whatever their operands, with
the identifier and the reason. -/
def ExprNode.forbidden? : ExprNode → Option (String × String)
  | .floatConst _ => some ("slice.expr", "floating constants are outside the slice")
  | .sizeofType _ _ true | .alignofType _ _ true =>
    some ("slice.vla", "a sizeof or alignof whose operand, which the frontend drops, had a variable length array declarator's size expression or a variably modified typeof operand (erasedVM) is outside the slice")
  | .complexConst .. => some ("slice.complex", "complex constants are outside the slice")
  | .complexPart .. => some ("slice.complex", "__real__ and __imag__ are outside the slice")
  | .builtin .complex .. => some ("slice.complex", "__builtin_complex is outside the slice")
  | n@(.ptrDiff _ _ _) => if ExprNode.vmPtrDiffFixed n then
      some ("slice.vla", "a pointer subtraction whose pointee type is variably modified behind a pointer is outside the slice: the lengths are not compared (C17 6.5.6p3, 6.7.6.2p6)")
    else ExprNode.volForbidden? n
  | .bitField _ _ _ => some ("slice.expr", "bit-fields are outside the slice")
  -- `va_start` and `va_end` are in the slice (varargs-defs PR 1b), and
  -- `va_copy` (PR 3), on the objects `checkVaUses` allows, and `va_arg`
  -- (PR 2) at the operands and types it allows.
  | .builtin .vaArgPack .. | .builtin .vaArgPackLen .. =>
    some ("slice.builtin", "__builtin_va_arg_pack and __builtin_va_arg_pack_len are outside the slice")
  | .builtin .fabs .. | .builtin .sqrt .. => some ("slice.expr", "the floating builtins are outside the slice")
  | .builtin (.overflowP ..) .. =>
    some ("slice.builtin", "the overflow predicates (__builtin_add_overflow_p and the others) are outside the slice")
  | .builtin (.objectSize ..) .. =>
    some ("slice.builtin", "__builtin_object_size and __builtin_dynamic_object_size are outside the slice")
  | .builtin .embedder .. => some ("slice.builtin", "builtins declared by the embedder are outside the slice")
  -- `__builtin_alloca` and its variants (lean-c-frontend#365, docs/AST.md,
  -- *Builtins*): storage the frontend's model keeps until the function
  -- returns (GCC documents the aligned forms' storage as possibly
  -- released at the end of the enclosing block). The semantics'
  -- alloca rules are for the plain node (`IsAlloca`, `Step.alloca`); the
  -- aligned forms have none (stuck). Refused until milestone 9's 7c
  -- admits the plain node (`Typed` has no case for it either); the
  -- driver's profile refuses them first (`frontendProfile`).
  | .builtin (.alloca ..) .. =>
    some ("slice.builtin", "__builtin_alloca and its variants are outside the slice")
  | .compoundLit _ _ => some ("slice.expr", "compound literals are outside the slice")
  | .stmtExpr _ _ _ => some ("slice.expr", "a statement expression is outside the slice, except one at statement position with no objects and no value")
  | .vlaSizeof .. => some ("slice.vla", "sizeof of a variable length array is outside the slice")
  | .vmPtrAdd .. | .vmPtrDiff .. | .vmPtrCompoundAssign .. | .vmPtrIncDec .. =>
    some ("slice.vla", "pointer arithmetic on a pointer to a variable length array is outside the slice")
  | .vlaBoundExpr .. => some ("slice.vla", "a variable length array bound in a type name is outside the slice")
  -- Another C name of a symbol (`__asm__` labels make several share it):
  -- the symbol is the entity and its entry gives the linkage, but what the
  -- other name brings (its type, its attributes) has no rule yet
  -- (docs/C-SEMANTICS.md, *Names sharing a symbol*).
  | .var (.global _ (some n)) =>
    some ("slice.asm-shared", s!"a reference through '{n}', another name of a symbol that __asm__ labels share, is outside the slice")
  | .intPtrAddAssign .. =>
    some ("slice.expr", "a compound assignment adding a pointer to an integer (GNU) is outside the slice")
  | .atomicRMW .. | .atomicLoad .. | .atomicStore .. | .atomicExchange .. | .atomicCompareExchange ..
  | .atomicFence _ | .atomicSignalFence _ => some ("slice.atomic", "atomic operations are outside the slice")
  -- A call of a generic `libatomic` helper that the frontend's lowering of
  -- an atomic operation made (`generated`, lean-c-frontend#228,
  -- docs/AST.md, *Calls the lowering generates*): the atomic operation it
  -- stands for is outside the slice, and the generic helpers' contracts
  -- (docs/design/CONCURRENCY.md, 2.6) are not yet the semantics'.
  | .call _ _ _ true =>
    some ("slice.atomic", "a call of a libatomic helper that the lowering of an atomic operation generates is outside the slice")
  -- Builtins the semantics has no rule for: the roundings to an integral
  -- value, `copysign` and Clang's elementwise minimum and maximum
  -- (lean-c-frontend#230, #195). (`fabs`, which the frontend now also
  -- gives `float` and `long double` operands, is refused above with
  -- `sqrt`.)
  | .builtin (.toIntegral _) .. =>
    some ("slice.builtin", "__builtin_floor, __builtin_ceil, __builtin_trunc, __builtin_round, __builtin_rint and their variants are outside the slice")
  | .builtin .copysign .. => some ("slice.builtin", "__builtin_copysign and its variants are outside the slice")
  | .builtin (.elementwise _) .. =>
    some ("slice.builtin", "the elementwise minimum and maximum builtins are outside the slice")
  -- GNU labels as values (lean-c-frontend#283, docs/AST.md, *Labels as
  -- values*): the semantics has no rule for a label's address, nor for
  -- `goto *` (`checkStmt`, `slice.computed-goto`).
  | .labelAddr .. =>
    some ("slice.label-address", "the address of a label ('&&label', a GNU extension) is outside the slice")
  | n => if ExprNode.fenvAccess n then
      some ("slice.fenv", "a floating-point operation in the scope of #pragma STDC FENV_ACCESS ON is outside the slice")
    else ExprNode.volForbidden? n

/-- The expression nodes of variable length arrays and variably modified
types (`vlaSizeof`, `vlaBoundExpr`, the four `vmPtr*` nodes): refused
(`slice.vla`, `ExprNode.forbidden?`), and their operands checked beside
the refusal (`checkExpr`, `checkNode`), so that a call or a type outside
the slice that only such an operand reaches is reported with its own
diagnostic (docs/design/VLA.md, section 3.1, *The ordinary traversal*). -/
def ExprNode.isVla : ExprNode → Bool
  | .vlaSizeof .. | .vlaBoundExpr .. | .vmPtrAdd .. | .vmPtrDiff .. | .vmPtrCompoundAssign ..
  | .vmPtrIncDec .. => true
  | _ => false

/-- An expression whose value is discarded (an expression statement,
which a `for` loop's first clause also is, the loop's third clause, a
comma's left operand) is an rvalue: the
frontend lvalue-converts a designator there (C17 6.3.2.1p2), but its
`WellTyped` admits one without the conversion, which `Typed` has no rule
for (issue #28; docs/C-SEMANTICS.md, *Restrictions of the supported
domain*). -/
def checkDiscarded (e : Expr) : Result :=
  match e.cat with
  | .rvalue => ok
  | _ => reject "slice.discarded-lvalue" e.loc
      "an lvalue whose value is discarded, without its lvalue conversion, is outside the slice"

/-- The element size of a pointer subtraction is below `2 ^ 63`: the
condition selection's correctness asks of every `ptrDiff` instruction
(`Select.scaleOkB`, a scale that is positive and below `2 ^ 63`). The frontend's `WellTyped` gives only a positive size, and
`Bounds` bounds objects, not pointee types. No object of a larger
element type fits in the x86-64 Linux address space, and the frontend's
declarators already refuse such types (C17 6.5.6p9 itself bounds only
the result, not the element size).
The bound is a stated intake fact all the same (`Typed.node'`). -/
def ptrDiffScaleOk (sz : Nat) : Bool := decide (sz < 2 ^ 63)

/-- The pointer operand of pointer arithmetic (`p + i`, `p - i`, `p += i`,
`++p`), and each operand of a pointer subtraction (`p - q`), does not have type `void *`: C17 6.5.6p2 (`p + i`), p3 (`p - i`, `p - q`),
6.5.16.2p1 (`p += i`) and 6.5.3.1p2 (`++p`, as `p += 1`) ask a pointer to
a complete object type, and GCC's arithmetic on `void *` (as on `char *`, GCC's
manual, *Pointer Arith*) is an extension the slice refuses. -/
def checkNoVoidArith (es : Array EnumInfo) (loc : SrcPos) (p : Expr) : Result :=
  match QualType.sliceP? es p.ty with
  | some (.ptr .void) =>
    reject "slice.expr" loc "arithmetic on a 'void *' (a GNU extension) is outside the slice"
  | some (.ptr (.fn _ _)) =>
    reject "slice.expr" loc "arithmetic on a pointer to a function (a GNU extension) is outside the slice"
  -- A pointer to a function type outside `Ty.fn` (variadic, say):
  -- the same extension, whatever else refuses its type.
  | _ => if CType.isFnPtr p.ty.ty then
      reject "slice.expr" loc "arithmetic on a pointer to a function (a GNU extension) is outside the slice"
    else ok

/-- A comparison of pointers to functions is `==` or `!=` (C17 6.5.9p2);
a relational one (6.5.8p2 asks pointers to object types) is outside the
slice. -/
def checkFnCmp (es : Array EnumInfo) (loc : SrcPos) (op : CmpOp) (a : Expr) : Result :=
  match QualType.sliceP? es a.ty, op with
  | some (.ptr (.fn _ _)), .eq | some (.ptr (.fn _ _)), .ne => ok
  | some (.ptr (.fn _ _)), _ =>
    reject "slice.expr" loc "a relational comparison of pointers to functions is outside the slice (C17 6.5.8p2)"
  | _, _ => ok

/-- The classifier of the semantics an access through a pointer is judged
by (`Touch.repr`): `elem`, `C.elemRepr` (`*q`); `arr`, `C.arrRepr` (an
element at an index into `q`); `base`, `C.ptrCast` (a member of `*q`). -/
inductive ReprMode where
  | elem | arr | base

/-- The classifier of a mode. -/
def ReprMode.cls : ReprMode → Expr → Bool
  | .elem => C.elemRepr
  | .arr => C.arrRepr
  | .base => C.ptrCast

/-- How the classifier of `m` judges each pointer a chain of pointer
conversions to `dst` may start from (as `C.ptrConvQualOnly` follows the
chain: through pointer conversions, identity casts, the right operands of
comma expressions and assignments, both arms of conditionals, and `&*q`
and `q + 0` to `q`):
`!C.qualOnlyPtrConv start dst || cls start`, the terms of the
`pointerToPointer` arms of `C.elemRepr`, `C.arrRepr` and `C.ptrCast`. -/
def startsCls (m : ReprMode) (dst : QualType) : Expr → List Bool
  | .mk (.conv .pointerToPointer x _ _ _) .. | .mk (.conv .cast x _ _ _) .. => startsCls m dst x
  | .mk (.comma _ r) .. | .mk (.assign _ r) .. => startsCls m dst r
  | .mk (.cond _ t e) .. => startsCls m dst t ++ startsCls m dst e
  | .mk (.addrOf (.mk (.deref q _) ..)) .. => startsCls m dst q
  | .mk (.ptrAdd q (.mk (.intConst 0) ..) _ _) .. => startsCls m dst q
  | x => [!C.qualOnlyPtrConv x.ty dst || m.cls x]

/-- Whether the list holds two different values. -/
def mixed : List Bool → Bool
  | b :: bs => !bs.all (· == b)
  | [] => false

/-- Whether the pointer `q`, as the classifiers walk it (`mixedConv`), goes
through a pointer conversion between different slice types
(`identityConv`). A null
pointer constant of pointer type converted to another (`(void *)0` as an
arm of `k ? &g.c : (void *)0`, the frontend's `nullToPointer` of a
`nullToPointer`) is one too; the integer constant `0` converted to a
pointer is not. -/
def convIn (es : Array EnumInfo) : Expr → Bool
  | .mk (.conv .pointerToPointer x _ _ _) dst .. => !identityConv es x.ty dst || convIn es x
  | .mk (.conv .nullToPointer x _ _ _) dst .. =>
    ((x.ty.ty matches .pointer _) && !identityConv es x.ty dst) || convIn es x
  | .mk (.conv .cast x _ _ _) .. => convIn es x
  | .mk (.comma _ r) .. => convIn es r
  | .mk (.assign _ r) .. => convIn es r
  | .mk (.cond _ t e) .. => convIn es t || convIn es e
  | .mk (.ptrAdd q _ _ _) .. => convIn es q
  | .mk (.addrOf a) .. => convIn es a
  | .mk (.conv .arrayDecay a _ _ _) .. => convIn es a
  | .mk (.member e ..) .. => convIn es e
  | .mk (.deref q _) .. => convIn es q
  | _ => false
termination_by structural e => e

mutual
/-- Whether an access through `q`, judged by the classifier of `m`, goes
through a pointer conversion whose starts classify differently
(`startsCls`, `mixed`): one a declared object, another one that may be a
representation; or, below a conversion (`conv`), through a conditional
whose arms the classifier judges differently (`m.cls`: a conditional
reached past a start, through pointer arithmetic other than a literal 0,
as in `(void *)((k ? g.b : (unsigned char *)&g.i) + 1)`). The walk follows `q`
as the classifier does (conditionals, both arms; comma expressions and
assignments, the right operand; pointer arithmetic, the pointer, an index
other than 0 turning `C.elemRepr` into `C.arrRepr`; `&*q`, `q`; the
address or decay of a member, its structure or union, `mixedLv`) and,
below a conversion, the starts of its chain (`mixedStarts`). Each
conversion and conditional is judged on its own, so a sibling arm cannot
mask a mixed one (`k ? (char *)(j ? (void *)&g.c : (void *)&g.i) :
(char *)&x`), and the work is polynomial in the size of `q`. A
conditional above every conversion is judged only when an arm goes
through a conversion between different types (`convIn`:
`*(k ? &g.c : (char *)&g.i)`, refused); `*(k ? &g.c : q)`, with none, is
not. -/
def mixedConv (es : Array EnumInfo) : Bool → ReprMode → Expr → Bool
  | _, m, .mk (.conv .pointerToPointer x _ _ _) dst .. => mixed (startsCls m dst x) || mixedStarts es m x
  | c, m, .mk (.conv .cast x _ _ _) .. => mixedConv es c m x
  | c, m, .mk (.comma _ r) .. => mixedConv es c m r
  | c, m, .mk (.assign _ r) .. => mixedConv es c m r
  | c, m, .mk (.cond _ t e) .. =>
    ((c || convIn es t || convIn es e) && m.cls t != m.cls e) || mixedConv es c m t || mixedConv es c m e
  | c, .elem, .mk (.ptrAdd q (.mk (.intConst 0) ..) _ _) .. => mixedConv es c .elem q
  | c, .elem, .mk (.ptrAdd q _ _ _) .. => mixedConv es c .arr q
  | c, m, .mk (.ptrAdd q _ _ _) .. => mixedConv es c m q
  | c, .arr, .mk (.addrOf (.mk (.deref q _) ..)) .. => mixedConv es c .arr q
  | _, .arr, .mk (.addrOf _) .. => false
  | c, m, .mk (.addrOf a) .. => mixedLv es c (m matches .base) a
  | c, m, .mk (.conv .arrayDecay a _ _ _) .. => mixedLv es c (m matches .base) a
  | _, _, _ => false
termination_by structural _ _ e => e
/-- `mixedConv` below a conversion of each start of the chain `x` (as
`startsCls`). -/
def mixedStarts (es : Array EnumInfo) : ReprMode → Expr → Bool
  | m, .mk (.conv .pointerToPointer x _ _ _) .. => mixedStarts es m x
  | m, .mk (.conv .cast x _ _ _) .. => mixedStarts es m x
  | m, .mk (.comma _ r) .. => mixedStarts es m r
  | m, .mk (.assign _ r) .. => mixedStarts es m r
  | m, .mk (.cond _ t e) .. => mixedStarts es m t || mixedStarts es m e
  | m, .mk (.addrOf (.mk (.deref q _) ..)) .. => mixedStarts es m q
  | m, .mk (.ptrAdd q (.mk (.intConst 0) ..) _ _) .. => mixedStarts es m q
  -- A start: a pointer that is none of the above, so only pointer
  -- arithmetic, `&` and decay lead further (as for `mixedConv`).
  | .elem, .mk (.ptrAdd q _ _ _) .. => mixedConv es true .arr q
  | m, .mk (.ptrAdd q _ _ _) .. => mixedConv es true m q
  | .arr, .mk (.addrOf _) .. => false
  | m, .mk (.addrOf a) .. => mixedLv es true (m matches .base) a
  | m, .mk (.conv .arrayDecay a _ _ _) .. => mixedLv es true (m matches .base) a
  | _, _ => false
termination_by structural _ e => e
/-- `mixedConv` through the lvalue `a` whose address or decay the
classifier looks at, as `C.lvRepr` (`mb` false) and `C.memberBaseCast`
(`mb` true) do: a member access, through its structure or union
(`C.memberBaseCast`); `*q`, through `q`, as `C.elemRepr` (for `C.lvRepr`)
or `C.ptrCast` (for `C.memberBaseCast`) judges it. `C.arrRepr` looks at
no lvalue but an array's (its decay; `&*q` is `q`). -/
def mixedLv (es : Array EnumInfo) : Bool → Bool → Expr → Bool
  | c, _, .mk (.member e ..) .. => mixedLv es c true e
  | c, false, .mk (.deref q _) .. => mixedConv es c .elem q
  | c, true, .mk (.deref q _) .. => mixedConv es c .base q
  | _, _, _ => false
termination_by structural _ _ e => e
end

/-- Whether the pointer `q` is a pointer value read from an object (an
lvalue conversion: a variable, a member, an element, `*pp`) or returned
by a call, possibly through a chain of pointer conversions and identity
casts applied to it directly. `C.elemRepr` flags such a pointer whatever
the conversions; `C.ptrCast` still judges its conversion chain. -/
def directBase : Expr → Bool
  | .mk (.conv .pointerToPointer x _ _ _) .. => directBase x
  | .mk (.conv .cast x _ _ _) .. => directBase x
  | .mk (.conv .lvalue _ _ _ _) .. => true
  | .mk (.call ..) .. => true
  | _ => false
termination_by structural q => q

/-- `directBase`, or a conversion from an integer (`(int *)n`, since #440
PR 3b), through a chain of pointer conversions and identity casts applied
to it directly: the bases of an element access `slice.pun` admits
(`goodPun`). `C.elemRepr` flags an access through a conversion from an
integer as it does one through a pointer read from an object. -/
def punBase : Expr → Bool
  | .mk (.conv .pointerToPointer x _ _ _) .. => punBase x
  | .mk (.conv .cast x _ _ _) .. => punBase x
  | .mk (.conv .intToPointer _ _ _ _) .. => true
  -- Since #361 P1: pointer arithmetic, of any offset, and `&*q` (which is
  -- `q`, 6.5.3.2p3), at any place in the chain. `C.elemRepr` and
  -- `C.arrRepr` flag an access through every such chain, as they flag
  -- `*p` for a pointer `p` read from an object
  -- (`Frontend.PunFacts.punBase_repr`).
  | .mk (.ptrAdd q _ _ _) .. => punBase q
  | .mk (.addrOf (.mk (.deref q _) ..)) .. => punBase q
  | q => directBase q
termination_by structural q => q

/-- Since #361 P1: whether the pointer `q` is the address of a variable
of an integer type (one with an integer chunk, `C.chunkOf`), through a chain of
pointer conversions, identity casts and pointer arithmetic applied to it
directly: `(unsigned char *)&x`, `((unsigned char *)&x)[1]` for an
`unsigned x`. An access
through it is to the bytes of that variable's object, which no other
declared object overlaps (a variable is its own object, never a member
of a union). The semantics classifies a byte access through it as a
representation access (`C.elemRepr`), which conflicts with an unsequenced
access to the variable (`Touch.Same`: `(x = 1) + (*(unsigned char *)&x
= 2)` modifies the representation of `x` twice), the model choice that
a byte view of `x` is an access to `x`. A union member's address
(`(unsigned char *)&g.i`) or a structure's is no such start: a view of
a member of a union could designate another member it overlaps. Nor is a
pointer variable's (`((unsigned char *)&p)[0]`): a byte read of a
pointer object is docs/C-SEMANTICS.md `c17-143` and `c17-144`'s (`varView`
is false of it; its inline read passes `checkCondArms` since the
`slice.pun` read lift, as a read in place, and its inline store stays
refused). -/
def varView (es : Array EnumInfo) : Expr → Bool
  | .mk (.conv .pointerToPointer x _ _ _) .. => varView es x
  | .mk (.conv .cast x _ _ _) .. => varView es x
  | .mk (.ptrAdd q _ _ _) .. => varView es q
  | .mk (.addrOf (.mk (.var _) vty _ _)) .. => (C.chunkOf Target.x86_64_linux es vty.ty matches some (.int ..))
  | _ => false
termination_by structural q => q

/-- Since #361 P1: whether an access of type `ty` is of a chunk other
than one byte (`C.chunkOf`, `C.Chunk.size`): an integer wider than a
character, a pointer, a floating value. The semantics' classification
of the access's lvalue (`Touch.repr`) is read only for an access of one
byte (`Touch.Same`), so for such an access it changes nothing
(`Frontend.PunFacts.wideChunk_size`, `C.Touch.same_repr_left`,
`C.Touch.same_repr_right`, `C.writeClash_repr`). A type with no chunk (a
structure, a union, an array, a bit-field) is not one: an access of a
member or element of it is classified through it. -/
def wideChunk (es : Array EnumInfo) (ty : QualType) : Bool :=
  match C.chunkOf Target.x86_64_linux es ty.ty with
  | some c => c.size != 1
  | none => false

/-- Whether two types have the same structure once the qualifier records
(`Quals`: C's const, volatile and restrict, and the GNU alignment, which
is no C qualifier) are dropped along their consecutive pointer and array
layers, either way; below those layers the types are compared by
`CType.same`, which ignores typedef names and keeps the qualifiers inside
a function or atomic type. For example `double *` and `const volatile
double *` (C17 6.3.2.3p2 converts the first to the second). Unlike
`identityConv`, also of types outside the slice; `startsTC` uses it only
there (#1034). -/
def sameButQuals : CType → CType → Bool
  | .pointer (.mk a _ _), .pointer (.mk b _ _) => sameButQuals a b
  | .array (.mk a _ _) n, .array (.mk b _ _) m => sameButQuals a b && decide (n = m)
  | a, b => CType.same a b

/-- Whether a start of the chain of pointer conversions `q` to `dst` (as
`C.ptrConvQualOnly` follows it: pointer conversions, identity casts, the
right operands of comma expressions and assignments, both arms of
conditionals, `&*q` and `q + 0`) has a type other than `dst` other than
in qualifiers (`identityConv` false, also of a pointer pointee, and,
when either type is outside the slice, not `sameButQuals`: such a type,
`const volatile double *` for one, which the type checks refuse for
itself, has no `identityConv`; between two types of the slice
`identityConv` alone decides, as before #1034): the chain is not a round
trip. -/
def startsTC (es : Array EnumInfo) (dst : QualType) : Expr → Bool
  | .mk (.conv .pointerToPointer x _ _ _) .. | .mk (.conv .cast x _ _ _) .. => startsTC es dst x
  | .mk (.comma _ r) .. | .mk (.assign _ r) .. => startsTC es dst r
  | .mk (.cond _ t e) .. => startsTC es dst t || startsTC es dst e
  | .mk (.addrOf (.mk (.deref q _) ..)) .. => startsTC es dst q
  | .mk (.ptrAdd q (.mk (.intConst 0) ..) _ _) .. => startsTC es dst q
  | x => !(identityConv es x.ty dst ||
      ((QualType.slice? es x.ty).isNone || (QualType.slice? es dst).isNone) && sameButQuals x.ty.ty dst.ty)
termination_by structural q => q

/-- Whether the pointer `q`, as the classifiers walk it (as `convIn`),
goes through a pointer conversion to an object pointer type that is not
a round trip (`startsTC`): one that changes the type the classification
of the access is judged against. A conversion to `void *` is only a hop
of a chain, judged at the conversion ending it. A conversion from an
integer (`(struct s *)n`, admitted since #440 PR 3b) is one too: like a
type-changing pointer conversion, `C.ptrCast` flags a member access
through it as a possible representation access. -/
def tcIn (es : Array EnumInfo) : Expr → Bool
  | .mk (.conv .pointerToPointer x _ _ _) dst .. =>
    ((!(dst.ty matches .pointer (.mk .void _ _))) && startsTC es dst x) || tcIn es x
  | .mk (.conv .intToPointer _ _ _ _) .. => true
  | .mk (.conv .cast x _ _ _) .. => tcIn es x
  | .mk (.comma _ r) .. => tcIn es r
  | .mk (.assign _ r) .. => tcIn es r
  | .mk (.cond _ t e) .. => tcIn es t || tcIn es e
  | .mk (.ptrAdd q _ _ _) .. => tcIn es q
  | .mk (.addrOf a) .. => tcIn es a
  | .mk (.conv .arrayDecay a _ _ _) .. => tcIn es a
  | .mk (.member e ..) .. => tcIn es e
  | .mk (.deref q _) .. => tcIn es q
  | _ => false
termination_by structural e => e

/-- The recognised forms of an access through a type-changing conversion
(`tcIn`) the intake accepts: an element access (`*q`, `q[i]`; not a
member of `*q`) through a chain of conversions and pointer arithmetic
applied directly to a pointer read from an object, returned by a call or
converted from an integer (`punBase`: `*(int *)p`, `((unsigned char
*)p)[i]`, `*((int *)v + 1)`, `*(int *)n`, and since #361 P1
`((unsigned char *)p + 8)[1]`), which the semantics classifies as it
does `*p`, whatever the conversion; and since #361 P1 an element access
through a chain applied to the address of a variable of a scalar type
(`varView`: `*(unsigned char *)&x`). A member access through such a
chain is refused (`((struct s *)n)->c`) unless its type is wider than a
byte (`wideChunk`, `checkCondArms`), its member path is one the semantics
recognises (`memberPun`), or it is read in place (`checkCondArms`'s `rd`). -/
def goodPun (es : Array EnumInfo) : ReprMode → Expr → Bool
  | .base, _ => false
  | _, q => punBase q || varView es q

/-- Since #599's C2 (ledger 182:a): the accesses through a type-changing
conversion whose member path the semantics recognises, by its own
functions: `*q` with `C.addrPath q` (the element of a member array a
path names, `((const struct normal_encoding *)enc)->type[i]`) and a
member of `*q` with `C.ptrRoot q` (`((union u *)&g.i)->c`; the operand
`*q` itself, of a structure or union type, is checked as `.elem` too,
and its own aggregate touches are flagged whatever its classification,
`C.aggTouches`). The
semantics clears the flag of such an access where the block's declared
layout holds its path (`C.MemberRepr`). Where it keeps it, the access is
either undefined in C17 or one of `C.MemberRepr`'s completeness limits,
which can conflict spuriously only with an unsequenced write that may
share its bytes, which `slice.pun-unseq` refuses (`fullChecks`;
docs/C-SEMANTICS.md, *`slice.pun` and member chains*). -/
def memberPun : ReprMode → QualType → Expr → Bool
  | .elem, ty, q => (C.addrPath q).isSome || ((ty.ty matches .composite _) && C.ptrRoot q)
  | .base, _, q => C.ptrRoot q
  | .arr, _, _ => false

/-- An access of type `ty` through `q` that `slice.pun` admits only by
`memberPun` or, since the `slice.pun` read lift, because it is read in
place (`checkCondArms`'s `rd`): a type-changing conversion (`tcIn`) outside
the recognised forms (`goodPun`), of a byte, or of an aggregate (a
structure, union or array, which has no chunk), such as the `struct T`
operand of `.c` in `((struct S *)&g)->t.c`, whose own member is not
checked again. `slice.pun-unseq` refuses every such access beside a
nested write through a union member or a pointer (`fullChecks`;
docs/C-SEMANTICS.md, *`slice.pun` and member chains*). It is computed for
every such node, refused or not: a node `slice.pun` refuses is out
whatever this says. -/
def pun2 (es : Array EnumInfo) (m : ReprMode) (ty : QualType) (q : Expr) : Bool :=
  tcIn es q && !goodPun es m q && !wideChunk es ty

/-- Interim refusal (#221, Codex rounds 5 to 8): an access through the
pointer `q` (`*q`: `ReprMode.elem`; a member of `*q`: `ReprMode.base`)
that goes through a pointer conversion whose starts, through the arms of
the conditionals of its chain, the semantics classifies differently
(`mixedConv`): one an access to a declared object, the other one that may
be to a representation (`*(char *)(k ? (void *)&g.c : (void *)&g.i)`).
The semantics classifies the access syntactically, before an arm is
chosen, so it would flag the access even when the arm chosen designates
a member (C17 6.5.15p4 evaluates only that arm): a spurious unsequenced
conflict, kept out of the intake. Starts classified alike pass this
check (`*(char *)(k ? (void *)&g.c : (void *)&g.c)`), and so does a
conditional no conversion is applied to, unless an arm goes through a
conversion between different types (`convIn`: `*(k ? &g.c : (char *)&g.i)`
is refused, `*(k ? &g.c : q)` stays in, as before the void-pointer
intake); passing it, the access may still be refused by the `slice.pun`
check below (`*(k ? (unsigned char *)v : (unsigned char *)w)`, a
conditional outside `goodPun`). `*q` is checked as
`ReprMode.elem` also when it is the operand of a member access, where
the semantics classifies by `C.ptrCast` (both are checked there):
conservative, as the intake does not see the context of `*q`.

Also refused (`slice.pun`, Codex rounds 14 to 16; decision 72): an
access through `q` when `q` goes through a type-changing pointer
conversion (`tcIn`: not a round trip), unless it has a recognised form
(`goodPun`): `*q` or `q[i]` with `q` a chain of conversions and
pointer arithmetic applied
directly to a pointer read from an object, returned by a call or (since
#440 PR 3b) converted from an integer (`*(int *)n`; since #361 P1 with
offsets anywhere in the chain, `((unsigned char *)p + 8)[1]`), or since
#361 P1 applied to the address of a variable of a scalar type
(`varView`: `*(unsigned char *)&x`); never a member access through such
a chain, except, since #599's C2, one whose member path the semantics
recognises (`memberPun`; docs/C-SEMANTICS.md, *`slice.pun` and member
chains*, with `slice.pun-unseq` beside it). Nor is an access refused, since #361 P1, whose type has a chunk
other than one byte (`wideChunk`: `*(long *)&g.i`, `((struct s *)v)->a`
for an `int a`, `&((struct s *)v)->a`): the semantics reads the
classification only for a byte access (`Touch.Same`), so it cannot be
spurious for this one. `mixedConv` is checked first, so where it
applies (`((const struct s *)(k ? &g : (struct s *)n))->a`) the
refusal is `slice.expr`'s, not this one's.
Since the `slice.pun` read lift (docs/C-SEMANTICS.md, *`slice.pun` and
member chains*, the second class), an access outside those forms is
admitted when it is read in place (`rd`, computed by `checkNode`): its
lvalue is the operand of an lvalue conversion, possibly through member
accesses (`E.m`, to `E`) and through `*` of an array's decay or of that
decay plus an index (`E.a[i]`, `*(E.a + i)`, to the array lvalue `E.a`),
which consume its designation in the same expression. The access is then
a load, and it stays under `slice.pun-unseq` (`pun2`). A store, a
read-modify-write, the operand of `&` (`&*` included), an array's decay
used as a value (an argument, a returned pointer, an operand of `+` not
under `*`), and the operand of a structure assignment, which `checkNode`
checks without its lvalue conversion, are not read in place: these stay
refused (a copy or store of a pointer's bytes is `c17-143`'s and
`c17-152`'s, and an address that leaves the expression is #455's).

Without `rd`, everything else is refused, conservatively: a byte access written
inline through the address of a member or of a structure or union
(`*(unsigned char *)&g.i`, `((unsigned char *)&s)[1]`), a forward
cast to a first member (`((union U *)&h)->c`, 6.7.2.1p15), arithmetic
between conversions (`((union U *)((unsigned char *)&g + 1 - 1))->c`),
conditionals, an access of a structure, union or array type (a member
or element of it is classified through it), and a byte member access
through any type-changing conversion (`((struct s *)v)->c`) or a
conversion from an integer (`((struct s *)n)->c`, since #440 PR 3b). C17 makes many of these
designate a declared member, which the semantics' syntactic
classification cannot tell from a representation access, so an
unsequenced store to an overlapping member would be a spurious conflict.
Round trips through `void *` alone and qualifier-only conversions pass
this check (see `tcIn`; `mixedConv` is checked first). Conservative: may refuse other spellings C17 defines (#361);
subobject provenance (ledger decision 52) widens both lists. -/
def checkCondArms (es : Array EnumInfo) (m : ReprMode) (rd : Bool) (loc : SrcPos) (ty : QualType) (q : Expr) : Result :=
  if mixedConv es false m q then
    reject "slice.expr" loc
      "a pointer conversion of a conditional whose arms the semantics classifies differently (one a member access, the other a possible representation access) is outside the slice"
  else if tcIn es q && !goodPun es m q && !wideChunk es ty && !memberPun m ty q && !rd then
    reject "slice.pun" loc
      "a type-changing pointer conversion used inline for an access other than a read in place (a store, a read-modify-write, an address taken or an array decay used as a value) is outside the slice until subobject provenance (see Slice.checkCondArms)"
  else ok

/-- The pointer is an array's decay (`a` decayed, as a value). -/
def Expr.isDecay : Expr → Bool
  | .mk (.conv .arrayDecay ..) .. => true
  | _ => false

/-- The pointer operand of `*` is an array's decay, or that decay plus or
minus one offset (`a[i]`, `*(a + i)`, `*(a - i)`): the element it designates is in the array, so
the array lvalue's designation is consumed by the `*` (`checkNode`'s `rd`). -/
def Expr.decayProj : Expr → Bool
  | .mk (.conv .arrayDecay ..) .. => true
  | .mk (.ptrAdd p _ _ _) .. => Expr.isDecay p
  | _ => false

/-- `checkCondArms` for a member access `e.m`, with `e` the operand: when
`e` is `*q`, the semantics classifies the access by `C.ptrCast q`
(`C.memberBaseCast`); `ty` is the member's type, and `rd` whether the
member access is read in place (`checkCondArms`). -/
def checkMemberCondArms (es : Array EnumInfo) (rd : Bool) (loc : SrcPos) (ty : QualType) : Expr → Result
  | .mk (.deref q _) .. => checkCondArms es .base rd loc ty q
  | _ => ok

/-- The callee is a named function's decay (a direct call, `checkCallee`),
which `checkNode` does not check as an expression; any other callee is
(a call through a pointer to a function). -/
def calleeDirect : Expr → Bool
  | .mk (.conv .functionDecay (.mk (.var (.global _ _)) _ _ _) _ _ _) _ _ _ => true
  | _ => false

/-- The reason a node whose own type is refused (`checkExpr`, which then
walks no further) has from its operation as well, for the messages:
arithmetic on a pointer to a function (a GNU extension), a conversion
from or to one (`checkConv`'s reason: J.5.7's or
F5's; an identity cast of one, `identityMsg`, #808's). (The address of a function, `&f`, is in the slice since fn-ptr
F3b-i: its own refusal is removed, and `&f` and its designator are
checked as any other expression, for its type and, say, a designator
`checkFnDesignator` refuses, `slice.asm-shared`.) -/
def refusedOpWhy (es : Array EnumInfo) (loc : SrcPos) (ty : QualType) : ExprNode → Result
  | .ptrAdd p _ _ _ | .ptrCompoundAssign p _ _ _ | .ptrIncDec _ _ p _ =>
    if CType.isFnPtr p.ty.ty then checkNoVoidArith es loc p else ok
  | .conv .cast e _ _ _ =>
    -- Identity up to typedef spelling (`CType.same`), as the frontend
    -- classifies the cast (C17 6.7.8p3).
    if CType.isFnPtr e.ty.ty && CType.same e.ty.ty ty.ty then reject "slice.conv" loc (identityMsg es e.ty) else ok
  | .conv k e _ _ _ =>
    if (k == .pointerToPointer || k == .pointerToInt || k == .intToPointer || k == .nullToPointer) &&
        (CType.isFnPtr e.ty.ty || CType.isFnPtr ty.ty) then
      checkConv es loc k e.ty ty (nullSrc := nullVoidConst e)
    else ok
  | _ => ok

/-- The shape of a structure assignment of the slice (`checkExpr`): `l =
r` of a structure or union type, the right operand the lvalue
conversion of a designator `e`, all four of the same entry of the unit's
table (C17 6.5.16.1p1: compatible types, which the frontend gives one
entry), neither designator volatile (`C.Red.assignAgg` and
`C.Red.loadAgg` have no rule for a volatile one). That the entry is one
the slice assigns is `checkAggAssign`'s. -/
def aggAssignShape (ty : QualType) (l e : Expr) (rty : QualType) : Bool :=
  match ty.ty, l.ty.ty, e.ty.ty, rty.ty with
  | .composite c, .composite c₁, .composite c₂, .composite c₃ =>
    c == c₁ && c == c₂ && c == c₃ && !l.ty.quals.volatile && !e.ty.quals.volatile
  | _, _, _, _ => false

/-- **The operand of `return x;` of a structure result returned in
memory** (Quake Q5 PR 4; `Typed.retMem`, #1359): the lvalue conversion
(C17 6.3.2.1p2) of the name of a local `x`, declared not volatile, of a
structure type. `checkStmt` admits it only in the body of a definition
`retMemDefOk` admits (`memRes`), whose result `Typed.retMem` asks to be
of the same structure type, so this admits no other return of a
structure. A source
operand the frontend elaborates to this node (a `_Generic` selecting
`x`, 6.5.1.1p3) is admitted with it. -/
def retMemOperand : Expr → Bool
  | .mk (.conv .lvalue (.mk (.var (.local _)) xt _ _) _ _ _) t _ _ =>
    match t.ty, xt.ty with
    | .composite c, .composite c' => c == c' && !xt.quals.volatile
    | _, _ => false
  | _ => false

/-- A structure or union assignment: an `.assign` node of a structure or
union type (`checkExpr` admits it where its value is discarded). -/
def isAggAssign (ty : QualType) : ExprNode → Bool
  | .assign .. =>
    match ty.ty with
    | .composite _ => true
    | _ => false
  | _ => false

/-- Why the value of a structure assignment is refused. -/
def aggValueMsg : String :=
  "the value of a structure assignment is used; the slice admits one only where its value is discarded (as a statement, a for loop's third clause, the left operand of a comma, or cast to void)"

/-- Why a structure assignment of another shape is refused. -/
def aggShapeMsg : String :=
  "a structure or union assignment between different or volatile types is outside the slice"

/-- Why a structure assignment from a value that is no lvalue is refused. -/
def aggRhsMsg : String :=
  "a structure or union assignment whose right operand is not an lvalue (a call's result, a conditional, a comma, a cast or another assignment) is outside the slice"

mutual
/-- Check an expression: its form is in the slice (`ExprNode.forbidden?`),
its type is a slice type or `void` (or, for a variable, an object type of
the slice), and its operands are in the slice. An expression of a form or
type outside the slice is reported once, without its operands.
`discarded` says that the value of the expression is discarded: it is an
expression statement, the third clause of a `for`, the operand of a cast to
`void` or the left operand of a comma (C17 6.8.3p2, 6.8.5.3p1, 6.3.2.2p1,
6.5.17p2). With `floats` (the floats slice, the compiled language
since #692's S3b, `check`), a floating constant of type `float` or `double` is in the
slice, and so is an expression or a variable of a floating type
(`QualType.flt?`). `rd` says that the expression is part of a designation
that the eventual load consumes, read in place (`checkCondArms`): set by
an lvalue conversion for its operand, and passed on only through member
accesses, `*` of an array's decay (or of that decay plus one pointer
offset), that offset's pointer operand and that decay; every other operand
is checked with `rd` false. -/
def checkExpr (es : Array EnumInfo) : Expr → (discarded : Bool := false) → (floats : Bool := false) → (rd : Bool := false) → Result
  | .mk node ty _ loc, discarded, false, rd =>
    match ExprNode.forbidden? node with
    | some (id, msg) => reject id loc msg ++ (if ExprNode.isVla node then checkNode es loc ty rd node else ok)
    | none =>
      match node with
      -- A string literal designates its array object (`C.Red.stringLit`;
      -- the unit's literals are checked by `checkStrings`).
      | .var _ | .deref .. | .member _ _ _ | .stringLit _ => checkObjTyV es loc (ExprNode.what node) ty ++ checkNode es loc ty rd node
      -- Its value (the destination, a `void *`) is admitted only where it is
      -- discarded: an intake policy (the lowering gives it, as `Red.memcpy`
      -- does), kept from before `void *` was a slice type.
      | .builtin .memcpy .. =>
        if discarded then checkNode es loc ty rd node else
          reject "slice.expr" loc
            "the value of __builtin_memcpy is used; the slice admits it only where its value is discarded (as a statement, or cast to void)"
      | _ =>
        if isVoidTy ty || (QualType.sliceP? es ty).isSome then checkNode es loc ty rd node
        -- A structure assignment, only where its value is discarded; its
        -- operands are `checkNode`'s.
        else if isAggAssign ty node then
          (if discarded then checkNode es loc ty rd node else reject "slice.expr" loc aggValueMsg)
        else checkTy es loc (ExprNode.what node) ty ++ refusedOpWhy es loc ty node
  | .mk node ty _ loc, discarded, true, rd =>
    match node with
    -- A floating constant of type `float` or `double` (`C.Red.floatConst`;
    -- `Typed` checks that its bit pattern is of the type's format).
    | .floatConst _ => checkTy es loc (ExprNode.what node) ty true
    | _ =>
    match ExprNode.forbidden? node with
    | some (id, msg) => reject id loc msg ++ (if ExprNode.isVla node then checkNode es loc ty rd node true else ok)
    | none =>
      match node with
      | .var _ | .deref .. | .member _ _ _ | .stringLit _ =>
        checkObjTyV es loc (ExprNode.what node) ty true ++ checkNode es loc ty rd node true
      | .builtin .memcpy .. =>
        if discarded then checkNode es loc ty rd node true else
          reject "slice.expr" loc
            "the value of __builtin_memcpy is used; the slice admits it only where its value is discarded (as a statement, or cast to void)"
      | _ =>
        if isVoidTy ty || (QualType.sliceP? es ty).isSome || (QualType.flt? ty).isSome then checkNode es loc ty rd node true
        else if isAggAssign ty node then
          (if discarded then checkNode es loc ty rd node true else reject "slice.expr" loc aggValueMsg)
        else checkTy es loc (ExprNode.what node) ty true ++ refusedOpWhy es loc ty node

def checkNode (es : Array EnumInfo) (loc : SrcPos) (ty : QualType) (rd : Bool) : ExprNode → (floats : Bool := false) → Result
  | .var (.local _), _ => ok
  | .var (.global s none), _ => refer s
  | .var (.global _ (some n)), _ =>
    reject "slice.asm-shared" loc s!"a reference through '{n}', another name of a symbol that __asm__ labels share, is outside the slice"
  -- Integer constants; `sizeof` and `_Alignof` of a type that is not a
  -- variable length array are integer constants too (C17 6.5.3.4p2, p3),
  -- whose operand is not evaluated, so its type is not checked.
  | .intConst _, _ | .sizeofType .., _ | .alignofType .., _ => ok
  -- A string literal's object is the unit's, no symbol (`checkStrings`).
  | .stringLit _, _ => ok
  -- Refused by `ExprNode.forbidden?` before this is reached.
  | .labelAddr .., _ =>
    reject "slice.label-address" loc "the address of a label ('&&label', a GNU extension) is outside the slice"
  | .conv .toVoid e _ _ _, fl => checkConv es loc .toVoid e.ty ty fl ++ checkExpr es e (discarded := true) (floats := fl)
  -- A function designator's decay (C17 6.3.2.1p4): its operand is no
  -- object, so it is checked as a designator, not as an expression.
  | .conv .functionDecay e _ _ _, fl => checkConv es loc .functionDecay e.ty ty fl ++ checkFnDesignator es loc e fl
  -- The operand of an lvalue conversion is read in place (`rd`, for
  -- `checkCondArms`), and so is an array lvalue whose decay is read in
  -- place: the designations of `*`, `[]` and `.` above it are consumed
  -- by the read.
  | .conv k e cst _ _, fl =>
    (if k == .pointerToPointer && !cst && enumPtrCompat e.ty ty then
      reject "slice.conv" loc s!"an implicit conversion from '{QualType.show es e.ty}' to '{QualType.show es ty}', pointers to compatible types that differ through an enumerated type, is outside the slice: C17 keeps the pointer's value there (6.7.2.2p4, 6.3p2, 6.5.9p2, 6.5.16.1p2), and the semantics takes it as a conversion between different pointer types, with its alignment requirement; use one pointer type (a cast is in the slice, but is C17 6.3.2.3p7's conversion, with that alignment requirement)"
    else ok) ++
    checkConv es loc k e.ty ty fl (nullVoidConst e) ++
      checkExpr es e (floats := fl) (rd := (k matches .lvalue) || rd && (k matches .arrayDecay))
  | .unary _ k e, false =>
    (if intKind k then ok else reject "slice.expr" loc "a unary operator outside integer arithmetic") ++
      checkExpr es e
  -- With `floats`, also `-x` on a floating operand (`C.Red.fneg`).
  | .unary op k e, true =>
    (if intKind k || (op == .neg && fltKind k) then ok else
      reject "slice.expr" loc
        s!"a unary operator computed in type '{ArithKind.showIn es k ty}', outside integer arithmetic and floating negation") ++
      checkExpr es e (floats := true)
  | .logNot e, fl => checkExpr es e (floats := fl)
  | .arith _ k a b _, false =>
    (if intKind k then ok else reject "slice.expr" loc "an arithmetic operator outside integer arithmetic") ++
      checkExpr es a ++ checkExpr es b
  -- With `floats`, also `+ - * /` in a floating type (`C.Red.farith`).
  | .arith op k a b _, true =>
    (if intKind k || (fltKind k && fltOp op) then ok else
      reject "slice.expr" loc
        s!"an arithmetic operator computed in type '{ArithKind.showIn es k ty}', outside integer arithmetic and floating + - * /") ++
      checkExpr es a (floats := true) ++ checkExpr es b (floats := true)
  | .cmp op k a b _, false =>
    -- The operands' type is named. After `checkExpr`'s early checks (a
    -- comparison node on which the frontend has set `fenvAccess` is
    -- `slice.fenv` before any of this), a refused floating, `__int128` or
    -- complex comparison reaches this `slice.expr` refusal, as its result
    -- is an int; the arithmetic and unary operators above, whose refused
    -- kinds give a result type outside the slice, are refused first as
    -- `slice.type`, which names it. In an arithmetic comparison both
    -- elaborated operands have the common type, the frontend having
    -- inserted the usual arithmetic conversions (C17 6.5.8p3, 6.5.9p4).
    (if cmpKind k then ok else
      reject "slice.expr" loc
        s!"a comparison of '{QualType.show es a.ty}' values outside the supported integer and pointer comparisons") ++
      checkFnCmp es loc op a ++ checkExpr es a ++ checkExpr es b
  -- With `floats`, also a floating comparison (`C.Red.cmpFlt`).
  | .cmp op k a b _, true =>
    (if cmpKind k || fltCmpKind k then ok else
      reject "slice.expr" loc
        s!"a comparison of '{QualType.show es a.ty}' values outside the supported integer, floating and pointer comparisons") ++
      checkFnCmp es loc op a ++ checkExpr es a (floats := true) ++ checkExpr es b (floats := true)
  | .ptrAdd p i _ _, fl =>
    checkNoVoidArith es loc p ++ checkExpr es p (floats := fl) (rd := rd && Expr.isDecay p) ++ checkExpr es i (floats := fl)
  -- Pointer subtraction (`C.Red.ptrDiff`, C17 6.5.6p9). Not of `void *`
  -- operands: a constraint violation (6.5.6p3 asks pointers to complete
  -- object types), which GNU C defines with an element size of 1. Not
  -- with an element size of `2 ^ 63` or more (`ptrDiffScaleOk`). Of an
  -- integer result type (`Red.ptrDiff`'s `ty.ty = .int k`; the frontend
  -- gives `ptrdiff_t`): not an enumerated one, which has a slice type
  -- since docs/design/ENUMS.md E3-i.
  | .ptrDiff a b sz, fl =>
    (if ty.ty matches .int _ then ok else
      reject "slice.type" loc s!"a pointer subtraction of type '{QualType.show es ty}' is outside the slice") ++
    checkNoVoidArith es loc a ++ checkNoVoidArith es loc b ++
      (if ptrDiffScaleOk sz then ok else
        reject "slice.expr" loc "a pointer subtraction whose element size is 2^63 bytes or more is outside the slice") ++
      checkExpr es a (floats := fl) ++ checkExpr es b (floats := fl)
  | .comma a b, fl =>
    checkDiscarded a ++ checkExpr es a (discarded := true) (floats := fl) ++ checkExpr es b (floats := fl)
  | .logAnd a b, fl | .logOr a b, fl => checkExpr es a (floats := fl) ++ checkExpr es b (floats := fl)
  -- A structure assignment (`aggAssignShape`; whether the slice assigns the
  -- structure is `checkAggAssign`'s): its operands are designators, the
  -- right one under its lvalue conversion, which is checked here, not as
  -- a value of the structure type.
  | .assign a b, fl =>
    match ty.ty with
    | .composite _ =>
      match b with
      | .mk (.conv .lvalue e _ _ _) rty _ _ =>
        if aggAssignShape ty a e rty then checkExpr es a (floats := fl) ++ checkExpr es e (floats := fl)
        else reject "slice.type" loc aggShapeMsg
      | _ => reject "slice.type" loc aggRhsMsg
    | _ => checkExpr es a (floats := fl) ++ checkExpr es b (floats := fl)
  | .cond c a b, fl => checkExpr es c (floats := fl) ++ checkExpr es a (floats := fl) ++ checkExpr es b (floats := fl)
  -- Whether `*e` is a subscript (its flag) does not change what it does.
  | .deref e _, fl => checkCondArms es .elem rd loc ty e ++ checkExpr es e (floats := fl) (rd := rd && Expr.decayProj e)
  -- Of a function designator (`&f`, `&*fp`; C17 6.5.3.2p3, fn-ptr
  -- F3b-i): its operand is no object, so it is checked as a designator,
  -- as a decay's is, and the result is a pointer to its type.
  -- Not `&*E` for a call `E` (or a comma or conditional that gives a
  -- call's value unconverted, `Expr.callValued`), of any pointer type
  -- (`derefCallCheck`):
  -- the model evaluates the `*` that C17 6.5.3.2p3 cancels, so a call
  -- reaching its closing brace, defined when the value is discarded
  -- (6.9.1p12), has no value to dereference (c17-162, #908).
  | .addrOf e, fl =>
    match e.ty.ty with
    | .function _ =>
      derefCallCheck loc e ++
      (match QualType.sliceP? es ty with
       | some (.ptr (.fn r ps)) =>
         if CType.sliceV? es (.pointer e.ty) == some (.ptr (.fn r ps)) then ok else
           reject "slice.expr" loc "the address of a function at another type"
       | _ => reject "slice.type" loc (fnPtrTyMsg es "the address of a function" ty)) ++
      checkFnDesignator es loc e fl
    | _ => derefCallCheck loc e ++ checkExpr es e (floats := fl)
  -- The operand designates a structure or union (`Typed.lvalue`); the
  -- member exists, and its structure or union is in the slice
  -- (`checkComps`). A member of a type outside the slice (a pointer to
  -- a function type with a `long double` parameter, say) is refused by type where it is used:
  -- every node using it has a type outside the slice (an lvalue
  -- conversion, `&`, a decay), refused before its operands are reached.
  | .member e _ _, fl =>
    checkMemberCondArms es rd loc ty e ++ checkExpr es e (floats := fl) (rd := rd)
  | .compoundAssign _ k a b ct c₁ c₂ _, false =>
    (if intKind k && isIntTy es ct && compoundConvOk c₁ c₂ then ok else
      reject "slice.expr" loc "a compound assignment outside integer arithmetic") ++
    (if notBoolTy es a.ty then ok else
      reject "slice.expr" loc "a compound assignment to a _Bool is outside the slice") ++
      checkExpr es a ++ checkExpr es b
  -- With `floats`, also one computed in a floating type, `+ - * /`
  -- (`C.Red.fcompound`, `C.FltCompoundInSlice`), converting to it by the
  -- usual arithmetic conversions and back as if by assignment.
  | .compoundAssign op k a b ct c₁ c₂ _, true =>
    (if intKind k && isIntTy es ct && compoundConvOk c₁ c₂ ||
        fltKind k && (QualType.flt? ct).isSome && fltOp op && c₁ == .usualArith && c₂ == .assign then ok else
      reject "slice.expr" loc
        s!"a compound assignment computed in type '{ArithKind.showIn es k ct}', outside integer arithmetic and floating + - * /") ++
    (if notBoolTy es a.ty then ok else
      reject "slice.expr" loc "a compound assignment to a _Bool is outside the slice") ++
      checkExpr es a (floats := true) ++ checkExpr es b (floats := true)
  | .ptrCompoundAssign a i _ _, fl => checkNoVoidArith es loc a ++ checkExpr es a (floats := fl) ++ checkExpr es i (floats := fl)
  | .incDec _ _ a k ct _, false =>
    (if intKind k && isIntTy es ct then ok else
      reject "slice.expr" loc "'++' or '--' outside integer arithmetic") ++
    (if notBoolTy es a.ty then ok else
      reject "slice.expr" loc "'++' or '--' of a _Bool is outside the slice") ++ checkExpr es a
  -- With `floats`, also on a floating object (`C.Red.fincDec`).
  | .incDec _ _ a k ct _, true =>
    (if intKind k && isIntTy es ct || fltKind k && (QualType.flt? ct).isSome then ok else
      reject "slice.expr" loc
        s!"'++' or '--' computed in type '{ArithKind.showIn es k ct}', outside integer and floating arithmetic") ++
    (if notBoolTy es a.ty then ok else
      reject "slice.expr" loc "'++' or '--' of a _Bool is outside the slice") ++ checkExpr es a (floats := true)
  | .ptrIncDec _ _ a _, fl => checkNoVoidArith es loc a ++ checkExpr es a (floats := fl)
  | .call fn args fty _, fl =>
    checkCallee es loc fn fty args fl ++ (if calleeDirect fn then ok else checkExpr es fn (floats := fl)) ++
      checkArgs es args fl
  -- `__builtin_memcpy(d, s, n)`: two pointers converted to `void *` and
  -- `const void *` (the frontend's form), whose operands are checked, and
  -- a constant size (`memcpyLen?`).
  -- Its own type is `void *` (issue #28: the judgement admits a
  -- qualified pointer, or `const void *`, which the frontend never gives it).
  | .builtin .memcpy ⟨[d, s, n]⟩ _ _, fl =>
    (if isPlainVoidPtrTy ty then ok else
      reject "slice.expr" loc "a __builtin_memcpy whose type is not 'void *'") ++
    checkMemcpyPtr es loc d fl ++ checkMemcpyPtr es loc s fl ++
      (if (memcpyLen? es n).isSome then ok
       else if (match n.node with | .sizeofType _ _ true | .alignofType _ _ true => true | _ => false) then
        reject "slice.vla" n.loc
          "a sizeof or alignof whose operand, which the frontend drops, had a variable length array declarator's size expression or a variably modified typeof operand (erasedVM) is outside the slice"
       else
        reject "slice.expr" loc
          "the size of __builtin_memcpy must be an integer literal (possibly cast) or a sizeof, from 0 to 4096, and a converted literal must have an integer type of the slice (an enumerated one of the slice included), not volatile; other constant expressions, such as 1 + 1, are refused")
  | .builtin .memcpy .., _ => reject "slice.expr" loc "__builtin_memcpy with other than three operands"
  -- The byte swap, the bit counts, `__builtin_unreachable`,
  -- `__builtin_trap` and the overflow-checking builtins
  -- (the others
  -- are rejected by `checkExpr`, `ExprNode.forbidden?`); `Typed` checks
  -- their operand and result types. The name the builtin was called by
  -- (`__builtin_clzl` or `__builtin_clzll`) does not change what it does.
  | .builtin b args _ _, fl => checkBuiltinTy es loc b args ty ++ checkArgs es args fl
  -- The VLA nodes (`ExprNode.isVla`), refused by `checkExpr`
  -- (`slice.vla`), which checks their operands here beside the refusal:
  -- a bound, a canonical size and a stride, as ordinary expressions.
  | .vlaSizeof _ e, fl => checkExpr es e (floats := fl)
  | .vlaBoundExpr _ e r, fl => checkExpr es e (floats := fl) ++ checkExpr es r (floats := fl)
  | .vmPtrAdd a b c _, fl | .vmPtrDiff a b c, fl | .vmPtrCompoundAssign a b c _, fl =>
    checkExpr es a (floats := fl) ++ checkExpr es b (floats := fl) ++ checkExpr es c (floats := fl)
  | .vmPtrIncDec _ _ a b, fl => checkExpr es a (floats := fl) ++ checkExpr es b (floats := fl)
  -- `va_arg(e, T)`: its operand is an expression of its own
  -- (`checkVaUses` checks its type and `T`).
  | .vaArg e, fl => checkExpr es e (floats := fl)
  -- Rejected by `checkExpr` (`ExprNode.forbidden?`; a floating constant
  -- with `floats` is checked there).
  | .floatConst _, _ | .complexConst .., _ | .bitField _ _ _, _ | .complexPart .., _ | .intPtrAddAssign .., _
  | .compoundLit _ _, _ | .stmtExpr _ _ _, _ | .atomicLoad .., _ | .atomicStore .., _
  | .atomicExchange .., _ | .atomicRMW .., _ | .atomicCompareExchange .., _ | .atomicFence _, _
  | .atomicSignalFence _, _ => ok

/-- A pointer operand of `__builtin_memcpy`: a pointer to an object type
converted to `void *` or `const void *`; the pointer is checked as an
expression (`Typed` checks that it has a pointer type of the slice).
The operands designate objects (C17 7.24.2.1p2): a pointer to a function
converted to `void *` is no C17 conversion but a cast of a null pointer
(6.3.2.3p1, p4, p8, 6.5.4; implicitly, as an argument, a constraint
violation whatever the value, 6.5.2.2p2, 6.5.16.1p1), and stays
outside the slice after fn-ptr F3b-i; a copy of a function pointer
object's bytes passes `&fp`, which designates that object. -/
def checkMemcpyPtr (es : Array EnumInfo) (loc : SrcPos) : Expr → (floats : Bool := false) → Result
  | .mk (.conv .pointerToPointer e cast _ _) ty _ _, fl =>
    if (QualType.slice? es e.ty).any Ty.isFnPtr || CType.isFnPtr e.ty.ty then
      reject "slice.conv" loc s!"a __builtin_memcpy operand converted from a pointer to a function to '{QualType.show es ty}' (C17 defines a cast of a null pointer alone, 6.3.2.3p4, 6.5.4{if cast then "" else "; the argument's implicit conversion violates a constraint whatever the value, 6.5.2.2p2, 6.5.16.1p1"}; of any other value it is no C17 conversion, 6.3.2.3p1, p8, but a common extension, J.5.7, which GCC and POSIX give) is outside the slice; to copy the pointer itself, pass its address ('&fp')"
    -- Not of or to a pointer to a volatile object (#1190 (a), c-2c;
    -- `Typed.node'`'s `pointerToPointer` arm).
    else if volPointee e.ty || volPtrTy e.ty || volPointee ty then
      reject "slice.volatile" loc "a __builtin_memcpy operand that is, or is converted to, a pointer to volatile is outside the slice (pointers to volatile objects)"
    else if isVoidPtrTy ty then checkExpr es e (floats := fl) else
      reject "slice.expr" loc "a __builtin_memcpy operand that is not a pointer converted to 'void *'"
  | _, _ => reject "slice.expr" loc "a __builtin_memcpy operand that is not a pointer converted to 'void *'"

/-- The most INTEGER-class arguments a call passes: six in the integer
argument registers and up to sixteen more on the stack, in the caller's
128-byte outgoing argument area (psABI §3.2.3; `Open.argWindow`,
`Frame.outArea`). A call of a variadic function, which can pass more
than its type's parameters (or only them, C17 6.5.2.2p7), is bounded by
this here (`checkVaArgs`, `Typed.callArity`). Arguments are counted per
register class (`intCount`, `sseCount`): a floating one (with the floats
flag) goes in a vector register, at most `maxSseArgs` of them. `Bounds`
bounds the parameters of the unit's definitions, of the declarations it
uses and of its calls' function types by the same counts
(`Bounds.maxParams`, `maxSseArgs`), so a fixed-arity call passes at most
these many too. -/
def maxCallArgs : Nat := 22

/-- The most SSE-class (`float`, `double`) arguments a call passes, or
parameters a function has: eight, all in `%xmm0`-`%xmm7` (psABI
§3.2.3); none goes on the stack, which the slice does not compile. -/
def maxSseArgs : Nat := 8

/-- A parameter or argument type of class SSE (psABI §3.2.3): `float`
or `double` (`QualType.flt?`); every other type of the slice is of
class INTEGER. -/
def sseTy (q : QualType) : Bool := (QualType.flt? q).isSome

/-- The number of types of `ts` counted against the INTEGER limit: those
not of class SSE (`sseTy`). Every such type the slice admits is of class
INTEGER; a type outside the slice (a `_Complex` one, say, which the ABI
may pass in SSE registers) is counted here too, and has its own type
refusal, so the class the count diagnostics name holds of every
argument and parameter that passes the intake. -/
def intCount (ts : List QualType) : Nat := (ts.filter (!sseTy ·)).length

/-- The number of types of class SSE in `ts` (`sseTy`). -/
def sseCount (ts : List QualType) : Nat := (ts.filter sseTy).length

/-- A trailing argument of a variadic call, of type `q` after the
default argument promotions (C17 6.5.2.2p7): a scalar type of the slice
(`QualType.slice?`), or, with `floats`, unqualified `double` (#868). A
`float` argument is promoted to `double`, so none is passed as a `float`;
one would be refused, as would a `long double`. -/
def checkVaArgTy (es : Array EnumInfo) (loc : SrcPos) (name : String) (q : QualType) (floats : Bool) : Result :=
  match floats, QualType.sliceP? es q, QualType.flt? q with
  | _, some _, _ => ok
  | true, none, some .double => ok
  | true, none, _ => typeReject es loc s!"a variadic argument of '{name}'" q
      "(only the integer types other than __int128, double, and pointers to slice types, to float and double, to void, to structures and unions and to arrays of slice types, of structures and unions and of float and double, of fixed, positive lengths in every dimension, const or not, not volatile, and double unqualified)"
  | false, none, _ => checkTy es loc s!"a variadic argument of '{name}'" q

/-- The trailing arguments of a call through a variadic function type
`fty` (those past its named parameters, `Slice.callType`): each has,
after the default argument promotions (C17 6.5.2.2p7), a scalar type of
the slice or, with `floats`, `double` (`checkVaArgTy`), a pointer to a
function among them (passed as any pointer, fn-ptr F3b-i), and not a
structure or union (`C.VarAggs`) or an enumerated type (no variadic
class, `C.vaClass`; the promotions give an enumerated argument its
compatible integer type or `int`, `enumVaReject`); and the call passes, at the types of
`callType`, at most `maxCallArgs` arguments of class INTEGER and
`maxSseArgs` of class SSE (its floating ones, named and trailing, with
the floats flag). The count diagnostics name the call's `callee`: a
named function's by default, or, for a call through a pointer (fn-ptr
F3d), "a pointer to a variadic function"; they say what they count
(`intCount` charges every argument but a `float` or `double` to the
INTEGER limit, one of a type outside the slice included, which has its
own refusal). `name` labels the callee in a trailing argument's
diagnostic ("a variadic argument of 'name'"). -/
def checkVaArgs (es : Array EnumInfo) (loc : SrcPos) (name : String) (fty : FunType) (args : Array Expr) (floats : Bool := false)
    (callee : String := s!"the variadic function '{name}'") : Result :=
  if fty.variadic then
    (if intCount (callType fty args).params ≤ maxCallArgs then ok else
      reject "slice.call" loc
        s!"a call of {callee} passes {intCount (callType fty args).params} arguments counted as of class INTEGER (every argument but a float or double); the slice passes at most {maxCallArgs}") ++
    (if sseCount (callType fty args).params ≤ maxSseArgs then ok else
      reject "slice.call" loc
        s!"a call of {callee} passes {sseCount (callType fty args).params} arguments counted as of class SSE (its float and double ones); the slice passes at most {maxSseArgs}, all in registers") ++
    (args.toList.drop fty.params.length).foldl
      (fun acc a => acc ++ if CType.enumVal a.ty.ty then enumVaReject es loc s!"a variadic argument of '{name}'" a.ty
        else if CType.fnPtrHeld a.ty.ty then checkTy es loc s!"a variadic argument of '{name}'" a.ty
        else checkVaArgTy es loc name a.ty floats) ok
  else ok

/-- The arguments of a call without a prototype, which it passes at
their own types (`callType`), hold no pointer to a function: those would
be parameters of the call's type, which F3b-i admits only with a
prototype (`checkSigTy`); nor are they of an enumerated type
(`enumVaReject`: the default argument promotions convert one). -/
def checkUnprotoArgs (es : Array EnumInfo) (loc : SrcPos) (name : String) (fty : FunType) (args : Array Expr) : Result :=
  if fty.prototyped then ok else
    args.toList.foldl (fun acc a => acc ++ if CType.enumVal a.ty.ty then
      enumVaReject es loc s!"an argument of '{name}', called without a prototype," a.ty
      else if CType.fnPtrHeld a.ty.ty then
      checkSigTy es loc s!"an argument of '{name}', called without a prototype," a.ty else ok) ok

/-- The callee of a call: the decayed designator of a named function,
called through a function type of the slice, with its trailing
arguments, if it is variadic, of the slice's scalar types or, with
`floats`, `double` (`checkVaArgs`, `checkVaArgTy`); or, since fn-ptr
F3a, a value of a pointer to a function type of the slice (`Ty.fn`),
called through its pointee's type, with its trailing arguments, if that
type is variadic (fn-ptr F3d), as a direct call's (`checkVaArgs`). -/
def checkCallee (es : Array EnumInfo) (loc : SrcPos) (fn : Expr) (fty : FunType) (args : Array Expr) (floats : Bool := false) : Result :=
  match fn with
  | .mk (.conv .functionDecay (.mk (.var (.global f none)) _ _ _) _ _ _) _ _ _ =>
    refer f ++ checkFunType es loc f fty floats ++ checkVaArgs es loc f fty args floats ++
      checkUnprotoArgs es loc f fty args
  | .mk (.conv .functionDecay (.mk (.var (.global _ (some n))) _ _ _) _ _ _) _ _ _ =>
    reject "slice.asm-shared" loc s!"a call through '{n}', another name of a symbol that __asm__ labels share, is outside the slice"
  -- A call through a pointer to a function (fn-ptr F3a, C17 6.5.2.2p1):
  -- `fp(x)`, `ops[i](a, b)`, `(*fp)(x)`. Its type is the pointee's, which
  -- is prototyped, or since fn-ptr F3e without a prototype (`Ty.fn`), with
  -- at most `maxCallArgs` (22) named
  -- parameters in all, whatever their classes. Since fn-ptr F3c its
  -- parameters and result may be `float` or `double` (`sigPart?`),
  -- checked at the flag (`checkFunType`), at most `maxSseArgs` (8) of the
  -- parameters of class SSE. `Bounds` caps every call's type at 22
  -- INTEGER and 8 SSE parameters counted apart (`Bounds.maxParams`), so
  -- 22 named `int`s and a named `double` pass `Bounds` and are refused here. Since
  -- fn-ptr F3d the type may be variadic: its trailing arguments are
  -- checked as a direct variadic call's, at most `maxCallArgs` INTEGER
  -- and `maxSseArgs` SSE arguments of the call type counted apart
  -- (`checkVaArgs`, which names "a pointer to a variadic function"). A
  -- type without a prototype (fn-ptr F3e, `pp->procedure(pp->arg)`
  -- through `void (*)()`) lists no parameters; its arguments are
  -- `unprotoCallOk`'s.
  | _ =>
    match QualType.sliceP? es fn.ty with
    | some (.ptr (.fn _ _)) => checkFunType es loc "the called function" fty floats ++
      (if fty.params.length ≤ maxCallArgs then ok else
        reject "slice.call" loc
          s!"a call through a pointer to a function with {fty.params.length} parameters; the slice passes at most {maxCallArgs}") ++
      (if sseCount fty.params ≤ maxSseArgs then ok else
        reject "slice.call" loc
          s!"a call through a pointer to a function with {sseCount fty.params} parameters of class SSE; the slice passes at most {maxSseArgs}") ++
      checkVaArgs es loc "the called pointer" fty args floats "a pointer to a variadic function"
    | _ =>
      if CType.isFnPtr fn.ty.ty then reject "slice.type" loc (fnPtrTyMsg es "the called pointer" fn.ty) else
      reject "slice.expr" loc "only calls of a named function or through a pointer to a function of the slice are in the slice"

/-- A function designator as a decay's operand (C17 6.3.2.1p4): a named
function, or the dereference of a pointer to a function (`*fp`,
6.5.3.2p4), whose operand is checked as an expression. A function
named as a GNU builtin is a declaration that shadows the builtin, as in
GCC 14: the frontend refuses an external one
(`unsupported.builtin-redeclaration`, lean-c-frontend #477), so a
designator of that name is the unit's own internal function. -/
def checkFnDesignator (es : Array EnumInfo) (loc : SrcPos) : Expr → (floats : Bool := false) → Result
  | .mk (.var (.global f none)) _ _ _, _ => refer f
  | .mk (.var (.global _ (some n))) _ _ _, _ =>
    reject "slice.asm-shared" loc s!"a reference through '{n}', another name of a symbol that __asm__ labels share, is outside the slice"
  | .mk (.deref p _) _ _ _, fl => checkExpr es p (floats := fl)
  | _, _ => reject "slice.expr" loc "only a named function or the dereference of a pointer to a function decays to a pointer in the slice"

def checkArgs (es : Array EnumInfo) : Array Expr → (floats : Bool := false) → Result
  | ⟨xs⟩, fl => checkExprList es xs fl

def checkExprList (es : Array EnumInfo) : List Expr → (floats : Bool := false) → Result
  | [], _ => ok
  | e :: xs, fl => checkExpr es e (floats := fl) ++ checkExprList es xs fl
end

/-! ## Statements -/

/-- The subobjects the slice initialises: the whole object, an element
of an array, or a member of a structure or union, and their subobjects
in turn (which exist, and are no bit-fields: `checkComps`). -/
def pathOk : Array SubobjectStep → Bool
  | _ => true

/-- An initialisation step of a local: a store into, or the zero
initialisation of, the whole object or a subobject (`pathOk`). -/
def checkInitStep (es : Array EnumInfo) (loc : SrcPos) : InitStep → (floats : Bool := false) → Result
  | .store path v, fl =>
    (if pathOk path then ok else
      reject "slice.init" v.loc "an initialiser of this subobject is outside the slice") ++
      checkExpr es v (floats := fl)
  | .zero path, _ =>
    if pathOk path then ok else
      reject "slice.init" loc "an initialiser of this subobject is outside the slice"
  -- A character or wide array initialised from a string literal: checked
  -- with the object's type (`compInitStep`, `strArrOk`).
  | .string _ _ _, _ => ok

/-! ### GNU range designators without a temporary

A GNU range designator (`[lo ... hi] = x`) whose value the frontend
finds free of side effects and object reads, by a syntactic test over
the operands its traversal keeps (both arms of a conditional: `[0 ... 1]
= 1 ? 7 : n` gets a temporary, though it reads nothing, C17 6.5.15p4;
not a fixed-size `sizeof` operand or an unselected `_Generic`
association: `sizeof(n + 1)` gets none), gets no `__range.N` temporary, and neither
does a range of one element (`lo = hi`); the frontend holds the value
of any other range in one (`checkLocal`), since lean-c-frontend's
decision 56 (lean-c-frontend#318) for a value that reads an object. For
a range without a temporary the frontend repeats each leaf of `x` at each
element of the range: an expression as a store of the same elaborated
expression, at the same position, evaluated once per element (a string
as a string step, `{}` as a zero step). GCC's documentation promises only that its
side effects happen once; GCC can recompute a side-effect-free value at
each store (GCC 11.5 at `-O0 -fPIE`, for `[0 ... 2] = &x`), or compute
it once (`[0 ... 2] = i + 1`). The semantics makes an initialiser's
writes in the frontend's order (`Step.initStore`: the first pending
step) and evaluates its values in any order (`Step.initEarly`: C17
6.7.9p23 leaves them indeterminately sequenced; a value with the
implicit conversion as if by assignment, `convAtWrite`, only as the head
step; none early while a store assigning a range temporary is pending,
`RangeTemp`), so a replicated value that reads an object (`{[0 ... 1] = i, [2]
= ++i}` before decision 56, or a direct AST client's) is treated as the
expanded list `{i, i, ++i}`: an execution evaluates the increment
between the two reads of `i`, giving the elements values the one
evaluation of the written `i` cannot give them (found while writing PR
#174). C17 itself gives no order for
the extension's two evaluations of one written value. The slice accepts
a replicated value only when its evaluations cannot differ: when it
reads no object and has no side effect (`Expr.readsNothing`, which also
excludes an `.intToPointer` or `.pointerToInt` conversion, not a null
pointer constant or a `_Bool` conversion, since #440 PR 3b: each evaluation of `(int *)((unsigned long)a + sizeof a)` may give
its own provenance, so `[0 ... 1] = (int *)16` is refused too), and
does not compute with floating values (`Expr.floatValued`: each
evaluation of `0.0 / 0.0` may give its own NaN). -/


/-- The expression on an initialisation step reads nothing
(`Expr.readsNothing`). The pinned frontend evaluates every value of a
local's initialiser at its own step, in place (lean-c-frontend's decision
56, lean-c-frontend#318: no value is hoisted into a temporary before the
object's stores), so an ordinary self-reference needs no special case for
a hoist. The step's expression need not be the one written in C: a GNU
range's `__range.N` temporary, one per qualifying expression leaf, gives
that leaf's first surviving store an assignment to the temporary and its
later ones a read of it (no assignment when every store of that leaf is
overridden)
(`replicatedAt?` counts both). -/
def Expr.initPure (v : Expr) : Bool := Expr.readsNothing v

/-- A value that computes with floating values: of a real or complex
floating type other than a constant, or with a floating arithmetic or
unary operation, a floating comparison or a conversion from a floating
operand anywhere in it (`(int)1.0`, `0.0 == 1.0`, `(int)((double)0 +
(double)1)`); a conservative syntactic test, which refuses exact
operations such as `1.0 + 1.0` too. A floating constant under none of
those is not one: `!1.5` has an integer result, a comparison of the
constant with 0 (C17 6.5.3.3p5), whose evaluations agree. Its
evaluations may differ even when it reads nothing: an operation with a
NaN result may give any quiet NaN (`SemTestsFloat.zero_div_zero`), and
one on a signalling NaN any of several results (`SemTestsFloat.snan_any`),
so the two stores of a replicated `[0 ... 1] = 0.0 / 0.0` may get
different bits where one evaluation would give both the same. -/
def Expr.floatValued : Expr → Bool
  | .mk (.floatConst _) _ _ _ | .mk (.complexConst ..) _ _ _ => false
  | e@(.mk _ (.mk t _ _) _ _) =>
    (t matches .float _ || t matches .complex _) ||
      Expr.anyNode (fun
        | .arith _ k _ _ _ | .unary _ k _ => !(k matches .signed _ || k matches .unsigned _)
        | .cmp _ k _ _ _ => !(k matches .signed _ || k matches .unsigned _ || k matches .pointer)
        | .conv _ (.mk _ (.mk (.float _) _ _) _ _) _ _ _ | .conv _ (.mk _ (.mk (.complex _) _ _) _ _) _ _ _ => true
        | _ => false) e

/-- The first of two adjacent positions with the same offset. -/
def adjacentOffset? : List SrcPos → Option SrcPos
  | a :: b :: rest => if a.offset == b.offset then some a else adjacentOffset? (b :: rest)
  | _ => none

/-- The position of a value stored by two steps of one initialiser, when
it reads an object or has a side effect (`Expr.initPure`), or computes
with floating values (`Expr.floatValued`): a GNU range
designator's value, replicated without a temporary. A replicated value is
the same expression at the same position (the frontend's elaboration of a
range). Two values are taken to be one when their positions have the same
byte `offset`, which identifies a token occurrence in the preprocessed
text (unlike the line and column, which `#line` can repeat): distinct
values that only share a position the frontend made up (offset 0) are
refused too, as a precaution. The later stores of a range whose value is
held in a `__range.N` temporary (one with side effects or that reads an
object), which read the temporary, are reported here as well, when two
stores of the value survive the overrides (the first, which assigns the
temporary, counts: `int a[2] = {[0 ... 1] = n};` is reported), once per initialiser however many
ranges; `checkLocal` reports each temporary besides, once per temporary
(`int a[4] = {[0 ... 1] = n, [2 ... 3] = m};` gets three `slice.range`s).
Telling a temporary from a user's `__range`, renamed
`__range.N` too, needs the function's objects. The positions are sorted by offset, so
that equal ones are adjacent. -/
def replicatedAt? (steps : List InitStep) : Option SrcPos :=
  let ps := steps.filterMap fun
    | .store _ v => if Expr.initPure v && !Expr.floatValued v then none else some v.loc
    | _ => none
  adjacentOffset? (ps.mergeSort fun a b => decide (a.offset ≤ b.offset))

/-- An initialiser of a local repeats no value that reads an object
(`replicatedAt?`). -/
def checkReplicated (steps : Array InitStep) : Result :=
  match replicatedAt? steps.toList with
  | some pos => reject "slice.range" pos
      "a GNU range designator's value is stored into several elements, each store evaluating it again (or reading the temporary the frontend holds it in), and the slice cannot establish that the evaluations give one value: they may read an object another initialiser's side effect changes between them, convert an integer to a pointer, which takes the provenance exposed when it runs, or compute with floating values, whose NaN results may differ; a conversion of a pointer to an integer, which may expose its block, is refused as reading an object"
  | none => ok

/-- The first of the positions that comes before the position before it
(a smaller byte `offset`). -/
def descentAt? : List SrcPos → Option SrcPos
  | a :: b :: rest => if b.offset < a.offset then some b else descentAt? (b :: rest)
  | _ => none

/-- The place of a subobject step in layout order: a member's index (in
declaration order, which is layout order for a structure; a union's
members all start at offset 0, and its initialiser stores one of them),
or an element's. -/
def subobjectPlace : SubobjectStep → Nat
  | .member _ i | .element i => i

/-- Whether path `a` comes no later than path `b` in layout order: the
lexicographic order of their steps' places (a subobject before the
subobjects after it, and before its own subobjects). -/
def pathLayoutLE : List SubobjectStep → List SubobjectStep → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => subobjectPlace a < subobjectPlace b || (subobjectPlace a == subobjectPlace b && pathLayoutLE as bs)

/-- A store's path and value. -/
abbrev PathStore := List SubobjectStep × Expr

/-- The maximal runs of stores in layout order (`pathLayoutLE`), in list
order: a list already in layout order is one run. -/
def storeRuns : List PathStore → List (List PathStore)
  | [] => []
  | a :: as => match storeRuns as with
    | (b :: r) :: rs => if pathLayoutLE a.1 b.1 then (a :: b :: r) :: rs else [a] :: (b :: r) :: rs
    | rs => [a] :: rs

/-- Merge two runs, stably (the first run's store first among equal
places); `n` bounds the steps, structurally, and is the runs' total
length. -/
def mergeStores : Nat → List PathStore → List PathStore → List PathStore
  | 0, as, bs => as ++ bs
  | _ + 1, [], bs => bs
  | _ + 1, as, [] => as
  | n + 1, a :: as, b :: bs =>
    if pathLayoutLE a.1 b.1 then a :: mergeStores n as (b :: bs) else b :: mergeStores n (a :: as) bs

/-- Merge adjacent runs. -/
def mergeRunPairs : List (List PathStore) → List (List PathStore)
  | a :: b :: rest => mergeStores (a.length + b.length) a b :: mergeRunPairs rest
  | rs => rs

/-- Merge the runs into one, halving their number in each pass; `n`
bounds the passes and is the number of runs. -/
def mergeRuns : Nat → List (List PathStore) → List PathStore
  | _, [] => []
  | _, [r] => r
  | 0, rs => rs.flatten
  | n + 1, rs => mergeRuns n (mergeRunPairs rs)

/-- The stores' values in the layout order of their subobjects: the
frontend gives the steps in initialiser-list order
(lean-c-frontend#166), and this stably sorts the stores by their paths
(`pathLayoutLE`), so stores of one subobject keep their list order. It is
a natural merge sort, structural so that `decide` evaluates it: linear
for a list already in layout order (one without designators), and
`O(n log n)` otherwise. -/
def layoutStores (steps : List InitStep) : List Expr :=
  let stores := steps.filterMap fun
    | .store p v => some (p.toList, v)
    | _ => none
  let rs := storeRuns stores
  (mergeRuns rs.length rs).map (·.2)

/-- The position of a store's value written in the source before the
value of the store before it in layout order (`layoutStores`): an
initialiser list whose designators put its source order, which is the
order of the frontend's steps, out of the layout order (`int a[2] =
{[1] = x, [0] = y}`). The source order of two values is that of their
positions' byte offsets (see `replicatedAt?`). A GNU range's replicated
value, which repeats one position at each of its elements, is a descent
too when a later initialiser comes between two of its elements in layout
order (`{[0 ... 1].x = 1, [0].y = ...}`). -/
def layoutDescentAt? (steps : List InitStep) : Option SrcPos :=
  descentAt? ((layoutStores steps).map (·.loc))

/-- The position of a retained value of an initialiser with an
integer-to-pointer conversion in it, when another retained value may read
an object or have a side effect (`Expr.initPure`), at another position
(a GNU range's copies of one value share its position: `checkReplicated`
refuses those, and two values a position made up by the frontend, offset
0, shares are refused there too). An
integer-to-pointer conversion takes the provenance of what is exposed
when it is evaluated (`C.Mem.IntToPtr`), and C17 6.7.9p23 leaves the
evaluations of the values indeterminately sequenced. In
`int *v[2] = {(int *)((unsigned long)a + 3 * sizeof(int)), (int *)(unsigned long)b};`,
with private `static int a[2], b[2];` and `b` placed just after `a`, the
first value is the integer of `&b[1]`: list order gives `v[0]` no
provenance (`b` is not yet exposed), so a later `*v[0]` is undefined,
and evaluating the second value first gives it `b`'s, so `*v[0]` reads
`b[1]`. The refusal dates from when the semantics took only list order,
which lost that defined execution; the semantics now has both
(`Step.initEarly`, issue #688), and the refusal stays, conservatively,
until it is lifted (#768). A read or a call counts as
possibly exposing, in layout order too; a value an override drops is not
retained, so it does not count. -/
def intToPtrSiblingAt? (steps : List InitStep) : Option SrcPos :=
  let vs := steps.filterMap fun | .store _ v => some v | _ => none
  match vs.find? (Expr.anyNode fun | .conv .intToPointer .. => true | _ => false) with
  | some v => if vs.any (fun w => !Expr.initPure w && w.loc.offset != v.loc.offset) then some v.loc else none
  | none => none

/-- The local `x` occurs in `e`, at any depth (`Expr.anyNode`: a compound
literal's initialiser and a statement expression's body included): the
syntactic occurrence in the AST the frontend gives, which no longer has
the operand of a fixed-size `sizeof` (C17 6.5.3.4p2: `sizeof a != 0`
does not mention `a`) but keeps what a variable-length array's size
evaluates.

This is how `checkInitOrder` tells which initialisers can reach the
object being initialised. Inside the slice, for an array, structure or
union `x` (the objects whose initialisers the checks look into: a
scalar's whole-object store is not checked, and a jump back to a
scalar's declaration is not refused, so a scalar's initialiser can read
it through a pointer from its previous pass, which C17 6.2.4p6 and
6.8p3 define), nothing but an expression
naming `x` can reach `x` during its own initialiser (the escape
argument): its address cannot have been taken before its declarator,
whose scope starts there (C17 6.2.1p7); a jump back to the declaration
in its block, or into its scope past it, is refused (`slice.goto-reinit`,
`slice.jump-init`); statement expressions and compound literals are
outside the slice (`slice.expr`), so a value with one is refused
whether or not it mentions `x`, and one that does not gets no second
reason (`struct S s = {1, ((int[]){7})[0]};`); and a pointer to an
earlier instance, from an earlier iteration of a loop around its block,
is to an object whose lifetime has ended (6.2.4p2: a use of it is
undefined). So a function called by an initialiser reaches `x` only
through an address that the initialiser itself takes by naming `x`. -/
def Expr.mentionsLocal (x : String) (e : Expr) : Bool :=
  Expr.anyNode (fun | .var (.local y) => y == x | _ => false) e

/-- The subobject of the local `x` that `e` designates by a constant
path (`x`, a member of one, or an element of an array one at a
nonnegative index that elaborates directly to an integer constant node,
`a[k]`: for example a literal, an enumeration constant, a folded
`__builtin_constant_p` or a `_Generic` selecting one), as an
initialisation step's path. -/
def Expr.selfPath? (x : String) : Expr → Option (List SubobjectStep)
  | .mk (.var (.local y)) _ _ _ => if y == x then some [] else none
  | .mk (.member e c i) _ _ _ => (Expr.selfPath? x e).map (· ++ [.member c i])
  | .mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay e _ _ _) _ _ _) (.mk (.intConst k) _ _ _) _ false) _ _ _) true) _ _ _ =>
    if 0 ≤ k then (Expr.selfPath? x e).map (· ++ [.element k.toNat]) else none
  | _ => none

/-- Every use of the local `x` in `e` is a simple assignment to a
subobject in `writes` by a constant path (`Expr.selfPath?`), combined by
conversions other than an lvalue one, arithmetic, comparisons, `!`,
`&&`, `||`, `?:`, the comma operator and the right operand of a simple
assignment to a destination not naming `x` (`t = (a[0] = 9)`); other uses (a read, an address,
a call, an increment) are not. A compound literal or statement
expression, which the slice refuses (`slice.expr`), is not looked into. -/
def Expr.selfUsesStored (x : String) (writes : List (List SubobjectStep)) : Expr → Bool
  | e@(.mk n _ _ _) => !Expr.mentionsLocal x e || match n with
    | .conv .lvalue .. => false
    | .conv _ a _ _ _ | .unary _ _ a | .logNot a => Expr.selfUsesStored x writes a
    | .arith _ _ a b _ | .cmp _ _ a b _ | .logAnd a b | .logOr a b | .comma a b =>
      Expr.selfUsesStored x writes a && Expr.selfUsesStored x writes b
    | .cond c a b =>
      Expr.selfUsesStored x writes c && Expr.selfUsesStored x writes a &&
        Expr.selfUsesStored x writes b
    | .assign l r =>
      (!Expr.mentionsLocal x l || match Expr.selfPath? x l with
        | some p => writes.contains p
        | none => false) && Expr.selfUsesStored x writes r
    -- Refused anyway (`slice.expr`), whatever they do with `x`.
    | .compoundLit .. | .stmtExpr .. => true
    | _ => false

/-- The paths of the steps whose value elaborates to an integer constant
other than 0 with no conversion node (`.intConst`: for example a literal,
an enumeration constant, a folded `__builtin_constant_p` or a `_Generic`
selecting one; a conversion could
make it 0): a store the pinned GCC (`-O0`) makes even after filling the object
with zeros. -/
def nonzeroStored (steps : List InitStep) : List (List SubobjectStep) :=
  steps.filterMap fun
    | .store path (.mk (.intConst k) _ _ _) => if k != 0 then some path.toList else none
    | _ => none

/-- The position of a value of `x`'s initialiser that may read `x`, or
modify it other than by the writes below. The semantics evaluates an
initialiser's values in any order, each just before its store or
earlier (`Step.initEarly`, C17 6.7.9p23; a value with the implicit
conversion as if by assignment, `convAtWrite`, only as the head step;
none early while a store assigning a range temporary is pending,
`RangeTemp`), so a read of a subobject of `x` may come before that subobject's store,
also when an earlier step stores it: in `int a[2] = {1, a[0]};` the read
of `a[0]` may precede the store of 1. Until an initialisation step or an
evaluated expression writes it, the subobject holds 0 in an automatic
object with a structure or union in it, which the semantics fills with
zeros before its first step unless a single store at the empty path
initialises the whole object (`Step.initAgg`; a zero step at the empty
path, as for GNU `{}`, is prefilled too, to the same zeros), and the
lowering agrees on every admitted initialiser (it prefills whenever the
type holds a structure or union, `Lower.initPreL`, and the intake
refuses a whole-composite expression store, `wholeInit_false`), where C17 gives it an indeterminate value: in
`struct S { unsigned char a, b; } s = {1, 1 / *(&s.b)};` the divisor is
always 0 in the semantics, though C17 also allows the unspecified value
1 (6.2.6.1p3-p5, 6.3.2.1p2: `&s.b` takes the address), a defined
execution. In an array of scalars, which gets no prefill
(`Step.initS`), it holds an indeterminate value until then, whose rules
(docs/C-SEMANTICS.md `c17-147`, lifted by #574: outside a
`register`-like block a read at a chunk that picks, `Chunk.picks`,
picks the indeterminate bytes, `Mem.LoadChar.pick`, `Mem.LoadV.wide`,
and a use of the value picked meets only its own checks; a pointer
element still reads `mixed`) the intake does not rely on,
for any element type. So
every value naming `x` that may read or modify an object is refused, by
a syntactic test and conservatively, unless
it uses `x` only by writes (`Expr.selfUsesStored`): a simple assignment,
by a constant path and without reading `x`, to a subobject an earlier
step stored, as in `{1, (a[0] = 9, 2)}` (which may come before or after
the store of 1, both orders C17 allows), or to
one a later step stores a nonzero integer constant into
(`nonzeroStored`: `{(a[1] = 9, 1), 2}` ends with `a[1] == 2`, as in
GCC): the pinned GCC (`-O0`) fills a large object with zeros first and
then skips the stores of zero, so in
`int a[12] = {1, (a[2] = 9, 2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0};` it
returns 9 for `a[2]` where list order stores the 0 after the write
(refused, also with the write in the first value). A value that reads
nothing (`Expr.initPure`: an address computation, `&s.x + 32`) reads no
subobject and is accepted. A value that passes `x`'s address on
(`{1, f(&s.b)}`) is refused. A whole-object store (`C.wholeInit`: a
scalar's initialiser, or one structure value) is not checked:
`Step.initS` takes it without a prefill, so `int x = again ? x + 1 :
41;` reads the object as it is. After a write, even a second value that
only writes stored subobjects is refused: `int a[3] = {1, (a[0] = 9, 2),
(a[1] = 5, 3)};` fails at its third value. Once a stored value naming
`x` reads nothing (an address computation, or any other such value:
`&s.a != 0` too, conservatively), or a value writes to `x` (`dirty`),
what the earlier stores wrote is no longer known (a stored pointer may
reach any subobject, and a write to one member of a union leaves the
bytes of a wider one unspecified, C17 6.2.6.1p7, where the semantics
keeps them), so from then on a value naming `x` must read nothing. A
value that does not name `x` cannot reach it (`Expr.mentionsLocal`). For
an object with a structure or union in it `compSelfUseAt?` refuses
every value naming it that may read or modify an object first, so the
structure examples here that read, write or pass the object's address
on are refused by it (`checkInitOrder`; `&s.x + 32`, which reads
nothing, is accepted by both); the rules
hold for them too. -/
def selfReadAt? (x : String) : Bool → List (List SubobjectStep) → List InitStep → Option (SrcPos × String)
  | _, _, [] => none
  | dirty, stored, .store path v :: rest =>
    if Expr.initPure v then selfReadAt? x (dirty || Expr.mentionsLocal x v) (path.toList :: stored) rest
    else if !Expr.mentionsLocal x v || (!dirty && Expr.selfUsesStored x [] v) then
      selfReadAt? x dirty (path.toList :: stored) rest
    else if !dirty && Expr.selfUsesStored x (stored ++ nonzeroStored rest) v then
      selfReadAt? x true (path.toList :: stored) rest
    else if dirty then some (v.loc, "an initialiser names the object it initialises, and may read or modify an object, after an earlier initialiser either named it while reading nothing (an address in it, or a value computed from one) or has a write to it, found syntactically: the slice does not track what such a value leaves reachable (a stored pointer may reach any subobject) or what a write leaves of the object, so a later initialiser naming it must read nothing")
    else if Expr.anyNode (fun
        | .assign l r => Expr.mentionsLocal x l && !(match Expr.selfPath? x l with
            | some p => (stored ++ nonzeroStored rest).contains p && !Expr.mentionsLocal x r
            | none => false)
        | .compoundAssign _ _ l .. | .ptrCompoundAssign l .. | .intPtrAddAssign l ..
        | .vmPtrCompoundAssign l .. | .incDec _ _ l .. | .ptrIncDec _ _ l .. | .vmPtrIncDec _ _ l .. =>
          Expr.mentionsLocal x l
        | _ => false) v then
      some (v.loc, "an initialiser has a write, found syntactically and possibly never evaluated, to the object it initialises, or to an object it designates through an index or pointer computed from it, other than by a simple assignment, by a constant path and without reading it otherwise, to a subobject an earlier initialiser stored or a later one stores a value that elaborates to a nonzero integer constant with no conversion node: an increment, a compound assignment or a computed destination is not looked into, and a later store of 0 may be left out by the pinned GCC, which zeroes the object first")
    else some (v.loc, "an initialiser uses the object it initialises other than only by simply assigning, with a constant index or member path, subobjects earlier initialisers stored or a later initialiser stores a nonzero constant into: it reads the object, found syntactically and refused conservatively, since a read in one initialiser may in general be evaluated before the store it reads (C17 6.7.9p23 leaves the values' evaluations indeterminately sequenced) and then has no value C17 fixes, or it uses the object in a form the slice does not look into (its address passed on or compared, a call, pointer arithmetic, an index that does not elaborate to an integer constant)")
  | dirty, stored, _ :: rest => selfReadAt? x dirty stored rest

/-- The position of the first value of `x`'s initialiser that names `x`
and may read or modify an object, when a step's path goes into a
structure or union member: the frontend (GNU mode, `compoundAsList?`)
elaborates a compound literal of a structure's type that initialises it
as the braced list it holds, as GCC does, so in `struct S s = (struct
S){1, (s.a = 9, 2)};` the steps give `s.a == 9` when the second value
is evaluated in place, after the store of 1 (as GCC does), and 1 when it
is evaluated early (`Step.initEarly`), where C17 gives the literal its own object (6.5.2.5p4-p6), whose value is then
`s`'s (6.7.9p13): `s.a` is 1 there. The steps do not tell that from
`{1, (s.a = 9, 2)}`, so every such value is refused, conservatively.
The test is on the steps (a member step), not the type: an array of
structures initialised by whole values has none, and is refused anyway:
each structure-valued lvalue conversion for its type (`slice.type`), and
each store of a whole structure into an element (`slice.init`). An array of scalars cannot be initialised
from an array compound literal in C17; the frontend gives `int a[2] = (int[2]){1, 2};`
the braced list's meaning, where GCC 11.5 refuses an array compound
literal initialising an automatic array, whatever its elements (and
accepts one for a static array): a program GCC rejects, accepted as the
list (lvcc #829); `(int[2]){1, a[0]}` is refused as `{1, a[0]}` is
(`selfReadAt?`). -/
def compSelfUseAt? (x : String) (steps : List InitStep) : Option SrcPos :=
  let inComp := steps.any fun
    | .store p _ | .zero p | .string p .. => p.any (· matches .member ..)
  if !inComp then none else
  steps.findSome? fun
    | .store _ v => if !Expr.initPure v && Expr.mentionsLocal x v then some v.loc else none
    | _ => none

/-- C17 6.7.9p19 initialises the subobjects in initialiser list order,
and the frontend gives a local's initialisation steps in that order
(lean-c-frontend#166, since lean-c-frontend 63fa194), which the semantics
follows for the writes (`Step.initStore`: the first pending step; the
values' evaluations are in any order, `Step.initEarly`, a converted
value only as the head step's). GCC 11 (`-O0`)
can use another order: in `int a[2] = {[1] = (a[0] = 9, 2), [0] =
1};` list order gives `a[0] == 1` and GCC 9, and in `struct P p = {.y =
g(), .x = h()};` GCC calls `h` first. C17 6.7.9p19 fixes the order of
the explicit initialisations, and 6.7.9p23 leaves the evaluations of the
values indeterminately sequenced (calling `h` first is one of its
orders). Where the choice is open the semantics is to follow the pinned
GCC (decision 43), and the two orders differ, so an initialiser of `x` is
refused, conservatively, when a value may have a side effect or read an
object (`Expr.initPure`) and either

* a value has an integer-to-pointer conversion in it and another value
  may read an object or have a side effect (`intToPtrSiblingAt?`: where
  the conversion is evaluated among the other values matters, even in
  layout order),
* `x` has a structure or union in it and such a value mentions `x`
  (`compSelfUseAt?`), unless a single store at the empty path
  initialises the whole object,
* a value that may read or modify an object itself mentions `x` other
  than to simply assign, by a constant path and without reading `x`, a
  subobject an earlier step stored, or after a value that writes `x` or
  names it reading nothing (`selfReadAt?`, which also allows the
  assignment of a path a later nonzero constant stores; a read of `x`,
  as in `{1, a[0]}`, may be evaluated before the store it reads, and
  `{[1] = a[0]}` and `{[0] = 1, [2] = (a[1] = 9, 2)}` are refused here),
  unless a single store at the empty path initialises the whole object,
* the stores' values, taken in layout order (`layoutStores`), are out of
  their order in the list (`layoutDescentAt?`), or
* a value that may read or modify an object (conservatively: a read
  counts too, as for the first case) mentions `x` (`Expr.mentionsLocal`:
  the only way to reach `x` during its initialiser) and there is a zero
  step or a string step, whose place among the stores need not be GCC's
  (`int a[3] = {1, (a[0] = 9, 2)};`):
  `struct S s = {.b = (s.a.x = 9, 2), .a = {}};` (GNU, C23) zeroes `s.a`
  last in list order, first in layout order, and
  `{.b = (s.s[0] = 'z', 1), .s = "ab"}` initialises `s.s` last.

The layout-descent and self-reference cases are the programs refused
while the frontend gave layout order, re-expressed for list-order steps;
the integer-to-pointer sibling case is new with #440 PR 3b. Since
lean-c-frontend's decision 56 (lean-c-frontend#318) the frontend hoists
no value: each is evaluated like any other (`Step.initEarly`), so `int
a[2] = {1, a[0]};` may read `a[0]` before the store of 1, and is
refused (`selfReadAt?`), though GCC (`-O0`) reads it after; `{1, (a[0]
= 9, 2)}` writes `a[0]` before or after that store, both C17 orders, and
is accepted (no zero or string step). `selfReadAt?` also refuses `int a[3] = {[0] = 1, [2] = (a[1] =
9, 2)};` and `int a[2] = {[1] = a[0]};`, whose implicit zeros the
frontend places at a time of its choosing (6.7.9p19 leaves it open),
conservatively: the pinned frontend's place for those (right after the
explicit step before them in layout, or first when none is, as for
`a[0]` in `{[1] = a[0]}`), with each value evaluated just before its
store, gives GCC's result in both (an early evaluation does not: the
zero then overwrites the 9, or the read sees the indeterminate `a[0]`),
but the
intake does not rely on it. An out-of-order list whose values read
nothing is accepted: its values do not depend on the order; so is
`int a[4] = {f()};`, whose zero steps no value can reach. A value at a
position the frontend made up (offset 0) after a source one is refused
too, as a precaution. Admitting more means the semantics adopting GCC's
layout order (docs/COMPLETENESS.md). -/
def checkInitOrder (x : String) (steps : Array InitStep) : Result :=
  if steps.toList.all (fun | .store _ v => Expr.initPure v | _ => true) then ok else
  match intToPtrSiblingAt? steps.toList with
  | some pos => reject "slice.init-order" pos
      "an integer-to-pointer conversion in an initialiser takes the provenance of what is exposed when it is evaluated, and another value of the same initialiser may read an object or have a side effect: C17 6.7.9p23 leaves their evaluations indeterminately sequenced, and such an initialiser is refused, conservatively"
  | none =>
  match (if C.wholeInit steps then none else compSelfUseAt? x steps.toList) with
  | some pos => reject "slice.init-order" pos
      "an initialiser of an object with a structure or union in it names the object and may read or modify an object (not necessarily this one): the steps do not tell a braced list from a compound literal of the structure's type, which C17 gives its own object"
  | none =>
  match (if C.wholeInit steps then none else selfReadAt? x false [] steps.toList) with
  | some (pos, why) => reject "slice.init-order" pos why
  | none =>
  match layoutDescentAt? steps.toList with
  | some pos => reject "slice.init-order" pos
      "the designators put the initialiser list out of the subobjects' layout order, and an initialiser may have a side effect or read an object: the semantics initialises in list order (C17 6.7.9p19), and the pinned GCC's order can differ"
  | none =>
    match steps.toList.findSome? (fun
        | .store _ v => if !Expr.initPure v && Expr.mentionsLocal x v then some v.loc else none
        | _ => none) with
    | some pos =>
      if steps.toList.any (fun | .zero _ | .string _ _ _ => true | _ => false) then
        reject "slice.init-order" pos
          "an initialiser that names the object it initialises may read or modify it, and the initialisation has a zero or string step, whose place among the stores may differ from GCC's"
      else ok
    | none => ok

/-- The position of a statement's first expression, if it has one at its
top: the best position for a rejection of the statement, or of the
statements that follow it, which carry none of their own. -/
def Stmt.loc? : Stmt → Option SrcPos
  | .expr e | .ite e _ _ | .while e _ | .doWhile _ e | .switch e _ | .ret (some e) => some e.loc
  | .for (some e) _ _ _ => some e.loc
  | .vlaBound _ e | .vlaAlloc _ e _ => some e.loc
  | .init _ steps => match (steps[0]? : Option InitStep) with
    | some (.store _ v) => some v.loc
    | _ => none
  | _ => none

/-- The statement initialises an object of the block it is an item of
(`init` with steps, possibly labelled). The frontend gives a declaration
without an initialiser an `init` with no steps (lean-c-frontend
`docs/AST.md`, `Stmt.init`), which initialises nothing: it is not one. -/
def initsAt : Stmt → Bool
  | .init _ steps => !steps.isEmpty
  | .case _ _ s | .default s | .label _ s => initsAt s
  | _ => false

mutual
/-- A `case` or `default` label of the statement, outside nested
`switch`es, comes after the initialisation of an object of a block
around it inside the `switch` body (`seen`: of a block around the
statement): a jump to it would enter the object's scope past its
initialiser (C17 6.8.4.2p2 permits it; the slice does not, so every
initialised object is initialised before it is used). -/
def casePastInit (seen : Bool) : Stmt → Bool
  | .case _ _ s | .default s => seen || casePastInit seen s
  | .label _ s => casePastInit seen s
  | .block _ body => casePastInitArr seen body
  | .ite _ t e => casePastInit seen t || casePastInit seen e
  | .while _ b | .doWhile b _ | .for _ _ b _ => casePastInit seen b
  | .vlaExit _ j => casePastInit seen j
  | .switch _ _ | .expr _ | .init _ _ | .goto _ | .computedGoto _ | .break | .continue | .ret _ | .null
  | .vlaBound .. | .vlaAlloc .. | .vlaFree _ | .vmDecl _ | .vmStatic .. | .asm .. | .pragma _ => false

def casePastInitArr (seen : Bool) : Array Stmt → Bool
  | ⟨ss⟩ => casePastInitList seen ss

def casePastInitList (seen : Bool) : List Stmt → Bool
  | [] => false
  | s :: ss => casePastInit seen s || casePastInitList (seen || initsAt s) ss
end

/-- The objects a block item initialises (`init` with steps, as
`initsAt`, possibly labelled): those whose scope, in the block, the items
after it are in with the object initialised. -/
def initNames : Stmt → List String
  | .init x steps => if steps.isEmpty then [] else [x]
  | .case _ _ s | .default s | .label _ s => initNames s
  | _ => []

/-- The objects a block item declares (`init`, with or without steps,
possibly labelled): those whose declaration, in the block, is at it. -/
def declNames : Stmt → List String
  | .init x _ => [x]
  | .case _ _ s | .default s | .label _ s => declNames s
  | _ => []

/-- The objects a block item declares without an initialiser (`init`
with no steps, possibly labelled): those whose declaration makes them
indeterminate each time it is reached (C17 6.8p3, `C.Step.initIndet`). -/
def uninitNames : Stmt → List String
  | .init x steps => if steps.isEmpty then [x] else []
  | .case _ _ s | .default s | .label _ s => uninitNames s
  | _ => []

/-- A label (`isLabel`) or a `goto` of a function body, in source order
(`pos`), with the objects initialised before it in the blocks around it
(`inits`: it is in their scope, past their initialisation), the objects
declared without an initialiser before it in the blocks around it
(`uninits`: it is in their scope, past their declaration), the blocks
around it that have an object with no declaration among their items
(`blocks`, numbered in source order), and the objects of the blocks
around it (`scope`). -/
structure JumpSite where
  name : String
  isLabel : Bool
  pos : Nat
  inits : List String
  uninits : List String
  blocks : List Nat
  scope : List String
  deriving Repr, Inhabited

mutual
/-- The labels and `goto`s of a statement, numbered from `n` (the
statement's labels, `goto`s and blocks share the numbering), in the
blocks `blks` with the objects `inits` initialised and the objects
`uninits` declared without an initialiser before it, among the objects
`scope` of the blocks around it; and the next number. A label is found
everywhere, inside loops, `if` arms and nested `switch`es, as a `goto`
finds it (6.2.1p3). -/
def sites (inits uninits : List String) (blks : List Nat) (scope : List String) (n : Nat) :
    Stmt → Nat × List JumpSite
  | .label l s =>
    let r := sites inits uninits blks scope (n + 1) s
    (r.1, ⟨l, true, n, inits, uninits, blks, scope⟩ :: r.2)
  | .goto l => (n + 1, [⟨l, false, n, inits, uninits, blks, scope⟩])
  | .case _ _ s | .default s => sites inits uninits blks scope n s
  | .block xs body =>
    let undeclared := xs.toList.any fun x => !(body.toList.any fun s => x ∈ declNames s)
    sitesArr inits uninits (if undeclared then n :: blks else blks) (scope ++ xs.toList) (n + 1) body
  | .ite _ t e =>
    let a := sites inits uninits blks scope n t
    let b := sites inits uninits blks scope a.1 e
    (b.1, a.2 ++ b.2)
  | .while _ b | .doWhile b _ | .for _ _ b _ | .switch _ b => sites inits uninits blks scope n b
  | .vlaExit _ j => sites inits uninits blks scope n j
  -- A `goto *` is refused (`slice.computed-goto`); it has no named target.
  | .expr _ | .init _ _ | .computedGoto _ | .break | .continue | .ret _ | .null
  | .vlaBound .. | .vlaAlloc .. | .vlaFree _ | .vmDecl _ | .vmStatic .. | .asm .. | .pragma _ => (n, [])

def sitesArr (inits uninits : List String) (blks : List Nat) (scope : List String) (n : Nat) :
    Array Stmt → Nat × List JumpSite
  | ⟨ss⟩ => sitesList inits uninits blks scope n ss

def sitesList (inits uninits : List String) (blks : List Nat) (scope : List String) (n : Nat) :
    List Stmt → Nat × List JumpSite
  | [] => (n, [])
  | s :: ss =>
    let a := sites inits uninits blks scope n s
    let b := sitesList (inits ++ initNames s) (uninits ++ uninitNames s) blks scope a.1 ss
    (b.1, a.2 ++ b.2)
end

/-- The problems of a `goto` `g` of a function body whose labels are
`labels`: its label is not defined (the frontend checks 6.8.6.1p1, but
the slice relies on it), the jump enters the scope of an object past its
initialisation (`[slice.jump-init]`, as for a `case` label:
every initialised object is initialised before it is used), or it goes
back, in source order, across the declaration of an object declared
without an initialiser whose block stays (declared before the `goto`,
not before the label, and the object's block encloses the label), which
C makes indeterminate again if the jump then reaches its declaration
again (6.8p3; the semantics does
too, `C.Step.initIndet`, but the slice has not been checked against it,
so it keeps such jumps out: `[slice.goto-back]`; docs/C-SEMANTICS.md, *A
declaration reached again*), or goes back (its label at or before it)
while a block around both has an object with no declaration among its
items (`init`, `declNames`), whose place is not known; or it goes back over the
initialisation of an aggregate `agg` (a structure, union or array) whose
block stays (initialised before the `goto`, not before the label, and in
scope at the label), which would run again on the same object
(`[slice.goto-reinit]`): the semantics and the lowering zero an object
of a structure type before its initialiser, and take an array's steps
in order, while its initialiser may read the object's current value. -/
def gotoProblems (loc : SrcPos) (agg : List String) (labels : List JumpSite) (g : JumpSite) : Result :=
  match labels.find? (·.name == g.name) with
  | none => reject "slice.goto" loc s!"'goto {g.name}' has no label '{g.name}' in its function"
  | some l =>
    (if l.inits.all (· ∈ g.inits) then ok else
      reject "slice.jump-init" loc
        s!"'goto {g.name}' jumps past the initialisation of an object into its scope (the jump would bypass the initialiser), outside the slice") ++
    (if l.pos < g.pos then
      match g.uninits.find? (fun x => x ∉ l.uninits && x ∈ l.scope) with
      | some x => reject "slice.goto-back" loc
          s!"'goto {g.name}' jumps back to before the declaration of '{x}', declared without an initialiser, in a block it stays in, which the jump could reach again (C17 6.8p3 makes it indeterminate again), outside the slice"
      | none =>
        if l.blocks.any (· ∈ g.blocks) then
          reject "slice.goto-back" loc
            s!"'goto {g.name}' jumps back inside a block with an object that has no declaration among its items, outside the slice"
        else ok
     else ok) ++
    (if g.inits.any (fun x => x ∈ agg && x ∉ l.inits && x ∈ l.scope) then
      reject "slice.goto-reinit" loc
        s!"'goto {g.name}' jumps back over the initialisation of a structure, union or array in the same block, which would initialise the object again while its initialiser can read it, outside the slice"
     else ok)

mutual
/-- The statement has a label or a `goto` somewhere (issue #78: without
either, `checkGotos` has nothing to check, and skips building the
jump sites, whose cost grows with the initialised objects). -/
def hasJumps : Stmt → Bool
  | .label _ _ | .goto _ => true
  | .case _ _ s | .default s => hasJumps s
  | .block _ body => hasJumpsArr body
  | .ite _ t e => hasJumps t || hasJumps e
  | .while _ b | .doWhile b _ | .for _ _ b _ | .switch _ b => hasJumps b
  | .vlaExit _ j => hasJumps j
  | .expr _ | .init _ _ | .computedGoto _ | .break | .continue | .ret _ | .null
  | .vlaBound .. | .vlaAlloc .. | .vlaFree _ | .vmDecl _ | .vmStatic .. | .asm .. | .pragma _ => false

def hasJumpsArr : Array Stmt → Bool
  | ⟨ss⟩ => hasJumpsList ss

def hasJumpsList : List Stmt → Bool
  | [] => false
  | s :: ss => hasJumps s || hasJumpsList ss
end

/-- The checks of a function body's labels and `goto`s
(`gotoProblems`), with the function's objects of a structure, union or
array type `agg`; label names are unique (6.8.1p3, which the frontend
checks too). A body with no label and no `goto` (`hasJumps`) has
nothing to check, and the jump sites are not built (issue #78). -/
def checkGotos (loc : SrcPos) (agg : List String) (body : Stmt) : Result :=
  if !hasJumps body then ok else
  let ss := (sites [] [] [] [] 0 body).2
  let labels := ss.filter (·.isLabel)
  (if (labels.map (·.name)).Nodup then ok else
    reject "slice.goto" loc "a label is defined twice in this function") ++
  (ss.filter (!·.isLabel)).foldl (fun acc g => acc ++ gotoProblems loc agg labels g) ok

/-- The checks of the expression around the statement expression of a
statement expression at statement position (`Stmt.voidStmtExpr?`),
which the view does not make: a conversion's or a comma's own node, as
any node (`ExprNode.forbidden?`, `slice.fenv` among its refusals), and a
comma's left operand, as any discarded expression (`checkExpr`). -/
def checkSEShell (es : Array EnumInfo) (fl : Bool) : Expr → Result
  | .mk (.stmtExpr ..) _ _ _ => ok
  | .mk n@(.comma l _) _ _ loc =>
    (match ExprNode.forbidden? n with
      | some (id, msg) => reject id loc msg
      | none => ok) ++ checkDiscarded l ++ checkExpr es l (discarded := true) (floats := fl)
  | .mk n _ _ loc =>
    match ExprNode.forbidden? n with
    | some (id, msg) => reject id loc msg
    | none => ok

mutual
/-- Check a statement; `loc` is the position of the closest statement
before it that has one. An expression statement that is a statement
expression at statement position (`Stmt.voidStmtExpr?`) is its
statements, which are checked as statements (`seStmtsOk` and
`checkStmts`), with the expression around it (`checkSEShell`). With
`memRes`, the body is a definition's that `retMemDefOk` admits
(`checkFunction`), and `return x;` of its structure result is admitted
(`retMemOperand`). Elsewhere (the default) the ordinary value-expression
checks (`checkExpr`) refuse the structure's lvalue conversion in such a
return. -/
def checkStmt (es : Array EnumInfo) (loc : SrcPos) : Stmt → (floats : Bool := false) → (memRes : Bool := false) → Result
  | .expr e, fl, mr =>
    match _h : Stmt.voidStmtExpr? (.expr e) with
    | some body =>
      (if seStmtsOk body then ok else
        reject "slice.stmt-expr" e.loc
          "a statement expression at statement position is in the slice only if its statements are expression statements, null statements, blocks without objects, if statements and loops: not a label, a jump (goto, break, continue, return), a declaration of an object with automatic storage, a switch, an asm statement or a pragma") ++
      checkSEShell es fl e ++ checkStmts es e.loc body fl mr
    | none => checkDiscarded e ++ checkExpr es e (discarded := true) (floats := fl)
  | .init x steps, fl, _ =>
    steps.foldl (fun acc st => acc ++ checkInitStep es loc st fl) ok ++ checkReplicated steps ++ checkInitOrder x steps
  | .block _ body, fl, mr => checkStmts es loc body fl mr
  | .ite c t e, fl, mr => checkExpr es c (floats := fl) ++ checkStmt es c.loc t fl mr ++ checkStmt es c.loc e fl mr
  | .while c b, fl, mr => checkExpr es c (floats := fl) ++ checkStmt es c.loc b fl mr
  | .ret (some e), fl, mr =>
    -- `return e` with a `void` `e` as a node (in a `void` function, C17
    -- 6.8.6.4p1 makes it a constraint violation; in a non-`void` one the
    -- frontend refuses the conversion, 6.3.2.2p1 and 6.8.6.4p3,
    -- `conv.incompatible`). The pinned frontend never gives this node:
    -- in a `void` function, where GNU extensions are allowed (a GNU
    -- dialect, an `__extension__` region, a system header), it elaborates
    -- `return e;` with a `void` `e` (a GNU extension, lean-c-frontend#231)
    -- to the two statements `e; return;`, which this check does not see,
    -- and elsewhere, in a `void` function, it refuses it
    -- (`stmt.return-value`). Its checker refuses
    -- the raw node too (`StmtWT.retSome`). The refusal here is defensive.
    -- `return x;` of a structure returned in memory (`retMemOperand`), in
    -- a definition `retMemDefOk` admits only (`memRes`).
    if mr && retMemOperand e then ok else
    (match e.ty.ty with
      | .void => reject "slice.return-void" e.loc "a return statement with a void expression is outside the slice"
      | _ => ok) ++
    checkExpr es e (floats := fl)
  | .ret none, _, _ | .null, _, _ => ok
  | .doWhile b c, fl, mr => checkStmt es loc b fl mr ++ checkExpr es c (floats := fl)
  -- The record of the first clause (`ForInit`) does not change what the
  -- loop does: the clause is the statements before it in its block.
  | .for c st b _, fl, mr =>
    (match c with
      | some c => checkExpr es c (floats := fl)
      | none => ok) ++
    (match st with
      | some e => checkDiscarded e ++ checkExpr es e (discarded := true) (floats := fl)
      | none => ok) ++ checkStmt es loc b fl mr
  | .switch e b, fl, mr =>
    checkExpr es e (floats := fl) ++ checkStmt es e.loc b fl mr ++
      (if casePastInit false b then
        reject "slice.jump-init" e.loc
          "a case or default label of this switch is past the initialisation of an object in whose scope it is (the jump would bypass the initialiser), outside the slice"
      else ok)
  | .case _ _ s, fl, mr | .default s, fl, mr => checkStmt es loc s fl mr
  | .label _ s, fl, mr => checkStmt es loc s fl mr
  | .goto _, _, _ => ok
  -- GNU `goto *e` (lean-c-frontend#283, docs/AST.md, *Labels as values*):
  -- the semantics has no rule for it. Its operand is not checked: the
  -- statement is refused whatever it is.
  | .computedGoto e, _, _ =>
    reject "slice.computed-goto" e.loc "a computed goto ('goto *', a GNU extension) is outside the slice"
  | .break, _, _ | .continue, _, _ => ok
  -- Lifting this refusal: keep the dedicated refusals of the VLA cases
  -- the semantics makes more undefined than C17 (docs/C-SEMANTICS.md,
  -- *Intake refusals for VLAs*: `vlaExitRetStmtExpr`, `vmPtrDiffFixed`,
  -- and `compShallowOk`'s), fix or refuse the cases with none (its
  -- *Lifting `slice.vla`* list: a VLA pointer from foreign code at an
  -- empty flexible array member, case 6, needs no structure in the
  -- unit, so `compShallowOk` does not cover it). The expressions the
  -- VLA statements reach (a bound, a canonical size, the jump a
  -- `vlaExit` wraps) are checked beside the refusal, as ordinary ones
  -- (docs/design/VLA.md, section 3.1, *The ordinary traversal*).
  | st@(.vlaExit _ j), fl, mr =>
    (if vlaExitRetStmtExpr st then
      reject "slice.vla" loc "a return whose value has a statement expression, in the scope of a variable length array, is outside the slice: a jump out of the statement expression would free the arrays though it stays in their scope"
     else ok) ++
    reject "slice.vla" loc "variable length arrays and variably modified types are outside the slice" ++
    checkStmt es loc j fl mr
  | .vlaBound _ e, fl, _ | .vlaAlloc _ e _, fl, _ =>
    reject "slice.vla" loc "variable length arrays and variably modified types are outside the slice" ++
    checkExpr es e (floats := fl)
  | .vlaFree _, _, _ | .vmDecl _, _, _ | .vmStatic .., _, _ =>
    reject "slice.vla" loc "variable length arrays and variably modified types are outside the slice"
  | .asm .., _, _ => reject "slice.asm" loc "asm statements are outside the slice"
  | .pragma d, _, _ => reject "slice.pragma" d.loc s!"a #pragma in a function body ('{d.text}') is outside the slice"
  termination_by s => sizeOf s
  decreasing_by all_goals first | exact Stmt.voidStmtExpr?_sizeOf _h | decreasing_tactic

def checkStmts (es : Array EnumInfo) (loc : SrcPos) : Array Stmt → (floats : Bool := false) → (memRes : Bool := false) → Result
  | ⟨ss⟩, fl, mr => checkStmtList es loc ss fl mr
  termination_by ss => sizeOf ss

def checkStmtList (es : Array EnumInfo) (loc : SrcPos) : List Stmt → (floats : Bool := false) → (memRes : Bool := false) → Result
  | [], _, _ => ok
  | st :: ss, fl, mr =>
    let loc' := (Stmt.loc? st).getD loc
    checkStmt es loc' st fl mr ++ checkStmtList es loc' ss fl mr
  termination_by ss => sizeOf ss
end

/-! ## Declarations -/

/-- An object has the alignment of its element type, or, for an array of
at least 16 bytes, 16 (which GCC gives such arrays, and so does the
frontend, System V AMD64 ABI §3.1.2): no `_Alignas` or `aligned` beyond
it. A structure or union, or an array of them, has an alignment of at
most 16 (its table entry's, or an `_Alignas` up to 16: the alignment of
the stack frame, which the lowering's slots keep). A type with a
volatile part is checked with `volatile` dropped (`QualType.unVol`), so
a volatile object of the slice (`volObjTy`) is checked as the object
type it then is: a GNU `aligned` below its element's alignment removes
the alignment `C.accessOf` needs, so its accesses can be misaligned in
the semantics, where GCC honours it; one above what the slice allows
(`_Alignas(32)`, C17 6.7.5p6) is refused as for an ordinary object. -/
def checkAlign (es : Array EnumInfo) (loc : SrcPos) (what : String) (q : QualType) (align : Nat) (floats : Bool := false) : Result :=
  let q := if VerifiedCC.C.hasVolatile q then QualType.unVol q else q
  match QualType.object? es q with
  | some (t, n) =>
    if align == t.size || (n > 1 && t.size * n ≥ 16 && align == 16) then ok else
      reject "slice.align" loc s!"{what} has alignment {align}; explicit alignment is outside the slice"
  | none =>
    -- A pointer to volatile or to a function of `sliceP?` alone (#1190
    -- (a)) has its type's alignment, as a pointer of `object?` has.
    match QualType.sliceP? es q with
    | some t => if align == t.size then ok else
      reject "slice.align" loc s!"{what} has alignment {align}; explicit alignment is outside the slice"
    | none =>
    match floats with
    | false => if align ≤ 16 then ok else
      reject "slice.align" loc s!"{what} has alignment {align}; an alignment above 16 is outside the slice"
    -- With `floats`, a floating object has its type's alignment.
    | true => match QualType.flt? q with
      | some k =>
        if align == fltAlign k then ok else
          reject "slice.align" loc s!"{what} has alignment {align}; explicit alignment is outside the slice"
      | none => if align ≤ 16 then ok else
        reject "slice.align" loc s!"{what} has alignment {align}; an alignment above 16 is outside the slice"

def checkAttrs (loc : SrcPos) (what : String) (a : SymbolAttrs) : Result :=
  -- A visibility alone, the default or hidden, is in the slice
  -- (`C.Linked.WF.noObjAttrs`: it does not change the C semantics of an
  -- executable); `protected` and `internal` are not.
  if a == {} || a == { visibility := some .default } || a == { visibility := some .hidden } then ok else
    reject "slice.attribute" loc
      s!"{what} has symbol attributes (section, alias, weak, used, or a visibility other than default or hidden), outside the slice"

/-- A string literal of the unit, at index `i` of its `strings`, as the
compiler emits it (the read-only global `Compile.Lower.strGlobal`, of
`C.StrBlock`'s size and contents): its symbol names nothing the unit
declares (`C.Linked.resolve` would denote that symbol, not the literal)
and no earlier literal of the unit (`C.Linked.strBlock` takes the first),
it has a code unit (a block of the slice has a positive size; the
frontend appends the terminating null), its element type is 1, 2 or 4
bytes wide, and each code unit fits that width. The frontend gives every
literal a fresh `.str.owner.N`, which no C identifier spells, with its
code units in range, so this refuses no unit it elaborates whose
literals have such names (`litName`). When a declaration's assembler
name is a literal's (GNU `__asm__`, as in `int x
__asm__(".str.main.0");`), the frontend renames the literal
(`.str.main.0.0`), which `litName` refuses; this check refuses an AST
that keeps the clash. -/
def strOk (p : Program) (i : Nat) (d : StringData) : Bool :=
  let w := (Target.x86_64_linux.intLayout d.elem).size
  (C.declLinkage p d.symbol).isNone && !((p.strings.toList.take i).any (·.symbol == d.symbol)) &&
    d.units.size != 0 && (w == 1 || w == 2 || w == 4) && d.units.all (· < 2 ^ (8 * w))

/-- The tail `owner.N` of a generated symbol the slice takes
(lean-c-frontend#405, `Elab.freshOwned`): an owner that is an ASCII
identifier (a function definition's or a file-scope declarator's name,
not one of its later definitions or declarations, `f.def1`, `f.decl0`),
`.` and a nonempty decimal number (not the `sN` of code checked but not
evaluated, nor a further `.K` the frontend adds when an `asm` label has
the symbol). -/
def ownedTail (rest : List Char) : Bool :=
  let o := rest.takeWhile (· != '.')
  match rest.dropWhile (· != '.') with
  | '.' :: ds =>
    (match o with
     | c :: cs => (('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_') &&
       cs.all (fun c => ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_' || ('0' ≤ c && c ≤ '9'))
     | [] => false) &&
    !ds.isEmpty && ds.all Char.isDigit
  | _ => false

/-- The frontend's name of a string literal's object, `.str.owner.N`
(`Elab.freshOwned ".str"`, lean-c-frontend#405: numbered within its
owner, the function definition or file-scope declarator it is in;
`ownedTail`). It is no C identifier, and its label in the emitted
assembly, `tag..str.owner.N`, is no other symbol's: the part after its
last `.` starts with a digit, as no identifier does; the part before that
`.` is `tag..str.owner`, whose last part, the owner, has no `.`; and the
part before the owner ends in `..str`, as a block-scope static's
`tag'.n` (of `tag'.n.owner.N`) does only for `n = str`, which
`Names.blockStatic` excludes. -/
def litName (s : String) : Bool :=
  match s.toList with
  | '.' :: 's' :: 't' :: 'r' :: '.' :: rest => ownedTail rest
  | _ => false

/-- A literal has the frontend's name (`litName`) and fewer than `2 ^ 32`
code units (so its object's size is far below `2 ^ 63`). -/
def litOk (d : StringData) : Bool := litName d.symbol && d.units.size < 2 ^ 32

/-- The unit's string literals are as the compiler emits them (`strOk`,
`litOk`). -/
def stringsOk (p : Program) : Bool :=
  (p.strings.toList.zipIdx.all fun (d, i) => strOk p i d) && p.strings.toList.all litOk

theorem strOk_of_stringsOk {p : Program} (h : stringsOk p = true) {i : Nat} {d : StringData}
    (hd : p.strings.toList[i]? = some d) : strOk p i d = true := by
  unfold stringsOk at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  exact h.1 (d, i) (List.mk_mem_zipIdx_iff_getElem?.2 hd)

theorem litOk_of_stringsOk {p : Program} (h : stringsOk p = true) {d : StringData}
    (hd : d ∈ p.strings.toList) : litOk d = true := by
  unfold stringsOk at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 d hd

/-- The unit's string literals are as the compiler emits them
(`stringsOk`). -/
def checkStrings (p : Program) : Array Rejection :=
  if stringsOk p then #[] else
    #[{ id := "slice.string", message :=
      "a string literal object clashes with a name or another literal of the unit, is empty, has code units the compiler does not emit, is not named `.str.owner.N`, or has `2 ^ 32` code units or more" }]

/-- The data items of the slice's static initialisers. -/
def DataItem.inSlice : DataItem → (floats : Bool := false) → Bool
  | .zeros _, _ | .addr _ _, _ => true
  | .labelAddr _ _, _ => false
  | .int w _, _ => w == 1 || w == 2 || w == 4 || w == 8
  -- With `floats`, the bit patterns of `float` and `double` objects.
  | .float32 _, fl | .float64 _, fl => fl
  | .float80 _, _ | .float128 _, _ => false

def DataItem.refs : DataItem → Result
  | .addr s _ => refer s
  | _ => ok

mutual
/-- The typed static initialiser the frontend keeps beside the flattened
bytes (PR 10, second review): its scalar expressions are checked like an
automatic initialiser's (`checkExpr`), so a conversion or form outside the
slice is rejected even when its value flattens to allowed bytes. A
pointer-to-integer conversion the frontend retains in a static
initializer, as it does of an address (`unsigned long t = (unsigned
long)&x;`, which C17 6.6p10 leaves to the implementation and GCC
accepts), is refused (`slice.init`), conservatively (also of a null
pointer, which exposes nothing), and only where the value passes the
expression checks: the semantics checks the initializer's evaluation
for undefined behaviour (`C.InitExprsOK`) but starts from memory that
does not keep a new exposure the conversion may make
(`C.InitMem.exposedShared` exposes only the objects shared with the
environment), so for an object of internal linkage a later
integer-to-pointer conversion of the address could give a pointer
without provenance. A numeric value
the frontend folds is an integer constant here, and an
integer-to-pointer conversion is admitted (`int *p = (int *)16;`, by
6.3.2.3p5's mapping, a bare address where no object is there, which
6.6p10 lets the implementation accept). An array initialised from a string
literal (`StaticInit.string`) is accepted here (for the object and its
flattened data see `checkGlobal`); for a literal used as a pointer
value (`char *p = "hi";`) see `checkExpr` and `checkAt`;
structures and unions are checked member by member (their layout is the
frontend's, in the flattened bytes). -/
def checkStaticInit (es : Array EnumInfo) (loc : SrcPos) : StaticInit → (floats : Bool := false) → Result
  | .scalar e, fl =>
    let r := checkExpr es e (floats := fl)
    r ++ (if r.rejections.isEmpty && Expr.anyNode (fun | .conv .pointerToInt .. => true | _ => false) e then
      reject "slice.init" e.loc
        "a pointer-to-integer conversion retained in a static initializer is outside the slice, conservatively: the semantics' startup memory does not keep the exposure it may make (see Slice.checkStaticInit)"
    else ok)
  | .array ⟨is⟩, fl | .struct ⟨is⟩, fl => checkStaticInits es loc is fl
  | .union _ i, fl => checkStaticInit es loc i fl
  | .zero, _ => ok
  -- A character or wide array initialised from a string literal: its
  -- bytes are among the flattened ones, as for any other array (the
  -- frontend's `StaticInit.string` carries the code units retained for
  -- the destination (see `LeanCFrontend.Elab.toStatic`) and references
  -- no literal object; an unreferenced `StringData` the elaboration may
  -- still record, through brace elision into a nested member, is removed
  -- by `prune`).
  | .string _, _ => ok

def checkStaticInits (es : Array EnumInfo) (loc : SrcPos) : List StaticInit → (floats : Bool := false) → Result
  | [], _ => ok
  | i :: is, fl => checkStaticInit es loc i fl ++ checkStaticInits es loc is fl
end

mutual
/-- A static initialiser holds an initialisation from a string literal
(`StaticInit.string`) at some depth. -/
def StaticInit.hasString : StaticInit → Bool
  | .string _ => true
  | .array ⟨xs⟩ | .struct ⟨xs⟩ => StaticInit.listHasString xs
  | .union _ x => StaticInit.hasString x
  | .scalar _ | .zero => false

def StaticInit.listHasString : List StaticInit → Bool
  | [] => false
  | x :: xs => StaticInit.hasString x || StaticInit.listHasString xs
end

/-- An array, of arrays to any depth, of an enumerated type. -/
def CType.enumArr : CType → Bool
  | .array (.mk (.enum _) _ _) _ => true
  | .array (.mk t _ _) _ => CType.enumArr t
  | _ => false

def checkGlobal (es : Array EnumInfo) (g : GlobalVar) (floats : Bool := false) : Result :=
  let what := s!"the global '{g.name}'"
  checkObjTyV es g.loc what g.type floats ++ checkAlign es g.loc what g.type g.align floats ++ checkAttrs g.loc what g.attrs ++
  (if g.threadLocal then
    reject "slice.global" g.loc s!"{what} is thread-local; thread-local storage is a later slice" else ok) ++
  -- A common definition (`GlobalVar.isCommonDef`: a tentative
  -- definition under -fcommon or the common attribute) of a `const` type
  -- (`C.constObj`), a completeness limit (docs/COMPLETENESS.md; the
  -- lowering's `Lower.constCommonCheck` says why). Other common
  -- definitions pass this guard, and meet the checks above as any
  -- global does (docs/design/COMMONS.md).
  (if g.isCommonDef && VerifiedCC.C.constObj g.type then
    reject "slice.const-common" g.loc s!"{what} is a common definition (a tentative definition under -fcommon or the common attribute) of a const type, outside the slice" else ok) ++
  -- GNU labels as values (lean-c-frontend#283): an object whose
  -- initialiser takes the address of a label (`GlobalVar.labelOwner`, the
  -- function that declares it), and the label addresses of its flattened
  -- initialiser (`DataItem.labelAddr`). The semantics has no rule for them.
  (if g.labelOwner.isSome then
    reject "slice.label-address" g.loc s!"the initialiser of {what} takes the address of a label ('&&label', a GNU extension), outside the slice" else ok) ++
  (match g.init with
    | some i => if i.flat.any (fun | .labelAddr .. => true | _ => false) then
        reject "slice.label-address" g.loc s!"the initialiser of {what} has the address of a label ('&&label', a GNU extension), outside the slice"
      else ok
    | none => ok) ++
  (match g.init with
    | none => ok
    | some i =>
      let typed := checkStaticInit es g.loc i.typed floats
      typed ++
      -- A folded floating operation whose result C does not fix.
      (match i.freeFloat with
        | some pos => reject "slice.init" pos
            s!"the initialiser of {what} folds a floating-point operation whose result is not unique, outside the slice"
        | none => ok) ++
      -- GCC's static initialisation of a flexible array member (a GNU
      -- extension, lean-c-frontend#214): the object can extend past `sizeof`
      -- its type, which no rule of the semantics allocates
      -- (`GlobalInit.flexCount`). The guard is on the count, not the
      -- extent: it refuses the extension even where the elements add no
      -- bytes (zero-sized elements, as a GNU empty structure's).
      (if i.flexCount == 0 then ok else
        reject "slice.init" g.loc
          s!"the initialiser of {what} gives its flexible array member elements (a GNU extension), outside the slice") ++
      (if !typed.rejections.isEmpty || i.flat.all (DataItem.inSlice · floats) then ok else
        reject "slice.init" g.loc s!"the initialiser of {what} is outside the slice") ++
      i.flat.foldl (fun acc d => acc ++ DataItem.refs d) ok)

/-- The frontend's temporary for the shared value of a GNU range
designator (`[lo ... hi] = x` with side effects in `x`, or reading an
object, by the frontend's syntactic test, `docs/AST.md` of
lean-c-frontend, *Initialisers*): an unnamed automatic object (no source
name) `__range.N`. Its name contains a `.`, which no C identifier does, so
no object the program declares is taken for one (a user's shadowed
`__range` is also renamed `__range.N`, but keeps its source name). -/
def isRangeTemp (v : LocalVar) : Bool :=
  v.source.isEmpty && v.name.startsWith "__range."

/-- A local as a diagnostic names it: by its source name, or, for a GNU
range temporary, as what it is, since the program does not declare it. -/
def localDesc (fn : String) (v : LocalVar) : String :=
  if isRangeTemp v then s!"the temporary the frontend holds a GNU range designator's value in, in '{fn}',"
  else s!"'{if v.source.isEmpty then v.name else v.source}' in '{fn}'"

def checkLocal (es : Array EnumInfo) (fn : String) (v : LocalVar) (floats : Bool := false) : Result :=
  let what := localDesc fn v
  -- The first store of the range assigns the temporary and the later ones
  -- read it; the semantics takes the stores that share a temporary in list
  -- order (`Step.initStore`, `C.isRangeTempVar`, the same test as
  -- `isRangeTemp`), but the lowering has not been checked against that
  -- order, so the slice keeps them out (docs/C-SEMANTICS.md, *Small
  -- constructs*).
  (if isRangeTemp v then
    reject "slice.range" v.loc
      s!"a GNU range designator of more than one element whose value the frontend found may have side effects or read an object, by a syntactic test (it holds the value in a temporary of its own in '{fn}'), is outside the slice"
   else ok) ++
  (match v.asmRegister with
    | some r => reject "slice.asm" v.loc s!"{what} is an explicit register variable (register {r}), outside the slice"
    | none => ok) ++
  -- An automatic object or parameter with a volatile part (the third
  -- volatile flip): a volatile object of the slice, as a global's
  -- (`checkObjTyV`), but not `const` at any array level and with volatile
  -- innermost elements (`autoVolTy`), completeness limits (a static local
  -- is a global, `checkGlobal`).
  checkObjTyV es v.loc what v.type floats ++
  (if VerifiedCC.C.hasVolatile v.type && (VerifiedCC.C.arrayQuals v.type).const then
    reject "slice.volatile" v.loc s!"{what} has type '{QualType.show es v.type}', const and volatile: a const volatile automatic object or parameter is outside the slice"
   else ok) ++
  (if VerifiedCC.C.hasVolatile v.type && !(leafQuals v.type).volatile then
    reject "slice.volatile" v.loc s!"{what} has type '{QualType.show es v.type}', a volatile array whose elements are not volatile, outside the slice"
   else ok) ++ checkAlign es v.loc what v.type v.align floats

/-- **`_Noreturn` functions** (C17 6.7.4p8; GNU's `noreturn` attribute,
which the frontend merges into `FunctionDecl.noreturn` over a unit's
declarations, as it would C23's `[[noreturn]]`): in the slice, since the
semantics makes a return from such a function undefined
(`Step.retNoreturnUB`, `Step.extRetNoreturnUB`) and the lowering compiles
its calls and returns as any function's. This checks every function of
the unit, its entries (`functions`) and the other C names of their
symbols (`sharedFunctions`), whether the unit uses it or not, and refuses
a `noreturn` one that:

* is `main` by its C name (C17 6.7.4p4, a constraint: no function
  specifier in a declaration of `main` in a hosted environment; the
  closed start `closedInitA` gives a program with such an entry of
  `functions` none, by `Linked.noInlineMain`), or has the symbol `main` under another
  C name (an intake restriction: `int entry(void) __asm__("main")`, which
  `closedInitA` refuses as an external entry, `main_asm_refused`,
  and an internal helper so named, which it would allow);
* has a symbol other than its C name, or one that another C name of the
  unit shares (`__asm__` labels; `slice.asm-shared`), even with internal
  linkage: the semantics finds the promise by symbol
  (`Linked.NoreturnFn`), where GCC keeps it on the declarations of the
  name, so another name of the symbol would share it. -/
def checkNoreturn (p : Program) (f : FunctionDecl) : Result :=
  let what := s!"the function '{f.name}'"
  if !f.noreturn then ok
  else if f.name == "main" || f.symbol == "main" then
    reject "slice.function" f.loc
      (if f.name == "main" then s!"{what} is _Noreturn; C17 6.7.4p4 forbids a function specifier on main"
       else s!"{what} is _Noreturn and has the symbol 'main', outside the slice")
  else if f.name != f.symbol || p.sharedFunctions.any (·.symbol == f.symbol) then
    reject "slice.asm-shared" f.loc
      s!"{what} is _Noreturn and its symbol '{f.symbol}' is not its C name or is shared with another C name (__asm__), outside the slice"
  else ok

/-- **A declaration without a prototype** the slice takes for a function
the unit does not define (`T f();`, C17 6.7.6.3p14): no parameter list
and not variadic, of a result type the slice takes (`checkFunType`) that
is an integer or real floating type, or `void`. `unprotoCallOk` asks
a direct call by its name to pass no argument, so the call is lowered
at `T (void)`, the signature of its call type (`callType`). For such a
call, C17 6.5.2.2p6 asks the definition, in another unit or the
environment, to have no parameter and no ellipsis (a prototype ending
in one makes it undefined), and p9 asks its type to be compatible with
the call's; C checks both (`C.CallStep.internal`'s `C.ArgsOK` and
`Linked.CompatTy`, `C.ExtTypeOK`). No exception of 6.5.2.2p6 applies to
a call with no argument. The result names no structure or union, so no
call reads one through another unit's tables (docs/C-SEMANTICS.md, *The
home of an external definition is a unit of the program*). Its address,
taken anywhere but as a direct callee, is refused (`unprotoDeclAddr`,
`slice.function`, tests/intake/reject/unproto-addr.c): a pointer to its
type without a prototype is a slice type since fn-ptr F3e, but the
declaration gives no parameter information for a call through it. -/
def unprotoDeclOk (t : FunType) : Bool :=
  t.params.isEmpty && !t.variadic &&
    match t.ret.ty with
    | .void | .int _ | .float _ => true
    | _ => false

/-- Check a function declaration or definition. With `memRes`, its
result is not checked (`checkFunType`) and its body's `return x;` of
that result is admitted (`checkStmt`): `defsCheck` passes it for a
definition `retMemDefOk` admits. -/
def checkFunction (es : Array EnumInfo) (f : FunctionDecl) (floats : Bool := false) (memRes : Bool := false) : Result :=
  let what := s!"the function '{f.name}'"
  checkFunType es f.loc f.name f.type floats memRes ++ checkAttrs f.loc what f.attrs ++
  -- A function without a prototype (C17 6.7.6.3p14, 6.9.1p7): one the
  -- unit defines, of any linkage, or one it only declares
  -- (`unprotoDeclOk`). The unit's own calls without a prototype are
  -- checked against the definition, or, for a declaration, asked to pass
  -- no argument (`checkUnprotoCall`). Another unit calls an external
  -- definition through a prototype, which C checks against the
  -- definition's parameters (`C.ArgsOK`) and the link check against its
  -- promoted parameter types (`Linked.WF.knrProto`, C17 6.7.6.3p15), or
  -- with no argument through its own `T f();`, which C checks by
  -- `C.ArgsOK` too.
  (if f.type.prototyped || f.body.isSome || unprotoDeclOk f.type then ok else
    reject "slice.function" f.loc
      s!"function '{f.name}' has no prototype; the slice needs prototypes, except for functions the unit defines and declarations of a function with an integer, floating or void result, called with no arguments") ++
  -- A variadic definition is in the slice (varargs-defs PR 1a): its
  -- named parameters are bound as a non-variadic definition's, and its
  -- variadic arguments laid out as `C.CallStep.internalVa` lays them out;
  -- the varargs builtins that read them stay refused (`checkExpr`).
  -- A function declared with a qualified function type (`const FT f;`,
  -- `FunctionDecl.typeQuals`, lean-c-frontend#384): undefined in C17
  -- (6.7.3p9), and GCC reads `const` and `volatile` there as attributes.
  (if f.typeQuals != {} then
    reject "slice.function" f.loc s!"{what} is declared with a qualified function type (C17 6.7.3p9), outside the slice"
   else ok) ++
  -- `aligned(N)` on any declaration of the function (the frontend keeps the
  -- largest): the slice does not place code at a requested alignment.
  (match f.body, f.align with
    | some _, some n => reject "slice.align" f.loc
        s!"{what} has the code alignment {n} (aligned); function alignment is outside the slice"
    | _, _ => ok) ++
  (if f.definition == .inlineOnly then
    reject "slice.function" f.loc
      s!"{what} has an inline definition only (no symbol is emitted for it), outside the slice"
   else ok) ++
  match f.body with
  | none => ok
  | some b =>
    -- A K&R definition is in the slice without a prototype (above); with
    -- one (`int f(int); int f(x) int x; { ... }`), it is not.
    (if b.knr && f.type.prototyped then
      reject "slice.function" f.loc s!"{what} has a K&R definition and a prototype, outside the slice"
     else ok) ++
    -- A variadic definition has a prototype: an identifier list has no
    -- ellipsis (the syntax of C17 6.7.6p1), so a frontend type
    -- that marks one variadic is not C's (`Typed.func` asks it too).
    -- A variadic `main` is a form C17 5.1.2.2.1p1 leaves to the
    -- implementation; closing boots none (`C.MainDef`), so it is refused
    -- rather than admitted with no behaviour, conservatively for every
    -- variadic definition with the C name or symbol `main` (a static one,
    -- or one whose C name and symbol differ, included); a declaration
    -- without a body is not checked here.
    (if f.type.variadic && !f.type.prototyped then
      reject "slice.function" f.loc s!"{what} is a variadic definition without a prototype, outside the slice"
     else if f.type.variadic && (f.name == "main" || f.symbol == "main") then
      reject "slice.function" f.loc s!"{what} is a variadic definition with the C name or symbol 'main', which the slice refuses for any variadic definition (a variadic main is a form C17 5.1.2.2.1p1 leaves to the implementation), outside the slice"
     else ok) ++
    -- Without a prototype, the parameters' declared types are the type
    -- the definition is entered at (`defType`), which `checkFunType` did
    -- not see. In a K&R definition (`b.knr`) they are checked without
    -- their volatile qualifiers (`QualType.unVol`): a parameter with a
    -- volatile part is checked by `checkLocal` below, as a prototyped one
    -- is. Any other body is checked at the declared type, and a refusal
    -- is reported at the declared type itself.
    (if f.type.prototyped then ok else
      b.params.foldl (fun acc p => acc ++
        let c := fun q => checkSigTy es p.var.loc s!"a parameter of '{f.name}'" q floats
        if b.knr && (c (QualType.unVol p.var.type)).rejections.isEmpty then ok else c p.var.type) ok) ++
    b.params.foldl (fun acc p => acc ++ checkLocal es f.name p.var floats ++
      -- C converts an argument to a `_Bool` parameter at entry (`C.entryVal`),
      -- which the proof does not yet follow (`Typed.func`).
      (if notBoolTy es p.var.type then ok else
        reject "slice.type" p.var.loc s!"a _Bool parameter of {what} is outside the slice") ++
      -- The received type (`Param.incoming`) and the declared type. Their
      -- underlying types (`CType.erase` of `.ty`: top-level qualifiers and
      -- typedef spellings apart, nested qualifiers kept) differ only in a
      -- K&R definition, for a parameter the
      -- default argument promotions change (`char`, `short`, `float`),
      -- which is refused at either flag (a completeness limit), a volatile
      -- one included. Their qualifiers differ in a K&R definition's
      -- volatile parameter, which the frontend records as received at the
      -- unqualified type (`int f(b) volatile int b;`, received as an
      -- `int`): there the declared type is compared without its volatile
      -- qualifiers (`QualType.unVol`), so one of a type the promotions
      -- leave unchanged is admitted as a prototyped one, which is received
      -- at its declared type: C converts the argument on entry (6.9.1p10),
      -- and the semantics stores it by a volatile write (`C.volEntry`,
      -- the volatile-access profile, 6.7.3p8). A K&R body of a function
      -- with a prototype, refused above, is compared exactly. When the
      -- underlying types agree, a refusal is of the received annotation.
      (let sameTy := decide (p.incoming.ty.erase = p.var.type.ty.erase)
       let why : String × String := if sameTy then
           ("slice.type", s!"a parameter of {what} is received with type '{QualType.show es p.incoming}', which does not match its declared type '{QualType.show es p.var.type}', outside the slice")
         else ("slice.function", s!"a parameter of {what} is passed with another type")
       let dt := if b.knr && !f.type.prototyped then QualType.unVol p.var.type else p.var.type
       match floats with
        | false => if QualType.slice? es p.incoming == QualType.slice? es dt && sameTy then ok else
          reject why.1 p.var.loc why.2
        | true => if QualType.slice? es p.incoming == QualType.slice? es dt &&
            QualType.flt? p.incoming == QualType.flt? p.var.type && sameTy then ok else
          reject why.1 p.var.loc why.2) ++
      -- Its conversion at entry in the scope of `FENV_ACCESS`; also a
      -- K&R definition's.
      (if p.fenvAccess then
        reject "slice.fenv" p.var.loc s!"a parameter of {what} is converted at entry in the scope of #pragma STDC FENV_ACCESS ON, outside the slice"
       else ok)) ok ++
    b.locals.foldl (fun acc v => acc ++ checkLocal es f.name v floats) ok ++
    checkStmt es f.loc b.body floats memRes ++
    checkGotos f.loc (b.locals.toList.filterMap fun v => match v.type.ty with
      | .array .. | .composite .. => some v.name
      | _ => none) b.body

/-- A function with internal linkage that the unit declares, does not
define (`static int f(void);` and no definition) and uses (`used`, the
unit's `C.usedSyms`). C17 6.9p3 allows such a declaration only when the
function is not used, and GCC warns of it ("declared 'static' but never
defined"). The slice rejects a used one: its symbol would be a
declaration of the lowered unit that no unit can define, which the back
end's placement of symbols has no case for. An unused one is accepted
(PR 21's third review): the lowering keeps a body-less declaration only
when `C.usedSyms` has it (`Lower.unit`), so it takes no part in the
program. The frontend gives one declaration per symbol, with the body of
its definition if any, so a prototype followed by its definition is one
defined function; a header definition `prune` removes takes its prototype
with it. A used function without a body whose linkage is not external is
rejected the same way, whatever its `definition` field says: a function
has internal or external linkage (C17 6.2.2p3, p5), so the frontend never
gives one with no linkage, but the AST admits it, and its symbol would be
internal (`Lower.refOf`) with no definition to call. -/
def checkStaticDecl (used : List String) (f : FunctionDecl) : Result :=
  if f.linkage != .external && f.body.isNone && used.contains f.symbol then
    reject "slice.static" f.loc
      s!"the function '{f.name}' is declared static and never defined (C17 6.9p3), outside the slice"
  else ok

/-! ## Structures and unions

The checks that need the unit's composite table (the layouts of its
structures and unions), made in a pass of their own over what `check`
checks. -/

mutual
/-- The structure or union an object or member of this type holds by
value: itself, or the element of an array (of arrays) of it. -/
def CType.heldComp? : CType → Option Nat
  | .composite c => some c
  | .array e _ => QualType.heldComp? e
  | _ => none

def QualType.heldComp? : QualType → Option Nat
  | .mk t _ _ => CType.heldComp? t
end

mutual
/-- The type is `const`-qualified, or is an array (of arrays) of a
`const`-qualified element type (C11 6.7.3p9). -/
def CType.constElem : CType → Bool
  | .array e _ => QualType.constHeld e
  | _ => false

def QualType.constHeld : QualType → Bool
  | .mk t q _ => q.const || CType.constElem t
end

mutual
/-- The type is `volatile`-qualified, or is an array (of arrays) of a
`volatile`-qualified element type. -/
def CType.volatileElem : CType → Bool
  | .array e _ => QualType.volatileHeld e
  | _ => false

def QualType.volatileHeld : QualType → Bool
  | .mk t q _ => q.volatile || CType.volatileElem t
end

/-- The type is `_Bool`, or an array (of arrays) of `_Bool` elements. -/
def CType.boolHeld : CType → Bool
  | .int .bool => true
  | .array (.mk t _ _) _ => CType.boolHeld t
  | _ => false

mutual
/-- The type holds a type the slice does not admit at any depth
through pointers, arrays and function types: a complex or atomic type.
The semantics has rules for both (`Complex.lean`, `Atomic.lean`); the
slice refuses them until the compiler supports them: a restriction. -/
def CType.unmodelled : CType → Bool
  | .complex _ | .atomic .. => true
  | .pointer q | .array q _ => QualType.unmodelled q
  | .function (.mk r ps _ _) => QualType.unmodelled r || QualType.unmodelledList ps
  | _ => false

def QualType.unmodelled : QualType → Bool
  | .mk t _ _ => CType.unmodelled t

def QualType.unmodelledList : List QualType → Bool
  | [] => false
  | q :: qs => QualType.unmodelled q || QualType.unmodelledList qs
end

/-- The walk of `deepAll`: the entries `todo` still to visit, `seen` those
visited. Each entry is visited once, so the walk takes time linear in
the table (`fuel`, one step per entry pushed, bounds it; running out, on
a malformed table, refuses). -/
def deepAllGo (cs : Array Composite) (p : Composite → Bool) : Nat → List Nat → Array Bool → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => true
  | fuel + 1, c :: todo, seen =>
    match cs[c]? with
    | none => false
    | some d =>
      if seen[c]?.getD false then deepAllGo cs p fuel todo seen
      else p d && deepAllGo cs p fuel (d.members.toList.filterMap (fun m => QualType.heldComp? m.type) ++ todo)
        (seen.set! c true)

/-- Every structure or union that entry `c` holds by value, itself
included, at any depth (through members and arrays of them), exists and
has the property `p`. Each entry is checked once, however many paths
reach it (`deepAllGo`), so the check is linear in the table even when
entries are shared (two members of one type, at every level). -/
def deepAll (cs : Array Composite) (p : Composite → Bool) (c : Nat) : Bool :=
  deepAllGo cs p (cs.foldl (fun n d => n + d.members.size) 0 + 2) [c] (Array.replicate cs.size false)

/-- The type is, or holds by value at any depth (through arrays and the
members of the structures and unions of `cs`, `deepAll`), an array of an
enumerated type (`CType.enumArr`); a malformed table counts as holding one. -/
def enumArrHeld (cs : Array Composite) (q : QualType) : Bool :=
  CType.enumArr q.ty ||
    match QualType.heldComp? q with
    | some c => !deepAll cs (fun d => d.members.all fun m => !CType.enumArr m.type.ty) c
    | none => false

/-- The first array of an enumerated type that `q` is or holds by value
(`enumArrHeld`), for a refusal's message only; `fuel` bounds the depth
(`cs.size + 1` reaches every entry of an acyclic table). It descends
only into the first member that holds one (`enumArrHeld`, a walk that
visits each entry once), so a composite reached along many member paths
is not walked once per path. -/
def enumArrIn? (cs : Array Composite) : Nat → QualType → Option QualType
  | 0, _ => none
  | fuel + 1, q =>
    if CType.enumArr q.ty then some q else
    match QualType.heldComp? q with
    | some c => match cs[c]? with
      | some d => match d.members.toList.find? (fun m => enumArrHeld cs m.type) with
        | some m => enumArrIn? cs fuel m.type
        | none => none
      | none => none
    | none => none

/-- A static object holding an array of an enumerated type
(`enumArrHeld`) initialised in part from a string literal (C17 6.7.9p15,
for an enumerated type compatible with `wchar_t`, `char16_t` or
`char32_t`, 6.7.2.2p4): `C.Step.initString` and `strArrOk` take a raw
integer element type, so the slice refuses it for static objects, as
`strArrOk` does for automatic ones (docs/design/ENUMS.md section 4;
c17-139). Conservatively, the object's whole initialiser is asked: a
string initialising another member of a structure that also holds an
enumerated array is refused too. The refusal is for the raw string step
alone: a string the frontend has expanded into scalar code-unit
initialisers (a later designator overriding one of its elements,
`.a = U"ab", .a[1] = A`) is a list of scalar stores at the enumerated
type, which the semantics defines, and is in. -/
def checkGlobalEnumStr (cs : Array Composite) (es : Array EnumInfo) (g : GlobalVar) : Result :=
  match g.init with
  | some i => if enumArrHeld cs g.type && StaticInit.hasString i.typed then
      let held := match enumArrIn? cs (cs.size + 1) g.type with
        | some q => if CType.enumArr g.type.ty then "" else s!" ('{QualType.show es q}')"
        | none => ""
      reject "slice.init" g.loc s!"a string initialiser of the global '{g.name}', of type '{QualType.show es g.type}', which holds an array of an enumerated type{held}, is outside the slice (only arrays of a known length of a non-enumerated integer type)"
    else ok
  | none => ok

mutual
/-- The type names an enumerated type, at any depth (through pointers,
arrays and function types). -/
def CType.hasEnum : CType → Bool
  | .enum _ => true
  | .pointer q => QualType.hasEnum q
  | .array q _ => QualType.hasEnum q
  | .function f => FunType.hasEnum f
  | _ => false
  termination_by structural t => t

def QualType.hasEnum : QualType → Bool
  | .mk t _ _ => CType.hasEnum t
  termination_by structural q => q

def FunType.hasEnum : FunType → Bool
  | .mk r ps _ _ => QualType.hasEnum r || paramsHasEnum ps
  termination_by structural f => f

def paramsHasEnum : List QualType → Bool
  | [] => false
  | q :: qs => QualType.hasEnum q || paramsHasEnum qs
  termination_by structural qs => qs
end

/-- The enumerated types a member's type `t` names are of the slice
(docs/design/ENUMS.md E3-i): through pointers and arrays, each a complete
one with a compatible kind of the slice (`enumSliceKind?`, which
includes one-byte kinds since E5a, but not a `bool`-backed, bit-precise,
128-bit or incomplete one); inside
a function type none at all (`FunType.hasEnum`: E3-ii admits
enumerated parameters and results of functions and of pointers to them,
but not yet as members' types). -/
def CType.memberEnumOk (es : Array EnumInfo) : CType → Bool
  | .enum e => (enumSliceKind? es e).isSome
  | .pointer (.mk t _ _) => CType.memberEnumOk es t
  | .array (.mk t _ _) _ => CType.memberEnumOk es t
  | .function f => !FunType.hasEnum f
  | _ => true

/-- A member's enumerated types are of the slice (`CType.memberEnumOk`),
and a bit-field names none (enumerated bit-fields wait for the
bit-field intake; `ExprNode.forbidden?` refuses every bit-field access
node today). -/
def memberEnumOk (es : Array EnumInfo) (m : Member) : Bool :=
  if m.bitField.isSome then !QualType.hasEnum m.type else CType.memberEnumOk es m.type.ty

mutual
/-- The structures and unions a type names, at any depth (through
pointers, arrays, function and atomic types; not through their
members). -/
def CType.comps : CType → List Nat
  | .composite c => [c]
  | .atomic b _ _ => CType.comps b
  | .pointer q => QualType.comps q
  | .array q _ => QualType.comps q
  | .function f => FunType.comps f
  | _ => []
  termination_by structural t => t

def QualType.comps : QualType → List Nat
  | .mk t _ _ => CType.comps t
  termination_by structural q => q

def FunType.comps : FunType → List Nat
  | .mk r ps _ _ => QualType.comps r ++ paramsComps ps
  termination_by structural f => f

def paramsComps : List QualType → List Nat
  | [] => []
  | q :: qs => QualType.comps q ++ paramsComps qs
  termination_by structural qs => qs
end

/-- The walk of `reachAll`, as `deepAllGo`'s, but following every
structure or union a member's type names (`QualType.comps`: through
pointers and function types too, not only by value). -/
def reachAllGo (cs : Array Composite) (p : Composite → Bool) : Nat → List Nat → Array Bool → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => true
  | fuel + 1, c :: todo, seen =>
    match cs[c]? with
    | none => false
    | some d =>
      if seen[c]?.getD false then reachAllGo cs p fuel todo seen
      else p d && reachAllGo cs p fuel (d.members.toList.flatMap (fun m => QualType.comps m.type) ++ todo)
        (seen.set! c true)

/-- Every structure or union reachable from the entries `roots` through
the types of members (`QualType.comps`), the roots included, exists and
has the property `p`: the entries the link check's walk of two
declarations' types can meet (`Driver.CLinkCheck.memberPairs` follows
pointer members as well as members held by value). Each entry is visited
once, so the walk is linear in the table and the roots. -/
def reachAll (cs : Array Composite) (p : Composite → Bool) (roots : List Nat) : Bool :=
  reachAllGo cs p (cs.foldl (fun n d => n + d.members.foldl (fun k m => k + (QualType.comps m.type).length) 0) 0 +
    roots.length + 1) roots (Array.replicate cs.size false)

/-- No member of the entry names an enumerated type outside the slice
(`memberEnumOk`, with the entry's unit's table `es`) or holds a complex
or atomic type (`CType.unmodelled`). A restriction
of the slice, which admits no members of these types in the structures
and unions reachable from the declarations it checks (`checkLinkReach`'s
roots): an unused declaration reaching such a structure passes the
intake, and the separate-link check refuses it when another unit
contributes the symbol (`CLinkCheck.enumUnitsOK`; DriverTests
`link_enum_unused`); their compatibility across units the link check establishes as
C17 6.2.7p1 does (`C.tyCompatIn`), so it is not what this keeps out. -/
def linkFree (es : Array EnumInfo) (d : Composite) : Bool :=
  d.members.all fun m => memberEnumOk es m && !CType.unmodelled m.type.ty

/-- The alignment a member of type `t` needs: its element type's,
through arrays of arrays at any depth, of any length (`C.objAlign` sees
through arrays of fixed length only, and has none for a flexible array
member, which would leave its alignment unchecked). -/
def memberAlign (cs : Array Composite) (es : Array EnumInfo) : CType → Option Nat
  | .array (.mk t _ _) _ => memberAlign cs es t
  | t => VerifiedCC.C.objAlign Target.x86_64_linux cs es t


/-- A member of `d` the slice admits: not `const` (C11 6.7.3p6: storing
into it through any lvalue would be undefined, which the slice keeps out
rather than modelling at the granularity of members); not `volatile`
(neither are the slice's scalars, `QualType.slice?`: a structure with a
`volatile` member would otherwise be zeroed, initialised and copied by
accesses that are not the member's volatile ones); of a type naming
no enumerated type outside the slice (`memberEnumOk`: since
docs/design/ENUMS.md E3-i a member may be of, or an array of or pointer
to, a multi-byte enumerated type of the slice, whose loads and stores
are its compatible type's, `C.chunkOf`, and whose layout `LaidOut` and
`PadStore` take from the table; enumerated bit-fields and the
enumerated types with no slice kind stay out);
not `_Bool`, nor an array of `_Bool` (`CType.boolHeld`: a `_Bool`
member's byte is reachable through another member of a union or through
the padding-preserving stores of its structure, and the zero runs and
static initialisers of members have not been checked against `_Bool`'s
two values, so the slice keeps them out until that step); holding no
complex or atomic type, also through a pointer, an array or a function
type (`CType.unmodelled`); and, unless it is a bit-field, placed at its type's own alignment (no
`_Alignas` or `aligned` raising it, no `packed` lowering it: the
frontend's `Member.align`), at an offset that alignment divides, in a
structure or union whose alignment it divides: never misaligned for its
type, so that its accesses meet `C.Mem.Load`'s alignment. -/
def memberOk (cs : Array Composite) (es : Array EnumInfo) (d : Composite) (m : Member) : Bool :=
  !QualType.constHeld m.type && !QualType.volatileHeld m.type && memberEnumOk es m &&
    !CType.boolHeld m.type.ty && !CType.unmodelled m.type.ty &&
    (m.bitField.isSome ||
      match memberAlign cs es m.type.ty with
      | some a => decide (0 < a) && m.align == a && m.offset % a == 0 && d.align % a == 0
      | none => true)

/-- The facts of one table entry the slice needs (`compOk`): complete, of
positive size, not packed, without a flexible array member, of an
alignment dividing 16 (the stack frame's), with members of `memberOk`. -/
def compShallowOk (cs : Array Composite) (es : Array EnumInfo) (d : Composite) : Bool :=
  d.complete && decide (0 < d.size) && !d.packed && !d.hasFlexibleArray &&
    decide (0 < d.align) && 16 % d.align == 0 && d.members.all (memberOk cs es d)

/-- A structure or union whose objects and members the slice has: it,
and every structure or union it holds by value at any depth (`deepAll`),
are of `compShallowOk`. -/
def compOk (cs : Array Composite) (es : Array EnumInfo) (c : Nat) : Bool :=
  deepAll cs (compShallowOk cs es) c

/-! ### Structure assignment (the aggregates unblocker's PR B)

A structure assignment `l = r` (`C.Red.loadAgg` of `r`, then
`C.Red.assignAgg`) is in the slice for the structures whose layout is
known (`C.LaidOut`) and whose padding (`C.PadAt`) is that of their
members and their gaps: no union, bit-field or `long double` at any
depth. The store is `C.PadStore`'s: each member byte as it is, each
padding byte any integer byte (C17 6.2.6.1p6; the lowered copy writes
zero there). -/

/-- The largest structure an assignment of the slice copies, in bytes,
the bound of `__builtin_memcpy`'s constant size (`memcpySize?`): the
lowered copy is one instruction, unrolled into 8-byte pieces and a tail
of 1-byte pieces. -/
def maxCopySize : Nat := 4096

mutual
/-- One level of `copyTyOk`, by structural recursion on the type: an
array's element type is checked at the same level, a structure's members
by `next` (the level below), and with `noFuel` a structure is refused.
`copyTyOk` is structural (on the fuel, then on the type), so the kernel
reduces it, as `decide +kernel` on a unit's intake check needs. -/
def copyTyAt (cs : Array Composite) (es : Array EnumInfo) (next : CType → Bool) (noFuel : Bool) : CType → Bool
  | .int _ | .pointer _ | .float .float | .float .double => true
  | .enum e => (enumSliceKind? es e).isSome
  | .array q (.fixed n) => decide (0 < n) && copyTyAtQ cs es next noFuel q
  | .composite c => !noFuel &&
    match cs[c]? with
    | some d =>
      !d.isUnion && d.complete && !d.hasFlexibleArray && decide (d.size ≤ maxCopySize) &&
        d.members.all (fun mb => mb.bitField.isNone && !mb.type.quals.volatile &&
          (VerifiedCC.C.layoutSize Target.x86_64_linux cs es mb.type.ty).isSome && next mb.type.ty)
    | none => false
  | _ => false
  termination_by structural t => t

/-- `copyTyAt` of an array's element type: not volatile, and of `copyTyAt`. -/
def copyTyAtQ (cs : Array Composite) (es : Array EnumInfo) (next : CType → Bool) (noFuel : Bool) : QualType → Bool
  | .mk t q _ => !q.volatile && copyTyAt cs es next noFuel t
  termination_by structural q => q
end

/-- A type whose objects have no volatile part, and whose layout is
known (`C.LaidOut`), for a structure assignment
(`copyOk`): an integer, pointer, `float` or `double` type (no
`long double`, whose bytes past its format's ten are padding,
`C.PadAt.flt`); an enumerated type with a kind of the slice
(`enumSliceKind?`: complete, its compatible type, C17 6.7.2.2p4, a kind
of the slice wider than a byte, whose representations on the pinned
x86-64 target have no padding bits and no trap representation, so the
byte copy keeps its value, 6.2.6.2p1–2; docs/design/ENUMS.md, E4); an
array of a fixed, nonzero
number of such elements, not volatile; or a complete structure (no
union) of at most `maxCopySize` bytes without a flexible array member or
bit-fields, whose members are of such types, not volatile, each with its
storage size (`C.layoutSize`); the bytes no member covers are padding
(`C.PadAt.comp`). An array of no element (a GNU zero-length array) is
refused. `fuel` bounds the depth of structures within
structures: a structure met with no fuel left is refused (`false`), so
running out narrows the slice and admits nothing. `copyOk` gives it
`cs.size + 1`, the number of entries of the table plus one: a
well-formed table (acyclic in by-value containment, the only edges
`copyTyOk` follows, as every table the frontend builds is: a structure
cannot hold itself, though it may hold a pointer to itself, C17
6.7.2.1p3) nests structures at most `cs.size` deep,
so no such table exhausts it. `long double`, complex and atomic
members, enumerated ones with no kind of the slice (`enumSliceKind?`:
one byte wide, bit-precise, 128-bit or incomplete), and nested unions,
are refused. One level at a time (`copyTyAt`): structural on the fuel,
then on the type, so that the kernel reduces it; its equations are
`copyTyOk_int` and the rest (VerifiedCC/Frontend/CopyFacts.lean). -/
def copyTyOk (cs : Array Composite) (es : Array EnumInfo) : Nat → CType → Bool
  | 0 => copyTyAt cs es (fun _ => false) true
  | fuel + 1 => copyTyAt cs es (copyTyOk cs es fuel) false

/-- A structure the slice assigns (`checkAggAssign`): of the slice
(`compOk`), with no volatile part, union, bit-field or `long double` at
any depth (`copyTyOk`), of a size from 1 to `maxCopySize` bytes. -/
def copyOk (cs : Array Composite) (es : Array EnumInfo) (c : Nat) : Bool :=
  compOk cs es c &&
    (match VerifiedCC.C.compSize cs c with
    | some n => decide (0 < n) && decide (n ≤ maxCopySize)
    | none => false) &&
    copyTyOk cs es (cs.size + 1) (.composite c)

/-- **A definition whose structure result is returned in memory**
(`C.retInMem`, psABI §3.2.3, class MEMORY; Quake Q5 PR 4): it has a body
(a declaration without one stays refused where the unit uses it,
`checkFunType` from `checkAt`; a call of such a function is refused on
its own, at the call's structure value, `checkExpr`), its type has a
prototype (possibly from a compatible earlier declaration, C17 6.2.7)
and no ellipsis (`Typed.defRetMemOk` asks the same), and its result is
unqualified (`f.type.ret.quals == {}`, #1396). The frontend strips an
ordinary top-level qualifier (`const struct S f(...)`, C17 6.7.6.3p5),
so for those the check is defensive. `_Atomic struct S` is an atomic type
constructor, not a qualifier: with atomics enabled at elaboration it
fails the `.composite` match, and the shipped profile refuses it earlier
(`profile.atomics`). The result is of
a structure the slice assigns (`copyOk`: of
the slice, of 17 to `maxCopySize` bytes here, the slice's subset of
class MEMORY, with no union, bit-field,
flexible array member, `long double`, enumerated, complex or atomic
member, and no volatile part, at any depth). A call in from the
environment enters it as `C.Step.callIn` does any definition, with the
result's address first (`C.InArgs.mem`); its `return x;` stores the
value there (`C.Step.retOutMem`). -/
def retMemDefOk (p : Program) (f : FunctionDecl) : Bool :=
  f.body.isSome && f.type.prototyped && !f.type.variadic && f.type.ret.quals == {} &&
    match f.type.ret.ty with
    | .composite c => VerifiedCC.C.retInMem Target.x86_64_linux p.composites p.enums (.composite c) &&
        copyOk p.composites p.enums c
    | _ => false

/-- The left operand `l` of an assignment: if it is a structure or union,
the structure is one the slice assigns (`copyOk`; the operands' shape is
`checkExpr`'s). -/
def checkAggAssign (cs : Array Composite) (es : Array EnumInfo) (loc : SrcPos) (l : Expr) : Result :=
  match l.ty.ty with
  | .composite c =>
    if copyOk cs es c then ok else
      reject "slice.type" loc
        s!"an assignment of '{QualType.show es l.ty}' is outside the slice: only a structure whose layout is in the slice (not packed, for example) of 1 to {maxCopySize} bytes, whose members are of integer, pointer, float, double, enumerated (with a supported compatible integer kind: not `_Bool`, bit-precise, 128-bit or incomplete), fixed nonempty array or such structure types (no union, bit-field or long double at any depth), none volatile, and with no flexible array member, is assigned"
  | _ => ok

/-- The bound of member offsets, exclusive (an implementation limit, as
`Bounds.maxObjSize` is of objects): the lowering adds the offset to the
structure's address as a 64-bit integer. -/
def maxMemberOffset : Nat := 2 ^ 62

/-- Why a structure or union is outside the slice (`compOk`). -/
def compOkMsg : String :=
  "a member of a structure or union outside the slice (incomplete, empty, packed, with a flexible array member, an alignment above 16, a const or volatile member, an enumerated one outside the slice, an explicitly aligned or misaligned member, or such a structure or union inside) is outside the slice"

/-- Member `i` of the structure or union `c` (which `.member` accesses):
in a structure or union of the slice (`compOk`), and at an offset below
`maxMemberOffset`. -/
def checkMember (cs : Array Composite) (es : Array EnumInfo) (loc : SrcPos) (c i : Nat) : Result :=
  if compOk cs es c then
    match VerifiedCC.C.memberOf cs c i with
    | some mb => if decide (mb.offset < maxMemberOffset) then ok else
        reject "slice.member" loc "a member at an offset of 2^62 bytes or more is outside the slice"
    | none => reject "slice.member" loc "an access to a member the structure or union does not have"
  else reject "slice.member" loc compOkMsg

/-- An object of type `q`, of alignment `align`: if it is a structure or
union, or an array of them, the structure or union is of the slice
(`compOk`), and the object has its alignment, or, for an array of at
least 16 bytes (of any number of elements, one included), 16 if that is
more (System V AMD64 ABI §3.1.2, as the frontend gives a global array;
`C.localAlign` gives a local one the same). -/
def checkCompObj (cs : Array Composite) (es : Array EnumInfo) (loc : SrcPos) (what : String) (q : QualType) (align : Nat) : Result :=
  match QualType.compObject? q with
  | some (c, n) =>
    if compOk cs es c then
      match VerifiedCC.C.compAlign cs c, VerifiedCC.C.compSize cs c with
      | some a, some sz =>
        let isArr := match q with | .mk (.array _ _) _ _ => true | _ => false
        if align == a || (isArr && sz * n ≥ 16 && align == max a 16) then ok else
          reject "slice.align" loc s!"{what} has alignment {align}; explicit alignment is outside the slice"
      | _, _ => reject "slice.type" loc s!"{what} has an incomplete structure or union type"
    else reject "slice.type" loc
      s!"{what} has the type '{QualType.show es q}' of a structure or union outside the slice (incomplete, empty, packed, with a flexible array member, an alignment above 16, a const or volatile member, an enumerated one outside the slice (`bool`-backed, bit-precise, 128-bit, incomplete, in a function type, or a bit-field), an explicitly aligned or misaligned member, or such a structure or union inside)"
  | none => ok

/-- An argument type a call without a prototype through a pointer to a
function passes (fn-ptr F3e, `unprotoIndirectOk`): a pointer to an
object type or to `void`, not to a function. -/
def unprotoPtrArg (q : QualType) : Bool :=
  match q.ty with
  | .pointer (.mk (.function _) _ _) => false
  | .pointer _ => true
  | _ => false

/-- **A call without a prototype through a pointer to a function**
(fn-ptr F3e): through a type that is not variadic and lists no
parameters (C17 6.7.6.3p14), with at most `maxCallArgs` arguments, each
a pointer to an object type or to `void` (`unprotoPtrArg`; their types
need no promotion, 6.5.2.2p6). C makes the call undefined unless it
reaches a definition, or the environment's function, whose type is
compatible with the call's (6.5.2.2p9) and whose parameters the
arguments agree with (6.5.2.2p6, `C.ArgsOK`): as many of them, each of a
compatible type, or, for a definition whose type has no prototype
(C17's rule: its type after composition with a visible declaration,
6.2.7p3-p4), a pointer to a character type or `void` for another
(`C.ArgExc`). The model applies the exception by its `knr` flag: for a
definition of a unit, an old-style body (the intake refuses a K&R
definition whose merged type has a prototype, so the two agree on what
it admits); for the environment's, `C.ExtCallOK` applies it when the
contract gives the type and says the definition is old-style, and
whenever the contract gives no type, whatever `knr` is
(docs/C-SEMANTICS.md c17-46). Each such parameter
is a pointer to an object type or to `void`, so the call's signature
(`callType`, the arguments' types) is the definition's. An integer
argument is refused (a completeness limit): for an old-style
definition 6.5.2.2p6 also defines an `int` argument for an `unsigned
int` parameter, and the reverse, at a value both represent, which the
lowered signatures, which record signedness, would tell apart. -/
def unprotoIndirectOk (fty : FunType) (args : Array Expr) : Bool :=
  !fty.variadic && fty.params.isEmpty && decide (args.size ≤ maxCallArgs) && args.all (fun a => unprotoPtrArg a.ty)

/-- **A call without a prototype** (C17 6.5.2.2p6, for a call whose
expression type has none): a call through a function type that is not
prototyped, or of a function whose type is not (a K&R definition, or
`T f() { ... }`). The two are different conditions: a call through a
prototype, `int (*)(int)` pointing to `int f(x) int x;`, converts its
arguments by the prototype (6.5.2.2p7) and must be compatible with the
definition (p9); this check does not ask anything of it (a call
through `int (*)(int)` pointing to the unit's own `int f(x) int x;`
passes, and so does one in another unit declaring `int f(int);`,
`call_sig_old`). A call without a prototype is either direct or
through a pointer. A direct call, by the function's C name, is
of a function the unit only declares, without a prototype
(`unprotoDeclOk`, which `checkFunction` asks of such a declaration),
passing no argument, through a type without one, lowered at `T
(void)`; or of a
function the unit defines without a prototype (`fs`, its functions,
whose merged type `d.type` is not prototyped; the slice keeps an
unprototyped definition, of any linkage, `checkFunction`; a call `f(1)`
through `int f();` of a later `int f(int x) { ... }`, which C17 defines,
is refused, a slice restriction), and the
type it passes its arguments as (`callType`: for a type without a
prototype, the arguments' types, which the frontend has given the
default argument promotions) must be compatible (`C.funCompat`) with the
type the definition is entered at (`defType`: for a definition without a
prototype, the types its parameters are declared with, from its own
identifier list, its body's `params`, not the type of any earlier `T
f()` declaration, which has none). So the definition is not variadic,
and the call passes as many arguments as the definition has parameters,
each of a type compatible with its parameter's unqualified type. C17
6.5.2.2p6 compares the promoted argument with the *promoted* parameter
type; the slice keeps only parameters the promotions leave unchanged
(`checkFunction` refuses a parameter passed with another type, as
`char x`: a call `f(3)` of it C17 defines, the promoted argument
matching the promoted parameter type, and `f(3L)` it makes undefined; a
slice restriction), so the two
comparisons agree, and the call is lowered at the definition's
signature. A call C17 makes undefined (another number of arguments, or
a promoted type incompatible with its promoted parameter's) or defines
only by an exception of 6.5.2.2p6 (a signed argument for the
corresponding unsigned parameter, or the reverse, its value
representable in both; two pointers, each to a character type or to
`void`, qualified or not, as `char *` for `unsigned char *` or for
`void *`) is refused. A direct call's type is also compatible with
the callee's declared type (`C.funCompat`, as `Typed.calleeCompat`
asks), and, without a prototype, has no parameter list (as the frontend
gives it, docs/AST.md). A call through a pointer to a function type
without a prototype, which is not direct, is checked by
`unprotoIndirectOk` instead, with no reference to the unit's functions
(fn-ptr F3e). A call through a prototype of a function declared with one is
not checked here.
-/
def unprotoCallOk (fs : Array FunctionDecl) (fn : Expr) (fty : FunType) (args : Array Expr) : Bool :=
  match fn with
  | .mk (.conv .functionDecay (.mk (.var (.global f none)) _ _ _) _ _ _) _ _ _ =>
    match fs.toList.find? (·.symbol == f) with
    | some d =>
      d.type.prototyped && fty.prototyped ||
      (fty.prototyped || fty.params.isEmpty) && !d.type.prototyped && C.funCompat d.type fty &&
      match d.body with
      | some b => C.funCompat (defType d b) (callType fty args)
      | none => !fty.prototyped && args.isEmpty
    | none => fty.prototyped
  | _ => fty.prototyped || unprotoIndirectOk fty args

/-- The refusal of `checkUnprotoCall` for a call without a prototype
whose callee is not a named function (through a pointer to a function
type without one, fn-ptr F3e) that `unprotoIndirectOk` does not take:
the tracker credits it to function pointers. -/
def unprotoIndirectMsg : String :=
  s!"a call without a prototype through a pointer to a function type is in the slice only with at most {maxCallArgs} arguments, each a pointer to an object type or to void: an integer or floating argument is outside the slice (C17 6.5.2.2p6 defines an 'int' argument for an 'unsigned int' parameter of an old-style definition, and the reverse, when the value is representable in both types, which the lowering does not yet follow), and so is a pointer to a function (fn-ptr F3e)"

/-- The refusal of a call without a prototype through a pointer that
`unprotoIndirectOk` takes but for its number of arguments: the bound on
the arguments a call passes, which `Bounds` refuses too (`bounds.params`),
not fn-ptr F3e's restriction on their types. -/
def unprotoIndirectCountMsg (n : Nat) : String :=
  s!"a call without a prototype through a pointer to a function type that passes {n} arguments, more than the {maxCallArgs} a call passes (6 in registers, up to 16 on the stack), is outside the slice"

/-- The refusal of `checkUnprotoCall` for a direct call: the call names
the function, so the rules for a call through a pointer
(`unprotoIndirectMsg`) do not apply to it. -/
def unprotoMsg : String :=
  "this direct call without a prototype is outside the slice: a direct call without a prototype, by the function's own C name, is in the slice only of a definition of the unit whose parameters its arguments match in number and type, or with no arguments of a function the unit only declares"

/-- The refusal of a call without a prototype that `unprotoCallOk`
does not take, naming the merged-prototype restriction when that is the
reason. -/
def checkUnprotoCall (es : Array EnumInfo) (fs : Array FunctionDecl) (loc : SrcPos) (fn : Expr) (fty : FunType) (args : Array Expr) :
    Result :=
  if unprotoCallOk fs fn fty args then ok else
    reject "slice.call" loc (match fn with
      | .mk (.conv .functionDecay (.mk (.var (.global f none)) _ _ _) _ _ _) _ _ _ =>
        match fs.toList.find? (·.symbol == f) with
        | some d =>
          if d.type.prototyped && !fty.prototyped then
            let knr := match d.body with | some b => b.knr | none => false
            s!"a call without a prototype of '{d.name}', whose merged type has one (a later prototype or prototype-form definition), is outside the slice: the slice keeps calls without a prototype to definitions of the unit without one, and calls with no arguments through a declaration without one of a function the unit does not define, the merged type having none; to bring the call in, declare a prototype compatible with the definition before the call, under which each argument converts to its parameter's type as by assignment (C17 6.5.2.2p2 and p7), so an argument C17 6.5.2.2p6 admits only by an exception needs a cast where that assignment is not allowed (a 'char *' for an 'unsigned char *'; an 'int' for an 'unsigned int', or a 'char *' for a 'void *', converts implicitly)" ++
              (if knr then ", and write the K&R definition in prototype form too, its parameters at their promoted types and each converted to its declared type in the body, as on entry (C17 6.9.1p10; the slice refuses a K&R definition of a function with a prototype)" else "")
          else unprotoMsg
        | none => unprotoMsg
      -- A call through another C name of an `__asm__`-labelled symbol
      -- (`checkCallee`'s `slice.asm-shared`) is still direct.
      | .mk (.conv .functionDecay (.mk (.var (.global _ (some _))) _ _ _) _ _ _) _ _ _ => unprotoMsg
      | _ =>
        if !fty.variadic && fty.params.isEmpty && args.all (fun a => unprotoPtrArg a.ty) then
          unprotoIndirectCountMsg args.size
        else unprotoIndirectMsg)

/-- A pointer operand of pointer arithmetic (`p + i`, `p - q`, `++p`,
`p += i`): if it points to a structure or union, or to an array (of
arrays) of them, the structure or union is of the slice (`compOk`),
whose size the arithmetic uses. A pointer
to any structure or union may be carried, passed and compared; its
pointee's layout is checked where it is used (here for arithmetic,
`checkMember` for members). -/
def checkPtrComp (cs : Array Composite) (es : Array EnumInfo) (loc : SrcPos) (e : Expr) : Result :=
  match e.ty with
  | .mk (.pointer (.mk (.composite c) _ _)) _ _ =>
    if compOk cs es c then ok else
      reject "slice.type" loc "pointer arithmetic on a pointer to a structure or union outside the slice"
  -- A pointer to an array (of arrays) of them (the arrays-of-structures
  -- unblocker): the structure or union of its rows, whose size is then
  -- positive (`compOk`), so is the row's.
  | .mk (.pointer (.mk (.array e _) _ _)) _ _ =>
    match QualType.heldComp? e with
    | some c => if compOk cs es c then ok else
        reject "slice.type" loc "pointer arithmetic on a pointer to an array of structures or unions outside the slice"
    | none => ok
  | _ => ok

/- A conversion to a pointer to a structure or union of a stricter
alignment than its source pointee's is not refused here (since #755 PR
3; `Slice.checkCompCast`, decision 72, refused it whatever the value by
comparing the pointee types' alignments): `C.Conv.ptrToPtr` checks the
destination's alignment in every placement the memory permits. A value
aligned in all of them converts and one misaligned in all of them is
undefined, as in C17 (6.3.2.3p7); a value that some permitted placement
misaligns has no step, where C17 defines the placements that align it
(SemTestsR1 `direct_struct_unrevealed_ub`): less defined than C17, docs/C-SEMANTICS.md `c17-129` (blocking; issue
#925), a class already admitted through a checked conversion from a
source of equal alignment. Through `void *` (unchecked, `fromVoidPtr`)
a member access checks only the member's alignment (`c17-4`), so that
spelling is more defined. -/

/-- **The address of a function the unit only declares without a
prototype** (`T f();`, `unprotoDeclOk`, #1349), taken anywhere but as
the callee of a direct call (`compNode`): refused. Its type gives no
parameter information (C17 6.7.6.3p14), and a call through the address
may pass arguments (fn-ptr F3e admits `T (*)()`), which the image
check's contract for the declaration (`ImageCheck.protosOf`, arity 0)
does not follow: with only `void ping();` declared,
`void (*gp)() = ping; gp(&x)` is defined for a foreign `void ping(int *)`.
A completeness limit; declare a prototype to take the address. -/
def unprotoDeclAddr (fs : Array FunctionDecl) (loc : SrcPos) (f : String) : Result :=
  match fs.toList.find? (·.symbol == f) with
  | some d =>
    if !d.type.prototyped && d.body.isNone then
      reject "slice.function" loc
        s!"the address of '{d.name}', a function the unit declares without a prototype and does not define, is outside the slice: such a declaration is in the slice only for direct calls with no arguments; declare a prototype to take its address"
    else ok
  | none => ok

/-- The function a decay or `&` names, as `unprotoDeclAddr` checks it. -/
def fnAddrName? : Expr → Option String
  | .mk (.var (.global f none)) _ _ _ => some f
  | _ => none

mutual
/-- The composite-layout checks of an expression: its member accesses
(`checkMember`) and its pointer arithmetic on structures and unions
(`checkPtrComp`); and, with the unit's functions `fs`, its calls without
a prototype (`checkUnprotoCall`, `slice.call`, as for `knr-long-arg.c`,
which has no structure). -/
def compExpr (cs : Array Composite) (es : Array EnumInfo) (fs : Array FunctionDecl) : Expr → Result
  | .mk node _ _ loc => compNode cs es fs loc node

def compNode (cs : Array Composite) (es : Array EnumInfo) (fs : Array FunctionDecl) (loc : SrcPos) : ExprNode → Result
  | .member e c i => checkMember cs es loc c i ++ compExpr cs es fs e
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. => ok
  -- The address of a function declared without a prototype and not
  -- defined (`unprotoDeclAddr`), by decay or `&`, outside a direct call.
  | .conv .functionDecay e _ _ _ | .addrOf e =>
      (match fnAddrName? e with | some f => unprotoDeclAddr fs loc f | none => ok) ++ compExpr cs es fs e
  | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .bitField e _ _
  | .incDec _ _ e _ _ _ | .vaArg e => compExpr cs es fs e
  | .ptrIncDec _ _ e _ => checkPtrComp cs es loc e ++ compExpr cs es fs e
  | .ptrAdd a b _ _ | .ptrDiff a b _ | .ptrCompoundAssign a b _ _ =>
      checkPtrComp cs es loc a ++ checkPtrComp cs es loc b ++ compExpr cs es fs a ++ compExpr cs es fs b
  | .arith _ _ a b _ | .cmp _ _ a b _ | .logAnd a b | .logOr a b
  | .comma a b | .compoundAssign _ _ a b _ _ _ _ =>
      compExpr cs es fs a ++ compExpr cs es fs b
  | .assign a b => checkAggAssign cs es loc a ++ compExpr cs es fs a ++ compExpr cs es fs b
  | .cond c a b => compExpr cs es fs c ++ compExpr cs es fs a ++ compExpr cs es fs b
  -- A direct call's callee is a decay of the named function, not its
  -- address taken (`unprotoDeclAddr`).
  | .call fn args fty _ => checkUnprotoCall es fs loc fn fty args ++
      (if calleeDirect fn then ok else compExpr cs es fs fn) ++ compArgs cs es fs args
  | .builtin _ args _ _ => compArgs cs es fs args
  -- The VLA nodes (refused by `checkExpr`, `slice.vla`): their operands,
  -- a bound, a canonical size, a stride, which only they may reach.
  | .vlaSizeof _ e => compExpr cs es fs e
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b => compExpr cs es fs a ++ compExpr cs es fs b
  | .vmPtrAdd a b c _ | .vmPtrDiff a b c | .vmPtrCompoundAssign a b c _ =>
      compExpr cs es fs a ++ compExpr cs es fs b ++ compExpr cs es fs c
  -- Rejected by `checkExpr`.
  | .compoundLit _ _ | .stmtExpr _ _ _ | .complexPart ..
  | .intPtrAddAssign .. | .atomicLoad .. | .atomicStore .. | .atomicExchange .. | .atomicRMW ..
  | .atomicCompareExchange .. | .atomicFence _ | .atomicSignalFence _ | .labelAddr .. => ok

def compArgs (cs : Array Composite) (es : Array EnumInfo) (fs : Array FunctionDecl) : Array Expr → Result
  | ⟨xs⟩ => compExprList cs es fs xs

def compExprList (cs : Array Composite) (es : Array EnumInfo) (fs : Array FunctionDecl) : List Expr → Result
  | [] => ok
  | e :: xs => compExpr cs es fs e ++ compExprList cs es fs xs
end

/-- The subobject at offset `off` of type `sty` lies within the object
of type `ty` (`Typed.fits`). -/
def initFits (cs : Array Composite) (es : Array EnumInfo) (ty : QualType) (off : Nat) (sty : QualType) : Bool :=
  match VerifiedCC.C.objSize Target.x86_64_linux cs es sty.ty, VerifiedCC.C.objSize Target.x86_64_linux cs es ty.ty with
  | some n, some N => decide (off + n ≤ N)
  | _, _ => false

/-- The path `path` into an object of type `ty` meets an array of arrays
(the object, or a subobject on the way or at its end): the semantics has
them (`C.subobject`, `C.objSize` at any depth), and since aggregates PR
C the intake admits objects of such types (`QualType.object?`), but it
still refuses every initialisation step that reaches one (an automatic
`int a[2][3] = {{1}}`, or a member `int m[2][3]` of a structure:
docs/C-SEMANTICS.md, *Arrays of arrays*), a restriction of the intake
kept from before, which `Typed.initStep` does not need. -/
def rowsOnPath (cs : Array Composite) : QualType → List SubobjectStep → Bool
  | .mk (.array (.mk (.array ..) _ _) _) _ _, _ => true
  | _, [] => false
  | .mk (.array q _) _ _, .element _ :: rest => rowsOnPath cs q rest
  | .mk (.composite c) _ _, .member _ i :: rest => match VerifiedCC.C.memberOf cs c i with
    | some mb => rowsOnPath cs mb.type rest
    | none => false
  | _, _ => false

/-- The array `sty` at `path` in an object of type `ty`, initialised
from the code units `units` of a string literal, `count` of them copied
(the frontend's `InitStep.string`), meets this array predicate (for
the slice's decision on the step see `compInitStep`, which also asks
`initFits` and `rowsOnPath`; for the rule's premises see
`C.Step.initString`): an array of a known
number `n` of elements of an
integer type of the slice (`intKindOk`, a restriction of the slice, not
of the rule), with no volatile part and not
inside a volatile object (`C.volAbove`), and `count` and `units` with: `count = min n units.size`, and at most one unit, the last,
not copied (`units.size ≤ n + 1`). No null is checked. For the
frontend's own check see `StringStepOK`; for the units the elaboration
gives see docs/TRUST.md. -/
def strArrOk (cs : Array Composite) (ty : QualType) (path : Array SubobjectStep) (sty : QualType)
    (units : Array Nat) (count : Nat) : Bool :=
  match sty.ty with
  | .array (.mk (.int k) _ _) (.fixed n) => intKindOk k && !VerifiedCC.C.hasVolatile sty &&
      !VerifiedCC.C.volAbove cs ty path.toList && count == min n units.size && decide (units.size ≤ n + 1)
  | _ => false

/-- The diagnostic of the string branch of `compInitStep` (see there)
past its `rowsOnPath` check: the premise of `initFits` and
`strArrOk` that fails, for the diagnostic, in this order: the shape of
the array (for an enumerated element type see `C.objSize`), the element kind (`intKindOk`), the fit,
the volatility, then the counts. -/
def strWhy (cs : Array Composite) (es : Array EnumInfo) (ty : QualType) (path : Array SubobjectStep) (off : Nat) (sty : QualType)
    (units : Array Nat) (count : Nat) : String :=
  let what := s!"a string initialiser of a destination of type '{QualType.show es sty}'"
  match sty.ty with
  | .array (.mk (.int k) _ _) (.fixed n) =>
    if !intKindOk k then s!"{what} is outside the slice (its element type)"
    else if !initFits cs es ty off sty then s!"{what} that does not fit in its object is outside the slice"
    else if VerifiedCC.C.hasVolatile sty || VerifiedCC.C.volAbove cs ty path.toList then
      s!"{what} is outside the slice (a volatile array, or one inside a volatile object)"
    else s!"{what} is outside the slice (the literal's {units.size} code units, {count} copied, are not a step of the semantics into {n} elements)"
  | _ => s!"{what} is outside the slice (only arrays of a known length of a non-enumerated integer type)"

/-- An initialisation step of an object of type `ty`: for what each case
asks see its branch below (`C.subobject`, `initFits`, `rowsOnPath`,
`strArrOk`, and the `.store` case's exemption, for which see that
branch, `checkObjTy` and `checkCompObj`). `rowsOnPath` is a restriction of the intake that
`Typed.initStep` does not ask. For typing see `Typed.initStep` (for the
zero case's volatility check, with `C.hasVolatile`). -/
def compInitStepNV (cs : Array Composite) (es : Array EnumInfo) (fs : Array FunctionDecl) (loc : SrcPos) (ty : QualType) : InitStep → (floats : Bool := false) → Result
  | .store path v, fl =>
    (if rowsOnPath cs ty path.toList then
      reject "slice.init" v.loc "an initialiser of an array of arrays is outside the slice" else
    match VerifiedCC.C.subobject Target.x86_64_linux cs es ty path.toList with
     | some (off, sty) =>
       if ((QualType.sliceP? es sty).isSome || fl && (QualType.flt? sty).isSome) && initFits cs es ty off sty ||
         (QualType.object? es ty).isNone && (QualType.compObject? ty).isNone then ok else
         reject "slice.init" v.loc s!"an initialiser of a subobject of type '{QualType.show es sty}' is outside the slice"
     | none => reject "slice.init" v.loc "an initialiser of this subobject (a bit-field, say) is outside the slice") ++
    compExpr cs es fs v
  | .zero path, _ =>
    if rowsOnPath cs ty path.toList then
      reject "slice.init" loc "an initialiser of an array of arrays is outside the slice" else
    match VerifiedCC.C.subobject Target.x86_64_linux cs es ty path.toList with
    | some (off, sty) => if initFits cs es ty off sty then ok else
        reject "slice.init" loc "a zero initialisation of this subobject is outside the slice"
    | none => reject "slice.init" loc "an initialiser of this subobject (a bit-field, say) is outside the slice"
  | .string path units count, _ =>
    match VerifiedCC.C.subobject Target.x86_64_linux cs es ty path.toList with
    | some (off, sty) =>
        if rowsOnPath cs ty path.toList then
          reject "slice.init" loc "a string initialiser into or through an array of arrays is outside the slice"
        else if initFits cs es ty off sty && strArrOk cs ty path sty units count then ok else
        reject "slice.init" loc (strWhy cs es ty path off sty units count)
    | none => reject "slice.init" loc "an initialiser of this subobject is outside the slice"


/-- An initialisation step of a local of type `ty`: `compInitStepNV`; for
an automatic volatile object of the slice (`autoVolTy`), its `.store`
steps' `compInitStepNV` at its type without its volatile qualifiers
(`QualType.unVol`), and the refusal of its `.zero` and `.string` steps;
or the refusal of an initialiser of any other object with a volatile
part. -/
def compInitStep (cs : Array Composite) (es : Array EnumInfo) (fs : Array FunctionDecl) (loc : SrcPos) (ty : QualType) : InitStep → (floats : Bool := false) → Result
  -- An automatic object with a volatile part (the third volatile flip).
  -- `checkLocal` admits only an `autoVolTy` one: a volatile integer, or an
  -- array of them. This is a check, and rewrites nothing: the program
  -- keeps the declared type, at which the semantics makes each store of
  -- the initialiser a volatile access with its event (`C.Step.initVol`;
  -- what an access is is implementation-defined, C17 6.7.3p8, N1570's
  -- p7). `unVol` only lets `compInitStepNV`'s type checks see its
  -- elements as the integer types they are. A zero or string step of an
  -- object with a volatile part is refused on its own type, a
  -- completeness limit (`volatile int a[3] = {1};`, `volatile char s[3] =
  -- "ab";`): the semantics makes the zero writes volatile ones
  -- (`Step.initZeroVol`) but the lowering's zero path is ordinary `init`
  -- instructions, and a volatile string step has no rule. Any other type
  -- with a volatile part is refused: a whole declared-volatile structure
  -- or union has no whole-zero rule nor rule for its structure and union
  -- stores (while a plain composite subobject's zeroing may be silent,
  -- C-SEMANTICS, the inherited-qualifier entry), and `checkLocal` refuses
  -- it as well.
  | st, fl =>
    if VerifiedCC.C.hasVolatile ty then
      -- The step's diagnostics for the type without its volatile
      -- qualifiers, as `volRestTy`'s: only added to a refusal.
      let rest : Result := let r := QualType.unVol ty
        if VerifiedCC.C.hasVolatile r then ok else compInitStepNV cs es fs loc r st fl
      match st with
      | .store _ v =>
        if autoVolTy ty then compInitStepNV cs es fs loc (QualType.unVol ty) st fl else
        reject "slice.volatile" v.loc
          s!"an initialiser of an automatic object of type '{QualType.show es ty}' (with a volatile part) is outside the slice"
        ++ rest
      | .zero _ | .string .. =>
        reject "slice.volatile" loc
          s!"a zero or string initialisation of a subobject of an automatic object of type '{QualType.show es ty}' (with a volatile part) is outside the slice"
        ++ rest
    else compInitStepNV cs es fs loc ty st fl

mutual
/-- The member accesses and initialisations of a statement of a function
whose objects are `vars`, and its calls without a prototype
(`checkUnprotoCall`, through `compExpr`). -/
def compStmt (cs : Array Composite) (es : Array EnumInfo) (fs : Array FunctionDecl) (vars : List LocalVar) (loc : SrcPos) : Stmt → (floats : Bool := false) → Result
  | .expr e, fl =>
    match _h : Stmt.voidStmtExpr? (.expr e) with
    | some body => compStmts cs es fs vars e.loc body fl
    | none => compExpr cs es fs e
  | .init x steps, fl =>
    match vars.find? (·.name == x) with
    -- The declaration's own position (`v.loc`): a zero or string step
    -- has none, and `loc` is only the position available, of an earlier
    -- statement, of this one's first store, or of the enclosing one.
    | some v => steps.foldl (fun acc st => acc ++ compInitStep cs es fs v.loc v.type st fl) ok
    | none => ok
  | .block _ body, fl => compStmts cs es fs vars loc body fl
  | .ite c t e, fl => compExpr cs es fs c ++ compStmt cs es fs vars c.loc t fl ++ compStmt cs es fs vars c.loc e fl
  | .while c b, fl => compExpr cs es fs c ++ compStmt cs es fs vars c.loc b fl
  | .doWhile b c, fl => compStmt cs es fs vars loc b fl ++ compExpr cs es fs c
  | .for c st b _, fl =>
    (match c with
      | some c => compExpr cs es fs c
      | none => ok) ++
    (match st with
      | some e => compExpr cs es fs e
      | none => ok) ++ compStmt cs es fs vars loc b fl
  | .switch e b, fl => compExpr cs es fs e ++ compStmt cs es fs vars e.loc b fl
  | .case _ _ b, fl | .default b, fl | .label _ b, fl => compStmt cs es fs vars loc b fl
  | .ret (some e), _ => compExpr cs es fs e
  -- The VLA statements (refused by `checkStmt`, `slice.vla`): a bound, a
  -- canonical size, and the jump a `vlaExit` wraps (a return's value).
  | .vlaBound _ e, _ | .vlaAlloc _ e _, _ => compExpr cs es fs e
  | .vlaExit _ j, fl => compStmt cs es fs vars loc j fl
  | _, _ => ok

  termination_by s => sizeOf s
  decreasing_by all_goals first | exact Stmt.voidStmtExpr?_sizeOf _h | decreasing_tactic

def compStmts (cs : Array Composite) (es : Array EnumInfo) (fs : Array FunctionDecl) (vars : List LocalVar) (loc : SrcPos) : Array Stmt → (floats : Bool := false) → Result
  | ⟨ss⟩, fl => compStmtList cs es fs vars loc ss fl
  termination_by ss => sizeOf ss

def compStmtList (cs : Array Composite) (es : Array EnumInfo) (fs : Array FunctionDecl) (vars : List LocalVar) (loc : SrcPos) : List Stmt → (floats : Bool := false) → Result
  | [], _ => ok
  | st :: ss, fl =>
    let loc' := (Stmt.loc? st).getD loc
    compStmt cs es fs vars loc' st fl ++ compStmtList cs es fs vars loc' ss fl
  termination_by ss => sizeOf ss
end

/-- The structures and unions of a global object: its type
(`checkCompObj`), and the member accesses of its typed initialiser. -/
def compGlobal (cs : Array Composite) (es : Array EnumInfo) (fs : Array FunctionDecl) (g : GlobalVar) : Result :=
  checkCompObj cs es g.loc s!"the global '{g.name}'" g.type g.align ++
  match g.init with
  | some i => (VerifiedCC.C.staticScalars i.typed).foldl (fun acc e => acc ++ compExpr cs es fs e) ok
  | none => ok

mutual
/-- The objects a statement initialises at their declarations (`init`
statements with steps, as `initsAt`), wherever they are. -/
def stmtInits : Stmt → List String
  | .init x steps => if steps.isEmpty then [] else [x]
  | .block _ body => stmtsInits body
  | .ite _ t e => stmtInits t ++ stmtInits e
  | .while _ b | .doWhile b _ | .for _ _ b _ | .switch _ b | .case _ _ b | .default b | .label _ b => stmtInits b
  | _ => []

def stmtsInits : Array Stmt → List String
  | ⟨ss⟩ => stmtListInits ss

def stmtListInits : List Stmt → List String
  | [] => []
  | st :: ss => stmtInits st ++ stmtListInits ss
end

/-- Of a union entry `d` (`checkCompInit` asks it of the entries with
`isUnion`): every member covers all of it. `d` is complete and nonempty,
and its members are all named, at offset 0, neither bit-fields nor
volatile, each of a standard integer type other than `_Bool` (`char` to
`unsigned long long`: not `__int128`, nor a GNU bit-field-width type), an
enumerated type of the slice (`enumSliceKind?`), a pointer type, `float` or `double`, whose size (`C.scalarSize`) is the
union's. An ordinary scalar store to any member (`C.Mem.Store`) then
writes every byte of the union, so no byte corresponds to another member
but not to the one stored (C17 6.2.6.1p7), and none is padding (p6). -/
def unionFull (es : Array EnumInfo) (d : Composite) : Bool :=
  d.complete && !d.members.isEmpty &&
    d.members.all (fun mb => mb.name.isSome && mb.bitField.isNone && mb.offset == 0 &&
      !mb.type.quals.volatile &&
      (match mb.type.ty with
       | .int .char | .int .schar | .int .uchar | .int .short | .int .ushort | .int .int | .int .uint
       | .int .long | .int .ulong | .int .llong | .int .ullong
       | .pointer _ | .float .float | .float .double => true
       -- An enumerated member of the slice is stored as its compatible
       -- integer type (`C.chunkOf`), all of its bytes (docs/design/ENUMS.md E3-i).
       | .enum e => (enumSliceKind? es e).isSome
       | _ => false) &&
      VerifiedCC.C.scalarSize Target.x86_64_linux es mb.type.ty == some d.size)

/-- An automatic object of a structure or union type, or of an array of
them, declared without an initialiser (`.init x #[]`). Reaching the
declaration either zeroes it (`C.Step.initAgg`, which the compiler
takes) or makes every byte indeterminate (`C.Step.initIndet`, C17
6.7.9p10). On the second path, its bytes hold `.undef` until a store
writes them or a scalar lvalue load at a chunk that picks
(`C.Chunk.picks`) picks them (`C.Mem.LoadChar.pick` and, since #574,
`C.Mem.LoadV.wide` install the bytes they pick; a member of a
structure value, `C.Red.memberVal`, and a bit-field read take no pick).
While a byte still holds `.undef`:
* a scalar character lvalue load of it picks an unspecified one, as C17 has it (a
  member never stored: 6.7.9p10, 3.19.2, 3.19.3, 6.2.6.1p4, p5; padding
  after a store: 6.2.6.1p6), except in a `register`-like object (`C.regLikeIn`, of the
  enclosing object's block), whose character member read loads
  `.undef` (docs/C-SEMANTICS.md, `c17-146`): such an object is refused
  here;
* the bytes of a union beyond the member stored still hold `.undef`
  (6.2.6.1p7 makes them unspecified; bytes an earlier store wrote keep
  their values), and another member's read of them gives, by chunk: a
  pointer access `mixed`, a one-byte `_Bool` one `undef`, a character
  one a pick (`C.Mem.LoadChar`), and since #574 a multi-byte integer or
  a floating one a pick (`C.Chunk.wide`, `C.Mem.LoadV.wide`): an object that holds a union by value, at any depth
  (`deepAll`), is refused here, unless every member of the union covers
  all of it (`unionFull`: then every member store writes every byte, so
  no such bytes exist, and a member read before any store is the
  never-stored case below, docs/C-SEMANTICS.md, `c17-147`), and so is one
  for which the table lacks a by-value entry (`deepAll` fails too;
  completeness is `checkCompObj`'s);
* a plain multi-byte integer read (`C.Chunk.int n s` with `n > 1`: not
  a character or `_Bool` type), or a floating read
  (`C.Chunk.flt`, since #692's S3b, of a floating member or, since #869,
  of an element of its floating array member), of a member any of whose
  bytes still holds `.undef` picks those bytes (`C.Mem.LoadV.wide`;
  docs/C-SEMANTICS.md, `c17-147`, lifted by #574), for members as for
  scalars, as C17 gives an unspecified value; an object pointer member's read
  does not pick and gives `mixed` (`C.Mem.Decode.ptrIndet`), under the general restriction on
  using an indeterminate value (*Not yet kept out*, *Using an
  indeterminate value*), as for a pointer scalar.
Stores to ordinary scalar members write only their member's bytes
(`C.Mem.Store`; a bit-field store, `C.Mem.BFWrite`, has its own rule). An object
initialised by a list is zeroed first (`C.Step.initAgg`), so its padding
is determinate after that zeroing. A byte copy of a pointer's fragment
into it reads as `C.Mem.intByte` gives it, also after the pointee dies
(docs/C-SEMANTICS.md, `c17-143`). A
store of `.undef`
bytes into it (a byte copy, `__builtin_memcpy`, from an uninitialised object, also
from one of the list's own expressions, or a scalar store of an
indeterminate value through a character view) makes it read as
indeterminate again (docs/C-SEMANTICS.md, `c17-149`). One initialised by a single expression
(`wholeInit`, `C.Step.initS` then `C.Step.initAggV`) is not zeroed: its
bytes outside padding are the value's, and its padding bytes are chosen
concrete bytes, which may differ from the value's (`C.PadStore`, C17
6.2.6.1p6, 6.7.9p13). Padding is the enclosing object's (`C.PadAt`): a
nested member's padding byte is padding only if every member covering
it, at each level, covers it as padding (in a union, a byte that is
padding in one member but another member's value byte is copied from
the value). A GNU range temporary (`isRangeTemp`), which the program
does not declare and `checkLocal` refuses already (`slice.range`), gets
no advice to initialise it. -/
def checkCompInit (cs : Array Composite) (es : Array EnumInfo) (fb : FunctionBody) (inits : List String) (fn : String)
    (v : LocalVar) : Result :=
  match QualType.heldComp? v.type with
  | some c => if inits.contains v.name || isRangeTemp v then ok else
      let nm := if v.source.isEmpty then v.name else v.source
      if !deepAll cs (fun d => !d.isUnion || unionFull es d) c then
        reject "slice.init" v.loc
          s!"'{nm}' in '{fn}' has no initialiser and is, or holds by value, a union whose layout is not known, complete and nonempty, or some member of which is not a named, non-volatile, non-bit-field member at offset 0, of the union's size and of a standard integer type other than _Bool, an enumerated type of the slice, a pointer type, float or double; such an object needs an initialiser in this step"
      else if C.regLikeIn fb v then
        reject "slice.init" v.loc
          s!"'{nm}' in '{fn}' is a structure or union (or an array of them) without an initialiser whose address the function never takes, that it never assigns to and that has no alignment specifier (the intake classes it register-like, C17 6.3.2.1p2); such an object needs an initialiser in this step"
      else ok
  | none => ok

/-- The structures and unions of a function definition: its objects'
types, its structures and unions' initialisers (`checkCompInit`), and its body's
member accesses and initialisations; and its body's calls without a
prototype (`checkUnprotoCall`, through `compStmt`). -/
def compFunction (cs : Array Composite) (es : Array EnumInfo) (fs : Array FunctionDecl) (f : FunctionDecl) (floats : Bool := false) : Result :=
  match f.body with
  | none => ok
  | some b =>
    let vars := b.params.toList.map (·.var) ++ b.locals.toList
    let inits := stmtInits b.body
    vars.foldl (fun acc v => acc ++ checkCompObj cs es v.loc s!"'{v.name}' in '{f.name}'" v.type v.align) ok ++
    b.locals.foldl (fun acc v => acc ++ checkCompInit cs es b inits f.name v) ok ++
    -- An automatic object with a volatile part has an initialiser (the
    -- third volatile flip, a completeness limit: the flip admits
    -- initialised ones only; an addressed uninitialised one is read by a
    -- picked value, `Mem.LoadV.wide`, and an indeterminate result has no
    -- volatile read, restriction 2). No jump passes its initialiser
    -- (`slice.jump-init`).
    b.locals.foldl (fun acc v =>
      if VerifiedCC.C.hasVolatile v.type && !inits.contains v.name then
        acc ++ reject "slice.volatile" v.loc
          s!"'{if v.source.isEmpty then v.name else v.source}' in '{f.name}' is an automatic object with a volatile part and no initialiser, outside the slice"
      else acc) ok ++
    compStmt cs es fs vars f.loc b.body floats

/-- The structures and unions the type of a global or function names
(`QualType.comps`); of a definition, the type it is entered at
(`defType`), so that the parameters of a definition without a prototype,
which its own type does not list, count too. -/
def globalRoots (g : GlobalVar) : List Nat := QualType.comps g.type
def funRoots (f : FunctionDecl) : List Nat :=
  match f.body with
  | some b => FunType.comps (defType f b)
  | none => FunType.comps f.type

/-- No structure or union the link check can compare across units has a
member naming an enumerated type outside the slice (`memberEnumOk`), or
holding a complex or atomic type
(`linkFree`): none reachable (`reachAll`) from the type of any global or
function the unit defines, or declares and uses (`used`; its symbols of
`C.unitSyms`). A restriction: the semantics compares these types across
units as C17 6.2.7p1 does (`C.tyCompatIn`, `C.enumMatch`, an enumerated
type with its compatible integer type too, 6.7.2.2p4), so the comparison
is not what this keeps out: the semantics has no access to a `bool`-backed,
bit-precise or incomplete enumerated member object, nor to an enumerated
bit-field, and the slice admits no complex or atomic type until the
compiler supports them (`CType.unmodelled`). `memberOk` keeps these
members out of the entries held by value but not of those reached
through a pointer member. An unused declaration's type
is compared only if another unit defines or uses its symbol: the
driver's link check refuses such a declaration then
(`Driver.CLinkCheck.enumOK`), so that an unused header declaration
(expat's, say) does not put the unit outside the slice. One walk checks
every root; on failure, the first global or function at fault is
named. -/
def checkLinkReach (p : Program) (used : String → Bool) : Result :=
  let gs := p.globals.toList.filter fun g => g.status != .declaration || used g.symbol
  let fs := p.functions.toList.filter fun f => f.body.isSome || f.definition != .none || used f.symbol
  let roots := gs.flatMap globalRoots ++ fs.flatMap funRoots
  if reachAll p.composites (linkFree p.enums) roots then ok else
    let msg (what : String) :=
      s!"{what} names a structure or union that has, or reaches through its members, a member of an enumerated type outside the slice (a `bool`-backed, bit-precise, 128-bit or incomplete one, a bit-field, or one in a function type), or of a complex or atomic type (or a malformed table entry); these types in structures and unions are outside the slice"
    match gs.find? (fun g => !reachAll p.composites (linkFree p.enums) (globalRoots g)) with
    | some g => reject "slice.type" g.loc (msg s!"the type of '{g.name}'")
    | none => match fs.find? (fun f => !reachAll p.composites (linkFree p.enums) (funRoots f)) with
      | some f => reject "slice.type" f.loc (msg s!"the type of '{f.name}'")
      | none => reject "slice.type" { file := "", line := 0, col := 0 } (msg "a type of the unit")

/-! ### Programs on which the semantics is less defined than C17 (decision 72)

The semantics may resolve a choice C17 leaves open, but must never be
less defined than C17. An undefined behaviour C17 does not have weakens
the main theorems for the program: the safety statements (`SafeAt`)
assume no source execution reaches undefined behaviour, so they say
nothing about it, and the version with undefined behaviour lets the
target do anything after the trace prefix of a source execution that
reaches it (when that prefix is empty, the target is not constrained
at all). An outcome C17 excludes lets a wrong result count as correct.
Where it is, the intake keeps the programs out, except for the open
cases docs/C-SEMANTICS.md lists (*Not yet kept out*), by the coarse
syntactic over-approximations below
(docs/C-SEMANTICS.md, *Restrictions of the supported domain*, the
decision-72 refusals). Each refuses more than the programs it is for. -/

/-- The entry `c` of the composite table is a union. -/
def compIsUnion (cs : Array Composite) (c : Nat) : Bool :=
  (cs[c]?.map (·.isUnion)).getD false

mutual
/-- The lvalue is a member of a union, or a subobject, at any depth, of
such a member (`g.i`, `g.s.a`, `pu->i`, `g.b[1]`, `*(&g.s.a)`): its
member path passes through a member of a union, also through the
elements of a member array and the addresses of its subobjects
(`unionPtr`). -/
def Expr.unionPath (cs : Array Composite) : Expr → Bool
  | .mk (.member e c _) _ _ _ => compIsUnion cs c || Expr.unionPath cs e
  | .mk (.deref p _) _ _ _ => Expr.unionPtr cs p
  | _ => false
  termination_by structural x => x

/-- The pointer is the address of such a subobject (`Expr.unionPath`),
or an element offset from one: `&g.s`, `g.b` decayed, `g.b + 1`. -/
def Expr.unionPtr (cs : Array Composite) : Expr → Bool
  | .mk (.conv .arrayDecay e _ _ _) _ _ _ | .mk (.addrOf e) _ _ _ => Expr.unionPath cs e
  | .mk (.ptrAdd q _ _ _) _ _ _ => Expr.unionPtr cs q
  | _ => false
  termination_by structural x => x
end

/-- `[slice.union-addr]`: the address of `e`, taken by `&` or by an
array's decay, when `e` is a member of a union or a subobject of one
(`Expr.unionPath`) and its syntax does not name it from a declared object
(`C.rootedLv`: `&p->u.a`, `&a[i].u.b` for a pointer `a`, `&f()->u.c` are
refused; `&u.a`,
`&s.u.b[1]`, `u.c` decayed are not). A rooted lvalue's root is a
variable or a compound literal, whose block has the declared layout of
its type (`Linked.declTy`, `Step.allocLocals`, `InitBlock`). An access
through a pointer made from the address is either rooted again
(`*&u.a`, `(&u.a)->x`, which designate exactly as `u.a` does) or not
rooted (below a load of the pointer, a conversion or pointer arithmetic
other than an index into a designated array), and then, on bytes two
members of the union share, `TouchKind.opaque`
(`C.touchKindAt`, `C.aggKindAt`, `C.asmKindAt`), which conflicts with
nothing (docs/C-SEMANTICS.md, `c17-1519-1`): the access is not taken for
another member's, where C17 has distinct objects (6.2.5p20). Direct
bit-field accesses (`bfTouch`) keep their kind, and bit-fields are
refused (`slice.expr`). `Expr.unionPath` itself is unchanged: its uses
by the access checks (`unionWrite`, `Expr.mayOverlap`) concern member
accesses, not addresses. -/
def unionAddr (cs : Array Composite) (loc : SrcPos) (e : Expr) : Result :=
  if Expr.unionPath cs e && !VerifiedCC.C.rootedLv e then
    reject "slice.union-addr" loc
      "the address of a member of a union, or of a subobject of one, reached through a pointer, a call or another lvalue whose syntax does not name a declared object: the semantics cannot tell an access through it from one to the representation of the union's other members, where C17 has distinct objects (docs/C-SEMANTICS.md, decision 72)"
  else ok

mutual
/-- The pointer's value comes from the address of a union member, or of a
subobject of one (`Expr.unionPath`), taken by `&` or an array's decay:
directly, through any conversion but a load (`.conv .lvalue`), pointer
arithmetic, `&*` and a member or element of what it points to (C17
6.5.3.2p3, 6.5.2.1p2: `&*(const int *)(u.a.x + 1) + 1`, `&u.a.s[1].f`),
or as the value of an assignment, a comma's right operand or a
conditional's arm (6.5.16p3, 6.5.17p2, 6.5.15p4: `(q = u.a.x + 2)`).
A pointer loaded from an object (`q` itself, later) is not followed. -/
def Expr.unionPtrVia (cs : Array Composite) : Expr → Bool
  | .mk (.conv .lvalue _ _ _ _) _ _ _ => false
  | .mk (.conv .arrayDecay e _ _ _) _ _ _ | .mk (.addrOf e) _ _ _ =>
    Expr.unionPath cs e || Expr.unionLvVia cs e
  | .mk (.conv _ e _ _ _) _ _ _ => Expr.unionPtrVia cs e
  | .mk (.ptrAdd q _ _ _) _ _ _ | .mk (.vmPtrAdd q _ _ _) _ _ _ => Expr.unionPtrVia cs q
  | .mk (.assign _ r) _ _ _ | .mk (.comma _ r) _ _ _ => Expr.unionPtrVia cs r
  | .mk (.cond _ t e) _ _ _ => Expr.unionPtrVia cs t || Expr.unionPtrVia cs e
  | _ => false
  termination_by structural x => x

/-- The lvalue is reached, through members and `__real__`/`__imag__`,
from the dereference of a pointer that `Expr.unionPtrVia` holds of. -/
def Expr.unionLvVia (cs : Array Composite) : Expr → Bool
  | .mk (.member e _ _) _ _ _ | .mk (.complexPart _ e) _ _ _ => Expr.unionLvVia cs e
  | .mk (.deref p _) _ _ _ => Expr.unionPtrVia cs p
  | _ => false
  termination_by structural x => x
end

/-- `[slice.union-addr]` at a pointer comparison or difference (`==`,
`!=`, `<`, `-`) of which an operand's value comes from a union member's
address (`Expr.unionPtrVia`: `&u.a.x == &u.b.y`, `u.a.x + 2 == u.b.y +
1`, `&u.a.x[2] == &u.b.y[1]`). The semantics compares addresses within a
block (`Mem.PtrEq`), so two pointers into distinct members at the same
offset, or one past the end of one member's array where another's
subobject starts, compare equal, where C17 has them unequal (6.5.9p6:
distinct objects, neither at the beginning of the other, and not arrays
one of which immediately follows the other), and the comparison could
steer the program where C17 does not (docs/C-SEMANTICS.md, *Pointer
equality across union members*, issue #1506). The refusal is
conservative: it also takes in equalities C17 defines as the semantics
does (`&u.a` and `&u.a.x` converted to `void *`, `x` at the beginning of
`a`), relational comparisons (6.5.8p5 orders members of one union
alike) and differences (6.5.6p9). Only pointer comparisons are checked
(`CmpKind.pointer`; `d72Node`): an integer comparison of converted
addresses compares integers (6.3.2.3p6). A pointer stored first and
compared later is that recorded imprecision. -/
def unionCmp (cs : Array Composite) (loc : SrcPos) (a b : Expr) : Result :=
  if Expr.unionPtrVia cs a || Expr.unionPtrVia cs b then
    reject "slice.union-addr" loc
      "a comparison or difference of a pointer made from the address of a union member: pointers into two members at the same address compare equal in the semantics, where C17 may have them unequal (docs/C-SEMANTICS.md, decision 72, #1506)"
  else ok

/-- The lvalue is reached through a dereference (`*q`, `p->x`, `a[i]`),
whatever it then selects. -/
def Expr.derefBase : Expr → Bool
  | .mk (.member e _ _) _ _ _ => Expr.derefBase e
  | .mk (.deref _ _) _ _ _ => true
  | _ => false

/-- The lvalue may share bytes with an object distinct from it: it is
reached through a union member (`Expr.unionPath`) or a dereference
(`Expr.derefBase`, which an element of a named array also is,
conservatively). A named object, or a member of one with no union on
the way, does not. The `slice.pun` read lift's soundness argument reads
this definition, and `FullFacts.riskyWrite`, as they are (docs/C-SEMANTICS.md,
*Accesses read in place*, **Premise**): a change to either needs that
argument re-checked (tests/lean/IntakeTests.lean, `pun_read_premise`). -/
def Expr.mayOverlap (cs : Array Composite) (e : Expr) : Bool :=
  Expr.unionPath cs e || Expr.derefBase e

/-- The lvalue is of a type whose accesses `Touch.Same` treats as byte
accesses: a character type, which may access any object's
representation (6.5p7), `_Bool` (a `_Bool` member of a union the
environment defines may share a byte with a member the units name), or,
since docs/design/ENUMS.md E5a, a one-byte enumerated type, which has a
character type's chunk (`C.chunkOf`; `Touch.Same` asks the access's size,
not its type); and it may share bytes with an object distinct from it
(`Expr.mayOverlap`). -/
def Expr.reprAccess (cs : Array Composite) (es : Array EnumInfo) (e : Expr) : Bool :=
  (match e.ty with
   | .mk (.int .char) _ _ | .mk (.int .schar) _ _ | .mk (.int .uchar) _ _
   | .mk (.int .bool) _ _ => true
   | .mk (.enum en) _ _ => (enumSliceKind? es en).any fun k => (Target.x86_64_linux.intLayout k).size == 1
   | _ => false) && Expr.mayOverlap cs e

mutual
/-- The variable an lvalue is part of, with whether it is automatic,
when its syntax shows one: the variable (`x`), a member of an lvalue that
is part of it (`x.m`, `x.s.a`), or a dereference of a pointer into it
(`Expr.ptrBase?`: `x.b[i]`, `*(&x.b[0] + 1)`, `(&x)->m`, `buf[n]` for an
array `buf`). Such an access is to the variable's block or undefined:
the variable designates its block (`Red.localVar`, `Red.globalVar`), and a member
step (`Red.member`), `&`, an array's decay and pointer arithmetic (`Mem.PtrAdd`, only
within the block and one past its end) keep its block, so it never
touches another variable's bytes (`Touch.Same` needs the same block). -/
def Expr.baseName? : Expr → Option (Bool × String)
  | .mk (.var (.local x)) _ _ _ => some (true, x)
  | .mk (.var (.global x)) _ _ _ => some (false, x)
  | .mk (.member e _ _) _ _ _ => Expr.baseName? e
  | .mk (.deref p _) _ _ _ => Expr.ptrBase? p
  | _ => none
  termination_by structural x => x

/-- The variable from whose block a pointer is derived, when its syntax shows one
(`Expr.baseName?`): the address of an lvalue that is part of it, by `&`
or by an array's decay (`&x`, `&x.m`, `buf`), or such a pointer moved by
pointer arithmetic (`buf + i`, `&x.b[0] + 1`). A conversion other than
an array's decay, a conditional, a comma, an assignment or a load does
not show one. -/
def Expr.ptrBase? : Expr → Option (Bool × String)
  | .mk (.conv .arrayDecay e _ _ _) _ _ _ | .mk (.addrOf e) _ _ _ => Expr.baseName? e
  | .mk (.ptrAdd q _ _ _) _ _ _ => Expr.ptrBase? q
  | _ => none
  termination_by structural x => x
end

/-- The size of an access of type `t`, when it is a slice scalar. -/
def accessSize (es : Array EnumInfo) (t : QualType) : Option Nat := (QualType.sliceV? es t).map Ty.size

/-- Accesses of these sizes may be to the same object without a type
mismatch C17 already makes undefined (6.5p7): the same size, a character
access, or a size not known here. -/
def sizeMayAlias : Option Nat → Option Nat → Bool
  | some a, some b => a == b || a == 1 || b == 1
  | _, _ => true

/-- An access, by the variable it is part of (`Expr.baseName?`, if its
syntax shows one, with whether it is an automatic object whose address,
or any part's, the function never takes, by `&` or an array's decay, which
no pointer reaches) and its size
(`accessSize`). -/
abbrev Access := Option (Bool × String) × Option Nat

/-- The access of lvalue `e`; `addr` lists the automatic objects whose
address the function takes. -/
def Access.of (es : Array EnumInfo) (addr : List String) (e : Expr) : Access :=
  (match Expr.baseName? e with
    | some (true, x) => some (!addr.contains x, x)
    | some (false, x) => some (false, x)
    | none => none, accessSize es e.ty)

/-- The access names an automatic object no pointer reaches. -/
def Access.unreached : Access → Bool
  | (some (u, _), _) => u
  | _ => false

/-- Two accesses may be to one object: they are not parts of two
different variables (`Expr.baseName?`: `buf[n]` and `len`, `g.a` and
`x`, are not), neither is an access through a pointer whose syntax shows
no variable while the other is part of an automatic object no pointer
reaches (`Access.unreached`), and their
sizes may alias (`sizeMayAlias`). Two accesses naming such an object do
meet: a call sequenced after a write to it can reveal the order by its
own effects (`(n = 1, set()) + (flag && n)`, with `flag` 0 initially and
`set` doing `flag = 1`). -/
def mayMeet : Access → Access → Bool
  | (v, a), (w, b) =>
    (match v, w with
      | some x, some y => x == y
      | _, _ => !Access.unreached (v, a) && !Access.unreached (w, b)) && sizeMayAlias a b

/-- Accesses with their multiplicities, one entry per distinct access. -/
abbrev AccSet := List (Access × Nat)

/-- `s` with `n` more of `a`. -/
def AccSet.add (s : AccSet) (a : Access) (n : Nat) : AccSet :=
  if s.any (·.1 == a) then s.map fun (k, m) => if k == a then (k, m + n) else (k, m) else s ++ [(a, n)]

def AccSet.union (s t : AccSet) : AccSet := t.foldl (fun r (k, n) => r.add k n) s

/-- How many accesses of `s` may meet `w` (`mayMeet`). -/
def AccSet.meet (w : Access) (s : AccSet) : Nat :=
  s.foldl (fun n (k, m) => if mayMeet w k then n + m else n) 0

/-- A write other than at the root of its full expression, for
`slice.call-order`: its access, and what the calls of the part of the
expression summarised so far can do to it. A call can order two
accesses that are otherwise unsequenced only when its body can run
between them: the body is indeterminately sequenced with every
evaluation not otherwise sequenced with it (6.5.2.2p10), but follows the
evaluations of its designator and arguments and those before a sequence
point from it, and precedes those after one and every operator's access
whose operand holds the call (an access follows its operands' value
computations, 6.5p1, 6.5.16p3, and a call's value follows its body). So
a call cannot separate two accesses both before it or both after it, or
when either is in the other arm of a conditional from it. Fields:
* `reach`: some call is not in the other arm of a conditional from the
  write (it may run when the write does);
* `precede`: some call's body may run after the write: the write is
  sequenced before it, or indeterminately sequenced with it
  (6.5.2.2p10), and not in the other arm from it (the root's
  store and read follow every call: the store its operands' value
  computations, 6.5.16p3, and the read of a compound assignment,
  increment or decrement is part of a single evaluation with it,
  6.5.16.2p3, 6.5.2.4p2, 6.5.3.1p2; so only such a call can separate the
  write from them);
* `pending`: some pair of the write with an access that may meet it
  (`mayMeet`), not sequenced with it, had, when it was formed, no call
  that could run between them;
* `bad`: for some such pair a call can run between them: the pair the
  check refuses. Both accumulate over the write's pairs (and `bad`
  suffices for refusal whatever `pending` says).
The tracking is conservative: it may pair a write with an access the
two are sequenced by (in `(x = (x = 1, f())) + 1` the outer store is
paired with the inner one), and a refusal is always sound.
`pending` records that a pair was formed with no call known to separate
it; when an operand not sequenced with both, with a call, joins them
(`NestedWrite.join`), that call may run between them, and the pair is
also `bad` (`pending` stays set; `bad` decides).
Then whether it is sequenced before the root's store (`beforeRoot`: it
is before a sequence point, or `byCall`), and whether a call's return
settles it in the semantics (`byCall`: it is in a call's designator or
arguments, or before a sequence point before a call evaluated whenever
it is, `PlugRet`), which then also orders it before the read of a root
compound assignment (`CompoundNoConflict`, 6.5.16.2p3: the compound
assignment is a single evaluation with respect to the call);
`condCalls`, if not zero, counts the calls of an operand after a
sequence point from it that may be skipped, which settle it when they
run: when they are all the calls of the full expression, a run that
skips them has no call to order the write, and is undefined in C17
too. -/
structure NestedWrite where
  access : Access
  reach : Bool := false
  precede : Bool := false
  pending : Bool := false
  bad : Bool := false
  beforeRoot : Bool := false
  byCall : Bool := false
  condCalls : Nat := 0

/-- The writes `ws` of one of two operands not sequenced with each other,
the other operand having `n` calls and the accesses `others`, of which
`othersN` are those no call of it may run with (each call there in the
other arm of a conditional from them: `FullFacts.accsN`). Each call of
the other operand is not sequenced with the writes, so it may run
before or after each, and between a write and an access of its own
operand still `pending` with it. A new pair, a write with an access of
the other operand that may meet it, can be separated by a call of the
write's operand that may run when it does (`reach`), or by a call of the
other operand that may run when the access does; otherwise it is
`pending`. -/
def NestedWrite.join (track : Bool) (ws : List NestedWrite) (n : Nat) (others othersN : AccSet) :
    List NestedWrite :=
  if !track then ws else
  ws.map fun w =>
    let m := AccSet.meet w.access others
    let mN := AccSet.meet w.access othersN
    { w with reach := w.reach || 0 < n, precede := w.precede || 0 < n,
             bad := w.bad || 0 < n && w.pending || (if w.reach then 0 < m else mN < m),
             pending := w.pending || !w.reach && 0 < mN }

/-- The writes of an operand of a sequenced operator, the other operand
having `n` calls, all after them when `before` (and before them
otherwise): those calls, when they run (an operand of `&&`, `||` or
`?:` may be skipped), cannot separate a pair within the operand; when `before`, each may run after the writes.
Each write is also sequenced with the other operand's accesses, and,
when `before`, before the root's store; when `call`, a call that is
evaluated whenever they are follows them across the sequence point,
whose return the semantics marks them settled by (`PlugRet`), as
`byCall`. -/
def NestedWrite.seq (track : Bool) (ws : List NestedWrite) (n : Nat)
    (before : Bool) (call : Bool := false) (condCalls : Nat := 0) : List NestedWrite :=
  if !track then ws else
  ws.map fun w =>
    { w with reach := w.reach || 0 < n, precede := w.precede || before && 0 < n,
             beforeRoot := w.beforeRoot || before, byCall := w.byCall || call,
             condCalls := max w.condCalls condCalls }

/-- The writes `ws` of the operands of an operator whose own access `s`
(a read, a store or a read-modify-write's store) follows their value
computations, and so their calls, but not their side effects: each that
may meet `s` is paired with it, `bad` when a call may run after the
write (`precede`), and so between it and `s`, `pending` otherwise. -/
def NestedWrite.pairAccess (track : Bool) (ws : List NestedWrite) (s : Access) : List NestedWrite :=
  if !track then ws else
  ws.map fun w =>
    if mayMeet w.access s then
      if w.precede then { w with bad := true } else { w with pending := true }
    else w

/-- The automatic object the lvalue names, if it is one (`x`). -/
def Expr.localName? : Expr → Option String
  | .mk (.var (.local x)) _ _ _ => some x
  | _ => none

/-- What a full expression does, for the decision-72 refusals of
`fullChecks`: which members of unions its member accesses select
(`unionSel`, each `(composite, index)` once), whether one of them is
of a union lvalue that is not rooted (`unionUnrooted`, `C.rootedLv`: one
that may designate storage with no declared layout), whether it writes, other than at its root, to an lvalue whose member path
passes through a union (`unionWrite`), whether it has a dereference
(`deref`) and a write, other than at its root, to an lvalue through a
union member or a dereference (`riskyWrite`: one that may share bytes
with a distinct object, `Expr.mayOverlap`; a premise of the `slice.pun`
read lift, docs/C-SEMANTICS.md, *Accesses read in place*), whether it
has an access of character, `_Bool` or one-byte enumerated type through
a union member or a dereference, at its root or not (`reprAcc`, `Expr.reprAccess`), whether
it has a builtin that acts
as a callee (`__builtin_memcpy` and the overflow builtins: `builtin`),
and whether it has a read-modify-write (`++`, `--`, a compound
assignment) other than at its root (`rmw`, each by its target: the
automatic object it names, or `none` for another lvalue). The root's own
read-modify-write is exempt: its store comes after the value
computations of its operands, and with respect to a call in its right
operand it is a single evaluation, sequenced after the call
(6.5.16.2p3, 6.5.2.2p10), as the semantics models (`Red.compoundRead`
takes the early read, held, only while no call in the right operand is
ready, and `Red.compoundDrop` discards the hold when one becomes
ready). A read-modify-write in a
sibling of a builtin is what `slice.builtin-rmw` refuses: the builtin,
modelled as a callee, may run between its read and its deferred store.
For `slice.call-order`: whether it
has a call or a builtin (`call`), whether one is evaluated whenever the
expression is (`sureCall`: not only in an operand of `&&`, `||` or `?:`
that may be skipped), its accesses (`accs`, only when counting, `track`; past 64 distinct
ones a merge drops `accs`, and past 64 writes other than at the root
(`nWrites`) it drops `nestedWrites`; either sets the shared flag
`manyAccs`, after which every later merge drops `accs` too, and which
the check refuses for a full expression with a call and a nested write
(the root's store and compound read are kept apart, `rootWrite` and
`rootRead`, and do not count toward the cap); the cap is tested on the two summaries'
sets before they are merged, so it is conservative: two operands with
the same 40 accesses set it too), those of its accesses no call of it may
run with (`accsN`: each call in the other arm of a conditional from
them; every access is there when it has no call), the root's store and,
for a read-modify-write, read (`rootWrite`, `rootRead`), and its writes
other than at its root (`nestedWrites`). -/
structure FullFacts where
  unionSel : List (Nat × Nat) := []
  unionUnrooted : Bool := false
  unionWrite : Bool := false
  deref : Bool := false
  riskyWrite : Bool := false
  reprAcc : Bool := false
  pun2 : Bool := false
  builtin : Bool := false
  rmw : List (Option String) := []
  call : Bool := false
  sureCall : Bool := false
  calls : Nat := 0
  accs : AccSet := []
  accsN : AccSet := []
  manyAccs : Bool := false
  nWrites : Nat := 0
  rootWrite : Option Access := none
  rootRead : Option Access := none
  nestedWrites : List NestedWrite := []

def FullFacts.join (a b : FullFacts) : FullFacts :=
  { unionSel := a.unionSel ++ b.unionSel.filter (!a.unionSel.contains ·),
    unionUnrooted := a.unionUnrooted || b.unionUnrooted, unionWrite := a.unionWrite || b.unionWrite,
    deref := a.deref || b.deref, riskyWrite := a.riskyWrite || b.riskyWrite,
    reprAcc := a.reprAcc || b.reprAcc,
    pun2 := a.pun2 || b.pun2,
    builtin := a.builtin || b.builtin, rmw := a.rmw ++ b.rmw,
    call := a.call || b.call, sureCall := a.sureCall || b.sureCall,
    calls := a.calls + b.calls, accs := if a.manyAccs || b.manyAccs || 64 < a.accs.length + b.accs.length then [] else AccSet.union a.accs b.accs,
    accsN := if a.manyAccs || b.manyAccs || 64 < a.accs.length + b.accs.length then [] else
      AccSet.union (if 0 < b.calls then [] else a.accsN) (if 0 < a.calls then [] else b.accsN),
    manyAccs := a.manyAccs || b.manyAccs || 64 < a.accs.length + b.accs.length || 64 < a.nWrites + b.nWrites, rootWrite := a.rootWrite <|> b.rootWrite,
    rootRead := a.rootRead <|> b.rootRead,
    nWrites := a.nWrites + b.nWrites,
    nestedWrites := if 64 < a.nWrites + b.nWrites then [] else a.nestedWrites ++ b.nestedWrites }

/-- The facts of two operands not sequenced with each other (of an
operator, or a call's designator and arguments): each write of one is
paired with the other's accesses that may meet it (`NestedWrite.join`). -/
def FullFacts.sib (track : Bool) (a b : FullFacts) : FullFacts :=
  { FullFacts.join a b with
    nestedWrites := if 64 < a.nWrites + b.nWrites then [] else
      NestedWrite.join track a.nestedWrites b.calls b.accs b.accsN ++
        NestedWrite.join track b.nestedWrites a.calls a.accs a.accsN }

/-- The facts of the two operands of a sequenced operator (`,`, `&&`,
`||`, and `?:` with its arms together): each write is sequenced with the
other operand's accesses, and the first's are before the root's store.
`runs` says that the second operand is evaluated whenever the first is
(`,`, `?:`). -/
def FullFacts.seq (track : Bool) (a b : FullFacts) (runs : Bool) : FullFacts :=
  let sure := runs && b.sureCall
  { FullFacts.join a b with
    sureCall := a.sureCall || sure,
    nestedWrites := if 64 < a.nWrites + b.nWrites then [] else
      NestedWrite.seq track a.nestedWrites b.calls true sure (if sure then 0 else b.calls) ++
        NestedWrite.seq track b.nestedWrites a.calls false }

/-- The facts of a call's designator and arguments, `a`: they precede
the call's body (6.5.2.2p10), so the call may run after each, but
cannot separate two of them; its writes are sequenced before the root's
store. -/
def FullFacts.callee (a : FullFacts) : FullFacts :=
  let ws := a.nestedWrites.map fun w =>
    { w with reach := true, precede := true, beforeRoot := true, byCall := true }
  { a with call := true, sureCall := true, calls := a.calls + 1, accsN := [], nestedWrites := ws }

instance : Append FullFacts := ⟨FullFacts.join⟩

mutual
/-- The facts of an expression; `root` says that it is the root of its
full expression, whose own write is exempt from `unionWrite`. -/
def Expr.facts (cs : Array Composite) (es : Array EnumInfo) (addr : List String) (track : Bool) : Expr → (root : Bool := false) → FullFacts
  | .mk n ty _ _, root =>
    { pun2 := match n with
        | .deref q _ => pun2 es .elem ty q
        | .member (.mk (.deref q _) ..) _ _ => pun2 es .base ty q
        | _ => false } ++ ExprNode.facts cs es addr track n root
  termination_by structural x => x

def ExprNode.facts (cs : Array Composite) (es : Array EnumInfo) (addr : List String) (track : Bool) : ExprNode → (root : Bool := false) → FullFacts
  | .member e c i, _ =>
    { unionSel := if compIsUnion cs c then [(c, i)] else [],
      unionUnrooted := compIsUnion cs c && !VerifiedCC.C.rootedLv e } ++ Expr.facts cs es addr track e
  | .conv .toVoid e _ _ _, root => Expr.facts cs es addr track e root
  | .assign a b, root =>
    let ops := FullFacts.sib track (Expr.facts cs es addr track a) (Expr.facts cs es addr track b)
    let w : Access := if track then Access.of es addr a else (none, none)
    let nested := !root && track
    { unionWrite := !root && Expr.unionPath cs a, riskyWrite := !root && Expr.mayOverlap cs a,
      reprAcc := Expr.reprAccess cs es a,
      accs := if nested then [(w, 1)] else [], accsN := if nested then [(w, 1)] else [],
      rootWrite := if root then some w else none,
      nWrites := if nested then 1 else 0,
      nestedWrites := if nested then [{ access := w, reach := 0 < ops.calls }] else [] } ++
      (if nested then { ops with nestedWrites := NestedWrite.pairAccess track ops.nestedWrites w } else ops)
  | .compoundAssign _ _ a b _ _ _ _, root | .ptrCompoundAssign a b _ _, root =>
    let ops := FullFacts.sib track (Expr.facts cs es addr track a) (Expr.facts cs es addr track b)
    let w : Access := if track then Access.of es addr a else (none, none)
    let nested := !root && track
    { unionWrite := !root && Expr.unionPath cs a, riskyWrite := !root && Expr.mayOverlap cs a,
      reprAcc := Expr.reprAccess cs es a,
      rmw := if root then [] else [Expr.localName? a],
      accs := if nested then [(w, 1)] else [], accsN := if nested then [(w, 1)] else [],
      rootWrite := if root then some w else none,
      rootRead := if root then some w else none,
      nWrites := if nested then 1 else 0,
      nestedWrites := if nested then [{ access := w, reach := 0 < ops.calls }] else [] } ++
      (if nested then { ops with nestedWrites := NestedWrite.pairAccess track ops.nestedWrites w } else ops)
  | .incDec _ _ a _ _ _, root | .ptrIncDec _ _ a _, root =>
    let fa := Expr.facts cs es addr track a
    let w : Access := if track then Access.of es addr a else (none, none)
    let nested := !root && track
    { unionWrite := !root && Expr.unionPath cs a, riskyWrite := !root && Expr.mayOverlap cs a,
      reprAcc := Expr.reprAccess cs es a,
      rmw := if root then [] else [Expr.localName? a],
      accs := if nested then [(w, 1)] else [], accsN := if nested then [(w, 1)] else [],
      rootWrite := if root then some w else none,
      rootRead := if root then some w else none,
      nWrites := if nested then 1 else 0,
      nestedWrites := if nested then [{ access := w, reach := 0 < fa.calls }] else [] } ++
      (if nested then { fa with nestedWrites := NestedWrite.pairAccess track fa.nestedWrites w } else fa)
  -- The read-modify-writes of a pointer to a VLA (refused, `slice.vla`):
  -- as `ptrCompoundAssign` and `ptrIncDec` (one read and one store of
  -- `a`, C17 6.5.16.2p3, 6.5.2.4p2, 6.5.3.1p2), with the stride `s`, which
  -- reads the saved bounds, a value computation before the store
  -- (lean-c-frontend docs/AST.md, *Variably modified types*).
  | .vmPtrCompoundAssign a b s _, root =>
    let ops := FullFacts.sib track (FullFacts.sib track (Expr.facts cs es addr track a) (Expr.facts cs es addr track b))
      (Expr.facts cs es addr track s)
    let w : Access := if track then Access.of es addr a else (none, none)
    let nested := !root && track
    { unionWrite := !root && Expr.unionPath cs a, riskyWrite := !root && Expr.mayOverlap cs a,
      rmw := if root then [] else [Expr.localName? a],
      accs := if nested then [(w, 1)] else [], accsN := if nested then [(w, 1)] else [],
      rootWrite := if root then some w else none,
      rootRead := if root then some w else none,
      nWrites := if nested then 1 else 0,
      nestedWrites := if nested then [{ access := w, reach := 0 < ops.calls }] else [] } ++
      (if nested then { ops with nestedWrites := NestedWrite.pairAccess track ops.nestedWrites w } else ops)
  | .vmPtrIncDec _ _ a s, root =>
    let ops := FullFacts.sib track (Expr.facts cs es addr track a) (Expr.facts cs es addr track s)
    let w : Access := if track then Access.of es addr a else (none, none)
    let nested := !root && track
    { unionWrite := !root && Expr.unionPath cs a, riskyWrite := !root && Expr.mayOverlap cs a,
      rmw := if root then [] else [Expr.localName? a],
      accs := if nested then [(w, 1)] else [], accsN := if nested then [(w, 1)] else [],
      rootWrite := if root then some w else none,
      rootRead := if root then some w else none,
      nWrites := if nested then 1 else 0,
      nestedWrites := if nested then [{ access := w, reach := 0 < ops.calls }] else [] } ++
      (if nested then { ops with nestedWrites := NestedWrite.pairAccess track ops.nestedWrites w } else ops)
  | .builtin b args _ _, _ =>
    { builtin := match b with | .memcpy | .overflow _ => true | _ => false } ++
      (Expr.argsFacts cs es addr track args).callee
  | .call f args _ _, _ =>
    (FullFacts.sib track (Expr.facts cs es addr track f) (Expr.argsFacts cs es addr track args)).callee
  -- The decay of a dereferenced function pointer (`(*p)(0)`, `*p != 0`)
  -- designates a function, no object (C17 6.5.3.2p4, 6.3.2.1p4): only
  -- the pointer operand's own accesses count (fn-ptr F3a's eighteenth
  -- review).
  | .conv .functionDecay (.mk (.deref e _) _ _ _) _ _ _, _ => Expr.facts cs es addr track e
  -- `&*E`, of an object or a function pointer: `&` and `*` cancel (C17
  -- 6.5.3.2p3), so it reads no object through the pointer; only `E`'s own
  -- accesses (its subscript arithmetic, say) count (fn-ptr F3b-i; a
  -- call-valued `E` is refused apart, `derefCallCheck`). The model
  -- evaluates the `*`, so a converted aggregate `*E` keeps its `pun2`
  -- fact (#599 C2's conservative `slice.pun-unseq`), as `Expr.facts`
  -- gives the `*` node.
  | .addrOf (.mk (.deref e _) dty _ _), _ => { pun2 := pun2 es .elem dty e } ++ Expr.facts cs es addr track e
  | .deref e _, _ => { deref := true } ++ Expr.facts cs es addr track e
  | .conv .lvalue e _ _ _, _ =>
    let fe := Expr.facts cs es addr track e
    let r := Access.of es addr e
    { reprAcc := Expr.reprAccess cs es e,
      accs := if track then [(r, 1)] else [], accsN := if track then [(r, 1)] else [] } ++
      { fe with nestedWrites := NestedWrite.pairAccess track fe.nestedWrites r }
  | .logAnd a b, _ | .logOr a b, _ => FullFacts.seq track (Expr.facts cs es addr track a) (Expr.facts cs es addr track b) false
  | .comma a b, _ => FullFacts.seq track (Expr.facts cs es addr track a) (Expr.facts cs es addr track b) true
  | .cond c t e, _ =>
    let ft := Expr.facts cs es addr track t
    let fe := Expr.facts cs es addr track e
    -- The arms never both run: their accesses are not paired, and no call
    -- of one arm runs with an access of the other.
    let arms := { ft ++ fe with
      sureCall := ft.sureCall && fe.sureCall,
      accsN := if ft.manyAccs || fe.manyAccs || 64 < ft.accs.length + fe.accs.length then [] else
        AccSet.union ft.accsN fe.accsN }
    FullFacts.seq track (Expr.facts cs es addr track c) arms true
  | .vlaSizeof _ e, _ | .conv _ e _ _ _, _ | .unary _ _ e, _ | .logNot e, _ | .addrOf e, _
  | .bitField e _ _, _ | .complexPart _ e, _ | .vaArg e, _ | .atomicLoad e _ _, _ => Expr.facts cs es addr track e
  | .arith _ _ a b _, _ | .cmp _ _ a b _, _ | .ptrAdd a b _ _, _ | .ptrDiff a b _, _
  | .intPtrAddAssign a b _ _, _ | .atomicStore a b _ _, _
  | .atomicExchange a b _ _, _ | .atomicRMW _ a b _ _, _
  -- The VLA nodes are refused (`slice.vla`; IntakeTests
  -- `vla_nodes_forbidden`); the updates' own writes are counted above.
  | .vlaBoundExpr _ a b, _ =>
    FullFacts.sib track (Expr.facts cs es addr track a) (Expr.facts cs es addr track b)
  | .vmPtrAdd c t e _, _ | .vmPtrDiff c t e, _ | .atomicCompareExchange c t e _ _ _ _ _, _ =>
    FullFacts.sib track (FullFacts.sib track (Expr.facts cs es addr track c) (Expr.facts cs es addr track t))
      (Expr.facts cs es addr track e)
  | .var _, _ | .intConst _, _ | .floatConst _, _ | .complexConst .., _ | .stringLit _, _
  | .sizeofType .., _ | .alignofType .., _ | .atomicFence _, _ | .atomicSignalFence _, _
  | .compoundLit _ _, _ | .stmtExpr _ _ _, _ | .labelAddr .., _ => {}
  termination_by structural x => x

def Expr.argsFacts (cs : Array Composite) (es : Array EnumInfo) (addr : List String) (track : Bool) : Array Expr → FullFacts
  | ⟨xs⟩ => Expr.listFacts cs es addr track xs
  termination_by structural x => x

def Expr.listFacts (cs : Array Composite) (es : Array EnumInfo) (addr : List String) (track : Bool) : List Expr → FullFacts
  | [] => {}
  | e :: xs => FullFacts.sib track (Expr.facts cs es addr track e) (Expr.listFacts cs es addr track xs)
  termination_by structural x => x
end

/-- The decision-72 refusals of a full expression (an expression
statement, a condition, a `for` clause, a `return` value, an
initialiser's value).

* `[slice.union-unseq]`: member accesses to unions that select two or
  more distinct members (`(composite, index)` pairs, counted across all
  unions, so two union types nested in one object count apart), and a
  write, other than at the root, to an lvalue through a union member.
  `Touch.Same` makes two accesses to the same bytes with the same size
  one scalar object's, so `(g.i = 1) + g.u` with `union { int i;
  unsigned u; } g` is undefined in the semantics, where 6.5p2 does not
  make it undefined for distinct members (6.2.5p20; *Known
  imprecisions*, *Union members of the same size at the same offset*).
  When every member access selects the same member, two scalar accesses
  through them to the same bytes are to one object, and an unsequenced
  pair is undefined in C17 too (a whole structure access beside its
  member's is kept placed and sequenced by `Slice.checkAggPlaced`),
  unless pointers to two distinct instances of one union type that
  overlap inside another object reach the expression (`(p->x = 1u) +
  (q->x = 2u)` with `union I { unsigned x; int y; }`). Such accesses are
  not rooted (`C.rootedLv`), so in a block with a declared layout they
  are `opaque` on the bytes two members share and conflict with nothing
  (docs/C-SEMANTICS.md, c17-1519-1); the pair stays undefined here only
  in storage with no declared layout (the model's `untyped` and
  `unknown` blocks: allocated storage, the environment's allocations,
  `EnvOps.alloc`, and its own static storage; #1507), reached
  through pointers the environment hands over (*Pointers the environment
  hands over*, #1097) or that the program converts (#455), which is not
  kept out here.
  Also refused: a member access to a union whose lvalue is not rooted
  (`p->c`, `a[i].u.c` for a pointer `a`), a dereference, a write, other
  than at the root, through a union member or a dereference, and an
  access of character, `_Bool` or one-byte enumerated type through a
  union member or a dereference (`((p->i = 2) != 0) + *q` with `q` an `unsigned char *`):
  `p` may point into storage with no declared layout, where the
  semantics keeps the syntactic classification (#1507) and takes a
  character access through `q` to the byte of a distinct member, the
  environment's or a converted pointer's, for a representation access
  (`C.lvRepr`; *A byte member reached through a pointer*). Where every
  union member access is rooted, the expression is exempt from this
  second clause (the first may still refuse it): a rooted lvalue names
  part of a variable (a compound-literal lvalue is outside the slice), a block with a declared layout, so an access that
  overlaps it is to that block, and one that is not rooted is `opaque`
  on the bytes two members share and conflicts with nothing
  (c17-1519-1); a rooted dereference (`*&g.c`, `g.b[0]`) names its
  member as a member access does, so with a rooted write through a union
  member the pair selects two distinct members (the first clause) or
  one; and a rooted write through no union member overlaps a union
  member only as an aggregate containing it, as without the
  dereference; two accesses neither rooted nor through a union member
  are as in an expression with no union member access, which this rule
  never refused. Without a character, `_Bool` or one-byte enumerated
  access, such an
  expression conflates two members only where a pointer the
  environment hands over, or one the program converts, or obtains by
  reinterpreting or copying the representation of a pointer to the union
  (6.7.2.1p16 and p15, 6.3.2.3p1, p5 and p6, 6.5.2.3p3), designates a
  member other than the one the expression names, in storage with no
  declared layout (elsewhere the access through it is `opaque`): the
  documented gaps *Pointers the environment hands over* and a member
  reached through a converted pointer (#455, #1507), not kept out here.
  A `_Bool` access, which `Touch.Same` also treats as a byte access,
  counts as a character one: the slice has no `_Bool` member in the
  units (`Slice.memberOk`), but a union the environment defines may
  hold one beside a union the units name (`union { union I i; _Bool b;
  } u` handing over `&u.i` and `&u.b`).
* `[slice.call-order]`: a write other than at the root with another
  access unsequenced with it that may be to the same object
  (`mayMeet`), and a call (or a builtin) whose body may run between
  them (`NestedWrite`). The body of a call is indeterminately
  sequenced with every evaluation of the expression not otherwise
  sequenced with it (6.5.2.2p10: its arguments and designator precede
  it),
  so it can order two of them when one precedes the body and the other
  follows it (it cannot when both are in its arguments, both before a
  sequence point before it or after one after it, both after it as an
  operator's own access and a write in that operator's operands that
  also follows the call, or when one is in the other arm of a
  conditional from it), and the program can depend on which
  order it took: with `x = y = flag = 0`, `*pick() += (x = 1, 1)` (`pick`
  returning `x ? &x : &y`), `(x = 1) + (peek() && x)`, `((x = 1) +
  mark()) + (flag && x)` (`mark` doing `flag = x` and returning 0), `(x =
  1, y = 1) + (x = get())` (`get` looping unless `y`, a `volatile`, so that 6.8.5p6 does not apply) and `(n = 1, set())
  + (flag && n)` (`set` doing `flag = 1` and returning 0) are defined in
  C17. The
  semantics checks sibling operands' footprints against each other
  whatever settled them (`Conflict`), a store against its operands' side
  effects unless a sequence point settled them (`WriteClash`), and a
  compound assignment's read against its right operand's unless a call
  settled them (`CompoundNoConflict`, `byCall`), so each of these can go
  wrong in the semantics on an execution C17 defines (`peek()` running
  after `x = 1` and returning it).
  Sequenced pairs are not counted: a write's own operands' value
  computations (the store follows their value computations, 6.5.16p3, not their side effects: in `x = (x = 1)` the pair is still counted, from the inner write), accesses
  across a sequence point from it (`NestedWrite.seq`), the root's store
  after a write before a sequence point or in a call's arguments, and the
  root compound assignment's read after a write the semantics marks
  settled by a call (`NestedWrite.byCall`). Nor are pairs no call can
  separate: such a pair is unsequenced in C17 as in the semantics, so
  an execution where the two touch one scalar object is undefined in
  both (6.5p2). So `B->b[B->n++] = c` after `(B->n < B->size ||
  grow(B))` and a comma (Lua's `luaL_addchar`), `s->a = t->c = f()`
  with `s` and `t` parameters (the call precedes both stores; with `s` a
  global its load is paired with the store to `t->c`, conservatively), and `h(x = 1, x)` (both precede
  `h`'s body) stay in. The check is conservative (it may pair accesses
  that are sequenced), and it reads the program as lowered: a call the
  frontend lowers away, as `__builtin_expect` (issue #358), is no call
  here. Two caveats, gaps this rule does not keep out, as they are not
  kept out without a call: where the semantics takes two distinct
  objects for one (`Touch.Same`, union members of the same size at the
  same offset reached through pointers the environment hands over or
  converted pointers, in storage with no declared layout: #455, #1507;
  in a declared one such an access is `opaque`, c17-1519-1), a
  pair is undefined here only (docs/C-SEMANTICS.md, *Pointers the
  environment hands over*); and `__builtin_expect`'s erased call
  boundary (*`__builtin_expect`'s erased call boundary and dropped
  hint*).
* `[slice.builtin-rmw]`: `__builtin_memcpy` or an overflow builtin, and
  a `++`, `--` or compound assignment other than at the root, of an
  lvalue the builtin may reach: any but an automatic object whose address
  the function never takes (`addr`, `Stmt.addrLocals`), which the
  builtin, reaching memory only through its pointer operands, cannot
  access. The builtin may run between the read of the read-modify-write
  and its deferred store, an outcome the call model excludes (*Known
  imprecisions*, *Callee-like builtins and deferred read-modify-write
  stores*). -/
def fullChecks (cs : Array Composite) (es : Array EnumInfo) (addr : List String) (e : Expr) : Result :=
  -- The call-order counts only when the expression has a call (`track`).
  let f0 := Expr.facts cs es addr false e (root := true)
  let f := if f0.call then Expr.facts cs es addr true e (root := true) else f0
  (if 2 ≤ f.unionSel.length && f.unionWrite then
    reject "slice.union-unseq" e.loc
      "an expression with a write, not at its root, through a union member, and member accesses selecting two distinct members of unions: the semantics takes two members with the same bytes for one object, where C17 has two, and the check does not tell whether the accesses overlap or are sequenced (docs/C-SEMANTICS.md, decision 72)"
  else if f.unionUnrooted && f.deref && f.riskyWrite && f.reprAcc then
    reject "slice.union-unseq" e.loc
      "an expression with a member access to a union reached through a pointer, a call or a conversion rather than named from a variable (`p->i`, not `g.i` or `s.u.i`), a dereference, a write, not at its root, through a union member or a pointer, and a character, `_Bool` or one-byte enumerated access through a union member or a pointer: the semantics may take such a byte access for one to the representation of another member, where C17 has distinct objects, and the check does not tell whether the accesses overlap or are sequenced (docs/C-SEMANTICS.md, decision 72)"
  else ok) ++
  (if f.pun2 && f.riskyWrite then
    reject "slice.pun-unseq" e.loc
      "an expression with a designation through a type-changing pointer conversion, of a byte or an aggregate, and a write through a union member or a pointer that is not the root of the elaborated full expression (an implicit conversion, such as of a returned value, is a root above it): the semantics may keep the representation flag of the designated bytes where C17 has a distinct member, and the check does not tell whether the accesses overlap or are sequenced (docs/C-SEMANTICS.md, decision 72)"
  else ok) ++
  (if f.builtin && f.rmw.any (fun | some x => addr.contains x | none => true) then
    reject "slice.builtin-rmw" e.loc
      "an expression with both __builtin_memcpy or an overflow builtin and a '++', '--' or compound assignment inside it: the semantics lets the builtin run between the read and the store of the read-modify-write, an outcome C17 excludes (docs/C-SEMANTICS.md, decision 72)"
  else ok) ++
  (if f.call && (f.manyAccs && 0 < f.nWrites || f.nestedWrites.any (fun w =>
       w.bad || w.precede &&
         (!w.beforeRoot && (f.rootWrite.any (mayMeet w.access)) ||
          !(w.byCall || 0 < w.condCalls && w.condCalls == f.calls) && (f.rootRead.any (mayMeet w.access))))) then
    reject "slice.call-order" e.loc
      "an expression with a call, and a write inside it with another access that may be to the same object (or, past the check's cap of 64 accesses or 64 writes at any merge of two summaries, a nested operator's own access included and the root's not, counted conservatively, any write inside it): the semantics treats the two as unsequenced even when the call's body orders them, where C17 does not (docs/C-SEMANTICS.md, decision 72)"
  else ok)


/-- The automatic object at the base of an lvalue's member path (`x`,
`x.m`, `x.m.n`), if any. -/
def Expr.baseLocal? : Expr → Option String
  | .mk (.var (.local x)) _ _ _ => some x
  | .mk (.member e _ _) _ _ _ => Expr.baseLocal? e
  | _ => none

mutual
/-- The automatic objects whose address the expression takes, by `&` or
by an array's decay, of the object or of a member at any depth (`&x`,
`x` an array, `&x.m`, `x.a` an array member). An element's address
(`&x[1]`) is taken through the decay of `x`. -/
def Expr.addrLocals : Expr → List String
  | .mk n _ _ _ => ExprNode.addrLocals n
  termination_by structural x => x

def ExprNode.addrLocals : ExprNode → List String
  | .addrOf e => (Expr.baseLocal? e).toList ++ Expr.addrLocals e
  | .conv .arrayDecay e _ _ _ => (Expr.baseLocal? e).toList ++ Expr.addrLocals e
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e
  | .atomicLoad e _ _ => Expr.addrLocals e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
    Expr.addrLocals a ++ Expr.addrLocals b
  | .cond c t e | .vmPtrAdd c t e _ | .vmPtrDiff c t e | .atomicCompareExchange c t e _ _ _ _ _
  | .vmPtrCompoundAssign c t e _ =>
    Expr.addrLocals c ++ Expr.addrLocals t ++ Expr.addrLocals e
  | .call f args _ _ => Expr.addrLocals f ++ Expr.argsAddrLocals args
  | .builtin _ args _ _ => Expr.argsAddrLocals args
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .atomicFence _ | .atomicSignalFence _ | .compoundLit _ _ | .stmtExpr _ _ _
  | .labelAddr .. => []
  termination_by structural x => x

def Expr.argsAddrLocals : Array Expr → List String
  | ⟨es⟩ => Expr.listAddrLocals es
  termination_by structural x => x

def Expr.listAddrLocals : List Expr → List String
  | [] => []
  | e :: es => Expr.addrLocals e ++ Expr.listAddrLocals es
  termination_by structural x => x
end

mutual
/-- The automatic objects whose address a statement takes
(`Expr.addrLocals`), in its expressions and initialisers. -/
def Stmt.addrLocals : Stmt → List String
  | .expr e =>
    match _h : Stmt.voidStmtExpr? (.expr e) with
    | some body => Stmt.arrAddrLocals body
    | none => Expr.addrLocals e
  | .ret (some e) => Expr.addrLocals e
  | .init _ steps => steps.toList.flatMap fun
      | .store _ v => Expr.addrLocals v
      | _ => []
  | .block _ body => Stmt.arrAddrLocals body
  | .ite c t e => Expr.addrLocals c ++ Stmt.addrLocals t ++ Stmt.addrLocals e
  | .while c b | .doWhile b c | .switch c b => Expr.addrLocals c ++ Stmt.addrLocals b
  | .for c st b _ =>
    (c.map Expr.addrLocals).getD [] ++ (st.map Expr.addrLocals).getD [] ++ Stmt.addrLocals b
  | .case _ _ b | .default b | .label _ b => Stmt.addrLocals b
  -- The VLA statements' expressions: a bound, a canonical size, the jump
  -- a `vlaExit` wraps.
  | .vlaBound _ e | .vlaAlloc _ e _ => Expr.addrLocals e
  | .vlaExit _ j => Stmt.addrLocals j
  | _ => []
  termination_by x => sizeOf x
  decreasing_by all_goals first | exact Stmt.voidStmtExpr?_sizeOf _h | decreasing_tactic

def Stmt.arrAddrLocals : Array Stmt → List String
  | ⟨ss⟩ => Stmt.listAddrLocals ss
  termination_by x => sizeOf x

def Stmt.listAddrLocals : List Stmt → List String
  | [] => []
  | st :: ss => Stmt.addrLocals st ++ Stmt.listAddrLocals ss
  termination_by x => sizeOf x
end

/-! ### Member addresses confined to a callee (`[slice.union-addr]`)

The address of a union member, or of a subobject of one, passed as an
argument (`sum_bytes(w.b, 8)`: the argument is `&` or an array's decay
under pointer-to-pointer conversions only, `Expr.unionArg`, so
`f(g.b + 1)` stays refused) is not refused when the call designates by
name (`Expr.directCallee?`) a function of the unit with internal linkage
whose parameter is confined
(`confinedParam`): its value is used only as the pointer of
dereferences (`p[k]`, `*(p + k)`, `p->m`), so no pointer derived from it
outlives the call or reaches other code, and every full expression that
dereferences it writes only automatic objects of the callee that no
pointer reaches: a variable, or a member of one (`Expr.baseName?`; an
element of an array counts its decay as taking the address), whose address, or any part's, it
never takes (`Access.unreached`), with no builtin, atomic store,
exchange, read-modify-write or compare-exchange, or `va_arg`
(`ExprNode.writesReached`; atomic loads and fences are refused on their
own, `slice.atomic`). The inventory of automatic objects whose address is
taken (`Stmt.addrLocals`) does not look inside `asm` operands, VLA
bounds, computed gotos, statement expressions or compound literals, which
the intake refuses on their own. The refusal keeps out a character access through a pointer
to a byte member (a representation access, `C.lvRepr`) in conflict with
an unsequenced access to an overlapping member, and two pointers to
members with the same bytes meeting `Touch.Same`'s one-object reading,
where C17 has distinct objects (*Known imprecisions*). Through a confined
parameter neither can happen: no access through it is unsequenced with a
write that may touch the union, and the accesses of a call's body are
not in the caller's footprints (`Conflict` relates the caller's own
operands), so they meet no access of the caller's full expression.
The exemption concerns sequencing only: the values the callee's reads
through the parameter give are those the caller's own reads of the
member's elements (`g.b[k]`, not refused) give, with the same documented
byte-value imprecisions (docs/C-SEMANTICS.md, `slice.union-addr`). -/

/-- The function a call designates directly, by the symbol's own name
(`f(...)`). -/
def Expr.directCallee? : Expr → Option String
  | .mk (.conv .functionDecay (.mk (.var (.global s)) _ _ _) _ _ _) _ _ _ => some s
  | _ => none

/-- The pointer is the value of parameter `x` moved by pointer
arithmetic (`p`, `p + k`). -/
def Expr.paramChain (x : String) : Expr → Bool
  | .mk (.conv .lvalue (.mk (.var (.local y)) _ _ _) _ _ _) _ _ _ => y == x
  | .mk (.ptrAdd q _ _ _) _ _ _ => Expr.paramChain x q
  | _ => false

/-- The lvalue is reached through a dereference of such a pointer
(`p[k]`, `p->m`, `p[k].a`, `Expr.paramChain`). -/
def Expr.paramDeref (x : String) : Expr → Bool
  | .mk (.member e _ _) _ _ _ => Expr.paramDeref x e
  | .mk (.deref q _) _ _ _ => Expr.paramChain x q
  | _ => false

/-- The node names the automatic object `x`. -/
def ExprNode.namesLocal (x : String) : ExprNode → Bool
  | .var (.local y) => y == x
  | _ => false

/-- Some direct operand of the node satisfies `g` (not looking into the
statements and initialisers of statement expressions and compound
literals). -/
def ExprNode.anyOperand (g : Expr → Bool) : ExprNode → Bool
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .atomicFence _ | .atomicSignalFence _ | .labelAddr .. => false
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e
  | .atomicLoad e _ _ => g e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b => g a || g b
  | .cond a b c | .vmPtrAdd a b c _ | .vmPtrDiff a b c | .atomicCompareExchange a b c _ _ _ _ _
  | .vmPtrCompoundAssign a b c _ => g a || g b || g c
  | .call f args _ _ => g f || args.any g
  | .builtin _ args _ _ => args.any g
  | .compoundLit .. | .stmtExpr .. => false

/-- The lvalue is the automatic object `x`. -/
def Expr.isLocal (x : String) : Expr → Bool
  | .mk (.var (.local y)) _ _ _ => y == x
  | _ => false

/-- An operand that would carry parameter `x` or its value on: `x`
itself, or its value moved by pointer arithmetic (`Expr.paramChain`). -/
def Expr.carriesParam (x : String) (k : Expr) : Bool :=
  Expr.paramChain x k || Expr.isLocal x k

/-- At this node, parameter `x` or its value is used other than as the
pointer of a dereference: an operand is `x` other than under an lvalue
conversion (`&p`, `p = q`, `p++`), or its value moved by pointer
arithmetic other than under `*` or further arithmetic (`q = p + 1`,
`g(p)`, `p == q`, `(char *)p`); the address of an lvalue reached through
it is taken, by `&` or an array's decay (`&p[1]`, `p->arr`); or a
statement expression or compound literal names `x`. -/
def ExprNode.leaksParam (x : String) : ExprNode → Bool
  | .deref _ _ | .conv .lvalue _ _ _ _ => false
  | .ptrAdd _ i _ _ => Expr.carriesParam x i
  | .addrOf e | .conv .arrayDecay e _ _ _ => Expr.paramDeref x e || Expr.carriesParam x e
  | .compoundLit p s => ExprNode.anyKid (ExprNode.namesLocal x) (.compoundLit p s)
  | .stmtExpr a b c => ExprNode.anyKid (ExprNode.namesLocal x) (.stmtExpr a b c)
  | n => ExprNode.anyOperand (Expr.carriesParam x) n

/-- The node is a dereference of parameter `x`'s value (`Expr.paramChain`). -/
def ExprNode.derefsParam (x : String) : ExprNode → Bool
  | .deref q _ => Expr.paramChain x q
  | _ => false

/-- The node may write an object other than an automatic object no
pointer reaches (`Access.unreached`; `addr` lists the automatic objects
whose address the function takes): an assignment, compound assignment,
`++` or `--` of another lvalue, or a builtin, an atomic store,
exchange, read-modify-write or compare-exchange, `va_arg`, a statement
expression or a compound literal (atomic loads and fences are refused on
their own, `slice.atomic`). -/
def ExprNode.writesReached (es : Array EnumInfo) (addr : List String) : ExprNode → Bool
  | .assign a _ | .compoundAssign _ _ a _ _ _ _ _ | .ptrCompoundAssign a _ _ _ | .intPtrAddAssign a _ _ _
  | .incDec _ _ a _ _ _ | .ptrIncDec _ _ a _ => !Access.unreached (Access.of es addr a)
  | .builtin .. | .atomicStore .. | .atomicExchange .. | .atomicRMW .. | .atomicCompareExchange ..
  | .vmPtrIncDec .. | .vmPtrCompoundAssign .. | .vaArg _ | .stmtExpr .. | .compoundLit .. => true
  | _ => false

/-- A full expression of the callee keeps parameter `x` confined: it is
not `x`'s value itself, carries it nowhere (`ExprNode.leaksParam`), and,
if it dereferences it, writes only automatic objects no pointer reaches
(`Access.unreached`, `ExprNode.writesReached`). -/
def Expr.confines (es : Array EnumInfo) (x : String) (addr : List String) (e : Expr) : Bool :=
  !Expr.paramChain x e && !Expr.anyNode (ExprNode.leaksParam x) e &&
    (!Expr.anyNode (ExprNode.derefsParam x) e || !Expr.anyNode (ExprNode.writesReached es addr) e)

mutual
/-- Every full expression of the statement keeps parameter `x` confined
(`Expr.confines`), and no `asm` statement names it. -/
def Stmt.confines (es : Array EnumInfo) (x : String) (addr : List String) : Stmt → Bool
  | .expr e | .vlaBound _ e | .vlaAlloc _ e _ | .computedGoto e => Expr.confines es x addr e
  | .init _ steps => steps.all fun
      | .store _ v => Expr.confines es x addr v
      | _ => true
  | .block _ body => Stmt.arrConfines es x addr body
  | .ite c t e => Expr.confines es x addr c && Stmt.confines es x addr t && Stmt.confines es x addr e
  | .while c b | .switch c b => Expr.confines es x addr c && Stmt.confines es x addr b
  | .doWhile b c => Stmt.confines es x addr b && Expr.confines es x addr c
  | .for c st b _ => c.all (Expr.confines es x addr) && st.all (Expr.confines es x addr) && Stmt.confines es x addr b
  | .case _ _ b | .default b | .label _ b | .vlaExit _ b => Stmt.confines es x addr b
  | .ret e => e.all (Expr.confines es x addr)
  | .asm _ outs ins => !Expr.anyArgs (ExprNode.namesLocal x) outs && !Expr.anyArgs (ExprNode.namesLocal x) ins
  | .goto _ | .break | .continue | .null | .vlaFree _ | .vmDecl _ | .vmStatic .. | .pragma _ => true
  termination_by structural x => x

def Stmt.arrConfines (es : Array EnumInfo) (x : String) (addr : List String) : Array Stmt → Bool
  | ⟨ss⟩ => Stmt.listConfines es x addr ss
  termination_by structural x => x

def Stmt.listConfines (es : Array EnumInfo) (x : String) (addr : List String) : List Stmt → Bool
  | [] => true
  | st :: ss => Stmt.confines es x addr st && Stmt.listConfines es x addr ss
  termination_by structural x => x
end

/-- The argument is the address of a member of a union, or of a subobject
of one (`Expr.unionPath`), taken by `&` or by an array's decay, under
pointer conversions: what `d72Arg` exempts for a confined parameter. -/
def Expr.unionArg (cs : Array Composite) : Expr → Bool
  | .mk (.conv .pointerToPointer e _ _ _) _ _ _ => Expr.unionArg cs e
  | .mk (.conv .arrayDecay e _ _ _) _ _ _ | .mk (.addrOf e) _ _ _ => Expr.unionPath cs e
  | _ => false

/-- Parameter `i` of the function with symbol `s` is confined: the unit
defines `s` with internal linkage and a prototype body (not K&R), and
every statement of the body keeps the parameter confined
(`Stmt.confines`). -/
def confinedParam (p : Program) (s : String) (i : Nat) : Bool :=
  p.functions.any fun f =>
    f.symbol == s && f.linkage == .internal &&
      match f.body with
      | some b => !b.knr && match b.params[i]? with
          | some prm => Stmt.confines p.enums prm.var.name (Stmt.addrLocals b.body) b.body
          | none => false
      | none => false

mutual
/-- The decision-72 refusals of the parts of an expression:
`[slice.union-addr]` (`unionAddr`) at `&` and at an array's decay,
unless only dereferenced (`d72Ptr`) or passed directly to a confined
parameter (`d72CallArgs`, `confinedParam`). -/
def d72Expr (cs : Array Composite) (conf : String → Nat → Bool) : Expr → Result
  | .mk node _ _ loc => d72Node cs conf loc node
  termination_by structural x => x

def d72Node (cs : Array Composite) (conf : String → Nat → Bool) (loc : SrcPos) : ExprNode → Result
  | .member e _ _ => d72Expr cs conf e
  | .addrOf e => unionAddr cs loc e ++ d72Expr cs conf e
  | .conv .arrayDecay e _ _ _ => unionAddr cs loc e ++ d72Expr cs conf e
  | .deref p _ => d72Ptr cs conf p
  | .builtin _ args _ _ => d72Args cs conf args
  | .call f args _ _ => d72Expr cs conf f ++ d72CallArgs cs conf (Expr.directCallee? f) args
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e
  | .atomicLoad e _ _ => d72Expr cs conf e
  | .cmp _ .pointer a b _ | .ptrDiff a b _ => unionCmp cs loc a b ++ d72Expr cs conf a ++ d72Expr cs conf b
  | .vmPtrDiff a b e => unionCmp cs loc a b ++ d72Expr cs conf a ++ d72Expr cs conf b ++ d72Expr cs conf e
  | .cmp _ _ a b _ | .arith _ _ a b _ | .ptrAdd a b _ _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
    d72Expr cs conf a ++ d72Expr cs conf b
  | .cond c t e | .vmPtrAdd c t e _ | .atomicCompareExchange c t e _ _ _ _ _
  | .vmPtrCompoundAssign c t e _ =>
    d72Expr cs conf c ++ d72Expr cs conf t ++ d72Expr cs conf e
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .atomicFence _ | .atomicSignalFence _ | .compoundLit _ _ | .stmtExpr _ _ _
  | .labelAddr .. => ok
  termination_by structural x => x

/-- The pointer operand of `*`: an address taken there only to be
dereferenced (`g.b[1]`, `*(&g.b[0] + 1)`, `(&g.s)->a`, `*&g.c`)
designates the subobject (*Byte accesses through a member*), so it is no
`[slice.union-addr]`; its operands are checked. Under pointer arithmetic,
only an array's elements are exempt (`d72PtrArith`). -/
def d72Ptr (cs : Array Composite) (conf : String → Nat → Bool) : Expr → Result
  | .mk (.conv .arrayDecay e _ _ _) _ _ _ | .mk (.addrOf e) _ _ _ => d72Expr cs conf e
  | .mk (.ptrAdd q i _ _) _ _ _ => d72PtrArith cs conf q ++ d72Expr cs conf i
  | .mk n _ _ loc => d72Node cs conf loc n
  termination_by structural x => x

/-- The pointer operand of pointer arithmetic under `*`: an array's decay
(`g.b + 1`) or the address of an array element (`&g.b[0] + 1`) moves
within the array, whose elements are designated (`C.elemRepr`); the
address of any other subobject is `[slice.union-addr]` (`d72Node`). With
a computed index (`*(&g.c + (1 - 1))`, a scalar byte member) the
semantics classifies the access a representation access; with the
literal `0` (`*(&g.c + 0)`) `C.elemRepr` recognises the member, and the
refusal is conservative. -/
def d72PtrArith (cs : Array Composite) (conf : String → Nat → Bool) : Expr → Result
  | .mk (.conv .arrayDecay e _ _ _) _ _ _ => d72Expr cs conf e
  | .mk (.addrOf (.mk (.deref p _) _ _ _)) _ _ _ => d72PtrArith cs conf p
  | .mk (.ptrAdd q i _ _) _ _ _ => d72PtrArith cs conf q ++ d72Expr cs conf i
  | .mk n _ _ loc => d72Node cs conf loc n
  termination_by structural x => x

def d72Args (cs : Array Composite) (conf : String → Nat → Bool) : Array Expr → Result
  | ⟨es⟩ => d72List cs conf es
  termination_by structural x => x

def d72List (cs : Array Composite) (conf : String → Nat → Bool) : List Expr → Result
  | [] => ok
  | e :: es => d72Expr cs conf e ++ d72List cs conf es
  termination_by structural x => x
/-- The arguments of a call of `g` (`Expr.directCallee?`): a union
member's address (`Expr.unionArg`) for a parameter `conf` gives as
confined (`confinedParam`) is checked by `d72Arg`, the others as any
expression. -/
def d72CallArgs (cs : Array Composite) (conf : String → Nat → Bool) (g : Option String) :
    Array Expr → Result
  | ⟨es⟩ => d72CallList cs conf g 0 es
  termination_by structural x => x

def d72CallList (cs : Array Composite) (conf : String → Nat → Bool) (g : Option String) (i : Nat) :
    List Expr → Result
  | [] => ok
  | e :: es =>
    (match g with
      | some s => if Expr.unionArg cs e && conf s i then d72Arg cs conf e else d72Expr cs conf e
      | none => d72Expr cs conf e) ++ d72CallList cs conf g (i + 1) es
  termination_by structural x => x

/-- An argument for a confined parameter: the address of a member of a
union, or of a subobject of one, taken by `&` or by an array's decay,
under pointer conversions, is no `[slice.union-addr]` (*Member addresses
confined to a callee*); its operand is checked. -/
def d72Arg (cs : Array Composite) (conf : String → Nat → Bool) : Expr → Result
  | .mk (.conv .pointerToPointer e _ _ _) _ _ _ => d72Arg cs conf e
  | .mk (.conv .arrayDecay e _ _ _) _ _ _ | .mk (.addrOf e) _ _ _ => d72Expr cs conf e
  | .mk n _ _ loc => d72Node cs conf loc n
  termination_by structural x => x
end

/-! ### The place of a structure assignment (the aggregates unblocker's PR B)

A structure assignment's whole store (`C.Red.assignAgg`) and whole read
(`C.Red.loadAgg`) cover every byte of their objects, whatever members
they hold, and the semantics finds the store in conflict with an
unsequenced access to any of those bytes, and the read with an
unsequenced write to any of them: also to another member of a union
holding the structure, reached through a pointer, where C17 has distinct
objects (6.5p2, 6.2.5p20), and also where a call's body orders the two
(6.5.2.2p10; `fullChecks`' call-order check relates a whole access to
the members of the same variable, `Expr.baseName?`, and pairs accesses
through pointers whose syntax shows no variable, but it applies only to a
full expression with a call, and this placement is checked whatever it
finds). The slice admits a structure assignment
only where no access is unsequenced with its store and no write with its
read: as the whole of its full expression, or on a path from its root
through successive comma operands (the right one only under a cast to
`void`: a comma whose right operand is a structure assignment has the
structure's type, which `checkExpr` refuses, `slice.type`) and operands
of casts to `void`
(`aggPlaced`; `(0, (void)(x = y))` is admitted), its own operands of
the node forms `ExprNode.noEffect` allows (no store, call (whatever its
body does), builtin (even a pure one) or `volatile` read, a syntactic
allowlist on elaborated nodes, stricter than having no side effect;
`__builtin_expect` and `__builtin_constant_p` are elaborated away
before it, so an effect in a dropped hint argument is not seen, #358),
so they are value computations, sequenced before its store (6.5.16p3), and the comma's
other operand is sequenced with it (6.5.17p2). Its whole read may still
be unsequenced with its operands' other reads (`out[p->b.i & 1u] =
p->a`), which the semantics does not find in conflict either. -/

/-- A node of the forms a structure assignment's operands may have: no
store, call, builtin or read of a volatile object (C17 5.1.2.3p2), by its
form alone, so a call or builtin with no side effect is excluded too;
its operands are `Expr.anyNode`'s. -/
def ExprNode.noEffect : ExprNode → Bool
  | .conv .lvalue e _ _ _ => !e.ty.quals.volatile
  | .var _ | .intConst _ | .floatConst _ | .stringLit _ | .sizeofType .. | .alignofType ..
  | .conv .. | .unary .. | .logNot _ | .deref .. | .addrOf _ | .member .. | .arith .. | .cmp ..
  | .ptrAdd .. | .ptrDiff .. | .logAnd .. | .logOr .. | .comma .. | .cond .. => true
  | _ => false

/-- A structure or union assignment, by its left operand's type. -/
def ExprNode.isAggAssign : ExprNode → Bool
  | .assign a _ =>
    match a.ty.ty with
    | .composite _ => true
    | _ => false
  | _ => false

mutual
/-- Each structure assignment of a full expression is in its place: the
whole expression, an operand of a comma in place, or the operand of a
cast to `void` in place, with operands of the node forms
`ExprNode.noEffect` allows; none is elsewhere. -/
def Expr.aggPlaced : Expr → Bool
  | .mk node _ _ _ => ExprNode.aggPlaced node

def ExprNode.aggPlaced : ExprNode → Bool
  | .comma a b => Expr.aggPlaced a && Expr.aggPlaced b
  | .conv .toVoid e _ _ _ => Expr.aggPlaced e
  | .assign a b =>
    if ExprNode.isAggAssign (.assign a b) then
      !Expr.anyNode (fun n => !ExprNode.noEffect n) a && !Expr.anyNode (fun n => !ExprNode.noEffect n) b
    else !ExprNode.anyKid ExprNode.isAggAssign (.assign a b)
  | n => !ExprNode.anyKid ExprNode.isAggAssign n
end

/-- A full expression's structure assignments are in place (`aggPlaced`). -/
def checkAggPlaced (e : Expr) : Result :=
  if Expr.aggPlaced e then ok else
    reject "slice.expr" e.loc
      "a structure assignment inside a larger expression (other than on a path of comma operands and casts to void from the full expression's root), or with an operand holding a store, a call, a builtin or a volatile read: its whole store and read could be unsequenced with another access to the structure's bytes, which the semantics treats as a conflict where C17 may not (docs/C-SEMANTICS.md, decision 72)"

/-- The decision-72 refusals of a full expression: those of its parts
(`d72Expr`) and those of the whole (`fullChecks`, `checkAggPlaced`). -/
def d72Full (cs : Array Composite) (es : Array EnumInfo) (conf : String → Nat → Bool) (addr : List String) (e : Expr) : Result :=
  d72Expr cs conf e ++ fullChecks cs es addr e ++ checkAggPlaced e

mutual
/-- The decision-72 refusals of the full expressions of a statement:
its expressions, conditions, `for` clauses, `return` values and the
values of its initialisers (each a full expression, C17 6.8p4). -/
def d72Stmt (cs : Array Composite) (es : Array EnumInfo) (conf : String → Nat → Bool) (addr : List String) : Stmt → Result
  | .expr e =>
    match _h : Stmt.voidStmtExpr? (.expr e) with
    | some body => d72Stmts cs es conf addr body
    | none => d72Full cs es conf addr e
  | .init _ steps => steps.foldl (fun acc st => match st with
      | .store _ v => acc ++ d72Full cs es conf addr v
      | _ => acc) ok
  | .block _ body => d72Stmts cs es conf addr body
  | .ite c t e => d72Full cs es conf addr c ++ d72Stmt cs es conf addr t ++ d72Stmt cs es conf addr e
  | .while c b => d72Full cs es conf addr c ++ d72Stmt cs es conf addr b
  | .doWhile b c => d72Stmt cs es conf addr b ++ d72Full cs es conf addr c
  | .for c st b _ =>
    (match c with
      | some c => d72Full cs es conf addr c
      | none => ok) ++
    (match st with
      | some e => d72Full cs es conf addr e
      | none => ok) ++ d72Stmt cs es conf addr b
  | .switch e b => d72Full cs es conf addr e ++ d72Stmt cs es conf addr b
  | .case _ _ b | .default b | .label _ b => d72Stmt cs es conf addr b
  | .ret (some e) => d72Full cs es conf addr e
  -- A VLA declarator's bound (`vlaBound`) and its allocation's canonical
  -- size (`vlaAlloc`), each a full expression (C17 6.7.6.2p5, 6.8p4), and
  -- the jump a `vlaExit` wraps (a return's value).
  | .vlaBound _ e | .vlaAlloc _ e _ => d72Full cs es conf addr e
  | .vlaExit _ j => d72Stmt cs es conf addr j
  | _ => ok
  termination_by x => sizeOf x
  decreasing_by all_goals first | exact Stmt.voidStmtExpr?_sizeOf _h | decreasing_tactic

def d72Stmts (cs : Array Composite) (es : Array EnumInfo) (conf : String → Nat → Bool) (addr : List String) : Array Stmt → Result
  | ⟨ss⟩ => d72StmtList cs es conf addr ss
  termination_by x => sizeOf x

def d72StmtList (cs : Array Composite) (es : Array EnumInfo) (conf : String → Nat → Bool) (addr : List String) : List Stmt → Result
  | [] => ok
  | st :: ss => d72Stmt cs es conf addr st ++ d72StmtList cs es conf addr ss
  termination_by x => sizeOf x
end

/-! ### Function types naming a structure or union with a twin (fn-ptr F3b-ii)

The semantics borrows a unit's tables for the type of an external
definition (docs/C-SEMANTICS.md, *Known imprecisions*, the home of an
external definition), and within one unit compares structure and union
entries by identity (`Linked.CompatTy`). When that unit is the home, two
distinct entries that another translation unit's single type is
compatible with (C17 6.2.7p1) are incompatible here, so a call through a
converted pointer whose function type names one, to a function declared
or defined with the other, can be undefined (`Step.callUB`, 6.5.2.2p9)
where C17 defines it: a block-scope redeclaration of a file-scope tag
(tests/intake/reject/fncast-blockstruct.c), two untagged twins, or a
union or byte copy carrying the pointer between the two types. The
refusal is by type, at the sites this checks (`twinHits`): no expression
but a direct call's callee (`calleeDirect`), and no object, parameter or
signature the unit defines or uses, has a type holding a function type
that names a twinned entry (`slice.fnptr-twin`). The same sites, with
the entries that have a twin in another unit of the link and are not
compatible with it, are checked by the link check (`Driver.CLinkCheck`,
`twinUnitsOK`), for two units whose entries one foreign type is
compatible with. -/

/-- The member data that the corresponding members of a completed
compatible structure or union of another translation unit must share
with an entry under C17 6.2.7p1, projected to names and bit-field widths.
p1 also asks for compatible member types; the key deliberately leaves
them out, which matches more pairs and so only refuses more. Offsets are
left out too. GNU layout
attributes (`packed`, `aligned`) can change the offsets, and a bit-field's
storage unit, between two entries a single type of a third unit is
compatible with (an environment's definition, which has no table, may be
such a unit: #1404, docs/C-SEMANTICS.md, the home of an external
definition). An incomplete entry
matches without sharing them. -/
def compKeys (d : Composite) : List (Option String × Option Nat) :=
  d.members.toList.map fun m => (m.name, m.bitField.map (·.width))

/-- **Twins** (`slice.fnptr-twin`): two entries that a single structure
or union type of another unit may be compatible with (C17 6.2.7p1),
over-approximated. Both are structures or both unions, and
* both have one tag, whatever their members: an incomplete entry of
  that tag elsewhere is compatible with each (p1 asks for corresponding
  members only of types completed in both units); or
* both are untagged, and either is incomplete, or they have the same
  member names and bit-field widths (`compKeys`), in order for
  structures and in any order for unions, which a completed third entry
  compatible with both forces on them (C17 6.2.7p1). Offsets are not
  compared (since #1404): GNU layout attributes can change them between
  compatible types, so `struct { char c; int i; }` and the same with
  `__attribute__((packed))` are twins. An untagged structure or union type is
  declared only by its member list and is complete after it (C17
  6.7.2.1p8), so an incomplete untagged entry, a bridge that would match
  both without sharing their keys, is no type of C17 source: the first
  case is kept for safety. Sizes and alignments
  are not compared: `struct { int n; char d[]; }` and `struct { int n;
  char d[8]; }`, of sizes 4 and 12, are compatible (6.7.6.2p6), which
  `C.CompMatch`, asking for one size, does not see. The member types are
  not compared, so `struct { long quot; long rem; }` and `struct { long
  long quot; long long rem; }` are twins though no type is compatible
  with both. -/
def compTwin (a b : Composite) : Bool :=
  a.isUnion == b.isUnion &&
    match a.tag, b.tag with
    | some t, some t' => t == t'
    | none, none =>
      !a.complete || !b.complete ||
        (let ka := compKeys a
         let kb := compKeys b
         if a.isUnion then ka.length == kb.length && ka.all fun k => ka.count k == kb.count k
         else ka == kb)
    | _, _ => false

/-- For each entry of the table, whether another entry is its twin
(`compTwin`). -/
def twinned (cs : Array Composite) : Array Bool :=
  cs.mapIdx fun i a => cs.toList.zipIdx.any fun (b, j) => j != i && compTwin a b

mutual
/-- An entry satisfying `bad` (a twinned one, `twinned`), or an
enumerated type's entry satisfying `ebad` (`checkEnumFnSites`), that a
function type inside the type names, at any depth: through pointers, arrays,
atomic types and nested signatures, not through structure or union
members (entries are compared by identity within a unit, so only the
entries a signature names matter; a call through a member is an
expression of the member's type, checked there). `inFn`: inside a
function type. -/
def CType.fnTwin? (bad ebad : Nat → Bool) (inFn : Bool) : CType → Option Nat
  | .composite c => if inFn && bad c then some c else none
  | .enum e => if inFn && ebad e then some e else none
  | .pointer q | .array q _ => QualType.fnTwin? bad ebad inFn q
  | .atomic b _ _ => CType.fnTwin? bad ebad inFn b
  | .function f => FunType.fnTwin? bad ebad f
  | _ => none
  termination_by structural t => t

def QualType.fnTwin? (bad ebad : Nat → Bool) (inFn : Bool) : QualType → Option Nat
  | .mk t _ _ => CType.fnTwin? bad ebad inFn t
  termination_by structural q => q

def FunType.fnTwin? (bad ebad : Nat → Bool) : FunType → Option Nat
  | .mk r ps _ _ => QualType.fnTwin? bad ebad true r <|> paramsFnTwin? bad ebad ps
  termination_by structural f => f

def paramsFnTwin? (bad ebad : Nat → Bool) : List QualType → Option Nat
  | [] => none
  | q :: qs => QualType.fnTwin? bad ebad true q <|> paramsFnTwin? bad ebad qs
  termination_by structural qs => qs
end

/-- An entry, spelt for the messages, with where it is defined. -/
def compDesc (cs : Array Composite) (c : Nat) : String :=
  match cs[c]? with
  | some d =>
    let kind := if d.isUnion then "union" else "structure"
    let name := match d.tag with
      | some t => s!"'{if d.isUnion then "union" else "struct"} {t}'"
      | none => s!"an untagged {kind}"
    let at_ := match d.defRange with
      | some r => s!" (defined at {r.start})"
      | none => " (declared only)"
    name ++ at_
  | none => "a structure or union"

/-- The function type a call through a pointer to a function type
without a prototype is made at (`callType`: its arguments' types), when
it names an entry satisfying `bad`, as the type of a pointer to it, with
the call's position. The callee's type has no parameter types to
inspect, and without this the definition the call reaches, entered at
its own parameter types (`defType`), with which C's check makes the
arguments agree (`C.ArgsOK`), could be one naming an entry's twin, as
for a call through a converted pointer. A direct call is
checked at the callee's declaration (`twinHits`, `calleeDirect`). -/
def callTwin? (bad ebad : Nat → Bool) (loc : SrcPos) : ExprNode → Option (SrcPos × String × QualType)
  | .call f args fty _ =>
    if fty.prototyped || calleeDirect f then none else
    let q : QualType := .mk (.pointer (.mk (.function (callType fty args)) {} none)) {} none
    (QualType.fnTwin? bad ebad false q).map fun _ =>
      (loc, "the function type that a call through a pointer to a function type without a prototype is checked at, from its arguments' types, taken as a pointer,", q)
  | _ => none

mutual
/-- The first subexpression whose type holds a function type naming an
entry satisfying `bad` (`QualType.fnTwin?`), with its position and type,
or, for a call through a pointer to a function type without a
prototype, whose arguments' types name one (`callTwin?`); not a direct
call's callee (`calleeDirect`), whose type is the declaration's.
Compound literals, and statement expressions in expression position, are
refused by `checkExpr`; a statement expression in statement position
(`Stmt.voidStmtExpr?`), which `checkStmt` admits, is not walked by
`twinStmt` (issue #1383). -/
def Expr.twin? (bad ebad : Nat → Bool) : Expr → Option (SrcPos × String × QualType)
  | .mk n ty _ loc =>
    ((QualType.fnTwin? bad ebad false ty).map fun _ => (loc, "an expression", ty)) <|> callTwin? bad ebad loc n <|> ExprNode.twin? bad ebad n
  termination_by structural x => x

def ExprNode.twin? (bad ebad : Nat → Bool) : ExprNode → Option (SrcPos × String × QualType)
  | .call f args _ _ => (if calleeDirect f then none else Expr.twin? bad ebad f) <|> Expr.listTwin? bad ebad args.toList
  | .builtin _ args _ _ => Expr.listTwin? bad ebad args.toList
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e
  | .atomicLoad e _ _ => Expr.twin? bad ebad e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
    Expr.twin? bad ebad a <|> Expr.twin? bad ebad b
  | .cond c t e | .vmPtrAdd c t e _ | .vmPtrDiff c t e | .atomicCompareExchange c t e _ _ _ _ _
  | .vmPtrCompoundAssign c t e _ =>
    Expr.twin? bad ebad c <|> Expr.twin? bad ebad t <|> Expr.twin? bad ebad e
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .atomicFence _ | .atomicSignalFence _ | .compoundLit _ _ | .stmtExpr _ _ _
  | .labelAddr .. => none
  termination_by structural x => x

def Expr.listTwin? (bad ebad : Nat → Bool) : List Expr → Option (SrcPos × String × QualType)
  | [] => none
  | e :: es => Expr.twin? bad ebad e <|> Expr.listTwin? bad ebad es
  termination_by structural x => x
end

/-- A site of the twin refusal whose type holds a function type naming
an entry satisfying `bad`: its position, what it is, its type and the
entry (`QualType.fnTwin?`). -/
structure TwinHit where
  loc : SrcPos
  what : String
  type : QualType
  comp : Nat

/-- The hit of a site of type `q`, if its type names such an entry. -/
def siteHit (bad ebad : Nat → Bool) (loc : SrcPos) (what : String) (q : QualType) : Array TwinHit :=
  match QualType.fnTwin? bad ebad false q with
  | some c => #[{ loc, what, type := q, comp := c }]
  | none => #[]

/-- The hit of a full expression (`Expr.twin?`): its first such
subexpression. -/
def twinFull (bad ebad : Nat → Bool) (e : Expr) : Array TwinHit :=
  match Expr.twin? bad ebad e with
  | some (loc, what, q) => siteHit bad ebad loc what q
  | none => #[]

mutual
/-- The hits of the full expressions of a statement, as `d72Stmt`
visits them: a GNU statement expression at statement position that
`Stmt.voidStmtExpr?` recognizes (of type `void`, with no objects and no
result expression; `checkStmt` checks its body apart, `seStmtsOk`),
through its body's statements (#1383); a VLA declarator's bound and
allocation size, and the jump a `vlaExit` wraps. -/
def twinStmt (bad ebad : Nat → Bool) : Stmt → Array TwinHit
  | .expr e =>
    match _h : Stmt.voidStmtExpr? (.expr e) with
    | some body => twinStmts bad ebad body
    | none => twinFull bad ebad e
  | .init _ steps => steps.foldl (fun acc st => match st with
      | .store _ v => acc ++ twinFull bad ebad v
      | _ => acc) #[]
  | .block _ body => twinStmts bad ebad body
  | .ite c t e => twinFull bad ebad c ++ twinStmt bad ebad t ++ twinStmt bad ebad e
  | .while c b | .switch c b => twinFull bad ebad c ++ twinStmt bad ebad b
  | .doWhile b c => twinStmt bad ebad b ++ twinFull bad ebad c
  | .for c st b _ =>
    (match c with
      | some c => twinFull bad ebad c
      | none => #[]) ++
    (match st with
      | some e => twinFull bad ebad e
      | none => #[]) ++ twinStmt bad ebad b
  | .case _ _ b | .default b | .label _ b => twinStmt bad ebad b
  | .ret (some e) => twinFull bad ebad e
  | .vlaBound _ e | .vlaAlloc _ e _ => twinFull bad ebad e
  | .vlaExit _ j => twinStmt bad ebad j
  | _ => #[]
  termination_by x => sizeOf x
  decreasing_by all_goals first | exact Stmt.voidStmtExpr?_sizeOf _h | decreasing_tactic

def twinStmts (bad ebad : Nat → Bool) : Array Stmt → Array TwinHit
  | ⟨ss⟩ => twinStmtList bad ebad ss
  termination_by x => sizeOf x

def twinStmtList (bad ebad : Nat → Bool) : List Stmt → Array TwinHit
  | [] => #[]
  | st :: ss => twinStmt bad ebad st ++ twinStmtList bad ebad ss
  termination_by x => sizeOf x
end

/-- **The sites of the twin refusal** of a unit, with the entries `bad`
picks: the types of the globals and functions it defines, or declares
and uses (`used`; a function's parameters and result, not its own
function type, so that a direct call keeps its admission), of each
definition's parameters and locals, and of every expression of the
bodies and of the static initialisers (`twinFull`). The intake refuses
each hit with the unit's own twins (`checkTwins`); the link check, with
the entries that have an incompatible twin in another unit
(`Driver.CLinkCheck.twinUnitsOK`), so that the two refuse at the same
sites. -/
def twinHits (bad ebad : Nat → Bool) (p : Program) (used : String → Bool) : Array TwinHit :=
  -- Over the lists, as `checkAt`'s loops (issue #933: the kernel reads
  -- an array's element `i` by walking `i` cells).
  p.globals.toList.foldl (fun acc g =>
    if g.status != .declaration || used g.symbol then
      acc ++ siteHit bad ebad g.loc s!"the global '{g.name}'" g.type ++
      match g.init with
      | some i => (VerifiedCC.C.staticScalars i.typed).foldl (fun acc e => acc ++ twinFull bad ebad e) #[]
      | none => #[]
    else acc) #[] ++
  p.functions.toList.foldl (fun acc f =>
    if f.body.isSome || f.definition != .none || used f.symbol then
      acc ++ siteHit bad ebad f.loc s!"the result of '{f.name}'" f.type.ret ++
      f.type.params.foldl (fun acc q => acc ++ siteHit bad ebad f.loc s!"a parameter of '{f.name}'" q) #[] ++
      match f.body with
      | some b =>
        (b.params.toList.map (·.var) ++ b.locals.toList).foldl
          (fun acc v => acc ++ siteHit bad ebad v.loc s!"'{v.name}' in '{f.name}'" v.type) #[] ++
        twinStmt bad ebad b.body
      | none => #[]
    else acc) #[]

/-- The refusal of a hit (`twinHits`) of a unit whose table `cs` has
the entry's twin. -/
def twinReject (cs : Array Composite) (es : Array EnumInfo) (h : TwinHit) : Result :=
  let other := match (cs.toList.zipIdx.find? fun (b, j) => j != h.comp && (cs[h.comp]?.map (compTwin · b)).getD false) with
    | some (_, j) => compDesc cs j
    | none => "another entry"
  reject "slice.fnptr-twin" h.loc
    s!"{h.what} has type '{QualType.show es h.type}', whose function type names {compDesc cs h.comp}, and the unit has another structure or union, {other}, of the same tag and kind or, untagged, of the same member names and bit-field widths: a type of another translation unit may be compatible with both (C17 6.2.7p1), and then a call through a pointer converted between function types naming the two, or a call without a prototype passing an argument whose type names one to a definition taking the other (C17 6.5.2.2p6), may be defined in C17 where the semantics, which compares them as distinct types when this unit is the home of the function's definition, leaves it undefined; refused as a conservative test for that possible mismatch (decision 72; docs/C-SEMANTICS.md, the home of an external definition)"

/-- **The twin refusal of a unit** (`slice.fnptr-twin`, in `checkD72`):
each site naming a twinned entry (`twinHits`, `twinned`), refused.
Computed only when some entry has a twin. -/
def checkTwins (p : Program) (used : String → Bool) : Result :=
  let cs := p.composites
  let tw := twinned cs
  if !tw.any id then ok else
  (twinHits (tw.getD · false) (fun _ => false) p used).foldl (fun acc h => acc ++ twinReject cs p.enums h) ok

mutual
/-- Whether each function type a type holds has a prototype, in order,
through pointers, arrays, atomic types and signatures (not through
structure or union members): two compatible types (C17 6.7.6.3p15) have
the same list exactly when they agree, at every nested function type, in
having a prototype. -/
def CType.protoShape : CType → List Bool
  | .pointer q | .array q _ => QualType.protoShape q
  | .atomic b _ _ => CType.protoShape b
  | .function f => FunType.protoShape f
  | _ => []
  termination_by structural t => t

def QualType.protoShape : QualType → List Bool
  | .mk t _ _ => CType.protoShape t
  termination_by structural q => q

def FunType.protoShape : FunType → List Bool
  | .mk r ps _ p => p :: (QualType.protoShape r ++ paramsProtoShape ps)
  termination_by structural f => f

def paramsProtoShape : List QualType → List Bool
  | [] => []
  | q :: qs => QualType.protoShape q ++ paramsProtoShape qs
  termination_by structural qs => qs
end

mutual
/-- The enumerated types a type holds, in order, through pointers,
arrays, atomic types and signatures (not through structure or union
members), with `none` at every other leaf: two compatible types (C17
6.2.7p1, 6.7.2.2p4) with the same `protoShape` have the same list exactly
when they agree, at every leaf, in being the same enumerated type or
neither an enumerated type (an enumerated type is compatible with its
compatible integer type, so `enum E *` and `unsigned *` may differ here). -/
def CType.enumShape : CType → List (Option Nat)
  | .enum e => [some e]
  | .pointer q | .array q _ => QualType.enumShape q
  | .atomic b _ _ => CType.enumShape b
  | .function f => FunType.enumShape f
  | _ => [none]
  termination_by structural t => t

def QualType.enumShape : QualType → List (Option Nat)
  | .mk t _ _ => CType.enumShape t
  termination_by structural q => q

def FunType.enumShape : FunType → List (Option Nat)
  | .mk r ps _ _ => QualType.enumShape r ++ paramsEnumShape ps
  termination_by structural f => f

def paramsEnumShape : List QualType → List (Option Nat)
  | [] => []
  | q :: qs => QualType.enumShape q ++ paramsEnumShape qs
  termination_by structural qs => qs
end

/-- **A definition whose type may differ from its composite type**
(decision 72, fn-ptr F3e): the semantics checks a call (C17 6.5.2.2p9)
against the function's type as the frontend merges it over all its
declarations, while C checks it against the type the function is defined
with, the composite of the declarations visible there (6.2.7p3-p4).
Compatibility is not transitive across a function type without a
prototype (`void (**)()` is compatible with `void (**)(void)` and with
`void (**)(int)`, which are not compatible with each other), so a call
through `void (*)(void (**)(int))` to `static void f(void (**p)()) { }`,
later declared `static void f(void (**p)(void));`, is defined in C and
goes wrong in the semantics. Refused as a conservative test: a
prototyped definition whose parameter's declared type differs from the
merged type's parameter in having a prototype at a nested function type
(`protoShape`), and a definition with another declaration whose result
holds a pointer to a function (the result as defined is not recorded).
Likewise for enumerated types (docs/design/ENUMS.md E3-ii): an enumerated
type is compatible with its compatible integer type (C17 6.7.2.2p4), but
two different enumerated types compatible with the same integer type are
not compatible with each other, so `int g(enum E);` in a block
that the definition `int g(unsigned x) { ... }` does not see (6.2.7p4:
no composite) leaves the merged parameter `enum E` (the frontend's
composite keeps the first declaration's leaf), and a call through
`int (*)(enum F)` is defined in C and goes wrong in the semantics.
Refused: a prototyped definition whose parameter's declared type differs
from the merged type's in its enumerated types (`enumShape`), and a
definition whose result holds an enumerated type (`CType.enumHeld`)
with a block-scope declaration, or with internal linkage and another
declaration: for external linkage a file-scope declaration before the
definition is visible there and the frontend's merged result keeps its
leaf, a composite type of the definition (6.2.7p3-p4), but for internal
linkage the frontend composes the definition's visible type preferring
the definition's own leaf (`static enum E h(void); static unsigned
h(void)` is defined at `unsigned (void)`), which the merged type does not
keep. -/
def checkRedeclShape (f : FunctionDecl) : Result :=
  match f.body with
  | none => ok
  | some b =>
    (if f.type.prototyped && !(b.params.toList.zip f.type.params).all (fun (pa, q) =>
        QualType.protoShape pa.var.type == QualType.protoShape q) then
      reject "slice.function" f.loc
        s!"a parameter of the function '{f.name}' is declared with a type whose nested function types differ in having a prototype from those of the function's composite type (C17 6.2.7p3): a call compatible with the type the function is defined with (6.5.2.2p9) may be incompatible with the composite of its other declarations, which the semantics checks it against; refused as a conservative test for that possible mismatch (decision 72, fn-ptr F3e)"
     else ok) ++
    -- Where the prototypes differ (above) the lists do not align.
    (if f.type.prototyped && !(b.params.toList.zip f.type.params).all (fun (pa, q) =>
        QualType.protoShape pa.var.type != QualType.protoShape q ||
        QualType.enumShape pa.var.type == QualType.enumShape q) then
      reject "slice.function" f.loc
        s!"a parameter of the function '{f.name}' is declared with a type whose enumerated types differ from those of the function's composite type (an enumerated type where the other has its compatible integer type, C17 6.7.2.2p4, or another enumerated type): a call compatible with the type the function is defined with (6.5.2.2p9) may be incompatible with the composite of its other declarations, which the semantics checks it against; refused as a conservative test for that possible mismatch (decision 72, docs/design/ENUMS.md E3-ii)"
     else ok) ++
    (if CType.enumHeld f.type.ret.ty &&
        (f.declLocs.any (·.scope == .block) || f.linkage == .internal && f.declLocs.size > 1) then
      reject "slice.function" f.loc
        s!"the function '{f.name}' returns a type holding an enumerated type and has a declaration at block scope, or has internal linkage and a declaration besides its definition: the type it is defined with may differ from its composite type in an enumerated type (C17 6.2.7p4, 6.7.2.2p4), and a call compatible with the former (6.5.2.2p9) may be incompatible with the latter, which the semantics checks it against; refused as a conservative test for that possible mismatch (decision 72, docs/design/ENUMS.md E3-ii)"
     else ok) ++
    (if CType.fnPtrHeld f.type.ret.ty && f.declLocs.size > 1 then
      reject "slice.function" f.loc
        s!"the function '{f.name}' returns a type holding a pointer to a function and has a declaration besides its definition: the type it is defined with may differ from its composite type in having a prototype at a nested function type (C17 6.2.7p3-p4), and a call compatible with the former (6.5.2.2p9) may be incompatible with the latter, which the semantics checks it against; refused as a conservative test for that possible mismatch (decision 72, fn-ptr F3e)"
     else ok)

/-- **Two enumerated types compatible in C that the semantics does not
relate** (decision 72, docs/design/ENUMS.md E3-ii): complete, of the same
tag (or both without one) and the same constants with the same values,
so compatible across units (C17 6.2.7p1), but of different compatible
integer types or uses of a fixed underlying type (GCC's `packed`
attribute or `-fshort-enums`; 6.7.2.2p4 leaves the choice to the
implementation), which `C.enumMatch` asks to agree. -/
def enumTwin (e e' : EnumInfo) : Bool :=
  -- The compatible types first, so that the constants are compared only
  -- for a candidate (`C.enumMatch` of two complete entries of one tag and
  -- the same constants fails exactly here).
  e.complete && e'.complete && e.tag == e'.tag &&
    (e.compatible != e'.compatible || e.fixedUnderlying != e'.fixedUnderlying) &&
    e.enumerators.size == e'.enumerators.size && e.enumerators.all (e'.enumerators.contains ·)

/-- The first entry of a list with a twin (`enumTwin`) after it, each
tail walked once. -/
def firstEnumTwin? : List EnumInfo → Option EnumInfo
  | [] => none
  | e :: es => if es.any (enumTwin e) then some e else firstEnumTwin? es

/-- **No enumerated twins in one unit** (`enumTwin`): a block-scope
`enum __attribute__((packed)) E { V = 256 };` beside a file-scope
`enum E { V = 256 };`. A call through a pointer type naming one, to a
function another unit defines with the other's tag and constants, is
defined in C (6.2.7p1, 6.5.2.2p9), but no type the semantics' call rules
compare is compatible with both (`C.ExtDefOK`, `C.Linked.CompatTy`); the
semantics' `va_arg` likewise (`C.VaArgOK`). Refused, every pair of the
table whether or not the unit uses them; `Driver.CLinkCheck` refuses
twins across units. -/
def checkEnumTwins (p : Program) : Result :=
  match firstEnumTwin? p.enums.toList with
  | some e =>
    { rejections := #[{ id := "slice.type", message :=
      s!"the unit has two complete enumerated types{(e.tag.map (s!" 'enum " ++ · ++ "'")).getD " without a tag"} of the same tag and constants with different compatible integer types (GCC's packed attribute or -fshort-enums): they are compatible in C17 across units (6.2.7p1), but the semantics compares enumerated types by their compatible integer types too, so a call or va_arg through one of a function or argument of the other would be undefined there where C defines it; refused as a conservative test (decision 72, docs/design/ENUMS.md E3-ii)" }] }
  | none => ok

/-- The refusal of a site of `checkEnumFnSites`. -/
def enumFnReject (es : Array EnumInfo) (h : TwinHit) : Result :=
  reject "slice.type" h.loc
      s!"{h.what} has type '{QualType.show es h.type}', whose function type names an enumerated type: the environment's definition of a function is read in one unit's tables, and another translation unit's enumerated type (GCC's packed attribute, -fshort-enums, a forward declaration) may be compatible with types the semantics does not relate (C17 6.2.7p1, 6.7.2.2p4), so a call through a pointer of this type may be defined in C17 where the semantics leaves it undefined; refused as a conservative test until the environment's definition has tables of its own (decision 72; docs/design/ENUMS.md E3-ii; docs/C-SEMANTICS.md, the home of an external definition)"

/-- **No function type naming an enumerated type at a site of the twin
refusal** (decision 72, docs/design/ENUMS.md E3-ii; `twinHits` with
every enumerated entry picked): `int (*)(enum E *)`, `void (*)(enum E)`,
as an expression's, object's, parameter's or result's type, but not a
direct call's callee (`calleeDirect`), whose type is its declaration's.
The environment's definition of a function is read in one home unit's
tables (`C.ExtDefOK`), but another translation unit's enumerated type
can be compatible with types no table relates: GCC's `packed` `enum E {
V = 256 }`, of compatible type `unsigned short`, with this unit's
ordinary `enum E` and with `unsigned short` (C17 6.2.7p1, 6.7.2.2p4),
or a GNU forward-declared `enum E` with two of this unit's of that tag.
A call through a pointer converted between such function types, of a
function the environment defines, is defined in C (6.3.2.3p8, 6.5.2.2p9)
and undefined in the semantics when no type of the home is compatible
with every call (`C.ExtDefAgrees`). A pointer may hold the environment's
function whatever this unit declares, so each such site is refused, a
call of one of the units' definitions through it too (an over-refusal,
until the environment's definition has tables of its own). The calls of
a declared function the environment defines with an enumerated type in
its signature are `Driver.CLinkCheck.enumOutOK`'s (`enumOutDecls`). -/
def checkEnumFnSites (p : Program) (used : String → Bool) : Result :=
  if p.enums.isEmpty then ok else
  (twinHits (fun _ => false) (fun _ => true) p used).foldl (fun acc h => acc ++ enumFnReject p.enums h) ok

/-- The declarations of a unit that `Driver.CLinkCheck.enumOutOK`
refuses when no unit of the link defines them (decision 72,
docs/design/ENUMS.md E3-ii): each function the unit declares without
defining it (no body, no definition), and uses (`used`), whose type
holds an enumerated type (`CType.enumHeld`): `enum E get(void);`,
`int f(enum E *);`. If the environment defines it, a call through
another type, `(int (*)(unsigned short *))f`, or through a pointer
the environment gives, `int (*gp)(unsigned short *)`, may be defined
in C (another translation unit's `packed` `enum E` is compatible with
both, C17 6.2.7p1) where no type of the home of its definition is
(`C.ExtDefOK` compares each declaration). Also, in a unit with an
enumerated type, each such function with a declaration at block scope,
whatever its merged type: a block-scope `enum E get(void);` that
does not see a hidden file-scope `unsigned get(void);` gives its calls
its own type, holding `enum E`, while the merged type the frontend keeps
is `unsigned get(void)` (C17 6.2.2p4, 6.2.7p4; a direct call's callee is
not a site of `checkEnumFnSites`), as `checkRedeclShape`'s result rule
refuses for a definition. Per unit; the link decides which are the
environment's. -/
def enumOutDecls (p : Program) (used : String → Bool) : List FunctionDecl :=
  p.functions.toList.filter fun f =>
    f.body.isNone && f.definition == .none && used f.symbol &&
      (CType.enumHeld (.function f.type) || (!p.enums.isEmpty && f.declLocs.any (·.scope == .block)))

/-- **The decision-72 refusals** of a unit (`checkD72` in `check`): those
of the function definitions' bodies (`d72Stmt`), and of the address
constants of the static initialisers of the objects the unit defines, or
declares and uses (`d72Expr`: `unsigned char *q = &g.b[0];` at file
scope), the refusal of a definition whose type may differ from its
composite type (`checkRedeclShape`), the twin refusal (`checkTwins`,
`slice.fnptr-twin`), the enumerated twins' (`checkEnumTwins`) and the
refusal of function types naming enumerated types (`checkEnumFnSites`). -/
def checkD72 (p : Program) (used : String → Bool) : Result :=
  p.globals.toList.foldl (fun acc g =>
    if g.status != .declaration || used g.symbol then
      match g.init with
      | some i => (VerifiedCC.C.staticScalars i.typed).foldl (fun acc e => acc ++ d72Expr p.composites (confinedParam p) e) acc
      | none => acc
    else acc) ok ++
  p.functions.toList.foldl (fun acc f =>
    match f.body with
    | some b => acc ++ d72Stmt p.composites p.enums (confinedParam p) (Stmt.addrLocals b.body) b.body
    | none => acc) ok ++
  p.functions.toList.foldl (fun acc f => acc ++ checkRedeclShape f) ok ++
  checkTwins p used ++ checkEnumTwins p ++ checkEnumFnSites p used

/-- **No incomplete entry with members**: in the table the frontend saves
after elaboration, an entry left incomplete (a structure or union
declared and never defined, C17 6.7.2.3p7-9; complete at the end of its
definition's list, p4) has no members (a defined
one's members are installed with `complete := true`), so an entry that
is incomplete but lists members is a malformed table, which no C
program elaborates to, and is refused, every entry of the table whether
or not the unit uses it. Its members would otherwise reach the
semantics: when this unit declares an object of its type and leaves it
unused, another unit uses a compatible complete declaration of it, and
the environment supplies it (C17 6.2.7p1-2; `C.CompMatch` compares the
members of complete entries only), its block's declared type
(`InitBlock.objEnv`, one of the declarations') could be this unit's,
with the malformed members. The first such entry is
reported, with no source position (a malformed entry has no reliable
one). -/
def checkIncomplete (p : Program) : Result :=
  (match p.composites.toList.find? fun d => !d.complete && !d.members.isEmpty with
  | some d =>
    { rejections := #[{ id := "slice.type", message := s!"the structure or union table has an incomplete entry{(d.tag.map (s!" '" ++ · ++ "'")).getD ""} that lists members, which no C program elaborates to (a malformed table entry)" }] }
  | none => ok) ++
  -- **No linked forward entry** (`Composite.linkedForward`,
  -- lean-c-frontend#495): set by the frontend's linking only, for an
  -- incomplete entry that is compatible with several completions of its
  -- tag in other units (C17 6.2.7p1: compatibility across translation
  -- units is not transitive; `Program.linkedTagCompat`,
  -- `Compatible.linkedTag`). The intake takes one translation unit, whose
  -- table lists none, so an entry that lists completions is refused, every
  -- entry of the table whether or not the unit uses it: the slice's
  -- typing (`Typed`, the totality proofs) assumes that two composite
  -- types are compatible only when they are the same entry.
  (match p.composites.toList.find? fun d => !d.linkedForward.isEmpty with
  | some d =>
    { rejections := #[{ id := "slice.type", message := s!"the structure or union table has an entry{(d.tag.map (s!" '" ++ · ++ "'")).getD ""} that a link made compatible with completions of its tag in other units (linkedForward), which no translation unit has" }] }
  | none => ok)
  ++
  -- **No linked compatible entry** (`Composite.linkedCompatible`,
  -- lean-c-frontend#619, its decision 95a): set by the frontend's linking
  -- only, for a complete entry compatible with another unit's definition
  -- of its kind and tag (or both untagged), a definition that is not the
  -- same type (C17 6.2.7p1). As
  -- above, the intake takes one translation unit, whose table lists none,
  -- so an entry that lists any is refused, every entry of the table
  -- whether or not the unit uses it.
  (match p.composites.toList.find? fun d => !d.linkedCompatible.isEmpty with
  | some d =>
    { rejections := #[{ id := "slice.type", message := s!"the structure or union table has an entry{(d.tag.map (s!" '" ++ · ++ "'")).getD ""} that lists other entries as compatible definitions of other units (linkedCompatible), which only a link of several translation units sets" }] }
  | none => ok)

mutual
/-- The type has GNU `may_alias` (`Quals.mayAlias`, lean-c-frontend#480)
at any depth, through pointers, arrays, function types and atomic
types. -/
def CType.mayAliasHeld : CType → Bool
  | .pointer q | .array q _ => QualType.mayAliasHeld q
  | .function (.mk r ps _ _) => QualType.mayAliasHeld r || QualType.mayAliasList ps
  | .atomic t _ _ => CType.mayAliasHeld t
  | _ => false

def QualType.mayAliasHeld : QualType → Bool
  | .mk t q _ => q.mayAlias || CType.mayAliasHeld t

def QualType.mayAliasList : List QualType → Bool
  | [] => false
  | q :: qs => QualType.mayAliasHeld q || QualType.mayAliasList qs
end

/-- **No GNU `may_alias`** (lean-c-frontend#480; `Quals.mayAlias`,
`Composite.mayAlias`): an access through an lvalue of a may-alias type,
or of a member of a may-alias structure or union, may access an object
of any type, as one through a character type may. The slice refuses such
types (`slice.may-alias`), a restriction, so that no part of the intake
or the semantics reads a type-based aliasing rule that the attribute
lifts: the semantics enforces no effective types (docs/C-SEMANTICS.md,
*Effective types*), but `mayMeet`, for `slice.call-order`, pairs two
accesses of different sizes, neither a byte access, as never meeting,
since 6.5p7 makes such an access undefined (`sizeMayAlias`), and the
semantics compares types with their qualifiers (`Quals`'s equality,
which includes `mayAlias`). Refused here: a structure or union of the
table defined with it, every entry whether or not the unit uses it; and
a type that has it at any depth (`QualType.mayAliasHeld`) of an object
or function the unit declares, a parameter or local of a function it
defines, or a member of an entry of the table. Every other type with it
(the target of a pointer cast, `*(D *)p`) is outside the slice's
qualifiers (`sliceQuals`, `plainQuals`), so refused by the check of the
expression that has it. -/
def checkMayAlias (p : Program) : Result :=
  let tagOf (d : Composite) : String := (d.tag.map (s!" '" ++ · ++ "'")).getD ""
  let held (t : QualType) : Bool := QualType.mayAliasHeld t
  let fnHeld (f : FunctionDecl) : Bool :=
    CType.mayAliasHeld (.function f.type) ||
      (match f.body with
       | some b => b.params.any (fun x => held x.var.type || held x.incoming) || b.locals.any (held ·.type)
       | none => false)
  let table (d : Composite) (msg : String) : Result :=
    { rejections := #[{ id := "slice.may-alias", message := msg, loc := d.defRange.map (·.start) }] }
  let comps : Result := p.composites.toList.foldl (fun acc d =>
    if d.mayAlias then
      acc ++ table d s!"the structure or union{tagOf d} is defined with may_alias, outside the slice"
    else if d.members.any (held ·.type) then
      acc ++ table d s!"a member of the structure or union{tagOf d} has a may_alias type, outside the slice"
    else acc) ok
  let globals : Result := (p.globals.toList ++ p.sharedGlobals.toList).foldl (fun acc g =>
    if held g.type then acc ++ reject "slice.may-alias" g.loc
      s!"'{g.name}' has a may_alias type, outside the slice"
    else acc) ok
  let funcs : Result := (p.functions.toList ++ p.sharedFunctions.toList).foldl (fun acc f =>
    if fnHeld f then acc ++ reject "slice.may-alias" f.loc
      s!"function '{f.name}' has a may_alias type in its type, parameters or locals, outside the slice"
    else acc) ok
  comps ++ globals ++ funcs

/-- **The structure and union checks** of a unit (`checkComps` in
`check`): the objects the unit defines, or declares and uses (as
`check` checks them), and its function definitions. -/
def checkComps (p : Program) (used : String → Bool) (floats : Bool := false) : Result :=
  p.globals.toList.foldl (fun acc g =>
    if g.status != .declaration || used g.symbol then acc ++ compGlobal p.composites p.enums p.functions g else acc) ok ++
  p.functions.toList.foldl (fun acc f => acc ++ compFunction p.composites p.enums p.functions f floats) ok ++
  checkLinkReach p used

/-! ## Programs -/

/-- The target the slice is compiled for, by the frontend's name. -/
def targetName : String := "x86_64-linux"

/-- The separators of a pragma's words: white space and `(`, as the
frontend reads them (`Pragma.words`), and the vertical tab and form feed,
which C17 6.4p3 also counts as white space between preprocessing tokens
(but `Char.isWhitespace` does not). -/
def pragmaSep (c : Char) : Bool := c.isWhitespace || c == '(' || c == '\x0B' || c == '\x0C'

/-- The characters after the leading separators. -/
def dropSeps : List Char → List Char
  | c :: cs => if pragmaSep c then dropSeps cs else c :: cs
  | [] => []

/-- The pragma's text is `STDC FENV_ACCESS …` in the frontend's words
(`Pragma.words`: any separators before and between the two words, and
the second word whole, not `FENV_ACCESSORY`). -/
def isFenvAccess (text : String) : Bool :=
  match dropSeps text.toList with
  | 'S' :: 'T' :: 'D' :: 'C' :: c :: rest =>
    let r := dropSeps rest
    pragmaSep c && "FENV_ACCESS".toList.isPrefixOf r &&
      match r.drop 11 with
      | [] => true
      | d :: _ => pragmaSep d
  | _ => false

/-- With `floats`, the file-scope `#pragma STDC FENV_ACCESS` directives
(in any state) are refused: the frontend flags the floating operations
in the scope of `FENV_ACCESS ON` (`ExprNode.fenvAccess`), but not the
implicit truth tests of a floating value (`!x`, `if (x)`, `x && y`,
C17 6.5.3.3p5, 6.8.4.1p2), which compare with 0 and so raise the invalid
exception for a signalling NaN in the dynamic environment. Without
`floats` no floating value exists, and the flags suffice. (A pragma in
a function body is refused anyway, `slice.pragma`.) -/
def fenvPragmas : Bool → Program → Result
  | false, _ => ok
  | true, p => p.pragmas.toList.foldl (fun acc d =>
      if isFenvAccess d.text then acc ++ reject "slice.fenv" d.loc
          "#pragma STDC FENV_ACCESS with floating types is outside the slice"
      else acc) ok

/-- **A prototyped definition's parameters have its type's slice types**
(fn-ptr F3e): each parameter's declared type has the slice type, and the
floating type, of the corresponding parameter of the function's type
(the composite of its declarations, C17 6.2.7p3), as the definition is
typed (`Typed.func`, at `defType`). The two are compatible (6.7.6.3p15),
and compatible types of the slice's signatures agree on their slice
types but for a function type without a prototype against one with
(`void g(void (*)(int)); void g(void (*cb)()) { ... }`), whose slice
types differ: such a definition is refused (a completeness limit). A
parameter whose declared type is neither a slice type nor a floating one
(`volatile int`, an over-aligned typedef) is refused for that type by the
parameter's own checks, and not here as well; so is one whose function
type's parameter is neither (`void f(A *); void f(int *p) { }` with `A`
an over-aligned `int`), by the function type's checks. -/
def checkProtoParams (es : Array EnumInfo) (f : FunctionDecl) (b : FunctionBody) : Result :=
  if !f.type.prototyped then ok
  else if (b.params.toList.zip f.type.params).all (fun (pa, q) =>
      (QualType.sliceV? es pa.var.type == QualType.sliceV? es q && decide (QualType.flt? pa.var.type = QualType.flt? q)) ||
        ((QualType.sliceV? es pa.var.type).isNone && (QualType.flt? pa.var.type).isNone) ||
        ((QualType.sliceV? es q).isNone && (QualType.flt? q).isNone)) then ok
  else reject "slice.function" f.loc
    s!"a parameter of the function '{f.name}' is declared with a type whose function types differ in having a prototype from those of the function's type (compatible, C17 6.7.6.3p15, but with different slice types), outside the slice (fn-ptr F3e)"

/-- **A definition outside the ABI relation's domain** (decision 50,
docs/design/ABI-MATCH.md, section 4): a function the unit defines whose
type or parameters `C.DefCovered` does not cover. The environment may
call any shared definition, and a call in to an uncovered one is the
environment's violation (`C.Event.callInUncovered`), whatever the
compiled code does, so the compiler keeps such a definition out.
`DefCovered` excludes a result `C.RetCovered` does not cover, a variadic
definition, and a parameter whose passed type is no scalar of the ABI
(`C.abiScalar`: a structure or union, `long double`), is a `va_list`, is
declared with an enumerated type, or is a K&R one whose recorded atomic
passed type (`Param.incoming`) the promotions change (`C.promoChanges`).
The rest of the slice already rejects most of these by itself
(`checkFunction`, the type checks; a structure parameter by value gets
both refusals); this rejects the rest, such as a `va_list` parameter
(`C.isVaListParam`). The slice also refuses some of what `DefCovered`
covers (complete enumerated results, as their compatible integer type,
C17 6.7.2.2p4; atomics).

A variadic definition is checked at its named-parameter type
(`namedType`), as if its `...` were absent: the environment cannot call
it whatever this check says, since `C.CallInTarget` asks a definition
that is not variadic (`d.type.variadic = false`), so a call in to it is
the no-target violation, and only the units' calls (`C.CallStep.internalVa`)
enter it; its named parameters must still be covered, as a covered
definition's are (varargs-defs PR 1a). -/
def checkCovered (p : Program) (f : FunctionDecl) : Result :=
  (match f.body with | some b => checkProtoParams p.enums f b | none => ok) ++
  match f.body with
  | some b => if C.DefCovered Target.x86_64_linux p.composites p.enums (namedType f.type) b then ok else
      reject "slice.abi" f.loc
        s!"the function '{f.name}' has a parameter or result outside the ABI relation's domain (such as a va_list parameter), outside the slice"
  | none => ok

/-! ### The objects `va_start`, `va_end` and `va_copy` name (varargs-defs PRs 1b and 3)

Both checks are on the elaborated tree, not the source syntax. In it,
`va_start(ap, parmN)`, `va_end(ap)` and `va_copy(dest, src)` are in the
slice when the builtin is the whole expression of an expression
statement, not inside a statement expression or compound literal, and
each operand (the frontend drops `parmN`) is the decay of an automatic
`va_list` object of the function itself, neither `const` nor
`volatile`, named directly. So
source forms that elaborate to that are admitted: a `va_start` in a
`for` initialiser, GNU `return va_end(ap);` in a `void` function, and a
`_Generic` selection's chosen association (C17 6.5.1.1p3). Both are
completeness limits. The semantics and the IR take the builtins on any
pointer to a `va_list` structure (`Red.vaStart`, `Red.vaEnd`,
`Red.vaCopy`), but the compiler admits only this form, so
`va_end(ap + 0)` is refused here.
The object is otherwise used as any object is. Its cursor state is its
24 bytes, which `va_end` keeps (docs/C-SEMANTICS.md, anchor
`c17-1378-1`); `va_start` and `va_copy` also set the mark
`Mem.vaLive`, which only `va_end` reads, so two lists with the same
bytes can differ in whether `va_end` steps. -/

/-- A `va_start`, `va_end` or `va_copy` node. -/
def ExprNode.isVaSE : ExprNode → Bool
  | .builtin .vaStart .. | .builtin .vaEnd .. | .builtin .vaCopy .. => true
  | _ => false

/-- The expression is a `va_start`, `va_end` or `va_copy`. -/
def Expr.isVaSE : Expr → Bool
  | .mk n _ _ _ => ExprNode.isVaSE n

/-- The type of an object `va_start` and `va_end` may name: the built-in
`__builtin_va_list`, an array of one `__va_list_tag` (composite 0,
`C.isVaListParam`), neither `const` nor `volatile` (a qualifier of the
array is its element's, C17 6.7.3p10; both places are asked). -/
def vaListObjTy (cs : Array Composite) : QualType → Bool
  | .mk (.array el (.fixed 1)) q _ => !q.const && !q.volatile && !el.quals.const && !el.quals.volatile &&
      C.isVaListParam cs (.pointer el)
  | _ => false

/-- The operand names the automatic `va_list` object `x`
(`vaListObjTy`), decayed: the form of `va_start`'s and `va_end`'s `ap`. -/
def Expr.vaObj? (cs : Array Composite) : Expr → Option String
  | .mk (.conv .arrayDecay (.mk (.var (.local x)) q _ _) _ _ _) _ _ _ => if vaListObjTy cs q then some x else none
  | _ => none

/-- The node is a `va_start` or `va_end` with other than one operand, or
a `va_copy` with other than two, each naming an object of the
restricted form (`Expr.vaObj?`). -/
def ExprNode.vaBadOperand (cs : Array Composite) (n : ExprNode) : Bool :=
  ExprNode.isVaSE n && !(match n with
    | .builtin .vaCopy ⟨[d, e]⟩ _ _ => (Expr.vaObj? cs d).isSome && (Expr.vaObj? cs e).isSome
    | .builtin .vaCopy _ _ _ => false
    | .builtin _ ⟨[e]⟩ _ _ => (Expr.vaObj? cs e).isSome
    | _ => false)

/-- `Slice.checkVaUses`'s placement message. -/
def vaPlaceMsg : String :=
  "a va_start, va_end or va_copy other than as an expression statement of its own is outside the slice"

/-- `Slice.checkVaUses`'s operand message. -/
def vaOperandMsg : String :=
  "a va_start, va_end or va_copy whose operands are not automatic va_list objects of the function, neither const nor volatile, named directly, is outside the slice"

/-- `va_arg`'s operand (varargs-defs PR 2): a pointer to the built-in
`va_list` structure (`C.isVaListParam`: what `ap` decays to, or a
`va_list` parameter, or `*pap` for a `va_list *pap`), neither `const`
nor `volatile`. The semantics takes any pointer to one (`Red.vaArgReg`
... `Red.vaArgSseOvf`); a qualified structure is a completeness limit. -/
def vaArgOperandOk (cs : Array Composite) (e : Expr) : Bool :=
  match e.ty.ty with
  | .pointer el => C.isVaListParam cs (.pointer el) && !el.quals.const && !el.quals.volatile
  | _ => false

/-- `Slice.checkVaUses`'s message for `va_arg`'s operand. -/
def vaArgOperandMsg : String :=
  "a va_arg whose operand is not a pointer to a va_list structure, neither const nor volatile, is outside the slice"

/-- `Slice.checkVaUses`'s message for the list `va_arg` reads (code
`slice.va-arg-list`): at a `va_arg` whose operand is not the decay of an
automatic `va_list` object of the function named directly
(`Expr.vaObj?`), and at the declaration of such an object that `va_arg`
reads and that is used other than as an operand of `va_start`,
`va_end`, `va_copy` and `va_arg` (`Stmt.vaEsc`), or into which a
`va_copy` copies such an object, transitively (`vaTainted`). Another
function can write a list that escapes (through its address, or after
`va_copy` into a shared object, C17 7.16p3 and its footnote), and a copy
of such a list holds what that function wrote; a list another function
wrote can hold its addresses as integer bytes, of whose
`overflow_arg_area` the register checks accept any decoding, with the
reading's `reg_save_area` fixed (`VaArgRead`); admitting such lists is a
completeness limit not yet lifted. `Stmt.vaEsc`
restricts the references to the named object, not its writes: a list of
the function's own that never escapes, and into which `va_copy` copies
only such lists, is written only by that function, and its usable
cursor only by its `va_start`, its `va_copy` and its `va_arg` (its
declaration otherwise zeroes it or leaves it indeterminate; an
initialiser is refused, `vaListInitMsg`), with bytes only that function
wrote, and no other function reaches its storage. A `va_start` or
`va_copy` elsewhere is matched by a `va_end` in its own function (C17
7.16.1.2p2, 7.16.1.3p2). A completeness limit. -/
def vaArgListMsg : String :=
  "a va_arg whose operand is not an automatic va_list object of the function, named directly, used only as an operand of va_start, va_end, va_copy and va_arg, and copied by va_copy only from such objects, is outside the slice (another function could write the list; a completeness limit)"

mutual
/-- The local `x` is used in the expression other than as an operand,
decayed and named directly (`Expr.vaObj?`), of a `va_start`, a `va_end`,
a `va_copy` or a `va_arg`: at any depth, in its operands, arguments, a compound
literal's initialiser and the statements of a statement expression. -/
def Expr.vaEsc (cs : Array Composite) (x : String) : Ast.Expr → Bool
  | .mk n _ _ _ => ExprNode.vaEsc cs x n

def ExprNode.vaEsc (cs : Array Composite) (x : String) : ExprNode → Bool
  | .var (.local y) => y == x
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .atomicFence _ | .atomicSignalFence _ | .labelAddr .. => false
  | .vaArg e => if Expr.vaObj? cs e == some x then false else Expr.vaEsc cs x e
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _
  | .atomicLoad e _ _ => Expr.vaEsc cs x e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
      Expr.vaEsc cs x a || Expr.vaEsc cs x b
  | .cond a b c | .vmPtrAdd a b c _ | .vmPtrDiff a b c | .atomicCompareExchange a b c _ _ _ _ _
  | .vmPtrCompoundAssign a b c _ =>
      Expr.vaEsc cs x a || Expr.vaEsc cs x b || Expr.vaEsc cs x c
  | .call g args _ _ => Expr.vaEsc cs x g || Expr.vaEscArgs cs x args
  | .builtin b args nm fe =>
      if ExprNode.isVaSE (.builtin b args nm fe) then Expr.vaEscOpnds cs x args
      else Expr.vaEscArgs cs x args
  | .compoundLit _ steps => Expr.vaEscSteps cs x steps
  | .stmtExpr _ body v => Stmt.vaEscArr cs x body || Expr.vaEscOpt cs x v

def Expr.vaEscArgs (cs : Array Composite) (x : String) : Array Ast.Expr → Bool
  | ⟨es⟩ => Expr.vaEscList cs x es

def Expr.vaEscList (cs : Array Composite) (x : String) : List Ast.Expr → Bool
  | [] => false
  | e :: es => Expr.vaEsc cs x e || Expr.vaEscList cs x es

/-- `Expr.vaEsc` over a `va_start`'s, `va_end`'s or `va_copy`'s
operands, each that names `x` directly (`Expr.vaObj?`) excepted. -/
def Expr.vaEscOpnds (cs : Array Composite) (x : String) : Array Ast.Expr → Bool
  | ⟨es⟩ => Expr.vaEscOpndList cs x es

def Expr.vaEscOpndList (cs : Array Composite) (x : String) : List Ast.Expr → Bool
  | [] => false
  | e :: es => (if Expr.vaObj? cs e == some x then false else Expr.vaEsc cs x e) || Expr.vaEscOpndList cs x es

def Expr.vaEscOpt (cs : Array Composite) (x : String) : Option Ast.Expr → Bool
  | none => false
  | some e => Expr.vaEsc cs x e

def Expr.vaEscSteps (cs : Array Composite) (x : String) : Array InitStep → Bool
  | ⟨st⟩ => Expr.vaEscStepList cs x st

def Expr.vaEscStepList (cs : Array Composite) (x : String) : List InitStep → Bool
  | [] => false
  | .store _ e :: st => Expr.vaEsc cs x e || Expr.vaEscStepList cs x st
  | _ :: st => Expr.vaEscStepList cs x st

/-- `Expr.vaEsc` in some expression of the statement. -/
def Stmt.vaEsc (cs : Array Composite) (x : String) : Stmt → Bool
  | .expr e => Expr.vaEsc cs x e
  | .init _ steps => Expr.vaEscSteps cs x steps
  | .block _ body => Stmt.vaEscArr cs x body
  | .ite c t e => Expr.vaEsc cs x c || Stmt.vaEsc cs x t || Stmt.vaEsc cs x e
  | .while c b | .switch c b => Expr.vaEsc cs x c || Stmt.vaEsc cs x b
  | .doWhile b c => Stmt.vaEsc cs x b || Expr.vaEsc cs x c
  | .for c st b _ => Expr.vaEscOpt cs x c || Expr.vaEscOpt cs x st || Stmt.vaEsc cs x b
  | .case _ _ b | .default b | .label _ b => Stmt.vaEsc cs x b
  | .ret e => Expr.vaEscOpt cs x e
  | .vlaBound _ e | .vlaAlloc _ e _ | .computedGoto e => Expr.vaEsc cs x e
  | .vlaExit _ j => Stmt.vaEsc cs x j
  | .asm _ outs ins => Expr.vaEscArgs cs x outs || Expr.vaEscArgs cs x ins
  | .goto _ | .break | .continue | .null | .vlaFree _ | .vmDecl _ | .vmStatic .. | .pragma _ => false

def Stmt.vaEscArr (cs : Array Composite) (x : String) : Array Stmt → Bool
  | ⟨ss⟩ => Stmt.vaEscList cs x ss

def Stmt.vaEscList (cs : Array Composite) (x : String) : List Stmt → Bool
  | [] => false
  | st :: ss => Stmt.vaEsc cs x st || Stmt.vaEscList cs x ss
end

/-- `Slice.checkVaUses`'s messages for `va_arg`'s type. -/
def vaArgFloatMsg : String :=
  "a va_arg of type float is outside the slice (a float argument arrives promoted to double, C17 6.5.2.2p7)"
def vaArgPromotedMsg : String :=
  "a va_arg of type _Bool, char or short is outside the slice (such an argument arrives promoted to int, C17 6.5.2.2p7)"
def vaArgWideMsg : String :=
  "a va_arg of type __int128, long double or a complex type is outside the slice"
def vaArgAggMsg : String :=
  "a va_arg of a structure or union type is outside the slice"
def vaArgOtherMsg : String :=
  "a va_arg of a type other than int, long, long long, their unsigned types, a pointer, double and an enumerated type of the slice compatible with one of these is outside the slice"

/-- The types `va_arg` reads in the slice (varargs-defs PR 2): one
eightbyte of the INTEGER class after the default argument promotions
(`int`, `long`, `long long`, their unsigned types, a pointer), or
`double` (the SSE class); otherwise the refusal's message. A completeness
limit: the semantics reads every type `C.vaClass` classifies. -/
def vaArgTyMsg? : CType → Option String
  | .int .int | .int .uint | .int .long | .int .ulong | .int .llong | .int .ullong | .pointer _
  | .float .double => none
  | .float .float => some vaArgFloatMsg
  | .int .bool | .int .char | .int .schar | .int .uchar | .int .short | .int .ushort => some vaArgPromotedMsg
  | .int .int128 | .int .uint128 | .float .longDouble | .complex _ => some vaArgWideMsg
  | .composite _ => some vaArgAggMsg
  | _ => some vaArgOtherMsg

/-- `Slice.checkVaUses`'s message for an enumerated `va_arg` type whose
compatible type the default argument promotions change. -/
def vaArgEnumPromotedMsg : String :=
  "a va_arg of an enumerated type whose compatible type is _Bool, a character type or short is outside the slice (such an argument arrives promoted to int, C17 6.5.2.2p7, a type the enumerated type is not compatible with, 7.16.1.1p2)"

/-- The types `va_arg` reads in the slice with the enum table `es`
(docs/design/ENUMS.md E5): those of `vaArgTyMsg?`, and an enumerated type
of the slice (`enumSliceKind?`) whose compatible integer type it admits,
which an argument of the enumerated type arrives as (C17 6.7.2.2p4,
6.5.2.2p7: the default argument promotions leave that type unchanged)
and the semantics reads as that type (`C.vaTy`); otherwise the refusal's
message. -/
def vaArgTyMsgIn? (es : Array EnumInfo) : CType → Option String
  | .enum e => match enumSliceKind? es e with
    | some k => if (vaArgTyMsg? (.int k)).isNone then none else some vaArgEnumPromotedMsg
    | none => some vaArgOtherMsg
  | t => vaArgTyMsg? t

mutual
/-- The type names a structure or union: is one, or holds one through
pointers, arrays, atomic types and function types (a member is reached
only through its structure or union, which is named first). -/
def CType.namesComp : CType → Bool
  | .composite _ => true
  | .pointer q | .array q _ => QualType.namesComp q
  | .atomic b _ _ => CType.namesComp b
  | .function f => FunType.namesComp f
  | _ => false
  termination_by structural t => t

def QualType.namesComp : QualType → Bool
  | .mk t _ _ => CType.namesComp t
  termination_by structural q => q

def FunType.namesComp : FunType → Bool
  | .mk r ps _ _ => QualType.namesComp r || paramsNamesComp ps
  termination_by structural f => f

def paramsNamesComp : List QualType → Bool
  | [] => false
  | q :: qs => QualType.namesComp q || paramsNamesComp qs
  termination_by structural qs => qs
end

/-- `Slice.checkVaUses`'s message for a `va_arg` type naming a structure
or union. -/
def vaArgCompMsg : String :=
  "a va_arg of a type that names a structure or union (a pointer to one, say) is outside the slice: the semantics compares such a type with the argument's across translation units by layout (C.CompMatch), which is stricter than C17's compatibility (6.2.7p1, 6.7.6.2p6: a structure ending in 'char data[]' and one ending in 'char data[1]'), so a read C17 defines could be undefined; refused as a conservative test for that possible mismatch (decision 72)"

/-- A type `va_arg` reads in the slice: one `vaArgTyMsgIn?` admits, naming
no structure or union (`CType.namesComp`, decision 72: `vaArgCompMsg`). -/
def vaArgTyOk (es : Array EnumInfo) (t : CType) : Bool := (vaArgTyMsgIn? es t).isNone && !CType.namesComp t

/-- The checks of a `va_arg` node of type `ty`: its operand
(`vaArgOperandOk`) and its type (`vaArgTyMsgIn?`, then `CType.namesComp`
under its own code, `slice.va-arg-comp`), each with its own diagnostic
at the node's location. -/
def vaArgAt (cs : Array Composite) (es : Array EnumInfo) (ty : QualType) (loc : SrcPos) : ExprNode → Result
  | .vaArg e => (if !vaArgOperandOk cs e then reject "slice.expr" loc vaArgOperandMsg
      else if (Expr.vaObj? cs e).isNone then reject "slice.va-arg-list" loc vaArgListMsg else ok) ++
      (match vaArgTyMsgIn? es ty.ty with
       | some msg => reject "slice.expr" loc msg
       | none => if CType.namesComp ty.ty then reject "slice.va-arg-comp" loc vaArgCompMsg else ok)
  | _ => ok

mutual
/-- The restriction on `va_start` and `va_end` over an expression
(`root`: the whole of an expression statement), one diagnostic per
offending builtin, at the builtin's location: one other than at the
root is misplaced, and otherwise one whose operand is not of the
restricted form (`ExprNode.vaBadOperand`) is refused for it. Every
builtin inside a statement expression or a compound literal's
initialiser is misplaced, the statement expression's own statements
included (`vaStmt`); any refusal of the enclosing construct itself is
another check's, at its location. -/
def vaExpr (cs : Array Composite) (es : Array EnumInfo) (root : Bool) : Expr → Result
  | .mk node ty _ loc => vaArgAt cs es ty loc node ++ vaNode cs es root loc node

def vaNode (cs : Array Composite) (es : Array EnumInfo) (root : Bool) (loc : SrcPos) : ExprNode → Result
  | .builtin b args nm fe =>
      (if ExprNode.isVaSE (.builtin b args nm fe) && !root then reject "slice.expr" loc vaPlaceMsg
       else if ExprNode.vaBadOperand cs (.builtin b args nm fe) then reject "slice.expr" loc vaOperandMsg
       else ok) ++
      vaArgs cs es args
  | .stmtExpr _ body v => vaStmts cs es body ++ vaOpt cs es v
  | .compoundLit _ steps => vaSteps cs es steps
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .atomicFence _ | .atomicSignalFence _ | .labelAddr .. => ok
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e
  | .atomicLoad e _ _ => vaExpr cs es false e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b => vaExpr cs es false a ++ vaExpr cs es false b
  | .cond a b c | .vmPtrAdd a b c _ | .vmPtrDiff a b c | .atomicCompareExchange a b c _ _ _ _ _
  | .vmPtrCompoundAssign a b c _ => vaExpr cs es false a ++ vaExpr cs es false b ++ vaExpr cs es false c
  | .call f args _ _ => vaExpr cs es false f ++ vaArgs cs es args

def vaArgs (cs : Array Composite) (es : Array EnumInfo) : Array Expr → Result
  | ⟨xs⟩ => vaList cs es xs

def vaList (cs : Array Composite) (es : Array EnumInfo) : List Expr → Result
  | [] => ok
  | e :: xs => vaExpr cs es false e ++ vaList cs es xs

def vaOpt (cs : Array Composite) (es : Array EnumInfo) : Option Expr → Result
  | none => ok
  | some e => vaExpr cs es false e

def vaSteps (cs : Array Composite) (es : Array EnumInfo) : Array InitStep → Result
  | ⟨st⟩ => vaStepList cs es st

def vaStepList (cs : Array Composite) (es : Array EnumInfo) : List InitStep → Result
  | [] => ok
  | .store _ e :: st => vaExpr cs es false e ++ vaStepList cs es st
  | _ :: st => vaStepList cs es st

/-- `vaExpr` on every expression of a statement of a statement
expression, none of them at the root. -/
def vaStmt (cs : Array Composite) (es : Array EnumInfo) : Stmt → Result
  | .expr e => vaExpr cs es false e
  | .init _ steps => vaSteps cs es steps
  | .block _ body => vaStmts cs es body
  | .ite c t e => vaExpr cs es false c ++ vaStmt cs es t ++ vaStmt cs es e
  | .while c b | .switch c b => vaExpr cs es false c ++ vaStmt cs es b
  | .doWhile b c => vaStmt cs es b ++ vaExpr cs es false c
  | .for c st b _ => vaOpt cs es c ++ vaOpt cs es st ++ vaStmt cs es b
  | .case _ _ b | .default b | .label _ b => vaStmt cs es b
  | .ret e => vaOpt cs es e
  | .vlaBound _ e | .vlaAlloc _ e _ | .computedGoto e => vaExpr cs es false e
  | .vlaExit _ j => vaStmt cs es j
  | .asm _ outs ins => vaArgs cs es outs ++ vaArgs cs es ins
  | .goto _ | .break | .continue | .null | .vlaFree _ | .vmDecl _ | .vmStatic .. | .pragma _ => ok

def vaStmts (cs : Array Composite) (es : Array EnumInfo) : Array Stmt → Result
  | ⟨ss⟩ => vaStmtList cs es ss

def vaStmtList (cs : Array Composite) (es : Array EnumInfo) : List Stmt → Result
  | [] => ok
  | st :: ss => vaStmt cs es st ++ vaStmtList cs es ss
end

/-- The restriction on one full expression (`stmt`: an expression
statement's), `vaExpr`. -/
def checkVaFull (cs : Array Composite) (es : Array EnumInfo) (stmt : Bool) (e : Expr) : Result :=
  vaExpr cs es stmt e

mutual
/-- `g` on every full expression of the statement, told whether it is an
expression statement's (the expressions of statement expressions are
`g`'s to look into). -/
def Stmt.foldFull (g : Bool → Expr → Result) : Stmt → Result
  | .expr e => g true e
  | .init _ steps => steps.foldl (fun acc st => acc ++ match st with
      | .store _ v => g false v
      | _ => ok) ok
  | .block _ body => Stmt.arrFoldFull g body
  | .ite c t e => g false c ++ Stmt.foldFull g t ++ Stmt.foldFull g e
  | .while c b | .switch c b => g false c ++ Stmt.foldFull g b
  | .doWhile b c => Stmt.foldFull g b ++ g false c
  | .for c st b _ => (match c with | some e => g false e | none => ok) ++
      (match st with | some e => g false e | none => ok) ++ Stmt.foldFull g b
  | .case _ _ b | .default b | .label _ b | .vlaExit _ b => Stmt.foldFull g b
  | .ret e => match e with | some e => g false e | none => ok
  | .vlaBound _ e | .vlaAlloc _ e _ | .computedGoto e => g false e
  | .asm _ outs ins => outs.foldl (fun acc e => acc ++ g false e) ok ++ ins.foldl (fun acc e => acc ++ g false e) ok
  | .goto _ | .break | .continue | .null | .vlaFree _ | .vmDecl _ | .vmStatic .. | .pragma _ => ok
  termination_by structural x => x

def Stmt.arrFoldFull (g : Bool → Expr → Result) : Array Stmt → Result
  | ⟨ss⟩ => Stmt.listFoldFull g ss
  termination_by structural x => x

def Stmt.listFoldFull (g : Bool → Expr → Result) : List Stmt → Result
  | [] => ok
  | st :: ss => Stmt.foldFull g st ++ Stmt.listFoldFull g ss
  termination_by structural x => x
end

/-- `va_arg` reads the automatic object `x`, named directly
(`Expr.vaObj?`), somewhere in the statement. -/
def Stmt.vaArgReads (cs : Array Composite) (x : String) (s : Stmt) : Bool :=
  Stmt.anyNode (fun n => match n with
    | .vaArg e => Expr.vaObj? cs e == some x
    | _ => false) s

/-- Some `va_copy` in the statement copies the automatic object `y` into
the automatic object `x`, both named directly (`Expr.vaObj?`). -/
def Stmt.vaCopyInto (cs : Array Composite) (x y : String) (s : Stmt) : Bool :=
  Stmt.anyNode (fun n => match n with
    | .builtin .vaCopy ⟨[d, e]⟩ _ _ => Expr.vaObj? cs d == some x && Expr.vaObj? cs e == some y
    | _ => false) s

/-- The objects among `xs` that another function may have written: each
that escapes (`Stmt.vaEsc`), and each that a `va_copy` copies one of
these into (`Stmt.vaCopyInto`), to the fixpoint, which `xs.length`
rounds reach (each round that does not adds an object of `xs`). -/
def vaTainted (cs : Array Composite) (xs : List String) (s : Stmt) : List String :=
  (List.range xs.length).foldl (fun t _ =>
    xs.filter (fun x => t.contains x || t.any (fun y => Stmt.vaCopyInto cs x y s)))
    (xs.filter (fun x => Stmt.vaEsc cs x s))

/-- The type is a `va_list` (`__builtin_va_list`): an array of one
built-in `va_list` structure (`C.isVaListParam`, psABI §3.5.7), with any
qualifiers on the array or its element; an array of another length is
not one (`Expr.vaObj?` never names it). -/
def vaListTy (cs : Array Composite) : QualType → Bool
  | .mk (.array el (.fixed 1)) _ _ => C.isVaListParam cs (.pointer el)
  | _ => false

/-- `Slice.checkVaUses`'s message for an automatic `va_list` object
declared with an initialiser (code `slice.va-list-init`). C17 allows an
ordinary initialiser of a `va_list` object (6.7.9), but a list is fit
for `va_arg` only once `va_start` or `va_copy` initialised it
(7.16.1.1p2: `va_arg` on any other is undefined). The semantics reads a
list by its bytes (`VaListGet`) and reads a slot in an area the units do
not own without a record (`VaEnvArea`), so an initialiser can write a
list whose `reg_save_area` or `overflow_arg_area` names storage the
environment owns (`va_list ap = {{0, 48, 0, argv[0]}};`), on which a
`va_arg` whose selected load succeeds is defined where C17 makes it
undefined (decision 72). The slice refuses every such initialiser, of a
list `va_arg` reads or not: a blanket policy, simpler than tracking
where the list goes. -/
def vaListInitMsg : String :=
  "an automatic va_list object with an initialiser is outside the slice (an initialiser can write a list the semantics' va_arg accepts, though only va_start and va_copy make a list fit for va_arg, C17 7.16.1.1p2; decision 72)"

/-- The restriction on `va_start`, `va_end` and `va_copy`, and the checks
of `va_arg` (`vaArgAt`), over a definition's body (`checkVaFull`); at
its declaration, each automatic `va_list` object that `va_arg` reads
and that another function may have written: one that escapes
(`Stmt.vaEsc`) or that a `va_copy` copies such a one into
(`vaTainted`, `vaArgListMsg`); and each automatic `va_list` object
declared with an initialiser (`stmtInits`, `vaListInitMsg`). -/
def checkVaUses (p : Program) (f : FunctionDecl) : Result :=
  match f.body with
  | some b =>
      let inits := stmtInits b.body
      let tainted := vaTainted p.composites
        ((b.locals.toList.filter (fun v => vaListObjTy p.composites v.type)).map (·.name)) b.body
      Stmt.foldFull (checkVaFull p.composites p.enums) b.body ++
      b.locals.toList.foldl (fun acc v =>
        if vaListObjTy p.composites v.type && Stmt.vaArgReads p.composites v.name b.body &&
            tainted.contains v.name then
          acc ++ reject "slice.va-arg-list" v.loc vaArgListMsg
        else acc) ok ++
      b.locals.toList.foldl (fun acc v =>
        if vaListTy p.composites v.type && inits.contains v.name then
          acc ++ reject "slice.va-list-init" v.loc vaListInitMsg
        else acc) ok
  | none => ok

/-- The checks of the definitions of a unit (`checkGlobal`,
`checkFunction`, `checkCovered`, `checkVaUses`), and of the declarations of functions
with internal linkage that it uses (`C.usedSyms`, or a reference the
slice records, as of a retained static initialiser), which must be
defined (`checkStaticDecl`). Its `refs` are the symbols the unit refers
to (`checkAt`'s `used`). -/
def defsCheck (floats : Bool) (p : Program) : Result :=
  let es := p.enums
  let defs₀ : Result :=
    p.globals.toList.foldl (fun acc g => if g.status == .declaration then acc else acc ++ checkGlobal es g floats ++ checkGlobalEnumStr p.composites p.enums g) ok ++
    p.functions.toList.foldl (fun acc f =>
      if f.body.isSome || f.definition != .none then acc ++ checkFunction es f floats (retMemDefOk p f) ++ checkCovered p f ++ checkVaUses p f else acc) ok
  -- A function with internal linkage is used by the definitions' code
  -- and flattened initialisers (`C.usedSyms`), and by what the slice
  -- refers to besides: a function designator a retained typed
  -- initialiser evaluates though the flattened one drops it (`static F p
  -- = missing ? impl : 0;`, C17 6.9p3, fn-ptr F3a's seventeenth review).
  let usedAll := C.usedSyms p ++ defs₀.refs.toList
  defs₀ ++ p.functions.toList.foldl (fun acc f => acc ++ checkStaticDecl usedAll f) ok

/-- A member access of a definition's body `b` whose operand is rooted
(`rootL`) at a global whose declaration in the unit has a volatile part,
or at a parameter or automatic object of `b` with a volatile part (c-2c
and the third volatile flip, a completeness limit). A volatile object
of the slice has no member (`volObjTy`), but a member operand can reach
one through an otherwise admitted cast (`((struct S *)&x)->a`, the
cast removing `volatile` admitted as for any pointer, C17 6.3.2.3p7,
6.5.2.3p3): this root guard refuses it, for the proofs' `MemberTyped`
and `LocalMembersOK`. The diagnostic names a local by its source
spelling. -/
def volMemberRoot (p : Program) (b : FunctionBody) (e : Expr) : Result :=
  match rootL e with
  | some (.global s _) =>
    match p.globals.toList.find? (·.symbol == s) with
    | some g =>
      if VerifiedCC.C.hasVolatile g.type then
        reject "slice.volatile" e.loc s!"a member access of an object rooted at the global '{g.name}', which has a volatile part, is outside the slice"
      else ok
    | none => ok
  | some (.local x) =>
    match (b.params.toList.map (·.var) ++ b.locals.toList).find? (fun v => v.name == x && VerifiedCC.C.hasVolatile v.type) with
    | some v =>
      reject "slice.volatile" e.loc s!"a member access of an object rooted at the parameter or automatic object '{if v.source.isEmpty then v.name else v.source}', which has a volatile part, is outside the slice"
    | none => ok
  | _ => ok

/-- `volMemberRoot` at every member access of every definition's body
(`stmtMems`). -/
def checkVolMembers (p : Program) : Result :=
  p.functions.toList.foldl (fun acc f => match f.body with
    | some b => (stmtMems b.body).foldl (fun acc e => acc ++ volMemberRoot p b e) acc
    | none => acc) ok

/-- The structure is the frontend's built-in `va_list` structure by its
tag and members: `struct __va_list_tag { unsigned int gp_offset,
fp_offset; void *overflow_arg_area, *reg_save_area; }`
(`LeanCFrontend.Elab.vaListComposite`, psABI §3.5.7), by its members'
names. -/
def vaShaped (d : Composite) : Bool :=
  d.tag == some "__va_list_tag" &&
    d.members.toList.map (·.name) == [some "gp_offset", some "fp_offset", some "overflow_arg_area", some "reg_save_area"]

/-- The built-in `va_list` structure is at entry 0 of the unit's
composite table only (`vaEntry`): no other entry is shaped as it
(`vaShaped`). The frontend creates it at entry 0 before any declaration
(`LeanCFrontend.Elab.initState`); a decoded AST whose table was
renumbered could hold it elsewhere, which this refuses, so that the
index test of `vaEntry` cannot miss it while the built-in keeps its tag
and member names (the semantics, too, keys `va_list` on entry 0 and the
tag, `C.isVaListParam`, so a renamed copy elsewhere is an ordinary
structure). A structure the program declares with that reserved tag
(C17 7.1.3) and the built-in's members is refused with it, even if no
used declaration names it (a completeness limit); one with other members
is an ordinary structure. -/
def checkVaTag (p : Program) : Result :=
  p.composites.toList.zipIdx.foldl (fun acc (d, i) =>
    if !vaEntry i && vaShaped d then
      acc ++ { rejections := #[{ id := "slice.va-list-entry", message :=
        s!"entry {i} of the unit's structure and union table is shaped as the built-in 'va_list' structure (tag '__va_list_tag' and its four members), which the frontend creates at entry 0: either the program declares that reserved tag (C17 7.1.3) with those members, or the table was reordered; outside the slice (the refusal of pointers to 'va_list' objects is by entry 0)" }] }
    else acc) ok

/-- Every reason the translation unit is outside the slice: those of
the unit's globals and functions in their order, after those of its
file-scope `asm` statements and its `_Noreturn` functions
(`checkNoreturn`, which sees every function of the unit given, its
entries and `sharedFunctions`, used or not). The definitions among the
entries (`functions`) are checked whole (`defsCheck`; a body only in
`sharedFunctions` gets only `checkNoreturn`); a declaration only when the
unit refers to it (`refs` of `defsCheck`, the `used` of `checkD72`, which
the link check's twin test recomputes, `Driver.CLinkCheck.twinUnitsOK`),
and a function with internal linkage that the unit uses must be defined.
With `floats`, the floats slice (`float` and `double` and their
operations, *The floats slice behind its flag*), which is the language
the compiler accepts since #692's S3b (`check := checkAt true`). -/
def checkAt (floats : Bool) (p : Program) : Array Rejection :=
  let es := p.enums
  let tgtMsg := s!"the program was elaborated for '{p.target}', not '{targetName}'"
  -- The target, and with `floats` the floating environment's pragmas.
  let tgt : Result := if p.target == targetName then fenvPragmas floats p else
    { rejections := #[{ id := "slice.target", message := tgtMsg }] }
  let defs : Result := defsCheck floats p
  -- The references' list once, not one conversion per lookup.
  let refs := defs.refs.toList
  let used (s : String) : Bool := refs.contains s
  let decls : Result :=
    p.globals.toList.foldl (fun acc g =>
      if g.status == .declaration && used g.symbol then acc ++ checkGlobal es g floats ++ checkGlobalEnumStr p.composites p.enums g else acc) ok ++
    p.functions.toList.foldl (fun acc f =>
      if f.body.isNone && f.definition == .none && used f.symbol then acc ++ checkFunction es f floats else acc) ok
  -- File-scope `asm` statements put assembler text among the unit's
  -- symbols, which the slice does not see.
  let asms : Result := p.fileAsms.toList.foldl (fun acc a =>
    acc ++ reject "slice.asm" a.loc "a file-scope asm statement is outside the slice") ok ++
    -- `_Noreturn` on `main` and on names sharing a symbol, for every
    -- function of the unit, used or not (`checkNoreturn`).
    (p.functions.toList ++ p.sharedFunctions.toList).foldl (fun acc f => acc ++ checkNoreturn p f) ok
  -- String literals (the strings slice): the semantics gives each
  -- literal of the unit an object in the startup memory (`InitMem.strs`),
  -- which the compiler emits as a read-only global of the unit
  -- (`Compile.Lower.strGlobal`), so each must be as it emits them
  -- (`checkStrings`). `prune` keeps only the literal objects its kept
  -- definitions designate, so it removes those the frontend recorded
  -- unreferenced, of a folded `sizeof "abc"` or of brace elision. For a
  -- literal as an expression see `checkExpr` and `InSlice.strings`; one
  -- whose address a static initialiser takes is checked here too, its
  -- symbol left out of `Names.check` (`Names.isLit`). An array
  -- initialised from one references no literal object (`prune` removes
  -- any entry left unreferenced): automatic, it is a
  -- string step (`InitStep.string`); static, a `StaticInit.string` with
  -- flattened startup bytes; with a later designator overriding an
  -- element (`{ .a = "ab", .a[2] = 'x' }`), see
  -- `LeanCFrontend.Elab.ITree.setAt` and `LeanCFrontend.Elab.toSteps`
  -- (automatic) or `LeanCFrontend.Elab.toStatic` (static).
  let strs : Array Rejection := checkStrings p
  tgt.rejections ++ asms.rejections ++ defs.rejections ++ decls.rejections ++
    (checkComps p used floats).rejections ++ (strs ++ (checkD72 p used).rejections) ++
    (checkIncomplete p).rejections ++ (checkMayAlias p).rejections ++ (checkVolMembers p).rejections ++
    (checkVaTag p).rejections

/-- **The intake's decision for the language the compiler accepts**:
`checkAt` with the floats slice. This is the one place the slice's
floats flag is pinned (with `Typed.check` for the typing facts): the
compiler compiles floating code since #692's S3b
(docs/design/FLOATS.md, section 16). -/
def check (p : Program) : Array Rejection := checkAt true p

/-- The slice with or without floats, as a source predicate: `checkAt`
finds nothing. -/
def InSliceAt (floats : Bool) (p : Program) : Prop := (checkAt floats p).isEmpty = true

/-- **The first slice**, as a source predicate: `check` finds nothing.
It is the slice with floats (`InSliceAt true`), the language the
compiler accepts. -/
def InSlice (p : Program) : Prop := (check p).isEmpty = true

instance (p : Program) : Decidable (InSlice p) := inferInstanceAs (Decidable (_ = true))

/-- The string literals of a unit of the slice, with or without floats,
are as the compiler emits them (`checkAt`'s `slice.string`, `strOk`). -/
theorem InSliceAt.strings {fl : Bool} {p : Program} (h : (checkAt fl p).isEmpty = true) : stringsOk p = true := by
  cases hp : stringsOk p
  · unfold checkAt checkStrings at h
    simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
    have := congrArg Array.size (Array.isEmpty_iff.1 h)
    simp only [Array.size_append, List.size_toArray, List.length_singleton, List.length_nil] at this
    omega
  · rfl

/-- `InSliceAt.strings` for the first slice. -/
theorem InSlice.strings {p : Program} (h : InSlice p) : stringsOk p = true := InSliceAt.strings h

/-! ## Unused header definitions

A system header may define functions and objects with internal linkage:
lean-c-frontend's own `<math.h>` defines `static inline` helpers on
`float` and `double` (`__lean_cfront_fpclassifyf`, ...) for the
classification macros. A unit that includes the header but uses none of
them is otherwise in the slice. The intake therefore removes such a
definition when nothing the unit keeps refers to it (`prune`), and then
checks the rest (`check`): a use of a helper, through a macro or
directly, keeps it, and it is checked whole like any other definition.

On the ordinary source path the provenance is the frontend's: the
presumed file names of the tokens whose file is a system header by its
include context (`sysFile`, which the lexer takes from a line marker's
flag 3 only when the marker enters a file, returns to one or names
another file; `LeanCFrontend.FrontendResult.systemFiles`). The line
markers the preprocessor emits, and the presumed names they give, decide
it. A file can become a system file in several ways: it is found through
the system search path (the frontend's own, which it puts on the
`-isystem` path, the host's, and those of `C_INCLUDE_PATH`); it is a
quoted header found beside a system includer, whose status it inherits;
it is an included file (in the primary file the pragma is ignored, with
a warning) that uses `#pragma GCC system_header`, and an emitted marker
carrying flag 3 then enters or returns to it or names another presumed
file (the return from a nested include actually entered, or a change of
presumed file name), not before; or its input has a GNU marker with
flag 3, and the marker the preprocessor emits for it enters or returns
to a file or names another presumed file (a header beginning
`# 1 "h.h" 3`, whose presumed name `h.h` differs from the resolved path,
`headerIntake` in tests/lean/DriverTests.lean). An emitted marker with
neither flag 1 nor flag 2 that keeps the presumed name changes only its
tokens' flag at the lexer, though the preprocessor's updated status can
still pass to a quoted child or appear on a later return marker. The conditions are in
docs/LVCC-COMPILE.md (*The record*, the `intakeInputs` row). A frozen
unit's system files are not these. They are classified from its pinned
record's manifest (its search order and `system` flags), the recorded
inclusion searches, and the identity and read observations; a
linemarker's flag is no evidence there (docs/LVCC-COMPILE.md, *Frozen
units*, *The classification*).
The pruned unit, not the elaborated one, is the unit of the slice predicate
and the one compiled (`intake`), so the two cannot differ. Removing a
definition with internal linkage that nothing kept refers to does not
change the program's behaviour: no other unit can name it (C11 6.2.2p3),
and no kept definition does. -/

mutual
/-- The block-scope `static` objects of a variably modified type a
statement declares (`vmStatic`, whose symbol is the lifted global's),
wherever the marker is: in a nested statement, or in a statement
expression of an expression or an initialiser, as the frontend's
`LeanCFrontend.Check.vmStaticsS` finds them. `VerifiedCC.C.stmtRefs` does
not count the marker as a reference, while the frontend's checker needs
the global the marker names, so that `prune` keeps a lifted static that
only its marker mentions (`static inline int h(int n) { typedef int
Row[n]; static Row *p; return n; }` in a system header, or the same
declarations in a statement expression of `h`'s return value; C17
6.7.6.2p2 for the declaration's type and storage duration;
docs/design/VLA.md, section 3.1). -/
def stmtVmStatics : Stmt → List String
  | .expr e | .computedGoto e | .vlaBound _ e | .vlaAlloc _ e _ => exprVmStatics e
  | .init _ ⟨steps⟩ => initVmStatics steps
  | .block _ ⟨body⟩ => stmtListVmStatics body
  | .ite c t e => exprVmStatics c ++ stmtVmStatics t ++ stmtVmStatics e
  | .while c b | .switch c b | .doWhile b c => exprVmStatics c ++ stmtVmStatics b
  | .for c st b _ => optVmStatics c ++ optVmStatics st ++ stmtVmStatics b
  | .case _ _ b | .default b | .label _ b | .vlaExit _ b => stmtVmStatics b
  | .ret e => optVmStatics e
  | .vmStatic s _ => [s]
  | .goto _ | .break | .continue | .null | .vlaFree _ | .vmDecl _ | .pragma _ => []
  | .asm _ ⟨outs⟩ ⟨ins⟩ => exprListVmStatics outs ++ exprListVmStatics ins

def stmtListVmStatics : List Stmt → List String
  | [] => []
  | st :: ss => stmtVmStatics st ++ stmtListVmStatics ss

/-- The `vmStatic` markers of an expression's statement expressions
(`stmtVmStatics`). -/
def exprVmStatics : Expr → List String
  | .mk n _ _ _ => nodeVmStatics n

def nodeVmStatics : ExprNode → List String
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .labelAddr .. | .atomicFence _ | .atomicSignalFence _ => []
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e
  | .atomicLoad e _ _ => exprVmStatics e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b => exprVmStatics a ++ exprVmStatics b
  | .cond a b c | .atomicCompareExchange a b c _ _ _ _ _ | .vmPtrAdd a b c _ | .vmPtrDiff a b c
  | .vmPtrCompoundAssign a b c _ => exprVmStatics a ++ exprVmStatics b ++ exprVmStatics c
  | .call f ⟨args⟩ _ _ => exprVmStatics f ++ exprListVmStatics args
  | .builtin _ ⟨args⟩ _ _ => exprListVmStatics args
  | .compoundLit _ ⟨steps⟩ => initVmStatics steps
  | .stmtExpr _ ⟨body⟩ v => stmtListVmStatics body ++ optVmStatics v

def optVmStatics : Option Expr → List String
  | none => []
  | some e => exprVmStatics e

def exprListVmStatics : List Expr → List String
  | [] => []
  | e :: es => exprVmStatics e ++ exprListVmStatics es

def initVmStatics : List InitStep → List String
  | [] => []
  | .store _ v :: ss => exprVmStatics v ++ initVmStatics ss
  | _ :: ss => initVmStatics ss
end

/-- The global symbols a definition refers to, as for the symbols of a
linked program (`VerifiedCC.C.usedSyms`): in a function's body, and in
an object's initialiser, as addresses of its flattened form and as the
names of its typed form (`VerifiedCC.C.staticInitRefs`), so that a
definition only a typed initialiser names is kept (#922). -/
def funRefs (f : FunctionDecl) : List String :=
  match f.body with
  | some b => VerifiedCC.C.stmtRefs b.body ++ stmtVmStatics b.body
  | none => []

def globalRefs (g : GlobalVar) : List String :=
  if g.status = .declaration then [] else match g.init with
    | some i => i.flat.toList.filterMap (fun
      | .addr s _ => some s
      | _ => none) ++ VerifiedCC.C.staticInitRefs i.typed
    | none => []

mutual
/-- The string literals an expression designates (`stringLit`, the
literal's symbol in its unit's `strings`), including inside the
subexpressions, initialisers and statements of every form the frontend
has (as `VerifiedCC.C.exprRefs` for the global symbols). -/
def exprStrs : Ast.Expr → List String
  | .mk n _ _ _ => nodeStrs n

def nodeStrs : ExprNode → List String
  | .stringLit s => [s]
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .sizeofType ..
  | .alignofType .. | .atomicFence _ | .atomicSignalFence _ | .labelAddr .. => []
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e
  | .atomicLoad e _ _ => exprStrs e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
      exprStrs a ++ exprStrs b
  | .cond a b c | .vmPtrAdd a b c _ | .vmPtrDiff a b c | .atomicCompareExchange a b c _ _ _ _ _
  | .vmPtrCompoundAssign a b c _ =>
      exprStrs a ++ exprStrs b ++ exprStrs c
  | .call f args _ _ => exprStrs f ++ exprArrStrs args
  | .builtin _ args _ _ => exprArrStrs args
  | .compoundLit _ steps => stepArrStrs steps
  | .stmtExpr _ body v => stmtArrStrs body ++ optStrs v

def exprArrStrs : Array Ast.Expr → List String
  | ⟨es⟩ => exprListStrs es

def exprListStrs : List Ast.Expr → List String
  | [] => []
  | e :: es => exprStrs e ++ exprListStrs es

def optStrs : Option Ast.Expr → List String
  | none => []
  | some e => exprStrs e

def stepArrStrs : Array InitStep → List String
  | ⟨st⟩ => stepListStrs st

def stepListStrs : List InitStep → List String
  | [] => []
  | .store _ e :: st => exprStrs e ++ stepListStrs st
  | _ :: st => stepListStrs st

def stmtStrs : Stmt → List String
  | .expr e => exprStrs e
  | .init _ steps => stepArrStrs steps
  | .block _ body => stmtArrStrs body
  | .ite c t e => exprStrs c ++ stmtStrs t ++ stmtStrs e
  | .while c b | .switch c b => exprStrs c ++ stmtStrs b
  | .doWhile b c => stmtStrs b ++ exprStrs c
  | .for c st b _ => optStrs c ++ optStrs st ++ stmtStrs b
  | .case _ _ b | .default b | .label _ b => stmtStrs b
  | .ret e => optStrs e
  | .vlaBound _ e | .vlaAlloc _ e _ | .computedGoto e => exprStrs e
  | .vlaExit _ j => stmtStrs j
  | .asm _ outs ins => exprArrStrs outs ++ exprArrStrs ins
  | .goto _ | .break | .continue | .null | .vlaFree _ | .vmDecl _ | .vmStatic .. | .pragma _ => []

def stmtArrStrs : Array Stmt → List String
  | ⟨ss⟩ => stmtListStrs ss

def stmtListStrs : List Stmt → List String
  | [] => []
  | st :: ss => stmtStrs st ++ stmtListStrs ss
end

/-- The string literals of a typed static initialiser (an address
constant `"abc" + 1`, say). -/
def staticStrs : StaticInit → List String
  | .scalar e => exprStrs e
  | .array ⟨es⟩ | .struct ⟨es⟩ => staticListStrs es
  | .union _ i => staticStrs i
  | .string _ | .zero => []
where
  staticListStrs : List StaticInit → List String
    | [] => []
    | i :: is => staticStrs i ++ staticListStrs is

/-- The string literals a definition designates: in a function's body,
and in an object's initialiser (its typed form, and the flattened
addresses, `globalRefs`). -/
def funStrs (f : FunctionDecl) : List String :=
  match f.body with
  | some b => stmtStrs b.body
  | none => []

def globalStrs (g : GlobalVar) : List String :=
  globalRefs g ++ if g.status = .declaration then [] else match g.init with
    | some i => staticStrs i.typed
    | none => []

/-- The candidates of `prune`: definitions without external linkage from
a system header (`sys` holds of its file), without symbol attributes.
An attribute can make an unreferenced definition part of the program:
GCC emits a `used` one whether or not the unit refers to it (code outside
C, an `asm` statement say, may), and one in a `section` (`.init_array`,
say) is reached through the section, not a symbol. So a definition with
any symbol attribute is kept, and the slice then checks it (it refuses
the attribute, `checkAttrs`, but for a default or hidden visibility,
which makes nothing reachable and keeps such a definition only as a
conservative choice) rather than leaving it out of the object
silently (issue #132's follow-up, Codex's first and second reviews of
PR #135). The frontend refuses `constructor` and `destructor` itself,
and drops the attributes it does not keep (`retain`, `noinline`, `cold`,
...): none of them makes an unreferenced definition reachable (GCC at
`-O2` leaves such a `static inline` helper out too; `retain` only shields
a section from the linker's garbage collection, and with no `section`
the definition is reached through no name), so leaving it out is not
observable. -/
def funPrunable (sys : String → Bool) (f : FunctionDecl) : Bool :=
  f.body.isSome && f.linkage != .external && sys f.loc.file && f.attrs == {}

def globalPrunable (sys : String → Bool) (g : GlobalVar) : Bool :=
  g.status != .declaration && g.linkage != .external && sys g.loc.file && g.attrs == {}

/-- The symbols of the candidates `cs` (symbol and references) reachable
from the references `refs`. -/
def reachable (cs : List (String × List String)) (refs : List String) : List String :=
  let hit := cs.filter fun c => refs.contains c.1
  let rest := cs.filter fun c => !refs.contains c.1
  if h : hit = [] then [] else
    have : rest.length < cs.length := by
      apply List.length_filter_lt_length_iff_exists.mpr
      obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil hit h
      obtain ⟨hm, hr⟩ := List.mem_filter.mp hc
      exact ⟨c, hm, by rw [hr]; decide⟩
    hit.map (·.1) ++ reachable rest (hit.flatMap (·.2))
termination_by cs.length
decreasing_by exact this

/-- `p` without the definitions from system headers with internal (or no)
linkage and no symbol attribute (empty `SymbolAttrs`: `funPrunable`,
`globalPrunable`), that no definition it keeps refers to, directly or
through other such definitions, and without the string literals that
no definition it keeps designates (`funStrs`, `globalStrs`): those of
the removed definitions, so that an unused header helper with a literal
does not make the unit one with string literals (`slice.string`). The
other C names of a symbol (`sharedGlobals`, `sharedFunctions`, `__asm__`
labels) go with their symbol's entry: kept with it (with what an inline
body among them refers to and its literals), removed with it. -/
def prune (sys : String → Bool) (p : Program) : Program :=
  -- What a function refers to, with the bodies of the other names of its
  -- symbol (`sharedFunctions`: an inline definition's, which a call may
  -- use, C11 6.7.4p7): they go with it.
  let refsOf (f : FunctionDecl) : List String :=
    funRefs f ++ (p.sharedFunctions.toList.filter (·.symbol == f.symbol)).flatMap funRefs
  -- What an object refers to, with the symbol of the function that
  -- declares it when its initialiser takes a label's address
  -- (`GlobalVar.labelOwner`, a C name, which the frontend's checker
  -- requires of every label address, also when the folded bytes hold none,
  -- `static _Bool b = &&L;`), in `functions` or `sharedFunctions` (an
  -- inline body whose symbol another definition owns): kept with it
  -- (refused by `checkGlobal`).
  let grefsOf (g : GlobalVar) : List String :=
    globalRefs g ++ match g.labelOwner with
      | some o => ((p.functions.toList ++ p.sharedFunctions.toList).filter (·.name == o)).map (·.symbol)
      | none => []
  let roots := (p.functions.toList.filter (!funPrunable sys ·)).flatMap refsOf ++
    (p.globals.toList.filter (!globalPrunable sys ·)).flatMap grefsOf
  let cs := (p.functions.toList.filter (funPrunable sys)).map (fun f => (f.symbol, refsOf f)) ++
    (p.globals.toList.filter (globalPrunable sys)).map (fun g => (g.symbol, grefsOf g))
  let kept := reachable cs roots
  let fs := p.functions.toList.filter fun f => !funPrunable sys f || kept.contains f.symbol
  let gs := p.globals.toList.filter fun g => !globalPrunable sys g || kept.contains g.symbol
  -- The other names of a kept symbol, and only those: a removed entry's
  -- would name a symbol the unit no longer has.
  let sfs := p.sharedFunctions.toList.filter fun f => fs.any (·.symbol == f.symbol)
  let sgs := p.sharedGlobals.toList.filter fun g => gs.any (·.symbol == g.symbol)
  -- The literals a kept definition designates (not computed for a unit
  -- with none), a kept other name's inline body included; the others
  -- would be objects no code reaches.
  let strs := if p.strings.isEmpty then [] else
    fs.flatMap funStrs ++ sfs.flatMap funStrs ++ gs.flatMap globalStrs
  { p with
    functions := fs.toArray
    globals := gs.toArray
    sharedFunctions := sfs.toArray
    sharedGlobals := sgs.toArray
    strings := (p.strings.toList.filter fun d => strs.contains d.symbol).toArray }

/-- The intake of an elaborated unit whose system headers are the files of
`sys`: the unit to compile (`prune`), and why it is outside the first
slice (`check` of that same unit). The loops of `prune` and `check` over
the unit's top-level arrays run over their lists (`Array.toList`), so
that in the kernel each such fold or filter walks its list once, before
the work done for each element: the kernel has no array primitives, and
reads an array's element `i` by walking `i` cells of its list, so a fold
or filter over the array itself takes time quadratic in its length there
(issue #933: a unit that includes `<lean/lean.h>`). -/
def intake (sys : String → Bool) (p : Program) : Program × Array Rejection :=
  let q := prune sys p
  (q, check q)

end VerifiedCC.Frontend.Slice
