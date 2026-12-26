/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Compile.Error
import VerifiedCC.Compile.BitOps
import VerifiedCC.Compile.ConstCover
import VerifiedCC.Compile.Overflow
import VerifiedCC.Compile.PadMask
import VerifiedCCSpec.Frontend.Bounds
import VerifiedCCSpec.Frontend.Names
import VerifiedCCSpec.Frontend.Typed
import VerifiedCC.Frontend.CallTypeFacts
import VerifiedCCSpec.Frontend.Scoped
import VerifiedCC.IR.Lc
import VerifiedCC.Compile.LowerPos
import VerifiedCC.Compile.LowerDbg
import VerifiedCCSpec.C.Varargs
import VerifiedCC.IR.Expr.Sem
import VerifiedCCSpec.C.Step

/-!
# Lowering: the frontend's AST to `Lc`

`docs/design/COMPILER-ARCH.md`, *Lowering*. `lower` is the only pass
that may reject a unit: it first decides the source predicates
(`sourceCheck`: `Slice.check`, `Bounds.check`, `Names.check`) and returns `rejected` with every
reason; otherwise it checks `Typed` and `Scoped` (an internal error if
either fails) and succeeds on the units of `Lower.total`'s premises
(see it). It is total by structural recursion over the AST.

What it does, for each construct (the C semantics' rule it follows in
parentheses, `docs/C-SEMANTICS.md`):

* **One evaluation order.** Every full expression is evaluated left to
  right, a call's arguments before the call, which is one of the orders
  `C.Plug` permits. Each operator node of the AST becomes one instruction
  on a fresh temporary at the point the C semantics reduces it (`set` for
  the integer operators and conversions, `load` for lvalue conversion,
  `store` for the store of an assignment, `ptrAdd`, `ptrCmp`, `ptrTruth`,
  `call`), so the expression an instruction uses is always an *atom*: a
  temporary, a constant, a slot or symbol address, or null. Nodes with no
  value of their own (decays, `&`, `*`, conversions between identical
  pointer types, casts to `void`) produce no instruction.
* **Volatile accesses.** An access through a volatile-qualified lvalue
  is a volatile access, whatever object the lvalue designates
  (`C.VolStep`, `C.VolRMW`; `loadI`, `storeI`): `vload` for its lvalue
  conversion (a discarded `v;` too), `vstore` for a simple assignment,
  and for a compound assignment or `++`/`--` a `vload` and a `vstore`, in
  decision 26's order (the right operand, the read, the computation, the
  write). Only of an integer or a pointer to an object (`volOk`): a
  volatile floating, structure, union or function-pointer access, a
  floating compound assignment to a volatile lvalue, or a compound
  assignment or `++`/`--` of a volatile `_Bool`, is an internal error.
  The initialisation of a volatile scalar subobject of an automatic
  object is a `vstore` too (`initI`, `C.Step.initVol`).
* **Conversions** between integer types are `Expr.conv` (`C.convInt`),
  even between identical types, so that the lowered value is the C
  value exactly.
* **`&&`, `||`, `?:`** are `ite` on the first operand's truth value
  (`Red.logAndL`, `logOrL`, `condL`); the second operand of `&&` and `||`
  is normalised to 0 or 1 (`Red.logR`).
* **Pointer arithmetic** of a pointer and an integer is `ptrAdd` with
  the element size; the integer operand is converted to `ptrdiff_t`
  first (and negated for a subtraction). A difference of two pointers
  is `ptrDiff`, scaled by the element size, of type `ptrdiff_t`.
* **Variably modified types** (milestone 9, docs/design/VLA.md section
  4.1, PR 2a): a VLA `sizeof` is the value of its canonical size
  (`Red.vlaSizeof`); a bound, of a declarator (`vlaBound`,
  `Step.vlaBoundV`) or of a type name (`vlaBoundExpr`, `Red.vlaBoundL`),
  is an `init` of its hidden `size_t` object with the bound's value
  converted (`boundInit`), followed for a type name by the expression
  that uses it; pointer arithmetic on a pointer to a variable length
  array is `ptrAddDyn` and `ptrDiffDyn` with the element size computed
  after the operands (`Red.vmStride`, `Red.vmCompoundStride`,
  `Red.vmIncDecStride`), the index at its own type; a variably modified
  declaration that allocates nothing (`vmDecl`, `vmStatic`) is `skip`.
  The objects themselves (`vlaAlloc`, `vlaFree`, `vlaExit`) are PR 3's.
  The intake refuses all of these until 7b.
* **Loops.** `while`, `do` and `for` are `loop`s whose condition leaves
  the loop with `exit 0`; the body is a `block`, so that `continue` is
  `exit 0` from the body and `break` is `exit 1` (counted from the body's
  top level; each nested `block` or `loop` adds one).
* **`switch`** is `Lc.switch` on the promoted controlling expression's
  integer value; its body counts as a `block` for `exit`, so `break` is
  `exit 0` from its top level and `continue` one more than outside it.
  `case` and `default` labels are `Lc.case` and `Lc.dflt`, numbered with
  the other labels of the function in source order (`SCtx.lb`,
  `nlabels`), from 0, as `Lc.Func.check` requires.
* **Labels and `goto`.** A label is `Lc.label` with its number among the
  function's labels (`SCtx.lab`, `labs`); `goto` is `Lc.goto` to that
  number, with the scopes on the way to the label in the lowered body as
  its path (`setPaths`).
* **Objects.** Every parameter and block-scope object is a slot, numbered
  by its position among the function's parameters and locals (the
  frontend makes their names unique); each C block is a `scope` of its
  objects, in the order the C semantics allocates them (`AllocLocals`),
  `object true` with its declared type, which says which bits are
  `const` (`C.Block.ConstAt`).
  Initialisations are `init`s (`Mem.Initialise`, also into a `const`
  object) of the object or its element (`Step.initStore`); zero
  initialisation is `init`s of integer zeros of the element size
  (`Step.initZero`: every byte zero).
* **Symbols** are `SymRef`s with the unit's linkage (`C.declLinkage`), in
  the C semantics' order (`Lc.Unit.syms`); the frontend's flattened
  initialisers are kept (`DataItem`s).

The typing facts it relies on (operand types of each node, and that each
variable is declared) are those of `Frontend.Typed`; where one fails, it
returns an internal error, which `Lower.total` proves unreachable on
accepted units.

Owner: lane A.
-/

namespace VerifiedCC.Compile

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR

namespace Lower

/-! ### The lowering monad -/

/-- The lowering's state: the next fresh temporary, and the statements
of the full expression being lowered. -/
structure LState where
  next : Nat := 0
  out : Array Lc.Stmt := #[]

abbrev LM := StateT LState (Except CompileError)

/-- An internal error of the lowering (unreachable on accepted units). -/
def fail {α : Type} (msg : String) : LM α := throw (.internal "lower" msg)

/-- A fresh temporary of type `t`. -/
def fresh (t : Sty) : LM (Temp t) := do
  let s ← get
  set { s with next := s.next + 1 }
  pure ⟨s.next⟩

/-- Append a statement. -/
def emit (st : Lc.Stmt) : LM Unit := modify fun s => { s with out := s.out.push st }

def emitI (i : Instr) : LM Unit := emit (.instr i)

/-- Append statements, in order. -/
def emitList : List Lc.Stmt → LM Unit
  | [] => pure ()
  | st :: sts => do emit st; emitList sts

/-- A list of statements in sequence. -/
def seqList : List Lc.Stmt → Lc.Stmt
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (seqList ss)

/-- Run `x`, returning the statements it emits instead of emitting them. -/
def sub {α : Type} (x : LM α) : LM (Lc.Stmt × α) := do
  let saved := (← get).out
  modify fun s => { s with out := #[] }
  let a ← x
  let o := (← get).out
  modify fun s => { s with out := saved }
  pure (seqList o.toList, a)

/-! ### Types -/

/-- The integer width of `n` bits. -/
def bitsOf : Nat → Option Bits
  | 8 => some .b8 | 16 => some .b16 | 32 => some .b32 | 64 => some .b64
  | _ => none

/-- The scalar type of a C type: an integer type, or a pointer. A `_Bool`
is an unsigned byte holding 0 or 1: it is accessed as one (the C
semantics' `.bool` chunk reads the same byte, and is undefined where the
byte is neither, C17 6.2.6.1p5), and a conversion to it compares with 0
(`toBool`). (A target whose `_Bool` is not one byte has none.)

With `floats` (the floats slice, docs/design/FLOATS.md, *Status (floats
PR 3b-1)*), a floating type with values (`float`, `double`; `C.fltFmt`)
is `.flt` of its format. Without it, `styOf?` has no floating type, so
what needs one is an internal error of the lowering: a floating
parameter or result, a floating value (its constant, operation, load or
store). What needs only a layout lowers without it: `sizeof (double)`
(an integer constant), the slot of a `double` local, and a global, from
its flattened initial bytes (`global`), so `Lower.unit` alone lowers a
`double` global. `lower` refuses, through the intake (`Slice.check`,
`Typed.check`), every object of a floating type and every floating
value; a structure or union with a floating member is in the slice as
storage (its members are not read or written as values, and it is not
copied: `struct S { double x; } g;` lowers). The flag is the lowering's own,
until the compiler compiles floating code (it goes with 3b-2 or with
selection's step). -/
def styOf? (es : Array EnumInfo) (T : Target) (c : CType) : (floats : Bool := false) → Option Sty
  | false =>
    match c with
    | .int .bool => if (T.intLayout .bool).size = 1 then some (.int .b8 false) else none
    -- A bit-field width type (`IntKind.bits`), which the intake refuses
    -- (`Slice.intKindOk`): its width is not its size's.
    | .int (.bits ..) => none
    | .int k => (bitsOf (T.intWidth k)).map fun w => .int w (T.isSigned k)
    -- An enumerated type of the slice (docs/design/ENUMS.md E3-i): its
    -- compatible integer type's (`Slice.enumSliceKind?`, which has no
    -- `_Bool` and no bit-precise kind).
    | .enum e => (VerifiedCC.Frontend.Slice.enumSliceKind? es e).bind fun k => (bitsOf (T.intWidth k)).map fun w => .int w (T.isSigned k)
    | .pointer _ => some .ptr
    | _ => none
  | true =>
    match c with
    | .int .bool => if (T.intLayout .bool).size = 1 then some (.int .b8 false) else none
    | .int (.bits ..) => none
    | .int k => (bitsOf (T.intWidth k)).map fun w => .int w (T.isSigned k)
    | .enum e => (VerifiedCC.Frontend.Slice.enumSliceKind? es e).bind fun k => (bitsOf (T.intWidth k)).map fun w => .int w (T.isSigned k)
    | .pointer _ => some .ptr
    | .float k => (C.fltFmt T k).map .flt
    | _ => none

def styOf (es : Array EnumInfo) (T : Target) (q : QualType) (floats : Bool := false) : LM Sty :=
  match styOf? es T q.ty floats with
  | some t => pure t
  | none => fail "a type outside the lowering's scalar types"

/-- The result type of a function type (`none` for `void`). -/
def retOf (es : Array EnumInfo) (T : Target) (q : QualType) (floats : Bool := false) : LM (Option Sty) :=
  match q.ty with
  | .void => pure none
  | _ => some <$> styOf es T q floats

/-- A pointer to a function type, which C accesses at its own chunk
(`C.Chunk.fnPtr`) and reads from the ABI as the function exposed at the
address if there is one (`C.OfAbi.funPtr`), where a pointer to an
object type or to `void` is read as by an integer-to-pointer conversion. Its IR type is `ptr` as for any
pointer; its loads and its values from the environment are marked
(`LoadKind.fnPtr`, `Sig.fnParams`, `Sig.fnRet`). -/
def isFnPtr : CType → Bool
  | .pointer (.mk (.function _) _ _) => true
  | _ => false

/-- The marks of a parameter list (`Sig.fnParams`): which parameters
are pointers to functions (`isFnPtr`). -/
def fnMarks (ps : List QualType) : List Bool := ps.map fun q => isFnPtr q.ty

/-- The lowered type of a parameter or result: `styOf?`'s, an
enumerated type's its compatible integer type's (docs/design/ENUMS.md
E3-ii; the psABI passes and returns it as that type, §3.2.3). -/
def sigStyOf? (es : Array EnumInfo) (T : Target) (c : CType) (floats : Bool := false) : Option Sty :=
  styOf? es T c floats

/-- The signature of a function type, with its pointers to functions
marked (`Sig.fnParams`, `Sig.fnRet`). -/
def sigOf? (es : Array EnumInfo) (T : Target) (f : FunType) (floats : Bool := false) : Option Sig := do
  let ps ← f.params.mapM fun q => sigStyOf? es T q.ty floats
  let fns := fnMarks f.params
  match f.ret.ty with
  | .void => pure { params := ps, ret := none, fnParams := fns }
  | t => pure { params := ps, ret := some (← sigStyOf? es T t floats), fnParams := fns, fnRet := isFnPtr t }

/-- The C types of a call's trailing arguments through the function type
`fty`, past its named parameters, for a variadic prototype `fty`
(`Sig.vaTys`): what `C.CallStep.internalVa` records for each variadic
argument (`C.vaArgsOf`); none for any other type (a call through it
enters no variadic definition: the types would not be compatible, C17
6.7.6.3p15). -/
def vaTysOf (fty : FunType) (args : Array Expr) : List CType :=
  if fty.prototyped && fty.variadic then (args.toList.drop fty.params.length).map (·.ty.ty) else []

/-- A call through the function type `fty` is through a variadic
prototype (`Sig.va`). -/
def vaCallOf (fty : FunType) : Bool := fty.prototyped && fty.variadic

/-- A definition's variadic record (`Lc.Func.va`): for a variadic one,
the initial `gp_offset`, `fp_offset` and overflow offset past its named
parameters, as `C.CallStep.internalVa` computes them (`C.vaFixed` at the
lowering's target `T` and the types they are passed at, `Param.incoming`,
an enumerated one of the unit's enum table `es` at its compatible integer
type, `C.vaTy`); `none` for any other; an internal error for a variadic
one with a named parameter of no class at `T` (`C.vaClass`). -/
def vaOf (T : Target) (es : Array EnumInfo) (f : FunctionDecl) (body : FunctionBody) :
    Except CompileError (Option (Nat × Nat × Nat)) :=
  if f.type.variadic then
    match C.vaFixed T 0 C.vaGpEnd 0 (body.params.toList.map (C.vaTy es ·.incoming.ty.nonAtomic)) with
    | some r => pure (some r)
    | none => .error (.internal "lower" s!"the variadic function '{f.name}' has a named parameter the variadic classifier does not support")
  else pure none

def sigOf (es : Array EnumInfo) (T : Target) (f : FunType) (floats : Bool := false) : LM Sig :=
  match sigOf? es T f floats with
  | some s => pure s
  | none => fail "a function type outside the lowering's scalar types"

/-- How a read through an lvalue of type `q` reads (`Instr.load`,
`LoadKind`): a read that may pick an indeterminate byte (`LoadKind.char`,
`C.Mem.LoadV`: its chunk picks, `C.Chunk.picks`, a one-byte
integer's, which a `_Bool`'s is not, or a wide one, `C.Chunk.wide`),
a read of a pointer to a function type (its chunk is `C.Chunk.fnPtr`,
which the IR type `ptr` does not give), or a plain read. -/
def readKind (T : Target) (es : Array EnumInfo) (q : QualType) : LoadKind :=
  match C.accessOf T es q with
  | some (.fnPtr, _) => .fnPtr
  | some (c, _) => if c.picks then .char else .plain
  | none => .plain

/-- `readKind` never gives `entry`, which the lowering gives only where
its context's entry-read test approves the read (`convKind`): in the
function context `funcScalar` and `funcMem` install (`entryAtOf body`),
the entry reads of volatile parameters. -/
theorem readKind_ne_entry (T : Target) (es : Array EnumInfo) (q : QualType) : readKind T es q ≠ .entry := by
  unfold readKind; split
  · nofun
  · split <;> nofun
  · nofun

/-- The alignment of an access through an lvalue of type `q`
(`C.accessOf`). -/
def alignOfQ (T : Target) (es : Array EnumInfo) (q : QualType) : LM Nat :=
  match C.alignOf T es q.ty with
  | some a => pure a
  | none => fail "an access of a type with no alignment"

-- Volatile part (c), c-2a-iii: an access through a volatile-qualified
-- lvalue is a volatile access, whatever object it designates (C17
-- 5.1.2.3p6, 6.7.3p7; `C.VolStep` keys on the lvalue's type).

/-- Whether a volatile access of IR type `t`, read as `k`, is one the
lowering makes: an integer or a pointer to an object. A floating one is
refused (#1004 is undecided), and so is one of a pointer to a function
(its chunk, `C.Chunk.fnPtr`, is not the IR type's). The kind `entry` is
refused too: it marks an ordinary `load` only (`IR.LoadOk`), and a
`vload` of kind `entry` has no step (`IR.VolInstrStep.load`), so
`loadI` never emits one. -/
def volOk : Sty → LoadKind → Bool
  | .flt _, _ => false
  | _, .fnPtr => false
  | _, .entry => false
  | _, _ => true

/-- A `va_arg` type the lowering reads with one `vaArg`: a promoted
type of one eightbyte (`int`, `long`, `long long`, their unsigned types,
a pointer) or `double`, whose C chunk is the IR type's (`aChunk`); not
`_Bool`, `char`, `short` or `float`, which no argument has after the
default argument promotions and whose chunks differ. -/
def vaArgTyOk : CType → Bool
  | .int .int | .int .uint | .int .long | .int .ulong | .int .llong | .int .ullong | .pointer _
  | .float .double => true
  | _ => false

/-- The read `x := *a`, read as `k`: `vload` through a volatile lvalue
(`vol`; `C.VolStep.load`), else `load`. -/
def ldInstr {t : Sty} (x : Temp t) (a : Expr .ptr) (al : Nat) (k : LoadKind) (vol : Bool) : Instr :=
  if vol then .vload x a al k else .load x a al k

/-- The store `*a := v`: `vstore` through a volatile lvalue (`vol`;
`C.VolStep.store`), else `store`. -/
def stInstr {t : Sty} (a : Expr .ptr) (v : Expr t) (al : Nat) (vol : Bool) : Instr :=
  if vol then .vstore a v al else .store a v al

/-- A `_Bool` type. -/
def isBoolQ (q : QualType) : Bool :=
  match q.ty with
  | .int .bool => true
  | _ => false

/-- The read `x := *a` through an lvalue of type `q`, read as `k`
(`ldInstr`), refused if volatile outside `volOk`. The read of a
read-modify-write (`rmw`) is also refused through a volatile `_Bool`:
the integer read-modify-writes convert back by narrowing, not by
`toBool` (the slice keeps `_Bool` out of them, `Slice.notBoolTy`). -/
def loadI {t : Sty} (x : Temp t) (a : Expr .ptr) (al : Nat) (k : LoadKind) (q : QualType)
    (rmw : Bool := false) : LM Unit :=
  if q.quals.volatile && !volOk t k then fail "a volatile access outside the lowering's scalar types"
  else if q.quals.volatile && rmw && isBoolQ q then
    fail "a volatile read-modify-write of a _Bool"
  else emitI (ldInstr x a al k q.quals.volatile)

/-- The store `*a := v` through an lvalue of type `q` (`stInstr`),
refused if volatile outside `volOk`. -/
def storeI {t : Sty} (T : Target) (es : Array EnumInfo) (a : Expr .ptr) (v : Expr t) (al : Nat) (q : QualType) : LM Unit :=
  if q.quals.volatile && !volOk t (readKind T es q) then fail "a volatile access outside the lowering's scalar types"
  else emitI (stInstr a v al q.quals.volatile)

/-- The initialisation `*a := v` of (a scalar subobject of) an automatic
object (C17 6.7.9p11): `vstore` into a volatile subobject (`vol`;
`C.Step.initVol`, a volatile write with its event: the profile's
C17 6.7.3p8 choice that it is an access, evaluated as 5.1.2.3p6
requires), else `init` (`C.Step.initV`). The `vstore` checks
writability (`Mem.Store`, where `init` makes `Mem.Initialise`), so it
is wrong for a `const volatile` object, which C17 lets be initialised;
for a type `volOk` admits (`const volatile int x = 3`) the lowering emits
it regardless (`initI` refuses the others, `const volatile double`
among them), and only the intake's refusal
of `const volatile` automatic objects (`Slice.checkLocal`, and R2 of the
third flip, docs/design/VOLATILE.md) keeps such an object from reaching
it. -/
def initInstr {t : Sty} (a : Expr .ptr) (v : Expr t) (al : Nat) (vol : Bool) : Instr :=
  if vol then .vstore a v al else .init a v al

/-- The initialisation `*a := v` of a subobject of type `q`
(`initInstr`), refused if volatile outside `volOk`, as `storeI`. -/
def initI {t : Sty} (T : Target) (es : Array EnumInfo) (a : Expr .ptr) (v : Expr t) (al : Nat) (q : QualType) : LM Unit :=
  if q.quals.volatile && !volOk t (readKind T es q) then fail "a volatile initialisation outside the lowering's scalar types"
  else emitI (initInstr a v al q.quals.volatile)

-- Milestone 9 (docs/design/ATOMICS.md, PR A5-1): the atomic operations.

/-- The access of an atomic operation on an object designated through an
lvalue of type `q` that the lowering makes: its IR type `t`, its
alignment `al` and how it is read (`readKind`, `Instr.aload`'s kind, in
this order: an object of a pointer to a function as `fnPtr`, another
whose chunk picks as `char`, a `_Bool` as `plain`), with `q` not
volatile-qualified (a volatile
atomic access is outside the lowering, docs/design/ATOMICS.md, 1.4's
N1), lock-free on the target (`C.atomicAccessOf`: C has no atomic
operation on another, the frontend calls `libatomic`), of an integer or
pointer type (`styOf?` of its non-atomic type; a floating atomic access
is outside the lowering). -/
def atomAcc (T : Target) (es : Array EnumInfo) (q : QualType) (floats : Bool := false) : Option (Sty × Nat × LoadKind) :=
  if q.quals.volatile then none else
  match C.atomicAccessOf T es q, styOf? es T q.ty.nonAtomic floats with
  | some (_, al), some (.int w s) => some (.int w s, al, readKind T es q)
  | some (_, al), some .ptr => some (.ptr, al, readKind T es q)
  | _, _ => none

/-- The locked read-modify-write of a compound assignment's or fetch's
operator (docs/design/CONCURRENCY.md 7.1): `+ - & | ^`. The others
(`* / %`, shifts) need the `cmpxchg` loop (PR A7). -/
def armwOf : ArithOp → Option ARmwOp
  | .add => some .add | .sub => some .sub | .bitAnd => some .and | .bitOr => some .or | .bitXor => some .xor
  | _ => none

/-- The value of an atomic store (`C.storeResult`): none for the
functions and builtins, whose type is `void`, the stored value `v` for an
assignment. -/
def storeRes (ty : QualType) (v : AExpr) : Option AExpr :=
  match ty.ty with
  | .void => none
  | _ => some v

/-- An expression of type `t`. -/
def asTy (t : Sty) (e : AExpr) : LM (Expr t) :=
  if h : e.1 = t then pure (h ▸ e.2) else fail "an operand of an unexpected type"

/-- An integer expression. -/
def asInt (e : AExpr) : LM ((w : Bits) × (s : Bool) × Expr (.int w s)) :=
  match e with
  | ⟨.int w s, x⟩ => pure ⟨w, s, x⟩
  | _ => fail "an integer operand expected"

/-- The value of an expression that must have one. -/
def needVal : Option AExpr → LM AExpr
  | some e => pure e
  | none => fail "a void expression used as a value"

/-- The integer constant `v` of type `.int w s`. -/
def constOf (w : Bits) (s : Bool) (v : Int) : Expr (.int w s) := .const (BitVec.ofInt w.n v)

/-- The truth value of a scalar as an integer to branch on: an integer
itself, a pointer through `ptrTruth` (`C.truth`); with `floats`, a
floating value through `ftruth` (`C.fltTruth`), no code. -/
def condOf (v : AExpr) : (floats : Bool := false) → LM ((w : Bits) × (s : Bool) × Expr (.int w s))
  | false =>
    match v with
    | ⟨.int w s, x⟩ => pure ⟨w, s, x⟩
    | ⟨.ptr, p⟩ => do
      let t ← fresh .cint
      emitI (.ptrTruth t p)
      pure ⟨.b32, true, .temp t⟩
    | ⟨.flt _, _⟩ => fail "a floating condition"
  | true =>
    match v with
    | ⟨.int w s, x⟩ => pure ⟨w, s, x⟩
    | ⟨.ptr, p⟩ => do
      let t ← fresh .cint
      emitI (.ptrTruth t p)
      pure ⟨.b32, true, .temp t⟩
    | ⟨.flt _, x⟩ => pure ⟨.b32, true, .ftruth x⟩

/-- `x := (v != 0)`, 1 or 0 (`Red.logR`); with `floats`, `ftruth` of a
floating value. -/
def truthInto (x : Temp .cint) (v : AExpr) : (floats : Bool := false) → LM Unit
  | false =>
    match v with
    | ⟨.int _ _, e⟩ => emitI (.set x (.cmp .ne e (constOf _ _ 0)))
    | ⟨.ptr, p⟩ => emitI (.ptrTruth x p)
    | ⟨.flt _, _⟩ => fail "a floating truth value"
  | true =>
    match v with
    | ⟨.int _ _, e⟩ => emitI (.set x (.cmp .ne e (constOf _ _ 0)))
    | ⟨.ptr, p⟩ => emitI (.ptrTruth x p)
    | ⟨.flt _, e⟩ => emitI (.set x (.ftruth e))

/-- The binary operator of an `ArithOp` that is not a shift. -/
def binOf : ArithOp → Option IntBin
  | .add => some .add | .sub => some .sub | .mul => some .mul | .div => some .div | .rem => some .rem
  | .bitAnd => some .and | .bitOr => some .or | .bitXor => some .xor
  | .shl | .shr => none

/-- The shift of an `ArithOp`. -/
def shiftOf : ArithOp → Option Shift
  | .shl => some .shl | .shr => some .shr
  | _ => none

/-- The comparison of a `CmpOp`. -/
def cmpOf : CmpOp → Cmp
  | .eq => .eq | .ne => .ne | .lt => .lt | .le => .le | .gt => .gt | .ge => .ge

/-- `a op b` at the type of `a` (`C.intArith`). -/
def arithExpr (op : ArithOp) (a : AExpr) (b : AExpr) : LM AExpr := do
  let ⟨w, s, ea⟩ ← asInt a
  match shiftOf op with
  | some sh =>
    let ⟨_, _, eb⟩ ← asInt b
    pure ⟨.int w s, .shift sh ea eb⟩
  | none =>
    match binOf op with
    | some o => pure ⟨.int w s, .bin o ea (← asTy (.int w s) b)⟩
    | none => fail "an unknown arithmetic operator"

/-- The arithmetic of an `ArithKind` matches the operands' type. -/
def checkKind (T : Target) (k : ArithKind) (t : Sty) : LM Unit :=
  match k, t with
  | .signed n, .int w true => if w.n = n then pure () else fail "an arithmetic kind of another width"
  | .unsigned n, .int w false => if w.n = n then pure () else fail "an arithmetic kind of another width"
  | _, _ => let _ := T; fail "an arithmetic kind that does not match its operands"

/-- `x := e` into a fresh temporary; the temporary. -/
def setFresh (e : AExpr) : LM AExpr := do
  let x ← fresh e.1
  emitI (.set x e.2)
  pure ⟨e.1, .temp x⟩

/-- `x := conv v` to type `t`, a fresh temporary of type `t`. -/
def convFresh (t : Sty) (v : AExpr) : LM AExpr := do
  let ⟨_, _, e⟩ ← asInt v
  match t with
  | .int w' s' => setFresh ⟨.int w' s', .conv e⟩
  | .ptr => fail "an integer conversion to a pointer type"
  | .flt _ => fail "an integer conversion to a floating type"

/-! #### The floats slice (with `floats`) -/

/-- The floating instruction of an `ArithOp` (`C.fltBinOp`). -/
def fbinOf : ArithOp → Option FBin
  | .add => some .add | .sub => some .sub | .mul => some .mul | .div => some .div
  | _ => none

/-- The floating arithmetic of an `ArithKind` is in format `f`
(`C.arithFltOf`). -/
def checkFltKind (T : Target) (k : ArithKind) (f : C.FFmt) : LM Unit :=
  if C.arithFltOf T k = some f then pure () else fail "a floating arithmetic kind of another format"

/-- A conversion involving a floating type, into a fresh temporary of
type `t` (`C.Conv.intToFlt`, `fltToInt`, `fltToFlt`): an integer to a
floating type is `itof`, a floating value to an integer type (never
`_Bool`, whose conversion is `toBool`: the caller checks it) is `ftoi`,
both pure; one between floating formats is the instruction `fconv`, even
to the same format (`C.FltConv`). -/
def fltConvFresh (t : Sty) (v : AExpr) : LM AExpr :=
  match v, t with
  | ⟨.int _ _, x⟩, .flt f => setFresh ⟨.flt f, .itof x⟩
  | ⟨.flt _, x⟩, .int w s => setFresh ⟨.int w s, .ftoi x⟩
  | ⟨.flt _, x⟩, .flt f' => do
    let y ← fresh (.flt f')
    emitI (.fconv y x)
    pure ⟨.flt f', .temp y⟩
  | _, _ => fail "a floating conversion between unexpected types"

/-- `1.0` in the format (`C.fltOne`), the operand of a floating `++` or
`--`. -/
def fltOneE : (f : C.FFmt) → Expr (.flt f)
  | .f32 => .fconst 0x3F800000
  | .f64 => .fconst 0x3FF0000000000000

/-- `o`, or `-o` in a fresh temporary for a subtraction. -/
def negIf (o : Temp .offset) : Bool → LM (Temp .offset)
  | false => pure o
  | true => do
    let o' ← fresh .offset
    emitI (.set o' (.un .neg (.temp o)))
    pure o'

/-- `p + k * scale` (or `p - k * scale`) into a fresh temporary. -/
def ptrAddFresh (p : Expr .ptr) (k : AExpr) (scale : Nat) (sub : Bool) : LM (Expr .ptr) := do
  let ⟨_, _, ek⟩ ← asInt k
  let o ← fresh .offset
  emitI (.set o (.conv ek))
  let o' ← negIf o sub
  let x ← fresh .ptr
  emitI (.ptrAdd x p (.temp o') scale none)
  pure (.temp x)

/-- The initialisation of the hidden `size_t` bound object `x` with the
bound's value `e`, converted (`C.Step.vlaBoundV`, `C.Red.vlaBoundL`:
`Mem.Initialise` of `convInt` at the object's type, which `Typed`'s `vla`
facts ask to be `size_t`, `Typed.qIsSizeT`). The hidden object is the
model's record of the size C17 6.7.6.2p5 evaluates, and those two rules
initialise it: an `init`, not a `store`. -/
def boundInit (slotOf : String → Option SlotId) (T : Target) (es : Array EnumInfo) (x : String)
    {w : Bits} {s : Bool} (e : Expr (.int w s)) : LM Unit :=
  match slotOf x with
  | none => fail s!"the bound object '{x}' is not an object of the function"
  | some sl =>
    match C.alignOf T es (.int T.sizeT) with
    | some al => emitI (.init (.slot sl) (.conv e : Expr .size) al)
    | none => fail "a size_t with no alignment"

/-- The address `off` bytes into the object at `base`: `base` itself, or
a fresh temporary. -/
def offsetAddr (base : Expr .ptr) (off : Nat) : LM (Expr .ptr) :=
  if off = 0 then pure base else do
    let x ← fresh .ptr
    emitI (.ptrAdd x base (constOf .b64 true off) 1 none)
    pure (Expr.temp x)

/-- The `whole` hint of a member's address in structure or union `c` of
the table `cs` (`Instr.ptrAdd`): its size, if it is complete and
positive. -/
def memberWhole (cs : Array Ast.Composite) (c : Nat) : Option Nat :=
  (C.compSize cs c).filter (0 < ·)

/-! ### Expressions -/

/-- **What the lowering of a function reads from its unit**: the tables
of structures and unions, of enumerations and of string literals, and
each name's linkage (`C.declLinkage`). Nothing else of the unit (its
globals' definition status, initialisers or common flag, say) reaches a
lowered function, so units with one view lower each function alike
(`Program.view`): a rewrite of a unit's globals that keeps each name's
`C.declLinkage` (its first entry's linkage; keeping every entry's name
and linkage in place does) keeps its functions' lowerings, by
`congrArg`. -/
structure UnitView where
  composites : Array Composite
  enums : Array EnumInfo
  strings : Array StringData
  linkage : String → Option Linkage

instance : Inhabited UnitView := ⟨{ composites := #[], enums := #[], strings := #[], linkage := fun _ => none }⟩

/-- The view of a unit that its functions' lowering reads (`UnitView`). -/
def _root_.LeanCFrontend.Ast.Program.view (P : Program) : UnitView :=
  { composites := P.composites, enums := P.enums, strings := P.strings, linkage := C.declLinkage P }

@[simp] theorem _root_.LeanCFrontend.Ast.Program.view_composites (P : Program) : P.view.composites = P.composites := rfl
@[simp] theorem _root_.LeanCFrontend.Ast.Program.view_enums (P : Program) : P.view.enums = P.enums := rfl
@[simp] theorem _root_.LeanCFrontend.Ast.Program.view_strings (P : Program) : P.view.strings = P.strings := rfl
@[simp] theorem _root_.LeanCFrontend.Ast.Program.view_linkage (P : Program) : P.view.linkage = C.declLinkage P := rfl

/-- What lowering an expression needs: the target, the view of the unit
(its tables and its symbols' linkage, `UnitView`) and the function's
objects, as slots. -/
structure ECtx where
  T : Target
  P : UnitView
  /-- The slot of each automatic object, by the frontend's unique name. -/
  slotOf : String → Option SlotId
  /-- The number of each label of the function (`labs`, in source order
  among the labels, `case` and `default` labels of the function body). -/
  lab : String → Option Nat := fun _ => none
  /-- The entry-read test `convKind` consults, a supplied predicate (by
  default always `false`). `funcScalar` and `funcMem` set it to
  `entryAtOf body`: `x` is a volatile parameter of the function and `t`
  its type with `volatile` removed, `C.EntryRead`'s shape (`convKind`
  also asks the entry-only marker). -/
  entryAt : String → QualType → Bool := fun _ _ => false

/-- **The entry-read test of a function's parameters** (`ECtx.entryAt`):
`x` names a volatile parameter of `body` and `t` is its type with
`volatile` removed, the type `C.paramRead` reads it through (the shape
`C.EntryRead` recognises). -/
def entryAtOf (body : FunctionBody) (x : String) (t : QualType) : Bool :=
  body.params.toList.any fun p => p.var.name == x && p.var.type.quals.volatile &&
    t == .mk p.var.type.ty { p.var.type.quals with volatile := false } p.var.type.written

/-- **How an lvalue conversion of `e` reads** (`Instr.load`), `cst` the
conversion's `fromCast` flag: an `entry` read (`LoadKind.entry`) when
the conversion carries the entry-only marker (`cst`, `C.paramRead`'s)
and `e` is a local variable read at a non-volatile type that
`X.entryAt` approves, else `readKind` of its type. In the function
context (`entryAtOf body`) that is `C.EntryRead`, the read `C.volEntry`
makes of a volatile parameter's bound value (`C.paramRead`: the
parameter by name, through its type with `volatile` removed, marked):
`convKind_entry_iff`, at an `AtomR` of the activation, is the
classification. A source read is never one: the frontend never marks an
lvalue conversion (`CastFlagOK`) and `Typed.func` refuses a body with
the marker (`Typed.entryMark`). The shape is still tested, so the
classification needs no invariant that marked reads have it. The
simulation of the `entry` load (`head_load`) further needs the
parameter's type to be an integer other than `_Bool`
(`NodeEnv.volParam`, from `ObjsVolOK`), and the proof assumes that
domain: a `volatile _Bool` parameter's entry read is a `C.EntryRead`,
but the model's x86-64 `_Bool` chunk refuses a byte (such as 2) that the
lowered integer read decodes (a trap representation, C17 6.2.6.1p5). -/
def convKind (X : ECtx) (e : Ast.Expr) (cst : Bool) : LoadKind :=
  match e with
  | .mk (.var (.local x)) t _ _ => if cst && !t.quals.volatile && X.entryAt x t then .entry else readKind X.T X.P.enums t
  | _ => readKind X.T X.P.enums e.ty

/-- A volatile lvalue's conversion reads by `readKind` (`convKind`'s
`entry` reads are through non-volatile lvalues). -/
theorem convKind_of_vol (X : ECtx) {e : Ast.Expr} (cst : Bool) (h : e.ty.quals.volatile = true) :
    convKind X e cst = readKind X.T X.P.enums e.ty := by
  unfold convKind; split
  · simp_all [Ast.Expr.ty]
  · rfl

/-- An `entry` read is of a variable (`convKind`'s shape). -/
theorem convKind_entry_local {X : ECtx} {e : Ast.Expr} {cst : Bool} (h : convKind X e cst = .entry) :
    ∃ x t c l, e = .mk (.var (.local x)) t c l := by
  unfold convKind at h; split at h
  · exact ⟨_, _, _, _, rfl⟩
  · exact absurd h (readKind_ne_entry _ _ _)

/-- An `entry` read carries the entry-only marker (`convKind`'s `cst`). -/
theorem convKind_entry_marked {X : ECtx} {e : Ast.Expr} {cst : Bool} (h : convKind X e cst = .entry) :
    cst = true := by
  unfold convKind at h; split at h
  · split at h
    · rename_i hc; simp only [Bool.and_eq_true] at hc; exact hc.1.1
    · exact absurd h (readKind_ne_entry _ _ _)
  · exact absurd h (readKind_ne_entry _ _ _)

/-- `convKind` is `entry` or `readKind`. -/
theorem convKind_cases (X : ECtx) (e : Ast.Expr) (cst : Bool) :
    convKind X e cst = .entry ∨ convKind X e cst = readKind X.T X.P.enums e.ty := by
  unfold convKind; split
  · split
    · exact .inl rfl
    · exact .inr rfl
  · exact .inr rfl

/-- The reference to global `s` of the unit, with its linkage. -/
def symRef (X : ECtx) (s : String) : LM SymRef :=
  match X.P.linkage s with
  | some l => pure ⟨s, l != .external⟩
  | none => fail s!"the symbol '{s}' is not declared"

-- docs/design/BITFIELDS.md, BF-4a: the bit-field accesses.

/-- The expression is a bit-field designator (`.bitField`), whose load,
assignment, compound assignment and `++`/`--` the lowering takes by its
own branches (`rvalueNode`); every other lvalue goes through `lvalue`,
which has no rule for a bit-field (it has no address, C17 6.5.3.2p1). -/
def isBfDesig : Ast.Expr → Bool
  | .mk (.bitField ..) _ _ _ => true
  | _ => false

/-- The access to the bit-field member `i` of the structure or union
`c` that the lowering makes, through a designator of type `bty` of a
structure or union lvalue whose type is volatile or not (`xvol`): the
layout of member `i` and the structure's size (`C.BFAt`'s `memberOf`
and `compSize`), and the IR integer type of `bty`, which then holds
every value of the field (a positive width at most the type's, signed
as the type is: `Sty.IntFits`, `InstrStep.bfload`'s premise), and the
field's bytes within the structure's (`IR.BFOk`). That `bty` is the
member's declared type is not checked here: the frontend gives the
designator that type, and `Typed.bfMemberOk` asks it. Not through a
volatile designator or of a volatile object (`bty`'s and `xvol`'s
qualifiers): the C rules (`Red.bfLoad`, `bfAssign`, `bfCompound`,
`bfIncDec`) ask a non-volatile field. -/
def bfAcc (T : Target) (es : Array EnumInfo) (cs : Array Ast.Composite) (c i : Nat) (bty : QualType)
    (xvol : Bool) (floats : Bool := false) : Option (Ast.BitFieldLayout × Nat × Bits × Bool) :=
  if bty.quals.volatile || xvol then none else
  match C.memberOf cs c i, C.compSize cs c, styOf? es T bty.ty floats with
  | some mb, some sz, some (.int w s) =>
    match mb.bitField with
    | some bf =>
      if 0 < bf.width ∧ bf.width ≤ w.n ∧ bf.signed = s ∧ C.bfCoverOff bf + C.bfCoverLen bf ≤ sz then
        some (bf, sz, w, s)
      else none
    | none => none
  | _, _, _ => none

/-- `x := p->f` (`Red.bfLoad`), at the field's declared type: a fresh
temporary, its value. -/
def bfLoadI (a : Expr .ptr) (bf : Ast.BitFieldLayout) (sz : Nat) (w : Bits) (s : Bool) : LM AExpr := do
  let x ← fresh (.int w s)
  emitI (.bfload x a bf sz)
  pure ⟨.int w s, .temp x⟩

/-- `p->f := v` (`Red.bfAssign`, `bfAssignIndet`), its value read back
from the field after the store. C's value of a store to a bit-field is
the field's value after it: `bfWrap` of the stored value, or `.undef`
where the stored value is indeterminate (`Red.bfAssignIndet`). The
read-back (`Mem.BFRead` of what `Mem.BFWrite` wrote) gives `bfWrap` of
a defined value, and for an indeterminate one the defined value of the
bits the store chose, which refines C's `.undef`; computing the wrap
from `v` instead would be an operator on an indeterminate operand,
which `Lc` leaves undefined. -/
def bfStoreI {w : Bits} {s : Bool} (a : Expr .ptr) (v : Expr (.int w s)) (bf : Ast.BitFieldLayout) (sz : Nat) :
    LM AExpr := do
  emitI (.bfstore a v bf sz false)
  bfLoadI a bf sz w s

/-- A compound assignment to a bit-field (`Red.bfCompound`), after its
operands: the field read (the one read the operation uses), converted
to the computation type `tc`, the operation, converted back and stored,
as `compoundAssign`; its value read back after the store (`bfStoreI`). An integer computation type only: a floating one
(`Red.bfFCompound`) is outside the lowering (BF-7). -/
def bfCompoundI (T : Target) (a : Expr .ptr) (bf : Ast.BitFieldLayout) (sz : Nat) (w : Bits) (s : Bool)
    (op : ArithOp) (k : ArithKind) (tc : Sty) (vr : AExpr) : LM AExpr := do
  match tc with
  | .int _ _ =>
    let x ← bfLoadI a bf sz w s
    let y ← convFresh tc x
    checkKind T k tc
    let z ← setFresh (← arithExpr op y vr)
    let z' ← convFresh (.int w s) z
    bfStoreI a (← asTy (.int w s) z') bf sz
  | _ => fail "a compound assignment to a bit-field in a floating type"

/-- `++`/`--` of a bit-field (`Red.bfIncDec`): the field read (the
read the operation uses), converted to the computation type `tc`,
`± 1`, converted back and stored, as `incDec`, then read back after the
store (`bfStoreI`); a prefix operator's value is the read-back, a
postfix one's the value read first. -/
def bfIncDecI (T : Target) (a : Expr .ptr) (bf : Ast.BitFieldLayout) (sz : Nat) (w : Bits) (s : Bool)
    (pre inc : Bool) (k : ArithKind) (tc : Sty) : LM AExpr := do
  match tc with
  | .int wc sc =>
    let x ← bfLoadI a bf sz w s
    let y ← convFresh (.int wc sc) x
    checkKind T k (.int wc sc)
    let ⟨w', s', ey⟩ ← asInt y
    let r ← setFresh ⟨.int w' s', .bin (if inc then .add else .sub) ey (constOf w' s' 1)⟩
    let r' ← convFresh (.int w s) r
    let n ← bfStoreI a (← asTy (.int w s) r') bf sz
    pure (if pre then n else x)
  | _ => fail "an increment of a bit-field in a floating type"

mutual
/-- Lower an expression as a value: emit its instructions, in the chosen
order, and return its value as an atom (`none` for `void`). With
`floats`, also the floats slice's constructs (`styOf?`): floating
constants (`fconst`), loads and stores of floating objects, the floating
conversions (`fltConvFresh`), `-` (`fneg`), `+ - * /` (the instruction
`farith`), comparisons (`fcmp`), truth values (`ftruth`, `condOf`), and
compound assignment and `++`/`--` computed in a floating type. -/
def rvalue (X : ECtx) : Ast.Expr → (floats : Bool := false) → LM (Option AExpr)
  | .mk node ty _ _, fl => rvalueNode X ty node fl

def rvalueNode (X : ECtx) (ty : QualType) : ExprNode → (floats : Bool := false) → LM (Option AExpr)
  | .intConst v, fl => do
    match ← styOf X.P.enums X.T ty fl with
    | .int w s => pure (some ⟨.int w s, constOf w s v⟩)
    | .ptr => fail "a pointer-typed integer constant"
    | .flt _ => fail "a floating-typed integer constant"
  | .sizeofType _ v _, fl | .alignofType _ v _, fl => do
    -- `sizeof` and `_Alignof` (`Red.sizeofType`, `Red.alignofType`): the
    -- frontend's constant, as an integer constant.
    match ← styOf X.P.enums X.T ty fl with
    | .int w s => pure (some ⟨.int w s, constOf w s v⟩)
    | .ptr => fail "a pointer-typed integer constant"
    | .flt _ => fail "a floating-typed integer constant"
  -- A floating constant (`Red.floatConst`, `C.fltConst`): its bit pattern,
  -- of its type's format.
  | .floatConst v, true => do
    match ← styOf X.P.enums X.T ty true, v with
    | .flt .f32, .binary32 b => pure (some ⟨.flt .f32, .fconst (f := .f32) b⟩)
    | .flt .f64, .binary64 b => pure (some ⟨.flt .f64, .fconst (f := .f64) b⟩)
    | _, _ => fail "a floating constant of another format than its type's"
  | .conv .lvalue e cst _ _, fl =>
    match e with
    -- The lvalue conversion of a bit-field (`Red.bfLoad`, BF-4a): the
    -- structure's address, then `bfload`.
    | .mk (.bitField x c i) bty _ _ =>
      match bfAcc X.T X.P.enums X.P.composites c i bty x.ty.quals.volatile fl with
      | some (bf, sz, w, s) => do
        let a ← lvalue X x fl
        some <$> bfLoadI a bf sz w s
      | none => fail "a bit-field access outside the lowering's scope"
    | e => do
      let a ← lvalue X e fl
      let t ← styOf X.P.enums X.T ty fl
      let al ← alignOfQ X.T X.P.enums e.ty
      let x ← fresh t
      loadI x a al (convKind X e cst) e.ty
      pure (some ⟨t, .temp x⟩)
  | .conv .arrayDecay e _ _ _, fl | .conv .functionDecay e _ _ _, fl => do
    pure (some ⟨.ptr, ← lvalue X e fl⟩)
  | .conv .toVoid e _ _ _, fl => do
    let _ ← rvalue X e fl
    pure none
  | .conv .nullToPointer e _ _ _, fl => do
    -- A pointer operand (a null pointer constant of pointer type) is
    -- kept, as the C semantics keeps it (`Conv.nullPtr`); any other gives
    -- the null pointer (`Conv.nullInt`: the integer must be 0).
    match ← rvalue X e fl with
    | some ⟨.ptr, p⟩ => pure (some ⟨.ptr, p⟩)
    | _ => pure (some ⟨.ptr, .null⟩)
  | .conv .pointerToPointer e _ _ _, fl => do
    pure (some ⟨.ptr, ← asTy .ptr (← needVal (← rvalue X e fl))⟩)
  | .conv .pointerToInt e _ _ _, fl => do
    let p ← asTy .ptr (← needVal (← rvalue X e fl))
    match ← styOf X.P.enums X.T ty fl with
    | .int w s =>
      let x ← fresh (.int w s)
      emitI (.ptrToInt x p)
      pure (some ⟨.int w s, .temp x⟩)
    | .ptr => fail "a pointer-to-integer conversion to a pointer"
    | .flt _ => fail "a pointer-to-integer conversion to a floating type"
  | .conv .intToPointer e _ _ _, fl => do
    let ⟨_, _, v⟩ ← asInt (← needVal (← rvalue X e fl))
    let x ← fresh .ptr
    emitI (.intToPtr x v)
    pure (some ⟨.ptr, .temp x⟩)
  | .conv .toBool e _ _ _, fl => do
    -- `(v != 0)` as a `_Bool` (`C.Conv.toBool`): as `!`, on the truth
    -- value of an integer, a pointer or a floating value (`condOf`).
    let v ← needVal (← rvalue X e fl)
    let ⟨_, _, c⟩ ← condOf v fl
    some <$> setFresh ⟨.int .b8 false, .conv (.cmp .ne c (constOf _ _ 0))⟩
  | .conv .toTransparentUnion _ _ _ _, _ => fail "a conversion to a transparent union"
  | .conv _ e _ _ _, false => do
    -- Integer to integer: promotions, usual arithmetic conversions,
    -- default argument promotions, assignment conversions and casts;
    -- or a cast of a pointer to its own type (`Slice.identityPtrCast`),
    -- the value itself.
    let v ← needVal (← rvalue X e)
    let t ← styOf X.P.enums X.T ty
    match v.1, t with
    | .ptr, .ptr => pure (some v)
    | _, _ => some <$> convFresh t v
  | .conv _ e _ _ _, true => do
    -- As without `floats`, and the conversions involving a floating
    -- type (`fltConvFresh`); one to `_Bool` is `toBool`, never these.
    let v ← needVal (← rvalue X e true)
    let t ← styOf X.P.enums X.T ty true
    match v.1, t with
    | .ptr, .ptr => pure (some v)
    | .flt _, _ | _, .flt _ =>
      match ty.ty with
      | .int .bool => fail "a floating conversion to _Bool that is not toBool"
      | _ => some <$> fltConvFresh t v
    | _, _ => some <$> convFresh t v
  | .unary op k e, false => do
    let ⟨w, s, v⟩ ← asInt (← needVal (← rvalue X e))
    checkKind X.T k (.int w s)
    let o := match op with | .neg => IntUn.neg | .bitNot => IntUn.not
    some <$> setFresh ⟨.int w s, .un o v⟩
  | .unary op k e, true => do
    match ← needVal (← rvalue X e true) with
    -- `-x` on a floating value (`Red.fneg`): the sign bit flipped.
    | ⟨.flt f, x⟩ =>
      match op with
      | .neg =>
        checkFltKind X.T k f
        some <$> setFresh ⟨.flt f, .fneg x⟩
      | .bitNot => fail "~ of a floating value"
    | v =>
      let ⟨w, s, v⟩ ← asInt v
      checkKind X.T k (.int w s)
      let o := match op with | .neg => IntUn.neg | .bitNot => IntUn.not
      some <$> setFresh ⟨.int w s, .un o v⟩
  | .logNot e, fl => do
    let v ← needVal (← rvalue X e fl)
    let ⟨_, _, c⟩ ← condOf v fl
    some <$> setFresh ⟨.cint, .lnot c⟩
  | .arith op k a b _, false => do
    let va ← needVal (← rvalue X a)
    let vb ← needVal (← rvalue X b)
    checkKind X.T k va.1
    some <$> setFresh (← arithExpr op va vb)
  | .arith op k a b _, true => do
    let va ← needVal (← rvalue X a true)
    let vb ← needVal (← rvalue X b true)
    match va with
    -- `+ - * /` on floating values (`Red.farith`): the instruction
    -- `farith`, which chooses among the results the C view permits.
    | ⟨.flt f, ea⟩ =>
      checkFltKind X.T k f
      let eb ← asTy (.flt f) vb
      match fbinOf op with
      | some o =>
        let x ← fresh (.flt f)
        emitI (.farith x o ea eb)
        pure (some ⟨.flt f, .temp x⟩)
      | none => fail "a floating arithmetic operator other than + - * /"
    | _ =>
      checkKind X.T k va.1
      some <$> setFresh (← arithExpr op va vb)
  | .cmp op .pointer a b _, fl => do
    let pa ← asTy .ptr (← needVal (← rvalue X a fl))
    let pb ← asTy .ptr (← needVal (← rvalue X b fl))
    let x ← fresh .cint
    emitI (.ptrCmp x (cmpOf op) pa pb)
    pure (some ⟨.cint, .temp x⟩)
  | .cmp op _ a b _, false => do
    let va ← needVal (← rvalue X a)
    let vb ← needVal (← rvalue X b)
    let ⟨w, s, ea⟩ ← asInt va
    let eb ← asTy (.int w s) vb
    some <$> setFresh ⟨.cint, .cmp (cmpOf op) ea eb⟩
  | .cmp op k a b _, true => do
    let va ← needVal (← rvalue X a true)
    let vb ← needVal (← rvalue X b true)
    match va with
    -- A floating comparison (`Red.cmpFlt`, `C.fltCmp`).
    | ⟨.flt f, ea⟩ =>
      if C.cmpFltOf X.T k = some f then
        let eb ← asTy (.flt f) vb
        some <$> setFresh ⟨.cint, .fcmp (cmpOf op) ea eb⟩
      else fail "a floating comparison kind of another format"
    | _ =>
      let ⟨w, s, ea⟩ ← asInt va
      let eb ← asTy (.int w s) vb
      some <$> setFresh ⟨.cint, .cmp (cmpOf op) ea eb⟩
  | .ptrAdd p i sz sub, fl => do
    let vp ← asTy .ptr (← needVal (← rvalue X p fl))
    let vi ← needVal (← rvalue X i fl)
    pure (some ⟨.ptr, ← ptrAddFresh vp vi sz sub⟩)
  | .ptrDiff a b sz, fl => do
    let pa ← asTy .ptr (← needVal (← rvalue X a fl))
    let pb ← asTy .ptr (← needVal (← rvalue X b fl))
    let x ← fresh .offset
    emitI (.ptrDiff x pa pb sz)
    let t ← styOf X.P.enums X.T ty fl
    pure (some ⟨t, ← asTy t ⟨.offset, .temp x⟩⟩)
  | .logAnd a b, fl => do
    let ⟨_, _, c⟩ ← condOf (← needVal (← rvalue X a fl)) fl
    let x ← fresh .cint
    let (sb, _) ← sub do truthInto x (← needVal (← rvalue X b fl)) fl
    emit (.ite c sb (.instr (.set x (constOf .b32 true 0))))
    pure (some ⟨.cint, .temp x⟩)
  | .logOr a b, fl => do
    let ⟨_, _, c⟩ ← condOf (← needVal (← rvalue X a fl)) fl
    let x ← fresh .cint
    let (sb, _) ← sub do truthInto x (← needVal (← rvalue X b fl)) fl
    emit (.ite c (.instr (.set x (constOf .b32 true 1))) sb)
    pure (some ⟨.cint, .temp x⟩)
  | .cond c a b, fl => do
    let ⟨_, _, ec⟩ ← condOf (← needVal (← rvalue X c fl)) fl
    match ty.ty with
    | .void =>
      let (sa, _) ← sub (rvalue X a fl)
      let (sb, _) ← sub (rvalue X b fl)
      emit (.ite ec sa sb)
      pure none
    | _ =>
      let t ← styOf X.P.enums X.T ty fl
      let x ← fresh t
      let (sa, _) ← sub do emitI (.set x (← asTy t (← needVal (← rvalue X a fl))))
      let (sb, _) ← sub do emitI (.set x (← asTy t (← needVal (← rvalue X b fl))))
      emit (.ite ec sa sb)
      pure (some ⟨t, .temp x⟩)
  | .comma a b, fl => do
    let _ ← rvalue X a fl
    rvalue X b fl
  | .addrOf e, fl => do
    pure (some ⟨.ptr, ← lvalue X e fl⟩)
  | .assign l r, fl =>
    match l.ty.ty with
    | .composite k =>
      match r with
      | .mk (.conv .lvalue e _ _ _) _ _ _ =>
        -- A structure assignment (`Red.loadAgg` of `e`, then
        -- `Red.assignAgg`): the two addresses, then a `copy` of the
        -- structure's bytes that writes zero at its padding bytes
        -- (`aggPad`), one of the stores `PadStore` allows (C17
        -- 6.2.6.1p6). No value: the slice admits it only where its
        -- value is discarded.
        -- Not of a volatile structure or union (a volatile access of an
        -- aggregate is outside the lowering).
        if l.ty.quals.volatile || e.ty.quals.volatile then fail "a volatile structure or union assignment" else
        if Frontend.Slice.copyOk X.P.composites X.P.enums k then do
          let a ← lvalue X l fl
          let b ← lvalue X e fl
          match C.objSize X.T X.P.composites X.P.enums l.ty.ty with
          | some n =>
            emitI (.copy a b n (aggPad X.T X.P.composites X.P.enums k n))
            pure none
          | none => fail "a structure or union assignment of unknown size"
        else fail "a structure or union assignment of a type the slice does not copy"
      | _ => fail "a structure or union assignment from a value that is not an lvalue"
    | _ =>
      match l with
      -- A store to a bit-field (`Red.bfAssign`, `bfAssignIndet`, BF-4a):
      -- the structure's address, the value (already of the field's
      -- type), then `bfstore` and the value read back (`bfStoreI`).
      | .mk (.bitField x c i) bty _ _ =>
        match bfAcc X.T X.P.enums X.P.composites c i bty x.ty.quals.volatile fl with
        | some (bf, sz, w, s) => do
          let a ← lvalue X x fl
          let v ← asTy (.int w s) (← needVal (← rvalue X r fl))
          some <$> bfStoreI a v bf sz
        | none => fail "a bit-field access outside the lowering's scope"
      | l => do
        let a ← lvalue X l fl
        let t ← styOf X.P.enums X.T l.ty fl
        let v ← asTy t (← needVal (← rvalue X r fl))
        storeI X.T X.P.enums a v (← alignOfQ X.T X.P.enums l.ty) l.ty
        pure (some ⟨t, v⟩)
  | .compoundAssign op k l r ct _ _ _, false =>
    match l with
    -- A compound assignment to a bit-field (`Red.bfCompound`, BF-4a).
    | .mk (.bitField x c i) bty _ _ =>
      match bfAcc X.T X.P.enums X.P.composites c i bty x.ty.quals.volatile false with
      | some (bf, sz, w, s) => do
        let a ← lvalue X x false
        let vr ← needVal (← rvalue X r false)
        let tc ← styOf X.P.enums X.T ct false
        some <$> bfCompoundI X.T a bf sz w s op k tc vr
      | none => fail "a bit-field access outside the lowering's scope"
    | l => do
      let a ← lvalue X l
      let vr ← needVal (← rvalue X r)
      let tl ← styOf X.P.enums X.T l.ty
      let tc ← styOf X.P.enums X.T ct
      let al ← alignOfQ X.T X.P.enums l.ty
      let x ← fresh tl
      loadI x a al (readKind X.T X.P.enums l.ty) l.ty (rmw := true)
      let y ← convFresh tc ⟨tl, .temp x⟩
      checkKind X.T k tc
      let z ← setFresh (← arithExpr op y vr)
      let z' ← convFresh tl z
      storeI X.T X.P.enums a z'.2 al l.ty
      pure (some z')
  | .compoundAssign op k l r ct _ _ _, true =>
    match l with
    -- A compound assignment to a bit-field (`Red.bfCompound`, BF-4a).
    | .mk (.bitField x c i) bty _ _ =>
      match bfAcc X.T X.P.enums X.P.composites c i bty x.ty.quals.volatile true with
      | some (bf, sz, w, s) => do
        let a ← lvalue X x true
        let vr ← needVal (← rvalue X r true)
        let tc ← styOf X.P.enums X.T ct true
        some <$> bfCompoundI X.T a bf sz w s op k tc vr
      | none => fail "a bit-field access outside the lowering's scope"
    | l => do
      let a ← lvalue X l true
      let vr ← needVal (← rvalue X r true)
      let tl ← styOf X.P.enums X.T l.ty true
      let tc ← styOf X.P.enums X.T ct true
      let al ← alignOfQ X.T X.P.enums l.ty
      let x ← fresh tl
      loadI x a al (readKind X.T X.P.enums l.ty) l.ty (rmw := true)
      match tc with
      -- Computed in a floating type (`Red.fcompound`): `l`'s value to the
      -- computation type, `farith`, and back to `l`'s type, never `_Bool`
      -- (the intake keeps it out; its conversion back would be `toBool`).
      | .flt f =>
        -- Not of a volatile lvalue: `C.VolRMW` has no floating form
        -- (`Red.fcompound` takes a non-volatile lvalue only; #1004).
        if l.ty.quals.volatile then fail "a volatile compound assignment in a floating type" else
        match l.ty.ty with
        | .int .bool => fail "a floating compound assignment to a _Bool"
        | _ =>
          let y ← fltConvFresh (.flt f) ⟨tl, .temp x⟩
          let ey ← asTy (.flt f) y
          let er ← asTy (.flt f) vr
          checkFltKind X.T k f
          match fbinOf op with
          | some o =>
            let z ← fresh (.flt f)
            emitI (.farith z o ey er)
            let z' ← fltConvFresh tl ⟨.flt f, .temp z⟩
            storeI X.T X.P.enums a z'.2 al l.ty
            pure (some z')
          | none => fail "a floating compound assignment other than + - * /"
      | _ =>
        let y ← convFresh tc ⟨tl, .temp x⟩
        checkKind X.T k tc
        let z ← setFresh (← arithExpr op y vr)
        let z' ← convFresh tl z
        storeI X.T X.P.enums a z'.2 al l.ty
        pure (some z')
  | .ptrCompoundAssign l i sz sub, fl => do
    let a ← lvalue X l fl
    let vi ← needVal (← rvalue X i fl)
    let al ← alignOfQ X.T X.P.enums l.ty
    let q ← fresh .ptr
    loadI q a al .char l.ty
    let q' ← ptrAddFresh (.temp q) vi sz sub
    storeI X.T X.P.enums a q' al l.ty
    pure (some ⟨.ptr, q'⟩)
  | .incDec pre inc l k ct _, false =>
    match l with
    -- `++`/`--` of a bit-field (`Red.bfIncDec`, BF-4a).
    | .mk (.bitField x c i) bty _ _ =>
      match bfAcc X.T X.P.enums X.P.composites c i bty x.ty.quals.volatile false with
      | some (bf, sz, w, s) => do
        let a ← lvalue X x false
        let tc ← styOf X.P.enums X.T ct false
        some <$> bfIncDecI X.T a bf sz w s pre inc k tc
      | none => fail "a bit-field access outside the lowering's scope"
    | l => do
      let a ← lvalue X l
      let tl ← styOf X.P.enums X.T l.ty
      let tc ← styOf X.P.enums X.T ct
      let al ← alignOfQ X.T X.P.enums l.ty
      let x ← fresh tl
      loadI x a al (readKind X.T X.P.enums l.ty) l.ty (rmw := true)
      let y ← convFresh tc ⟨tl, .temp x⟩
      checkKind X.T k tc
      let ⟨w, s, ey⟩ ← asInt y
      let r ← setFresh ⟨.int w s, .bin (if inc then .add else .sub) ey (constOf w s 1)⟩
      let r' ← convFresh tl r
      storeI X.T X.P.enums a r'.2 al l.ty
      pure (some (if pre then r' else ⟨tl, .temp x⟩))
  | .incDec pre inc l k ct _, true =>
    match l with
    -- `++`/`--` of a bit-field (`Red.bfIncDec`, BF-4a).
    | .mk (.bitField x c i) bty _ _ =>
      match bfAcc X.T X.P.enums X.P.composites c i bty x.ty.quals.volatile true with
      | some (bf, sz, w, s) => do
        let a ← lvalue X x true
        let tc ← styOf X.P.enums X.T ct true
        some <$> bfIncDecI X.T a bf sz w s pre inc k tc
      | none => fail "a bit-field access outside the lowering's scope"
    | l => do
      let a ← lvalue X l true
      let tl ← styOf X.P.enums X.T l.ty true
      let tc ← styOf X.P.enums X.T ct true
      let al ← alignOfQ X.T X.P.enums l.ty
      let x ← fresh tl
      loadI x a al (readKind X.T X.P.enums l.ty) l.ty (rmw := true)
      match tl with
      -- On a floating object (`Red.fincDec`): `x ± 1.0` in its format,
      -- stored; the value is the new or the old one.
      | .flt f =>
        if tc = .flt f then
          checkFltKind X.T k f
          let ex ← asTy (.flt f) ⟨tl, .temp x⟩
          let r ← fresh (.flt f)
          emitI (.farith r (if inc then .add else .sub) ex (fltOneE f))
          storeI X.T X.P.enums a (.temp r) al l.ty
          pure (some (if pre then ⟨.flt f, .temp r⟩ else ⟨.flt f, ex⟩))
        else fail "'++' or '--' of a floating object in another type"
      | _ =>
        let y ← convFresh tc ⟨tl, .temp x⟩
        checkKind X.T k tc
        let ⟨w, s, ey⟩ ← asInt y
        let r ← setFresh ⟨.int w s, .bin (if inc then .add else .sub) ey (constOf w s 1)⟩
        let r' ← convFresh tl r
        storeI X.T X.P.enums a r'.2 al l.ty
        pure (some (if pre then r' else ⟨tl, .temp x⟩))
  | .ptrIncDec pre inc l sz, fl => do
    let a ← lvalue X l fl
    let al ← alignOfQ X.T X.P.enums l.ty
    let q ← fresh .ptr
    loadI q a al .char l.ty
    let q' ← fresh .ptr
    emitI (.ptrAdd q' (.temp q) (constOf .b64 true (if inc then 1 else -1)) sz none)
    storeI X.T X.P.enums a (.temp q') al l.ty
    pure (some ⟨.ptr, .temp (if pre then q' else q)⟩)
  | .call fn args fty _, fl => do
    let callee ← match fn with
      | .mk (.conv .functionDecay (.mk (.var (.global f none)) _ _ _) _ _ _) _ _ _ => do
        pure (Callee.direct (← symRef X f))
      | _ => do pure (Callee.indirect (← asTy .ptr (← needVal (← rvalue X fn fl))))
    let vs ← rvalueArgs X args fl
    -- A variadic call passes its trailing arguments at their own types
    -- (`Slice.callType`), and records their C types, which a variadic
    -- definition of the units it enters records for each slot
    -- (`Sig.vaTys`, `IR.VaEntry`, `vaTysOf`).
    let sig ← sigOf X.P.enums X.T (Frontend.Slice.callType fty args) fl
    match sig.ret with
    | none =>
      emitI (.call none callee { sig with vaTys := vaTysOf fty args, va := vaCallOf fty } vs)
      pure none
    | some t =>
      let x ← fresh t
      emitI (.call (some ⟨t, x⟩) callee { sig with vaTys := vaTysOf fty args, va := vaCallOf fty } vs)
      pure (some ⟨t, .temp x⟩)
  | .builtin .vaStart ⟨[e]⟩ _ _, fl => do
    -- `__builtin_va_start(ap, parmN)` (`Red.vaStart`; the frontend drops
    -- `parmN`): the pointer `ap` decays to, then a `vaStart` through it;
    -- the value is void.
    let p ← asTy .ptr (← needVal (← rvalue X e fl))
    emitI (.vaStart p)
    pure none
  | .builtin .vaEnd ⟨[e]⟩ _ _, fl => do
    -- `__builtin_va_end(ap)` (`Red.vaEnd`): the pointer, then a `vaEnd`
    -- through it; the value is void.
    let p ← asTy .ptr (← needVal (← rvalue X e fl))
    emitI (.vaEnd p)
    pure none
  | .builtin .vaCopy ⟨[d, s]⟩ _ _, fl => do
    -- `__builtin_va_copy(dest, src)` (`Red.vaCopy`): the two pointers, in
    -- order, then a `vaCopy` through them; the value is void.
    let pd ← asTy .ptr (← needVal (← rvalue X d fl))
    let ps ← asTy .ptr (← needVal (← rvalue X s fl))
    emitI (.vaCopy pd ps)
    pure none
  | .vaArg e, fl => do
    -- `va_arg(ap, T)` (`Red.vaArgReg`, `vaArgOvf`, `vaArgSse`,
    -- `vaArgSseOvf`): the pointer `ap` elaborates to, then a `vaArg` at
    -- `T`'s IR type, for a promoted `T` of one eightbyte or `double`
    -- (`vaArgTyOk`; an enumerated `T` as its compatible integer type,
    -- `C.vaTy`); `fn` for a pointer to a function type,
    -- read at C's chunk of one (`C.Chunk.fnPtr`).
    let t ← styOf X.P.enums X.T ty fl
    if vaArgTyOk (C.vaTy X.P.enums ty.ty) then
      let p ← asTy .ptr (← needVal (← rvalue X e fl))
      let x ← fresh t
      emitI (.vaArg x p (isFnPtr ty.ty))
      pure (some ⟨t, .temp x⟩)
    else fail "a va_arg of a type other than int, long, long long, their unsigned types, a pointer, double and an enumerated type compatible with one of these"
  | .builtin b ⟨[e]⟩ _ _, fl => do
    -- A byte swap or bit count (`Red.builtin`, `C.bitBuiltin`): one `set`
    -- of its tree (`BitOps.bitExpr?`).
    let ⟨_, _, v⟩ ← asInt (← needVal (← rvalue X e fl))
    match BitOps.bitExpr? b v with
    | some r => some <$> setFresh r
    | none => fail "a builtin outside the lowering's scope"
  | .builtin .unreachable ⟨[]⟩ _ _, _ =>
    -- `__builtin_unreachable()` has no `Red` rule (reaching it is
    -- undefined), so it needs no code.
    pure none
  | .builtin .trap ⟨[]⟩ _ _, _ => do
    -- `__builtin_trap()` traps (`C.Step.trap`): `Lc.Stmt.trap`.
    emit .trap
    pure none
  | .builtin (.overflow o) args _ _, fl => do
    -- `__builtin_add_overflow(a, b, p)`, `sub` and `mul` (`Red.overflow`): the
    -- operands, then one `set` per intermediate of the two-word
    -- arithmetic (`Overflow.sets`), the store to `*p`, and the `_Bool`
    -- result in the last temporary.
    match C.ovfTarget args.toList with
    | none => fail "an overflow builtin of an unexpected form"
    | some (_, pq) =>
      -- Not through a volatile lvalue: `Red.overflow` stores through a
      -- non-volatile one only (the store below is a plain `store`).
      if pq.quals.volatile then fail "an overflow builtin storing through a volatile lvalue" else
      let vs ← rvalueArgs X args fl
      let t ← styOf X.P.enums X.T pq fl
      let al ← alignOfQ X.T X.P.enums pq
      match vs, t with
      | [⟨.int _ _, ea⟩, ⟨.int _ _, eb⟩, ⟨.ptr, ep⟩], .int wk sk =>
        let n := (← get).next
        match Overflow.sets o ea eb wk sk n with
        | none => fail "an overflow builtin outside the lowering's scope"
        | some es =>
          modify fun s => { s with next := n + es.length }
          emitList (Overflow.code n es wk sk (Overflow.rkOff o) ep al)
          pure (some ⟨.int .b8 false, .temp ⟨n + es.length - 1⟩⟩)
      | _, _ => fail "an overflow builtin with operands of unexpected types"
  | .builtin .memcpy ⟨[d, s, k]⟩ _ _, fl => do
    -- `__builtin_memcpy(d, s, n)` (`Red.memcpy`, `Red.memcpyZero`): the
    -- pointers, then a `copy` of the constant size (`Slice.memcpyLen?`,
    -- taken from the literal: the size emits no code); the value is `d`.
    match Frontend.Slice.memcpyLen? X.P.enums k with
    | none => fail "a __builtin_memcpy size that is not a constant"
    | some v =>
      let pd ← asTy .ptr (← needVal (← rvalue X d fl))
      let ps ← asTy .ptr (← needVal (← rvalue X s fl))
      emitI (.copy pd ps (BitVec.ofInt 64 v).toNat [])
      pure (some ⟨.ptr, pd⟩)
  -- Milestone 9 (docs/design/ATOMICS.md, PR A5-1): the value forms of
  -- the atomic operations on a scalar object (`atomAcc`), one
  -- instruction each at the point C makes the operation (`C.Step.atomic`),
  -- after its operands, left to right. An order the operation does not
  -- allow is the source's undefined behaviour, which the lowering never
  -- emits (an internal error, a completeness limit).
  | .atomicLoad obj o false, fl => do
    -- `C.AtomicStep.load`: `aload` at the object's alignment.
    match atomAcc X.T X.P.enums obj.ty fl with
    | some (t, al, k) =>
      if o.isLoadOrder then do
        let a ← lvalue X obj fl
        let x ← fresh t
        emitI (.aload x a al o k)
        pure (some ⟨t, .temp x⟩)
      else fail s!"an atomic load with memory_order_{o.name}, which a load does not allow"
    | none => fail "an atomic access outside the lowering's scalar types"
  | .atomicStore obj val o false, fl => do
    -- `C.AtomicStep.store`: the value at the object's type, `astore`; the
    -- node's value is the stored one for an assignment (`storeRes`).
    match atomAcc X.T X.P.enums obj.ty fl with
    | some (t, al, _) =>
      if o.isStoreOrder then do
        let a ← lvalue X obj fl
        let v ← asTy t (← needVal (← rvalue X val fl))
        emitI (.astore a v al o)
        pure (storeRes ty ⟨t, v⟩)
      else fail s!"an atomic store with memory_order_{o.name}, which a store does not allow"
    | none => fail "an atomic access outside the lowering's scalar types"
  | .atomicExchange obj val o false, fl => do
    -- `C.AtomicStep.exchange`: `armw xchg`, whose result is the old value.
    match atomAcc X.T X.P.enums obj.ty fl with
    | some (t, al, k) => do
      let a ← lvalue X obj fl
      let v ← asTy t (← needVal (← rvalue X val fl))
      let x ← fresh t
      emitI (.armw .xchg x a v al o k)
      pure (some ⟨t, .temp x⟩)
    | none => fail "an atomic access outside the lowering's scalar types"
  | .atomicRMW (.arith op k ct _ _ false) obj val old o, fl => do
    -- `C.AtomicStep.rmw` of `+ - & | ^` on an integer object other than
    -- `_Bool` (`armwOf`): the operand converted to the object's type,
    -- then `armw`, which yields the old value and stores the new one at
    -- the object's width, wrapping (`ARmwOp.apply`). That is C's value
    -- (`C.AtomicRMWNew.arith`: the old value converted to the
    -- computation type, the operation, the conversion back) wherever C
    -- has one, as the computation type is at least as wide as the
    -- object's and the operations commute with the truncation. The new
    -- value, when it is the result (`old = false`: compound assignment,
    -- `__atomic_add_fetch`), is computed again from the old one as C
    -- computes it, as for `compoundAssign`.
    match atomAcc X.T X.P.enums obj.ty fl, armwOf op, styOf? X.P.enums X.T ct.ty fl with
    | some (.int w s, al, ka), some rop, some (.int wc sc) =>
      if isBoolQ (QualType.mk obj.ty.ty.nonAtomic {} none) then fail "an atomic read-modify-write of a _Bool" else
      -- The computation type is at least as wide as the object's (the
      -- integer promotions, or the fetch builtins' unsigned type), which
      -- makes the locked operation's wrapped result C's.
      if wc.n < w.n then fail "an atomic read-modify-write in a narrower type" else do
        let tc : Sty := .int wc sc
        checkKind X.T k tc
        let a ← lvalue X obj fl
        let vr ← needVal (← rvalue X val fl)
        let ⟨_, _, ev⟩ ← asInt vr
        let y ← fresh (.int w s)
        emitI (.set y (.conv ev))
        let x ← fresh (.int w s)
        emitI (.armw rop x a (.temp y) al o ka)
        if old then pure (some ⟨.int w s, .temp x⟩) else do
          let u ← convFresh tc ⟨.int w s, .temp x⟩
          let z ← setFresh (← arithExpr op u vr)
          some <$> convFresh (.int w s) z
    | _, _, _ => fail "an atomic read-modify-write outside the lowering's scope"
  | .atomicFence o, _ => do
    -- `C.AtomicStep.fence`: `afence`, no value.
    emitI (.afence o)
    pure none
  | .atomicSignalFence o, _ => do
    -- `C.AtomicStep.signalFence`: `asfence`, which selection drops (a
    -- sequential no-op in a model without signal handlers;
    -- docs/design/ATOMICS.md section 2, CONCURRENCY.md 7.1), no value.
    emitI (.asfence o)
    pure none
  -- Milestone 9 (docs/design/VLA.md section 4.1): pointer arithmetic on a
  -- pointer to a variable length array (`Red.vmPtrAdd`, `Red.vmPtrDiff`):
  -- both operands, then the element size (`Red.vmStride`), whose reads
  -- of the saved bounds come after them; the index at its own type.
  | .vmPtrAdd p i sz sub, fl => do
    let vp ← asTy .ptr (← needVal (← rvalue X p fl))
    let ⟨_, _, ei⟩ ← asInt (← needVal (← rvalue X i fl))
    let es ← asTy .size (← needVal (← rvalue X sz fl))
    let x ← fresh .ptr
    emitI (.ptrAddDyn x vp ei sub es)
    pure (some ⟨.ptr, .temp x⟩)
  | .vmPtrDiff a b sz, fl => do
    let pa ← asTy .ptr (← needVal (← rvalue X a fl))
    let pb ← asTy .ptr (← needVal (← rvalue X b fl))
    let es ← asTy .size (← needVal (← rvalue X sz fl))
    let x ← fresh .offset
    emitI (.ptrDiffDyn x pa pb es)
    let t ← styOf X.P.enums X.T ty fl
    pure (some ⟨t, ← asTy t ⟨.offset, .temp x⟩⟩)
  -- `sizeof` of a variable length array type (`Red.vlaSizeof`): the value
  -- of its canonical size expression.
  | .vlaSizeof _ sz, fl => rvalue X sz fl
  -- A type name's bound (`Red.vlaBoundL`, `Red.vlaBoundR`): the bound's
  -- value initialises its hidden object, then the expression using the
  -- type is evaluated, as a comma's second operand.
  | .vlaBoundExpr x sz rest, fl => do
    let ⟨_, _, e⟩ ← asInt (← needVal (← rvalue X sz fl))
    boundInit X.slotOf X.T X.P.enums x e
    rvalue X rest fl
  -- `+=`, `-=`, `++` and `--` on a pointer to a variable length array
  -- (`Red.vmPtrCompound`, `Red.vmPtrIncDec`): the designator and the
  -- index, then the element size (`Red.vmCompoundStride`,
  -- `Red.vmIncDecStride`), then the read, the `ptrAddDyn` and the write.
  -- Not of a volatile object (the C rules ask a non-volatile one).
  | .vmPtrCompoundAssign l i sz sub, fl =>
    if l.ty.quals.volatile then fail "a variably modified pointer update of a volatile object" else do
      let a ← lvalue X l fl
      let ⟨_, _, ei⟩ ← asInt (← needVal (← rvalue X i fl))
      let es ← asTy .size (← needVal (← rvalue X sz fl))
      let al ← alignOfQ X.T X.P.enums l.ty
      let q ← fresh .ptr
      emitI (.load q a al .char)
      let q' ← fresh .ptr
      emitI (.ptrAddDyn q' (.temp q) ei sub es)
      emitI (.store a (.temp q') al)
      pure (some ⟨.ptr, .temp q'⟩)
  | .vmPtrIncDec pre inc l sz, fl =>
    if l.ty.quals.volatile then fail "a variably modified pointer update of a volatile object" else do
      let a ← lvalue X l fl
      let es ← asTy .size (← needVal (← rvalue X sz fl))
      let al ← alignOfQ X.T X.P.enums l.ty
      let q ← fresh .ptr
      emitI (.load q a al .char)
      let q' ← fresh .ptr
      emitI (.ptrAddDyn q' (.temp q) (constOf .b32 true 1) (!inc) es)
      emitI (.store a (.temp q') al)
      pure (some ⟨.ptr, .temp (if pre then q' else q)⟩)
  | .var _, _ => fail "a designator used as a value"
  | .deref .., _ => fail "a dereference used as a value"
  | .floatConst _, false | .complexConst .., _ | .stringLit _, _ | .member _ _ _, _ | .bitField _ _ _, _ | .complexPart .., _ | .intPtrAddAssign .., _
  | .builtin .., _ | .compoundLit _ _, _ | .stmtExpr _ _ _, _ | .atomicLoad .., _
  | .atomicStore .., _ | .atomicExchange .., _ | .atomicRMW .., _ | .atomicCompareExchange .., _
  | .labelAddr .., _ =>
    fail "an expression outside the lowering's scope"

/-- Lower an lvalue (or function designator) to its address. -/
def lvalue (X : ECtx) : Ast.Expr → (floats : Bool := false) → LM (Expr .ptr)
  | .mk node _ _ _, fl => lvalueNode X node fl

def lvalueNode (X : ECtx) : ExprNode → (floats : Bool := false) → LM (Expr .ptr)
  | .var (.local x), _ =>
    match X.slotOf x with
    | some s => pure (.slot s)
    | none => fail s!"the local '{x}' is not an object of the function"
  | .var (.global s none), _ => do pure (.sym (← symRef X s))
  -- A string literal designates its array object (`Red.stringLit`,
  -- `C.Linked.strBlock`), the unit's read-only global of the literal's
  -- symbol (`strGlobal`), of internal linkage; a name the unit declares
  -- would denote its symbol instead (`C.Linked.resolve`), which the intake
  -- rules out (`Slice.checkStrings`).
  | .stringLit s, _ =>
    if (X.P.linkage s).isNone && X.P.strings.any (·.symbol == s) then pure (.sym ⟨s, true⟩)
    else fail s!"the string literal '{s}' is not one of the unit's"
  | .deref e _, fl => do asTy .ptr (← needVal (← rvalue X e fl))
  | .member e c i, fl => do
    -- The member at its offset in the unit's composite table
    -- (`Red.member`: `Mem.PtrAdd` by the offset, as `ptrAdd` with scale 1),
    -- committing an ambiguous base by the size of the whole object, as
    -- `Red.member` does (`whole`; an incomplete one has no `Red.member`).
    let base ← lvalue X e fl
    match C.memberOf X.P.composites c i with
    | some mb =>
      let x ← fresh .ptr
      emitI (.ptrAdd x base (constOf .b64 true mb.offset) 1 (memberWhole X.P.composites c))
      pure (.temp x)
    | none => fail "a member the structure or union does not have"
  | _, _ => fail "an lvalue outside the lowering's scope"

/-- Lower a call's arguments, left to right. -/
def rvalueArgs (X : ECtx) : Array Ast.Expr → (floats : Bool := false) → LM (List AExpr)
  | ⟨es⟩, fl => rvalueList X es fl

def rvalueList (X : ECtx) : List Ast.Expr → (floats : Bool := false) → LM (List AExpr)
  | [], _ => pure []
  | e :: es, fl => do
    let v ← needVal (← rvalue X e fl)
    let vs ← rvalueList X es fl
    pure (v :: vs)
end

/-! ### Statements -/

/-- What lowering a statement needs besides `ECtx`: the function's
objects with their types, and the `exit` depths of `break` and
`continue`, if inside a loop. -/
structure SCtx where
  E : ECtx
  vars : List LocalVar
  brk : Option Nat := none
  cont : Option Nat := none
  /-- The number of the statement's first label (`label`, `case`,
  `default`): the labels of the function body before it, in source
  order. -/
  lb : Nat := 0

/-- The number of each label of the function (`ECtx.lab`). -/
abbrev SCtx.lab (X : SCtx) : String → Option Nat := X.E.lab

/-- Inside one more `block` or `loop`. -/
def SCtx.deeper (X : SCtx) : SCtx := { X with brk := X.brk.map (· + 1), cont := X.cont.map (· + 1) }

/-- The body of a loop: inside its `block`, `continue` leaves the block
and `break` the loop too. -/
def SCtx.loopBody (X : SCtx) : SCtx := { X with brk := some 1, cont := some 0 }

/-- The body of a `switch`: inside it, `break` leaves the `switch`
(`exit 0` from its top level), and `continue` also leaves it. -/
def SCtx.switchBody (X : SCtx) : SCtx := { X with brk := some 0, cont := X.cont.map (· + 1) }

/-- `k` labels later. -/
def SCtx.shift (X : SCtx) (k : Nat) : SCtx := { X with lb := X.lb + k }

mutual
/-- The number of labels (`label`, `case`, `default`) of a statement. -/
def nlabels : Ast.Stmt → Nat
  | .case _ _ s | .default s | .label _ s => nlabels s + 1
  | .block _ body => nlabelsArr body
  | .ite _ t e => nlabels t + nlabels e
  | .while _ b | .doWhile b _ | .for _ _ b _ | .switch _ b => nlabels b
  | .expr _ | .init _ _ | .goto _ | .break | .continue | .ret _ | .null | .vlaBound .. | .vlaAlloc ..
  | .vlaFree _ | .vlaExit .. | .vmDecl _ | .vmStatic .. | .asm .. | .pragma _ | .computedGoto _ => 0

def nlabelsArr : Array Ast.Stmt → Nat
  | ⟨ss⟩ => nlabelsList ss

def nlabelsList : List Ast.Stmt → Nat
  | [] => 0
  | s :: ss => nlabels s + nlabelsList ss
end

mutual
/-- The labels (`label`, `case`, `default`) of a statement, in source
order: a label's name, none for a `case` or `default` label. -/
def labs : Ast.Stmt → List (Option String)
  | .label l s => some l :: labs s
  | .case _ _ s | .default s => none :: labs s
  | .block _ body => labsArr body
  | .ite _ t e => labs t ++ labs e
  | .while _ b | .doWhile b _ | .for _ _ b _ | .switch _ b => labs b
  | .expr _ | .init _ _ | .goto _ | .break | .continue | .ret _ | .null | .vlaBound .. | .vlaAlloc ..
  | .vlaFree _ | .vlaExit .. | .vmDecl _ | .vmStatic .. | .asm .. | .pragma _ | .computedGoto _ => []

def labsArr : Array Ast.Stmt → List (Option String)
  | ⟨ss⟩ => labsList ss

def labsList : List Ast.Stmt → List (Option String)
  | [] => []
  | s :: ss => labs s ++ labsList ss
end

/-- The `goto`s of `s` with their paths: the scopes on the way to their
labels in the function body `B` (`Lc.Stmt.goto`'s `path`). -/
def setPaths (B : Lc.Stmt) : Lc.Stmt → Lc.Stmt
  | .goto l _ => .goto l (match Lc.seek (.label l) B with
    | some (fs, _) => Lc.PathFrame.scopes fs
    | none => [])
  | .label l t => .label l (setPaths B t)
  | .case l lo hi t => .case l lo hi (setPaths B t)
  | .dflt l t => .dflt l (setPaths B t)
  | .block t => .block (setPaths B t)
  | .loop t => .loop (setPaths B t)
  | .scope ss t => .scope ss (setPaths B t)
  | .switch e t => .switch e (setPaths B t)
  | .seq a b => .seq (setPaths B a) (setPaths B b)
  | .ite c a b => .ite c (setPaths B a) (setPaths B b)
  | .skip => .skip
  | .instr i => .instr i
  | .exit n => .exit n
  | .ret v => .ret v
  | .trap => .trap
  | .dynExit ss j => .dynExit ss (setPaths B j)
  | .dynAlloc sl n dims => .dynAlloc sl n dims
  | .dynFree ss => .dynFree ss
  | .alloca x n => .alloca x n
  | .callMem dst f sig n al args => .callMem dst f sig n al args
  | .endFull => .endFull

/-- **The entry signature of a call through `fty` whose result is returned
in memory** (`C.retInMem`, psABI §3.2.3): as `entryType` gives a
definition's, a pointer to the result type as the result and as a first
parameter. -/
def memCallType (fty : FunType) : FunType :=
  match fty with
  | .mk _ ps v p => .mk (.mk (.pointer fty.ret) {} none) (.mk (.pointer fty.ret) {} none :: ps) v p

/-- Fail with `msg` unless `b`. -/
def need (b : Bool) (msg : String) : LM Unit := if b then pure () else fail msg

/-- The two expression statements with a call whose result is returned in
memory (`C.retInMem`; Quake Q5 PR C2-low): the call, its result
discarded, and a structure assignment from it. The lowering takes both,
with a direct callee (`memCall`, `memStmt`). -/
inductive MemStmt where
  | call (fn : Ast.Expr) (args : Array Ast.Expr) (fty : FunType)
  | assign (lv : Ast.Expr) (k : CompositeId) (fn : Ast.Expr) (args : Array Ast.Expr) (fty : FunType)

/-- The `MemStmt` the full expression `e` is, if any. A call returned in
memory anywhere else is refused, as before: `rvalue` finds no signature
for its result (`sigOf`), and a structure assignment's operand is not an
lvalue. -/
def memStmt? (X : ECtx) : Ast.Expr → Option MemStmt
  | .mk (.call fn args fty _) _ _ _ =>
    if C.retInMem X.T X.P.composites X.P.enums fty.ret.ty then some (.call fn args fty) else none
  | .mk (.assign lv (.mk (.call fn args fty _) _ _ _)) _ _ _ =>
    match lv.ty.ty with
    | .composite k =>
      if C.retInMem X.T X.P.composites X.P.enums fty.ret.ty then some (.assign lv k fn args fty) else none
    | _ => none
  | _ => none

/-- An expression with no store, call, builtin or volatile read
(`Slice.ExprNode.noEffect`, at every node). -/
def noEffect (e : Ast.Expr) : Bool := !Frontend.Slice.Expr.anyNode (fun n => !Frontend.Slice.ExprNode.noEffect n) e

/-- The callee of a call returned in memory: a function designator's
symbol. A call through a pointer to a function is refused for now (Quake
Q5 PR C2-low-1b-iii; the widenings PR admits it). -/
def calleeOf (X : ECtx) (fn : Ast.Expr) : LM Callee :=
  match fn with
  | .mk (.conv .functionDecay (.mk (.var (.global f none)) _ _ _) _ _ _) _ _ _ => do
    pure (Callee.direct (← symRef X f))
  | _ => fail "a call through a pointer to a function whose structure or union result is returned in memory"

/-- A call whose result is returned in memory: the callee, evaluated
first, then the arguments; neither may have an effect (`noEffect`), so
that nothing before the call suspends or stores. Then `Lc.Stmt.callMem`, which
allocates the result object, of the result type's size and alignment,
and puts its address in a fresh temporary, the value. Not through a
variadic prototype. -/
def memCall (X : ECtx) (fn : Ast.Expr) (args : Array Ast.Expr) (fty : FunType) (fl : Bool) : LM (Temp .ptr) := do
  need (args.toList.all noEffect) "a call returned in memory with an argument that has an effect"
  need (noEffect fn) "a call returned in memory through a callee that has an effect"
  let callee ← calleeOf X fn
  let vs ← rvalueArgs X args fl
  need (!vaCallOf fty) "a call through a variadic prototype whose result is returned in memory"
  let sig ← sigOf X.P.enums X.T (memCallType (Frontend.Slice.callType fty args)) fl
  let some n := C.objSize X.T X.P.composites X.P.enums fty.ret.ty | fail "a result of unknown size"
  let some al := C.objAlign X.T X.P.composites X.P.enums fty.ret.ty | fail "a result of unknown alignment"
  let p ← fresh .ptr
  emit (.callMem p callee sig n al vs)
  pure p

/-- A `MemStmt`: `f(args);` is the call; `x = f(args);` is the
destination's address, the call, then a `copy` of the result object's
bytes, zero at the structure's padding bytes (`aggPad`), as from an
lvalue (`rvalueNode`'s structure assignment), the destination of no
effect and not volatile, and the type one the slice's structure copy
takes (`Slice.copyOk`, with its layout and size limits). The destination is evaluated before the call:
C leaves the order of an assignment's operands unsequenced, and this is
one of its orders. Each ends with `Lc.Stmt.endFull`, which frees the
result object at the end of the full expression (C's `Step.tmpsEnd`). -/
def memStmt (X : ECtx) (fl : Bool) : MemStmt → LM Unit
  | .call fn args fty => do
    let _ ← memCall X fn args fty fl
    emit .endFull
  | .assign lv k fn args fty => do
    need (!lv.ty.quals.volatile) "a volatile structure or union assignment"
    need (noEffect lv) "a structure or union assignment to a destination that has an effect"
    need (Frontend.Slice.copyOk X.P.composites X.P.enums k) "a structure or union assignment of a type the slice does not copy"
    let some n := C.objSize X.T X.P.composites X.P.enums lv.ty.ty | fail "a structure or union assignment of unknown size"
    let a ← lvalue X lv fl
    let p ← memCall X fn args fty fl
    emitI (.copy a (.temp p) n (aggPad X.T X.P.composites X.P.enums k n))
    emit .endFull

/-- The step of a `for` (its value discarded). A call returned in memory
is refused there (`rvalue` finds no signature for its result), unlike in
an expression statement (`exprStmt`). -/
def stepStmt (X : SCtx) (e : Ast.Expr) (floats : Bool := false) : LM Lc.Stmt := do
  let (s, _) ← sub (rvalue X.E e floats)
  pure s

/-- A full expression as a statement (its value discarded); a `MemStmt`
by `memStmt`. -/
def exprStmt (X : SCtx) (e : Ast.Expr) (floats : Bool := false) : LM Lc.Stmt := do
  match memStmt? X.E e with
  | some ms =>
    let (s, _) ← sub (memStmt X.E floats ms)
    pure s
  | none =>
    let (s, _) ← sub (rvalue X.E e floats)
    pure s

/-- The condition of a selection or iteration statement: its statements
and the integer it branches on. -/
def condStmt (X : SCtx) (c : Ast.Expr) (floats : Bool := false) :
    LM (Lc.Stmt × ((w : Bits) × (s : Bool) × Expr (.int w s))) :=
  sub do condOf (← needVal (← rvalue X.E c floats)) floats

/-- The controlling expression of a `switch`: its statements and its
integer value (an integer type: the frontend promotes it). -/
def switchVal (X : SCtx) (e : Ast.Expr) (floats : Bool := false) :
    LM (Lc.Stmt × ((w : Bits) × (s : Bool) × Expr (.int w s))) :=
  sub do
    match ← needVal (← rvalue X.E e floats) with
    | ⟨.int w s, x⟩ => pure ⟨w, s, x⟩
    | ⟨.ptr, _⟩ => fail "a switch on a pointer"
    | ⟨.flt _, _⟩ => fail "a switch on a floating value"

/-- Leave the loop unless the condition holds. -/
def loopTest (X : SCtx) (c : Ast.Expr) (floats : Bool := false) : LM Lc.Stmt := do
  let (sc, ⟨_, _, ec⟩) ← condStmt X c floats
  pure (.seq sc (.ite ec .skip (.exit 0)))

/-- The body of the loop of a zero initialisation of `k` elements of
`es` bytes (`w` bits) from `base`, with the counter `i` and the address
temporary `p`: leave the loop once `i` is `k`; store a zero of `es` bytes
at `base + i * es`; count. -/
def zeroBody (base : Expr .ptr) (es k : Nat) (w : Bits) (i : Temp .offset) (p : Temp .ptr) : Lc.Stmt :=
  .seq (.ite (.cmp .lt (.temp i) (constOf .b64 true k)) .skip (.exit 0))
    (.seq (.instr (.ptrAdd p base (.temp i) es none))
      (.seq (.instr (.init (.temp p) (constOf w false 0) 1))
        (.instr (.set i (.bin .add (.temp i) (constOf .b64 true 1))))))

/-- A zero initialisation of `k` elements of `es` bytes from `base`
(`Step.initZero`, `Step.initAgg`: every byte zero, which is also the null
pointer on the targets): one store for one element, otherwise a loop, so
that its code does not grow with the object (`zeroBody`). -/
def zeroLoop (base : Expr .ptr) (es k : Nat) : LM Unit :=
  match bitsOf (8 * es) with
  | some w =>
    if k = 1 then emitI (.init base (constOf w false 0) 1) else do
    let i ← fresh .offset
    let p ← fresh .ptr
    emitI (.set i (constOf .b64 true 0))
    emit (.loop (zeroBody base es k w i p))
  | none => fail "zero initialisation of an element of an unsupported size"

/-- The number and size of the zero stores of a zero initialisation of a
subobject of type `q`: scalars and arrays of scalars by elements;
structures and unions, and arrays of them (and scalars of no store
width), byte by byte (`Step.initZero`: every byte zero). -/
def zeroShape (T : Target) (cs : Array Composite) (es : Array EnumInfo) (q : QualType) : Option (Nat × Nat) :=
  let elems := match q.ty with
    | .array (.mk et _ _) (.fixed n) => (C.scalarSize T es et).map ((n, ·))
    | t => (C.scalarSize T es t).map ((1, ·))
  match elems with
  | some (n, w) => if (bitsOf (8 * w)).isSome then some (n, w) else (C.objSize T cs es q.ty).map ((·, 1))
  | none => (C.objSize T cs es q.ty).map ((·, 1))

/-- The element kind and length of an array of a non-enumerated integer
type (the AST's `.int`; C17 6.2.5p17 counts enumerated types as integer
types too) of known length: the array shape `C.Step.initString` reads
(for its other premises see there). -/
def strArr? : CType → Option (IntKind × Nat)
  | .array (.mk (.int k) _ _) (.fixed n) => some (k, n)
  | _ => none

/-- The bytes of the first `count` code units of a string step, each `w`
bytes, little-endian (for its relation to `C.strInitBytes` see
`Proof.Lower.strInitBytes_split`). -/
def strData (w : Nat) (units : Array Nat) (count : Nat) : List (BitVec 8) :=
  (List.range count).flatMap fun j => C.bytesOfInt w (units.getD j 0 : Nat)

/-- The size of the next store when `n` bytes are left (`n > 0`): 8, 4
or 2 bytes while that many are left, else 1. `strStores` emits no store
when none are left, so `pieceLen 0` is never used. -/
def pieceLen (n : Nat) : Nat := if 8 ≤ n then 8 else if 4 ≤ n then 4 else if 2 ≤ n then 2 else 1

theorem pieceLen_pos (n : Nat) : 0 < pieceLen n := by unfold pieceLen; split <;> (try split) <;> (try split) <;> omega

/-- The size of the next piece depends only on the first 8 bytes, so
`strStores` need not count the rest (which would be quadratic). -/
theorem pieceLen_take {α : Type} (bs : List α) : pieceLen (bs.take 8).length = pieceLen bs.length := by
  rw [List.length_take]; unfold pieceLen
  by_cases h8 : 8 ≤ bs.length
  · rw [Nat.min_eq_left h8]; simp [h8]
  · rw [Nat.min_eq_right (by omega)]

/-- The stores of the bytes `bs` from offset `off` of the object of slot
`s`: pieces of 8, 4, 2 and 1 bytes (`pieceLen` of at most the first 8,
`pieceLen_take`, so the lowering is linear in the bytes), each an integer
constant of its bytes (`C.natOfBytes`), stored at its offset with
alignment 1. -/
def strStores (s : SlotId) (off : Nat) (bs : List (BitVec 8)) : LM Unit :=
  if _h : bs = [] then pure () else do
    let k := pieceLen (bs.take 8).length
    let some w := bitsOf (8 * k) | fail "a string initialisation piece of an unsupported size"
    let a ← offsetAddr (.slot s) off
    emitI (.init a (constOf w false (C.natOfBytes (bs.take k) : Nat)) 1)
    strStores s (off + k) (bs.drop k)
termination_by bs.length
decreasing_by
  have := pieceLen_pos (bs.take 8).length
  rw [pieceLen_take] at this ⊢
  have : bs.length ≠ 0 := by simpa using _h
  simp only [List.length_drop]; omega

/-- One initialisation step of the automatic object `x` (slot `s`, type
`ty`). A `.store` into a volatile scalar subobject, if it succeeds, is a
`vstore` (`initI`, which refuses the types outside `volOk`: floating
types and function pointers): the initialisation of a volatile object is
a volatile write (`C.Step.initVol`), made in the steps' order. The zero and string steps
lower to plain `init`s whatever the subobject's qualifiers. For a
volatile scalar or array subobject, `Typed.initStep` refuses them
(`C.hasVolatile`, `Slice.strArrOk`). `C.hasVolatile` does not look
through structure and union members, so an omitted member with a
volatile field passes it; the intake keeps that shape out separately
(docs/design/VOLATILE.md). -/
def initStep (X : SCtx) (s : SlotId) (ty : QualType) : InitStep → (floats : Bool := false) → LM Lc.Stmt
  | .store path e, fl => do
    let some (off, sty) := C.subobject X.E.T X.E.P.composites X.E.P.enums ty path.toList
      | fail "an initialiser of a subobject outside the lowering's scope"
    -- An `_Atomic` subobject is initialised at its non-atomic type's IR
    -- type (C17 7.17.2.1p2: initialisation is not an atomic operation;
    -- `C.Step.initV` writes at `C.accessOf`, its base's chunk). A
    -- volatile `_Atomic` subobject, by its own qualifier or an enclosing
    -- object's (`C.volAbove`, C17 6.5.2.3p3), is refused
    -- (docs/design/CONCURRENCY.md 1.4: no volatile atomic).
    if sty.ty.isAtomic && (sty.quals.volatile || C.volAbove X.E.P.composites ty path.toList) then
      fail "an initialiser of a volatile atomic object" else
    let t ← styOf X.E.P.enums X.E.T ⟨sty.ty.nonAtomic, sty.quals, sty.written⟩ fl
    let al ← alignOfQ X.E.T X.E.P.enums sty
    let (st, _) ← sub do
      let v ← asTy t (← needVal (← rvalue X.E e fl))
      let addr ← offsetAddr (.slot s) off
      initI X.E.T X.E.P.enums addr v al sty
    pure st
  | .zero path, _ => do
    let some (off, sty) := C.subobject X.E.T X.E.P.composites X.E.P.enums ty path.toList
      | fail "a zero initialisation of a subobject outside the lowering's scope"
    let some (n, w) := zeroShape X.E.T X.E.P.composites X.E.P.enums sty
      | fail "zero initialisation of an unsupported type"
    let (st, _) ← sub do
      let base ← offsetAddr (.slot s) off
      zeroLoop base w n
    pure st
  -- An array initialised from a string literal (`C.Step.initString`): the
  -- bytes of the units copied, in pieces (`strStores`), then the zero
  -- fill of the elements left over (`zeroLoop`: one store for one
  -- element, a loop for more).
  | .string path units count, _ => do
    let some (off, sty) := C.subobject X.E.T X.E.P.composites X.E.P.enums ty path.toList
      | fail "a string initialisation of a subobject outside the lowering's scope"
    let some (k, n) := strArr? sty.ty
      | fail "a string initialisation of other than an array of a known length of a non-enumerated integer type"
    let w := C.unitSize X.E.T k
    let (st, _) ← sub do
      strStores s off (strData w units count)
      if count < n then do
        let base ← offsetAddr (.slot s) (off + count * w)
        zeroLoop base w (n - count)
    pure st

/-- An initialisation step, or a run of zero initialisations of adjacent
subobjects lowered as one: from offset `off`, `k` elements of `es` bytes. -/
inductive InitGroup where
  | one (i : InitStep)
  | run (off es k : Nat)
  deriving Repr

/-- A zero initialisation of a subobject other than the whole object (a
nonempty path) of an object of type `ty`: the subobject's offset, and
the number and size of its elements (`zeroShape`). -/
def zeroAt (T : Target) (cs : Array Composite) (es : Array EnumInfo) (ty : QualType) : InitStep → Option (Nat × Nat × Nat)
  | .zero path =>
    if path.isEmpty then none else
    match C.subobject T cs es ty path.toList with
    | some (off, sty) => (zeroShape T cs es sty).map fun ke => (off, ke.1, ke.2)
    | none => none
  | _ => none

/-- The step `i` before the groups `gs` of the steps after it: merged
with the first group when both are zero initialisations, the first
group's subobjects right after `i`'s, of elements of one size. -/
def groupCons (T : Target) (cs : Array Composite) (es : Array EnumInfo) (ty : QualType) (i : InitStep) (gs : List InitGroup) :
    List InitGroup :=
  match zeroAt T cs es ty i, gs with
  | some (off, k, w), .run off' w' K :: gs' =>
    if off' = off + k * w ∧ w' = w then .run off w (k + K) :: gs' else .one i :: gs
  | some (off, k, w), .one j :: gs' =>
    match zeroAt T cs es ty j with
    | some (off', k', w') => if off' = off + k * w ∧ w' = w then .run off w (k + k') :: gs' else .one i :: gs
    | none => .one i :: gs
  | _, _ => .one i :: gs

/-- The initialisation steps of an object of type `ty`, grouped: runs of
zero initialisations of adjacent subobjects (`groupCons`), so that the
implicit zeros of a partly initialised array (`{ .a = { 1 } }`, one step
for each omitted element) are one loop, not a store each. -/
def initGroups (T : Target) (cs : Array Composite) (es : Array EnumInfo) (ty : QualType) : List InitStep → List InitGroup
  | [] => []
  | i :: rest => groupCons T cs es ty i (initGroups T cs es ty rest)

/-- One group of initialisation steps of the object of slot `s`, of type
`ty`: a step (`initStep`), or a run of zeros as one loop. -/
def initGroup (X : SCtx) (s : SlotId) (ty : QualType) : InitGroup → (floats : Bool := false) → LM Lc.Stmt
  | .one i, fl => initStep X s ty i fl
  | .run off es k, _ => do
    let (st, _) ← sub do
      let base ← offsetAddr (.slot s) off
      zeroLoop base es k
    pure st

/-- The zeroing of a whole structure or union, or array of them, before
its steps (`C.initPre`), lowered. -/
def initPreL (X : SCtx) (s : SlotId) (ty : QualType) : LM (List Lc.Stmt) :=
  if C.holdsComp ty.ty then do
    let st ← initStep X s ty (.zero #[])
    pure [st]
  else pure []

/-- The temporary holding the address of the result object of a
definition whose result is returned in memory (`C.retInMem`, psABI
§3.2.3; Quake Q5 PR C1b-ii-b): its lowering (`funcMem`) receives the
address in it, the function's temp entry parameter (`Lc.Func.resParam`),
and lowers its body with fresher temporaries only, so that no code of the body sets it (`resTemp`'s reservation,
decision D1 of the PR). -/
def resTemp : Temp .ptr := ⟨0⟩

/-- `return x;` in a definition whose result, of the structure `k`, is
returned in memory (`C.Step.retOutMem`): the `n` bytes of `x` copied
into the result object (`resTemp`), with zero at the structure's padding
bytes (`aggPad`, one of the stores `C.PadStore` allows, as for a
structure assignment), and the object's address returned. The code
exposes nothing: a return to the environment exposes the stored bytes'
pointer fragments (`Lc.Step.retOut`'s `Cfg.RetExpose`, as `retOutMem`'s
`ExposeFrags`, by `Lc.Func.resBytes`), and a return into a caller of the
units does not (`C.Step.retInternalMem`). The operand is the lvalue conversion of an
automatic object's name (`return x;`, the only form the intake admits,
#1359), whose lvalue `x` is not of a
volatile-qualified type (its annotation, as `Typed.retMem` checks it;
`C.Red.loadAgg` reads through such an lvalue only, and separately needs
no volatile member, `¬ VolIn`, C17 6.7.3p7). The conversion's own
annotation is not checked: its value has the unqualified type (C17
6.3.2.1p2), and `Typed.retMem` constrains only its unqualified type.
Any other operand is refused. -/
def retMem (X : ECtx) (e : Ast.Expr) (k : Nat) (floats : Bool := false) : LM Lc.Stmt :=
  match e with
  | .mk (.conv .lvalue x@(.mk (.var (.local _)) _ _ _) _ _ _) _ _ _ => do
    if x.ty.quals.volatile then fail "a volatile structure or union result" else
    match C.objSize X.T X.P.composites X.P.enums e.ty.ty with
    | some n =>
      let (s, b) ← sub (lvalue X x floats)
      pure (.seq s (.seq (.instr (.copy (.temp resTemp) b n (aggPad X.T X.P.composites X.P.enums k n)))
        (.ret (some ⟨.ptr, .temp resTemp⟩))))
    | none => fail "a structure or union result of unknown size"
  | _ => fail "a structure or union result that is not the value of an automatic object"

mutual
/-- Lower a statement (with `floats`, the floats slice: `rvalue`). -/
def stmt (X : SCtx) : Ast.Stmt → (floats : Bool := false) → LM Lc.Stmt
  -- A statement expression at statement position (`Stmt.voidStmtExpr?`):
  -- its statements, in sequence (`C.Step.stmtExprS`, its statements,
  -- `C.Step.stmtExprVoid`; it has no objects, so no `scope`), when they
  -- are of the forms the intake admits (`seStmtsOk`: no label, so no
  -- jump finds one inside the lowered statements that the semantics'
  -- `C.seek` does not).
  | .expr e, fl =>
    match h : Frontend.Stmt.voidStmtExpr? (.expr e) with
    | some body =>
      if Frontend.seStmtsOk body then stmts X body fl
      else fail "a statement expression whose statements are outside the slice"
    | none => exprStmt X e fl
  | .init x steps, fl => do
    let some s := X.E.slotOf x | fail s!"the initialised object '{x}' is not an object of the function"
    let some lv := X.vars.find? (·.name == x) | fail s!"the initialised object '{x}' has no declaration"
    -- A structure or union is zeroed first (`C.Step.initAgg`, `C.initPre`).
    let pre ← initPreL X s lv.type
    let ss ← (initGroups X.E.T X.E.P.composites X.E.P.enums lv.type steps.toList).mapM (initGroup X s lv.type · fl)
    pure (seqList (pre ++ ss))
  | .block xs body, fl => do
    let ss ← xs.toList.mapM fun x => match X.E.slotOf x with
      | some s => pure s
      | none => fail s!"the block's object '{x}' is not an object of the function"
    pure (.scope ss (← stmts X body fl))
  | .ite c t e, fl => do
    let (sc, ⟨_, _, ec⟩) ← condStmt X c fl
    pure (.seq sc (.ite ec (← stmt X t fl) (← stmt (X.shift (nlabels t)) e fl)))
  | .while c body, fl => do
    let test ← loopTest X c fl
    let b ← stmt X.loopBody body fl
    pure (.loop (.seq test (.block b)))
  | .doWhile body c, fl => do
    let b ← stmt X.loopBody body fl
    let test ← loopTest X c fl
    pure (.loop (.seq (.block b) test))
  | .for c step body _, fl => do
    let test ← match c with
      | some c => loopTest X c fl
      | none => pure .skip
    let b ← stmt X.loopBody body fl
    let st ← match step with
      | some e => stepStmt X e fl
      | none => pure .skip
    pure (.loop (.seq test (.seq (.block b) st)))
  | .break, _ => match X.brk with
    | some n => pure (.exit n)
    | none => fail "break outside a loop"
  | .continue, _ => match X.cont with
    | some n => pure (.exit n)
    | none => fail "continue outside a loop"
  | .ret (some e), fl =>
    match e.ty.ty with
    | .composite k => retMem X.E e k fl
    | _ => do
      let (s, v) ← sub (rvalue X.E e fl)
      pure (.seq s (.ret v))
  | .ret none, _ => pure (.ret none)
  | .null, _ => pure .skip
  | .switch e body, fl => do
    let (sc, ⟨_, _, ev⟩) ← switchVal X e fl
    pure (.seq sc (.switch ev (← stmt X.switchBody body fl)))
  | .case lo hi t, fl => do pure (.case X.lb lo hi (← stmt (X.shift 1) t fl))
  | .default t, fl => do pure (.dflt X.lb (← stmt (X.shift 1) t fl))
  | .label l t, fl => do
    if X.lab l = some X.lb then pure (.label X.lb (← stmt (X.shift 1) t fl))
    else fail s!"the label '{l}' is not numbered in source order"
  | .goto l, _ => match X.lab l with
    | some n => pure (.goto n [])
    | none => fail s!"'goto {l}' has no label in the function"
  -- Milestone 9 (docs/design/VLA.md section 4.1): a declarator's bound
  -- (`C.Step.vlaBoundV`): its value initialises the hidden bound object;
  -- a variably modified declaration that allocates nothing does nothing
  -- (`C.Step.vmDeclS`, `C.Step.vmStaticS`).
  | .vlaBound x sz, fl => do
    let (s, _) ← sub do
      let ⟨_, _, e⟩ ← asInt (← needVal (← rvalue X.E sz fl))
      boundInit X.E.slotOf X.E.T X.E.P.enums x e
    pure s
  | .vmDecl _, _ | .vmStatic .., _ => pure .skip
  | .vlaAlloc .., _ | .vlaFree _, _ | .vlaExit .., _
  | .asm .., _ | .pragma _, _ | .computedGoto _, _ => fail "a statement outside the lowering's scope"
  termination_by s => sizeOf s
  decreasing_by all_goals first | exact Frontend.Stmt.voidStmtExpr?_sizeOf h | decreasing_tactic

def stmts (X : SCtx) : Array Ast.Stmt → (floats : Bool := false) → LM Lc.Stmt
  | ⟨ss⟩, fl => do pure (seqList (← stmtList X ss fl))
  termination_by ss => sizeOf ss

def stmtList (X : SCtx) : List Ast.Stmt → (floats : Bool := false) → LM (List Lc.Stmt)
  | [], _ => pure []
  | s :: ss, fl => do
    let s' ← stmt X s fl
    pure (s' :: (← stmtList (X.shift (nlabels s)) ss fl))
  termination_by ss => sizeOf ss
end

/-! ### The entry of a function with volatile parameters -/

/-- The volatile parameters' initialisations that a function with
volatile parameters makes on entry (`C.volEntry`), in parameter order:
each one's object initialised with the value its binding stored
(`C.paramRead`), a volatile write (`C.Step.initVol`). -/
def entryInits (body : FunctionBody) : List Ast.Stmt :=
  body.params.toList.filterMap fun p =>
    if p.var.type.quals.volatile then some (.init p.var.name #[.store #[] (C.paramRead p)]) else none

theorem volEntry_eq (body : FunctionBody) :
    C.volEntry body = .block #[] ((entryInits body).toArray.push body.body) := rfl

/-- The statement a definition runs on entry, as the C semantics' call
chooses it (`C.CallStep.internal`, `C.CallStep.internalVol`): `C.volEntry`
for a function with a volatile parameter, else its body. -/
def entrySrc (body : FunctionBody) : Ast.Stmt :=
  if C.hasVolParam body then C.volEntry body else body.body

/-- **The statement a definition runs on entry, lowered** (`entrySrc`):
`C.volEntry`'s block for a function with a volatile parameter, else its
body. The volatile parameters' initialisations' reads (`C.paramRead`)
are `entry` reads by their marker and shape (`convKind`) when `X`'s entry-read test
is the body's (`X.E.entryAt = entryAtOf body`, as `funcScalar` and
`funcMem` set it). With the default test they are ordinary loads; with
another, each read's kind is whatever that test gives it. -/
def entryStmt (X : SCtx) (body : FunctionBody) (floats : Bool := false) : LM Lc.Stmt :=
  stmt X (entrySrc body) floats

/-! ### Functions and units -/

/-- Run a lowering from the empty state. -/
def run {α : Type} (x : LM α) : Except CompileError α := (x.run {}).map (·.1)

def liftOpt {α : Type} (msg : String) : Option α → Except CompileError α
  | some a => .ok a
  | none => .error (.internal "lower" msg)

/-- The linkage of a symbol as a reference: internal unless external. -/
def refOf (symbol : String) (l : Linkage) : SymRef := ⟨symbol, l != .external⟩

/-- Run a lowering from the state whose next fresh temporary is `n`. -/
def runFrom {α : Type} (n : Nat) (x : LM α) : Except CompileError α := (x.run { next := n }).map (·.1)

/-- **The type a definition is entered at by the compiled code**: its
entry type (`Slice.defType`), and, for a result returned in memory
(`C.retInMem`, psABI §3.2.3), a pointer to the result type as the
result and as a first parameter, the address of the result object the
caller passes and gets back (`C.InArgs.mem`, `C.Step.retOutMem`). -/
def entryType (T : Target) (P : UnitView) (f : FunctionDecl) (body : FunctionBody) : FunType :=
  if C.retInMem T P.composites P.enums f.type.ret.ty then
    match Frontend.Slice.defType f body with
    | .mk _ ps v p => .mk (.mk (.pointer f.type.ret) {} none) (.mk (.pointer f.type.ret) {} none :: ps) v p
  else Frontend.Slice.defType f body

/-- Lower a function definition with a scalar or `void` result (one of
the lowering's types, `sigOf?`; it refuses any other, a structure result
in registers included). Its parameters and locals are slots
`0, 1, …` in the order of the frontend's `params` and `locals`, a
`const` object's bits read-only and a volatile one's volatile by its
declared type, one in C17 6.3.2.1p2's case `register`-like
(`C.regLikeIn`, which gives the condition), of the alignment of the
object's block (`C.localAlign`), of its declared type with the unit's
tables (`SlotDecl.type`, `Func.tables`, as `C.Linked.declTy`). Its body
is the lowering of the statement it is entered at (`entryStmt`). -/
def funcScalar (T : Target) (P : UnitView) (f : FunctionDecl) (body : FunctionBody) (floats : Bool := false) :
    Except CompileError Lc.Func := do
  let vars := body.params.toList.map (·.var) ++ body.locals.toList
  let slots ← vars.zipIdx.mapM fun (v, i) => do
    let size ← liftOpt s!"the object '{v.name}' has a type of no size" (C.objSize T P.composites P.enums v.type.ty)
    pure ({ id := i, size, align := C.localAlign T P.composites P.enums v, regLike := C.regLikeIn body v,
               type := v.type } : SlotDecl)
  let params ← body.params.toList.zipIdx.mapM fun (p, i) => do
    let t ← liftOpt s!"the parameter '{p.var.name}' has a type outside the lowering's" (styOf? P.enums T p.var.type.ty floats)
    pure (i, t)
  let sig ← liftOpt s!"the function '{f.name}' has a type outside the lowering's"
    (sigOf? P.enums T (Frontend.Slice.defType f body) floats)
  -- A variadic definition records its named parameters' initial offsets
  -- (`C.vaFixed`, as `C.CallStep.internalVa` computes them; `IR.VaEntry`).
  let va ← vaOf T P.enums f body
  let L := labs body.body
  let X : SCtx := { E := { T, P, slotOf := fun x => vars.findIdx? (·.name == x),
                           lab := fun x => L.idxOf? (some x), entryAt := entryAtOf body }, vars }
  let b ← run (entryStmt X body floats)
  -- The `goto`s' paths, from the lowered body (`Lc.Func.check`'s `gotosOk`).
  let b := setPaths b b
  -- The presumed positions of the body's nodes (`LowerPos.sitePos`),
  -- which no semantics reads.
  let d := LowerPos.defPos f
  pure { name := refOf f.symbol f.linkage, sig, slots,
         tables := { target := T, comps := P.composites, enums := P.enums }, params, va, body := b,
         pos := LowerPos.sitePos d { body with body := entrySrc body } b, declPos := some d,
         dbg := LowerDbg.tables { body with body := entrySrc body } b }

/-- **The refusal of a `const` common definition** (issue #1077): a
common definition (`GlobalVar.isCommonDef`) whose type is `const`
(`C.constObj`). Its read-only flag is a declaration's (`global`), so its
lowered global would be read-only, while the startup block of the
symbol's definition, its own or another unit's, may have a bit the model
lets a store change (`C.Block.WritableAt`: a type `constCovered` does not
accept in the defining unit; in C a store through a non-`const` lvalue is
undefined, C17 6.7.3p6, but the model's type walk cannot establish full
`const` coverage); placing it writable instead would make `linkWith`
refuse the link when a foreign definition in `.rodata` preempts it
(`readOnlyObject`, `common_rodata_link`). A
completeness limit (docs/COMPLETENESS.md), the code
`lower.const-common`; GCC's default is `-fno-common`. -/
def constCommonCheck (g : GlobalVar) : Except CompileError Unit :=
  if g.isCommonDef && C.constObj g.type then
    .error (.rejected #[Frontend.Slice.Rejection.mk "lower.const-common"
      s!"the global '{g.name}' is a common definition (a tentative definition under -fcommon or the common attribute) of a const type, outside the slice"
      (some g.loc)])
  else .ok ()

/-- **Lower a function definition whose result is returned in memory**
(`C.retInMem`, psABI §3.2.3; Quake Q5 PR C1b-ii-b), as `funcScalar`
lowers the others, with `resTemp` as the temp entry parameter
(`Lc.Func.resParam`): the compiled code receives the caller's address
there, before the parameters, with no slot or block for it (`C.InArgs.mem`
keeps it as call metadata, `C.Act.resDest`), and returns it
(`entryType`). The statement the definition is entered at (`entryStmt`:
the body, or for a volatile parameter `C.volEntry`'s block, whose
parameter initialisations run first, after the result pointer is
received and before the body) is lowered with temporaries from 1, so that it
never sets `resTemp`; `return x;` copies into the object it addresses (`retMem`).
A definition reaching its closing `}` returns `.void`, any INTEGER
bits at the ABI, as `C.Step.retOutMemMissing` gives. Not variadic:
the environment calls in to no variadic definition, and the slice
refuses calls of such a definition. -/
def funcMem (T : Target) (P : UnitView) (f : FunctionDecl) (body : FunctionBody) (floats : Bool := false) :
    Except CompileError Lc.Func := do
  let vars := body.params.toList.map (·.var) ++ body.locals.toList
  let slots ← vars.zipIdx.mapM fun (v, i) => do
    let size ← liftOpt s!"the object '{v.name}' has a type of no size" (C.objSize T P.composites P.enums v.type.ty)
    pure ({ id := i, size, align := C.localAlign T P.composites P.enums v, regLike := C.regLikeIn body v,
               type := v.type } : SlotDecl)
  let params ← body.params.toList.zipIdx.mapM fun (p, i) => do
    let t ← liftOpt s!"the parameter '{p.var.name}' has a type outside the lowering's" (styOf? P.enums T p.var.type.ty floats)
    pure (i, t)
  let sig ← liftOpt s!"the function '{f.name}' has a type outside the lowering's"
    (sigOf? P.enums T (entryType T P f body) floats)
  if f.type.variadic then .error (.internal "lower" s!"the variadic function '{f.name}' returns its result in memory") else
  let L := labs body.body
  let X : SCtx := { E := { T, P, slotOf := fun x => vars.findIdx? (·.name == x),
                           lab := fun x => L.idxOf? (some x), entryAt := entryAtOf body }, vars }
  let b ← runFrom 1 (entryStmt X body floats)
  let b := setPaths b b
  let d := LowerPos.defPos f
  pure { name := refOf f.symbol f.linkage, sig, slots,
         tables := { target := T, comps := P.composites, enums := P.enums }, params,
         resParam := some ⟨.ptr, resTemp⟩, resBytes := C.objSize T P.composites P.enums f.type.ret.ty, va := none,
         body := b,
         pos := LowerPos.sitePos d { body with body := entrySrc body } b, declPos := some d,
         dbg := LowerDbg.tables { body with body := entrySrc body } b }

/-- Lower a function definition: `funcMem` for a result returned in
memory (`C.retInMem`), `funcScalar` otherwise. -/
def func (T : Target) (P : UnitView) (f : FunctionDecl) (body : FunctionBody) (floats : Bool := false) :
    Except CompileError Lc.Func :=
  if C.retInMem T P.composites P.enums f.type.ret.ty then funcMem T P f body floats else funcScalar T P f body floats

/-- Lower a global object. A tentative definition is zero-initialised
(C11 6.9.2p2), a declaration has no initialiser. A declaration of a
`const` object that is not a definition (nor a tentative one) is read-only, whatever the
frontend's placement flag (`GlobalVar.readOnly`, which the frontend sets
by its `isReadOnlyObject` for `const` objects with no volatile part,
tentative definitions included): its definition may be in a foreign read-only section, and
in C a store to it is undefined (its startup block is read-only storage,
`object false`, when every declaration is `const`: `C.InitBlock.objEnv`).
A definition is placed read-only only when the frontend places it so
and every bit of it is `const` (`constCovered`, sound by
`Proof.CStep.constAt_of_constCovered`): its startup block is `object
true`, and C lets the program modify every bit its type does not make
`const` (`C.Block.WritableAt`), so placing a definition with such a bit
in `.rodata` would make the machine fault where C is defined. A `const`
stored definition whose type the check does not accept (one with an
enumerated type, or nested deeper than `constCoverFuel`) is placed
writable (its section is `globalKind`'s: `.data`, or `.bss` when it is
all zeros).
A common definition (`GlobalVar.isCommonDef`) is marked `common`, and
emission requests it as `.comm` (docs/design/COMMONS.md, section 2). It
has no storage of its own, so its read-only flag is a declaration's
(`C.constObj` of its type): the object is a strong provider's when one
exists, ours or foreign, and the linked source then reads the common as
a declaration (`C.Linked.rewriteCommons`); when common storage wins, the
link allocates it writable whatever the flag says. A `const` common
definition is refused (`constCommonCheck`). -/
def global (T : Target) (cs : Array Composite) (es : Array EnumInfo) (g : GlobalVar) : Except CompileError Lc.Global := do
  -- The refusal of a `const` common comes first, so that its code is the
  -- diagnostic whatever else the type is (volatile, or of no size here).
  let _ ← constCommonCheck g
  -- An object with a volatile part only of the shapes `volScopeB` admits
  -- (volatile part (c), c-2c: integer and pointer scalars and fixed
  -- arrays of them; the intake's `Bounds.volShape`, the same predicate,
  -- refuses the others, and `Slice.volObjTy` the pointers too).
  let _ ← liftOpt s!"the global '{g.name}' has a volatile part of a shape the lowering does not admit"
    (if C.hasVolatile g.type && !volScopeB constCoverFuel g.type then none else some ())
  let size ← liftOpt s!"the global '{g.name}' has a type of no size" (C.objSize T cs es g.type.ty)
  let init := if g.status == .declaration then none else
    some ((g.init.map (·.flat)).getD #[.zeros size])
  let readOnly := C.constObj g.type &&
    ((g.readOnly && constCovered T cs es g.type) || g.status == .declaration || g.isCommonDef)
  pure { name := refOf g.symbol g.linkage, size, align := g.align, readOnly, init, common := g.isCommonDef }

/-- The read-only global of a string literal (C11 6.4.5p6: an array of
static storage duration; p7: modifying it is undefined): of the literal's
symbol `.str.N`, internal to its unit, as large and as aligned as its
startup block (`C.StrBlock`), holding its code units, each an integer of
the element type's width (`C.unitBytes`). -/
def strGlobal (T : Target) (d : StringData) : Lc.Global :=
  let w := C.unitSize T d.elem
  { name := ⟨d.symbol, true⟩, size := d.units.size * w, align := (T.intLayout d.elem).align,
    readOnly := true, init := some (d.units.map (DataItem.int w ·)) }

/-- The symbols of a unit, as references, in the C semantics' order
(`C.unitSyms`): the objects it defines, or declares and uses
(`C.usedSyms`), or declares and retains (`keep`, `C.Linked.retained`),
then the functions it defines or uses (`keep` names no functions). An
unused declaration that is not retained contributes no entry of this
unit (another unit's definition still makes the name a symbol of the
link), so that block `i` of the linked startup memory is the same
symbol for the C units and for their lowerings. -/
def unitRefs (P : Program) (keep : List String := []) : List SymRef :=
  (P.globals.toList.filter fun g =>
      g.status != .declaration || (C.usedSyms P).contains g.symbol || keep.contains g.symbol).map
      (fun g => refOf g.symbol g.linkage) ++
    (P.functions.toList.filter fun f => f.body.isSome || (C.usedSyms P).contains f.symbol).map
      (fun f => refOf f.symbol f.linkage)

/-- The external symbols of a unit that have a `visibility` attribute,
with whether it is hidden (`Lc.Unit.visAttrs`): the intake admits only
the default and hidden ones (`Slice.checkAttrs`). GCC ignores the
visibility of an internal symbol, and so does emission. -/
def visAttrs (P : Program) : List (String × Bool) :=
  (P.globals.toList.filterMap fun g => if g.linkage == .external then
      g.attrs.visibility.map fun v => (g.symbol, v == .hidden) else none) ++
    P.functions.toList.filterMap fun f => if f.linkage == .external then
      f.attrs.visibility.map fun v => (f.symbol, v == .hidden) else none

/-- Whether the lowered declaration of a function of type `t` fixes only
a prefix of a call's parameters (`Lc.FuncDecl.variadic`): for a variadic
prototype, and for every type without a prototype. The prefix is the
type's parameter list as lowered; for the declarations the slice admits
without a prototype it is empty (`Slice.unprotoDeclOk`'s shape check). -/
def declVariadic (t : FunType) : Bool := t.variadic || !t.prototyped

/-- Lower a translation unit (with `floats`, the floats slice: `styOf?`).
`keep` names the declarations the link retains (`C.Linked.retained`:
the common definitions its rewrites made declarations, docs/design/COMMONS.md,
section 3), which stay symbols and globals of the unit as `C.unitSyms`
keeps them; the compiler lowers each unit as elaborated, with none. -/
def unit (T : Target) (P : Program) (floats : Bool := false) (keep : List String := []) :
    Except CompileError Lc.Unit := do
  let syms := unitRefs P keep
  -- The objects the unit defines, or declares and uses or retains (as
  -- `unitRefs`: an unused declaration that is not retained, one from a
  -- header, say, contributes no entry of this unit: no symbol, no
  -- startup block and no part of the unit's interface).
  let globals ← (P.globals.toList.filter fun g =>
    g.status != .declaration || (C.usedSyms P).contains g.symbol || keep.contains g.symbol).mapM
      (global T P.composites P.enums)
  -- The declarations the unit uses (as `unitRefs`: an unused prototype,
  -- one from a header, say, contributes no entry of this unit and is no
  -- part of the unit's interface). Declarations whose types are
  -- outside the lowering's (unused, as the slice check makes sure) are
  -- left out too. A declaration without a prototype (`T f();`, of the
  -- shape `Slice.unprotoDeclOk` admits, called only directly with no
  -- arguments, `Slice.unprotoCallOk`) fixes no parameter: it is lowered
  -- as a variadic declaration with no named parameters, whose empty
  -- prefix any call with its result agrees with (`Lc.DeclSigOK`). That
  -- is what another unit's call through a C17-compatible prototype
  -- (6.7.6.3p15: no ellipsis, parameters the promotions leave unchanged)
  -- needs; the prefix check alone would also take prototypes C17 makes
  -- incompatible, which C's own check (`C.ExtDefOK`, `Linked.WF`) rules out.
  let decls := P.functions.toList.filterMap fun f =>
    if f.body.isNone && (C.usedSyms P).contains f.symbol then
      (sigOf? P.enums T f.type floats).map fun sig =>
        ({ name := refOf f.symbol f.linkage, sig, variadic := declVariadic f.type } : Lc.FuncDecl)
    else none
  let funcs ← P.functions.toList.filterMapM fun f => match f.body with
    | some b => some <$> func T P.view f b floats
    | none => pure none
  -- The string literals' objects: their symbols (`Lc.Unit.strs`, whose
  -- blocks follow every unit's symbols', `C.Linked.statics`) and their
  -- read-only globals (`strGlobal`).
  let strs := P.strings.toList.map (·.symbol)
  let globals := globals ++ P.strings.toList.map (strGlobal T)
  pure { target := P.target, syms, strs, globals, decls, funcs, visAttrs := visAttrs P }

end Lower

/-- Every reason the unit is outside the source domain: the first slice
(`Slice.check`), its bounds (`Bounds.check`) and its symbol names
(`Names.check`). -/
def sourceRejections (p : Program) : Array Frontend.Slice.Rejection :=
  Frontend.Slice.check p ++ Frontend.Bounds.check p ++ Frontend.Names.check p

/-- **The intake's decision**, the one function both `lower` and the
driver's `-fsyntax-only` call (`Driver.frontendSlice`), so that the two
cannot drift apart: `.ok` exactly on the units of the totality premise
`Main.TotalIntakeStatement` (`Intake ∧ Bounds ∧ Names`, with `Intake`
the first slice, `Typed` and `Scoped`; `Main.sourceCheck_ok_iff`).
A unit failing `Slice.check`, `Bounds.check` or `Names.check` is
rejected with every reason of the three (`sourceRejections`), which
take precedence: only when there is none, a unit without the typing and scoping facts the
lowering and the pipeline rely on (`Frontend.Typed` and
`Proof.Progress.Scoped`, which the frontend's `WellTyped` implies with
`InSlice`: `Proof.WellTyped.typed_of` and `scoped_of_wt`) is an internal error: the lowering's correctness is proved for
`Typed` and `Scoped` units only (`Proof.Lower.CorrectStatement`), so
that a successful lowering carries them.

A caller must check the frontend's `WellTyped` judgement first
(`LeanCFrontend.Check.checkWellTyped`), as the driver does: `Typed` does not
check all of C's constraints on `switch` (a promoted controlling
expression, `case` and `default` only inside a `switch`, distinct `case`
values, at most one `default`; docs/TRUST.md, *Callers of the AST API
check `WellTyped` first*), so an AST violating one is accepted here and
compiled by the semantics' rules, which then describe no C program. -/
def sourceCheck (p : Program) : Except CompileError Unit :=
  let rs := sourceRejections p
  if rs.isEmpty then
    if Frontend.Typed.check p && Proof.Progress.Scoped.check p then .ok ()
    else .error (.internal "lower" "the unit does not have the facts of Typed and Scoped")
  else .error (.rejected rs)

/-- Lower one translation unit for the C-level target `T` (the back
end's, `Backend.cTarget`; milestone 13, R3): if the intake does not
accept it (`sourceCheck`), the intake's error unchanged (a rejection, or
its internal error); otherwise, if the unit's recorded target name
(`Program.target`) is not `T.name`, an internal error; otherwise lower
it at `T`, with the floats slice (#692, S3b).

The intake is still x86-64's (`Slice.checkAt` requires the recorded
name `Slice.targetName`, x86-64 Linux's; per-target intake is milestone
13's S2), so at `T := Target.x86_64_linux` the name check never fails on
an accepted unit (`Proof.Lower.sourceCheck_target`,
docs/COMPLETENESS.md, row 3b), and at a `T` whose name is not x86-64
Linux's no unit reaches `Lower.unit`. The check compares names
only, not the targets' other fields; it is made here so that a back end
never lowers a unit whose recorded name is another target's, whatever
the intake becomes. -/
def lowerFor (T : Target) (p : Program) : Except CompileError Lc.Unit :=
  match sourceCheck p with
  | .ok () =>
    if p.target == T.name then Lower.unit T p true
    else .error (.internal "lower" s!"the unit was elaborated for '{p.target}', not the back end's target '{T.name}'")
  | .error e => .error e

/-- The lowering at x86-64 Linux, the C-level target of the x86-64 back
end (`Backend.x64.cTarget`): `lowerFor Target.x86_64_linux`
(`Proof.Lower.lowerFor_x86_64`), whose name check never fails on a
unit the intake accepts, and the specialisation the lowering's proofs
and the composition are stated about. It is defined without the check so
that those proofs see the intake's decision and `Lower.unit` directly.
It goes when they are stated over the supported targets (milestone 13,
R4a, `Target.Supported`;
docs/design/AARCH64.md). -/
def lower (p : Program) : Except CompileError Lc.Unit :=
  match sourceCheck p with
  | .ok () => Lower.unit Target.x86_64_linux p true
  | .error e => .error e

end VerifiedCC.Compile
