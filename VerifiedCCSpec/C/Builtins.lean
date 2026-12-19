/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Env

/-!
# The remaining builtins: object sizes, overflow predicates, checking functions

Helper definitions for GCC's builtins that the first slices did not
cover (docs/C-SEMANTICS.md, *Builtins*, *Object sizes and the checking
functions*):

* `objSizeUnknown`: the value of `__builtin_object_size(p, type)` and
  `__builtin_dynamic_object_size(p, type)`, which the semantics fixes as
  GCC's "unknown" answer (`Red.objectSize`);
* `fltBuiltinOp`: the C view's operation of `__builtin_fabs` and
  `__builtin_sqrt` (`Red.fltBuiltin`);
* `FitsBits`: the range check of `__builtin_add_overflow_p` and the
  others (`Red.overflowP`);
* `ChkSpec`, `chkSpec?` and `Contract.chk`: the contract shape of the
  checking functions `__memcpy_chk`, `__strcpy_chk`, `__sprintf_chk`, ...
  that `__builtin___memcpy_chk` and the others call. They are ordinary
  functions of the environment; the semantics gives them no rule of their own.
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

/-! ### Object sizes -/

/-- The value of `__builtin_object_size(p, type)` (and of
`__builtin_dynamic_object_size`), of the integer type `k` (`size_t`): GCC's
"unknown" answer, `(size_t)-1` for `type` 0 and 1 (a maximum: no upper
bound is known) and 0 for `type` 2 and 3 (a minimum: no lower bound is
known). GCC's manual (*Object Size Checking*) allows it whenever the
object `p` points to is not determined at compile time, which is the
implementation's choice, so it is always a correct answer. The frontend
gives only `type` 0 to 3; another has no value. -/
def objSizeUnknown (T : Target) (k : IntKind) (type : Nat) : Option Int :=
  if type = 0 ∨ type = 1 then some (convInt T k (-1))
  else if type = 2 ∨ type = 3 then some 0
  else none

/-! ### Overflow predicates -/

/-- `x` is a value of the `width`-bit signed (`signed`) or unsigned integer
range: the check of `__builtin_add_overflow_p(a, b, c)` and the others
(GCC's manual, *Integer Overflow Builtins*), whose `c` gives the range
(its type, or the width of its bit-field). -/
def FitsBits (signed : Bool) (width : Nat) (x : Int) : Prop :=
  if signed then FitsSigned width x else 0 ≤ x ∧ x < 2 ^ width

instance (signed : Bool) (width : Nat) (x : Int) : Decidable (FitsBits signed width x) := by
  unfold FitsBits; split <;> infer_instance

/-! ### Floating builtins -/

/-- The C view's unary operation of a floating builtin: `__builtin_fabs`
and `__builtin_sqrt`, on `double` (for which the frontend converts the
operand to `double`; `Red.fltBuiltin` steps only a node of type `double`
on a `double` operand, so `fabsf` and `fabsl`, the `fabs` node at `float`
and `long double`, have no step once their operand is a value, a `long
double` of `double`'s format included, and are outside `NodeInSlice`;
their operand is still evaluated first, and may itself step or be
undefined). -/
def fltBuiltinOp : Builtin → Option IEEEFloat.C.UnOp
  | .fabs => some .fabs
  | .sqrt => some .sqrt
  | _ => none

/-- `sqrt` has a domain error on `a` (C17 7.12.7.5p2, 7.12.1p2): `a` is
negative and not `-0.0` (`-inf` included); a NaN has none. With
`math_errhandling & MATH_ERRNO`, as glibc's default, it sets `errno` to
`EDOM`, an effect on the environment's state that the semantics does not
model, so such a call is outside it (`Red.fltBuiltin` has no step). -/
def sqrtDomainError (a : BitVec 64) : Bool :=
  IEEEFloat.Bits.sign (f := .binary64) a && !IEEEFloat.Bits.isZero (f := .binary64) a &&
    !IEEEFloat.Bits.isNaN (f := .binary64) a

/-! ### The checking functions (`__*_chk`)

`__builtin___memcpy_chk(d, s, n, os)` and the other checking builtins are
calls of the environment's functions `__memcpy_chk`, ... (lean-c-frontend
`docs/AST.md`, *Builtins*), with one or two arguments more than the
unchecked function `memcpy`: `os`, the number of bytes left in the object
the destination points to, or `(size_t)-1` if it is not known, and for the
formatted output functions a `flag`, passed on unchanged, which may ask
for implementation-specific further checks (GCC's manual, *Object Size
Checking*). The checking function behaves as the unchecked function,
except that it terminates the program abnormally when it detects that
the destination would overflow (glibc's `__chk_fail` writes a diagnostic
and aborts). With an unknown size, `(size_t)-1`, the size check never
fires (`Contract.chk`), and GCC calls the unchecked function instead
unless further checks are asked for: a formatted output call with a
nonzero `flag` may still be a checking call, and may still abort
(`ChkSpec.MayFire`). -/

/-- How a checking function decides that its destination would overflow:
by an argument (`arg i`: the function writes at most the value of
argument `i` bytes, and the check fires exactly when `os` is smaller:
`memcpy`'s `n`, C17 7.24.2.1p2; `memset`'s `n`, 7.24.6.1p2; `strncpy`'s
`n`, which it always writes, 7.24.2.4p2-3; `snprintf`'s `n`, 7.21.6.5p2),
or by the contents of memory: the length of a string or of the
formatted output. `zeroFirst` (`strcat`, `strncat`, `sprintf`,
`vsprintf`): the function refuses an `os` of 0 before it reads anything
(glibc's `__strcat_chk`, `__strncat_chk`, `__sprintf_chk`), so that case
is decided by the argument. This is the library's order of work, not a
consequence of a write: a successful `strncat` with `n` 0 may leave the
destination's terminator as it is. `content` (`strcpy`, `stpcpy`): the function
reads its source before it compares (glibc's `__strcpy_chk` takes
`strlen` of it first), so even an `os` of 0 is decided only after memory
is read. -/
inductive ChkNeed where
  | arg (i : Nat)
  | content
  | zeroFirst
  deriving DecidableEq, Repr

/-- A checking function: the unchecked function it checks (`base`), the
position of its object-size argument and how it is checked (`size`;
none for `__printf_chk`), and the position of its `flag` argument (none
for the memory and string functions). -/
structure ChkSpec where
  base : String
  size : Option (Nat × ChkNeed)
  flag : Option Nat
  deriving DecidableEq, Repr

/-- The checking functions the frontend calls (lean-c-frontend
`Ast.chkBuiltinType`, `docs/AST.md`, *Builtins*), with GCC's prototypes:
`__memcpy_chk(d, s, n, os)`, `__strcpy_chk(d, s, os)`,
`__sprintf_chk(s, flag, os, fmt, ...)`, `__snprintf_chk(s, n, flag, os,
fmt, ...)`, `__printf_chk(flag, fmt, ...)`. -/
def chkSpec? : String → Option ChkSpec
  | "__memcpy_chk" => some ⟨"memcpy", some (3, .arg 2), none⟩
  | "__memmove_chk" => some ⟨"memmove", some (3, .arg 2), none⟩
  | "__mempcpy_chk" => some ⟨"mempcpy", some (3, .arg 2), none⟩
  | "__memset_chk" => some ⟨"memset", some (3, .arg 2), none⟩
  | "__strcpy_chk" => some ⟨"strcpy", some (2, .content), none⟩
  | "__stpcpy_chk" => some ⟨"stpcpy", some (2, .content), none⟩
  | "__strcat_chk" => some ⟨"strcat", some (2, .zeroFirst), none⟩
  | "__strncpy_chk" => some ⟨"strncpy", some (3, .arg 2), none⟩
  | "__stpncpy_chk" => some ⟨"stpncpy", some (3, .arg 2), none⟩
  | "__strncat_chk" => some ⟨"strncat", some (3, .zeroFirst), none⟩
  | "__sprintf_chk" => some ⟨"sprintf", some (2, .zeroFirst), some 1⟩
  | "__vsprintf_chk" => some ⟨"vsprintf", some (2, .zeroFirst), some 1⟩
  | "__snprintf_chk" => some ⟨"snprintf", some (3, .arg 1), some 2⟩
  | "__vsnprintf_chk" => some ⟨"vsnprintf", some (3, .arg 1), some 2⟩
  | "__printf_chk" => some ⟨"printf", none, some 0⟩
  | "__vprintf_chk" => some ⟨"vprintf", none, some 0⟩
  | _ => none

/-- The positions of the arguments the unchecked function does not have. -/
def ChkSpec.extra (k : ChkSpec) : List Nat := (k.size.map (·.1)).toList ++ k.flag.toList

/-- The arguments of the unchecked function: those of the checking
function without `os` and `flag`. -/
def ChkSpec.baseArgs {α : Type} (k : ChkSpec) (args : List α) : List α :=
  (args.zipIdx.filter fun p => !k.extra.contains p.2).map (·.1)

/-- The value of an ABI argument of class INTEGER, as a natural number.
The arguments it is used for (`os`, `flag` and the lengths) have integer
types in the checking functions' prototypes, so they are never of class
SSE or aggregates, and the units pass them, so never `unread`; those give 0. -/
def abiNat : AbiVal → Nat
  | .mk _ v => v.toNat
  | .sse .. | .agg _ | .unread .. => 0

/-- `(size_t)-1`, the unknown object size: `2 ^ 64 - 1` on x86-64. -/
def sizeUnknown : Nat := 2 ^ 64 - 1

/-- The check fires for these ABI arguments: it is decided by an argument
(`ChkNeed.arg`), and `os` is smaller than it; or it is decided by memory,
the function refuses an `os` of 0 before it reads anything
(`ChkNeed.zeroFirst`), and `os` is 0. An object of size 0 cannot hold
the string that `strcat` and `strncat` append to, nor the terminating
null character `sprintf` and `vsprintf` write (C17 7.24.3.1p2,
7.24.3.2p2, 7.21.6.6p2, 7.21.6.13p2), so the library refuses it whatever
memory holds, and aborts instead. -/
def ChkSpec.Fires (k : ChkSpec) (args : List AbiVal) : Prop :=
  match k.size with
  | some (i, .arg j) => ∃ os n, args[i]? = some os ∧ args[j]? = some n ∧ abiNat os < abiNat n
  | some (i, .zeroFirst) => ∃ os, args[i]? = some os ∧ abiNat os = 0
  | _ => False

/-- The same, for the units' arguments (`Contract.pre`). -/
def ChkSpec.FiresV (k : ChkSpec) (vs : List ArgView) : Prop :=
  match k.size with
  | some (i, .arg j) => ∃ os n, vs[i]? = some (.int os) ∧ vs[j]? = some (.int n) ∧ os < n
  | some (i, .zeroFirst) => vs[i]? = some (.int 0)
  | _ => False

/-- The check may fire for these arguments, though it is not decided by
them: one decided by memory (`ChkNeed.content`, `ChkNeed.zeroFirst`) with a
known object size
(not `(size_t)-1`), or a nonzero `flag`, which may ask for further checks
(GCC's manual: "implementation specific flags", such as glibc's on `%n`
in a writable format string). -/
def ChkSpec.MayFire (k : ChkSpec) (args : List AbiVal) : Prop :=
  (match k.size with
   | some (i, .content) | some (i, .zeroFirst) => ∃ os, args[i]? = some os ∧ abiNat os ≠ sizeUnknown
   | _ => False) ∨
  (match k.flag with
   | some i => ∃ f, args[i]? = some f ∧ abiNat f ≠ 0
   | none => False)

/-- A response by which a check that fired before any work terminates the
program: an abnormal termination (`Event.abort`) after nothing but output
(the diagnostic, whose text and stream are glibc's). It reads and writes
no memory: a check decided by the arguments is made first. -/
def ChkAbort : Event → Prop
  | .abort ops => ∀ o ∈ ops, ∃ fd v, o = .output fd v
  | _ => False

/-- A response of a check that may fire after work has started (a check
decided by memory, or by `flag`, such as glibc's on a `%n` met while
formatting): an abort, after any operations. The work done before the
check fires is carried on the abort itself, not on earlier `envStep`
responses: an `envStep` is not remembered as a commitment to abort, so
one allowed here alone could be followed by a return the unchecked
function's contract allows. The operations are the environment's, so
they must still be valid (`Mem.EnvOps`), on shared memory only. -/
def ChkLate : Event → Prop
  | .abort _ => True
  | _ => False

/-- A trace event as the unchecked functions' contracts see it: the call
of a checking function is the call of its unchecked function, with the
unchecked function's arguments (`baseArgs`). Every other event is kept. -/
def chkProjEv : Event → Event
  | .extCall f args sp => match chkSpec? f with
    | some k => .extCall k.base (k.baseArgs args) sp
    | none => .extCall f args sp
  | ev => ev

/-- A trace as the unchecked functions' contracts see it (`chkProjEv`). -/
def chkProjLog (log : List Event) : List Event := log.map chkProjEv

/-- **The contract of a checking function**, from the contract `c` of the
unchecked function and its prototype `ty`, with the unit in whose tables
it is read (`Contract.type`). Most of GCC's prototypes have no composite
or enumerated type, but those of `__vsprintf_chk`, `__vsnprintf_chk` and
`__vprintf_chk` have a `va_list` parameter, on x86-64 a pointer to the
frontend's `struct __va_list_tag`: their home unit must be one whose
table has that structure, so that the call's type is compatible:

* the units' precondition: the check fires (`FiresV`: the call is
  defined, and aborts, whatever the unchecked function would have
  required), or the unchecked function's precondition holds on its own
  arguments (`baseArgs`). A check decided by memory is not credited: a
  call whose destination is too small is undefined as the unchecked call
  is, and the abort is one of its behaviours (docs/C-SEMANTICS.md);
* the environment's responses: when the check fires, only an abort after
  output alone (`ChkAbort`); otherwise a response the unchecked
  function's contract allows, or where the check may fire (`MayFire`) a
  late abort, after work (`ChkLate`);
* it may diverge only where the unchecked function may, and not when
  the check fires.

The unchecked function's contract sees the trace with every call of a
checking function as the call of its unchecked function (`chkProjLog`),
so that a contract that reads the call it answers finds it.

With `os` equal to `(size_t)-1` and `flag` 0 the check never fires, and
the contract is the unchecked function's on `baseArgs` and the projected
trace. Each clause reads the unchecked function's at the caller's
edition (`std`). -/
def Contract.chk (c : Contract) (k : ChkSpec) (ty : Nat × FunType) : Contract where
  type := some ty
  pre std log vs V := k.FiresV vs ∨ c.pre std (chkProjLog log) (k.baseArgs vs) V
  allowed std log args hist V₀ V ev :=
    (k.Fires args → ChkAbort ev) ∧
      (¬ k.Fires args → c.allowed std (chkProjLog log) (k.baseArgs args) (chkProjLog hist) V₀ V ev ∨
        (k.MayFire args ∧ ChkLate ev))
  diverge std log args hist := ¬ k.Fires args ∧ c.diverge std (chkProjLog log) (k.baseArgs args) (chkProjLog hist)

end VerifiedCC.C
