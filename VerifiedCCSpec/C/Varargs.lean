/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Program

/-!
# Variadic functions: the abstract arguments and their System V layout

The definitions behind the rules for variadic functions
(docs/C-SEMANTICS.md, *Variadic functions*):

* the abstract model: an activation of a variadic definition has the list
  of its variadic arguments, each with the unit of the call that passed
  it, its promoted type there and its value (`VaArg`);
* their representation: the System V AMD64 psABI layout (§3.5.7, *Variable
  Argument Lists*) of those arguments in a register save area and an
  overflow area (`vaLayout`, `Mem.vaInstall`), and the `va_list`
  structure that points into them (`vaListBytes`, `VaListGet`);
* the type check of `va_arg` against the argument (C11 7.16.1.1p2,
  `VaArgOK`).

The layout is the only part that knows the psABI. A `va_list` is
observable as bytes: the program may pass it to an external function such
as `vprintf` (C11 7.21.6.8), which reads it as the psABI lays it out, and
the program's own reads of its bytes are reads of memory. So the semantics
represents it with exactly that layout, in ordinary memory, and the
environment needs no special rule for it.

Only arguments of the INTEGER class (psABI §3.2.3) are laid out: the
integer types and pointers, in one or two eightbytes. The SSE class
(`float` promoted to `double`, and `double`) comes with the floating-point
slice; `long double` (of the X87 class on the default target, passed in
memory, and of the SSE class with `double`'s format on
`x86_64_linux_ldbl64`) is excluded by the slice's policy on every
target. The layout is System V's, so the rules apply on a target whose
`va_list` is (`Target.vaList = .sysvX86_64`); on another (AAPCS64) the
macros are outside the slice and calls to variadic definitions outside
the domain (`VaCallOut`).
-/

namespace VerifiedCC.C

open CFrontend CFrontend.Ast

/-! ### The psABI's constants (§3.5.7) -/

/-- The size of the register save area: the six general-purpose argument
registers (`rdi`, `rsi`, `rdx`, `rcx`, `r8`, `r9`), 8 bytes each, then the
eight vector argument registers (`xmm0`–`xmm7`), 16 bytes each. -/
def vaRegSaveSize : Nat := 176

/-- The offset in the register save area past the general-purpose
registers: `gp_offset` is at most this (psABI Figure 3.33). -/
def vaGpEnd : Nat := 48

/-- The size of the `va_list` structure, `struct __va_list_tag` (psABI
Figure 3.34): `unsigned int gp_offset` at 0, `unsigned int fp_offset` at
4, `void *overflow_arg_area` at 8, `void *reg_save_area` at 16. Its
alignment is 8. lean-c-frontend gives the same structure as entry 0 of
every unit's composite table (`docs/AST.md`, *The composite table*). -/
def vaListSize : Nat := 24

/-! ### The abstract model -/

/-- A variadic argument, as the abstract model has it: the unit whose call
passed it, its type there after the default argument promotions (C11
6.5.2.2p7: the frontend has applied them, `ConvKind.defaultArgPromotion`),
and its value. -/
structure VaArg where
  unit : Nat
  ty : CType
  val : Val

/-- What a variadic activation needs for `va_start`: the blocks of its
register save area (`reg`) and overflow area (`ovf`), the initial
`gp_offset` and `fp_offset`, past the registers its named parameters
take, and the offset in the overflow area past the named parameters
passed on the stack, where `overflow_arg_area` starts (psABI §3.5.7,
*The va_start Macro*). The overflow area stands for the call's stack
arguments from the 16-byte aligned start of their area, so the offsets
in it are the stack's. -/
structure VaFrame where
  reg : BlockId
  ovf : BlockId
  gp : Nat
  fp : Nat
  ovfOff : Nat
  deriving DecidableEq, Repr

/-- The variadic arguments of a call from unit `u`: the arguments past
the named parameters, with their promoted types `ts` and values `vs`. -/
def vaArgsOf (u : Nat) (ts : List CType) (vs : List Val) : List VaArg :=
  (ts.zip vs).map fun (t, v) => ⟨u, t, v⟩

/-! ### The layout (psABI §3.2.3, §3.5.7) -/

/-- The number of eightbytes of an argument of the INTEGER class: one for
an integer type of at most 8 bytes or a pointer, two for a 16-byte integer
type (`__int128`). Other types have no layout here (`none`). -/
def vaWords (T : Target) (t : CType) : Option Nat :=
  match t with
  | .int _ | .pointer _ => match scalarSize T t with
    | some n => if n ≤ 8 then some 1 else if n = 16 then some 2 else none
    | none => none
  | _ => none

/-- Where an argument is: at an offset of the register save area, or of
the overflow area. -/
inductive VaPlace where
  | reg (off : Nat)
  | ovf (off : Nat)
  deriving DecidableEq, Repr

/-- `o` rounded up to a multiple of 16. -/
def roundUp16 (o : Nat) : Nat := (o + 15) / 16 * 16

/-- The place of the next INTEGER argument of `w` eightbytes, with `gp`
bytes of the general-purpose registers and `o` bytes of the overflow area
taken, and what is taken after it (psABI §3.2.3): the next `w` registers
if they are all free; otherwise memory, at the next multiple of the
argument's alignment there (8, or 16 for a 16-byte type), and then no
register is taken, so a later one-eightbyte argument still gets the last
register. -/
def vaNext (gp o w : Nat) : VaPlace × Nat × Nat :=
  if gp + 8 * w ≤ vaGpEnd then (.reg gp, gp + 8 * w, o)
  else
    let o' := if w = 2 then roundUp16 o else o
    (.ovf o', gp, o' + 8 * w)

/-- The general-purpose register bytes and the stack bytes the named
parameters of types `ps` take (the initial `gp_offset`, and the offset of
the initial `overflow_arg_area`, psABI §3.5.7), placed as `vaNext` places
arguments; `none` if one is not of the INTEGER class. -/
def vaFixed (T : Target) : Nat → Nat → List CType → Option (Nat × Nat)
  | gp, o, [] => some (gp, o)
  | gp, o, t :: ts => match vaWords T t with
    | some w => let (_, gp', o') := vaNext gp o w; vaFixed T gp' o' ts
    | none => none

/-- One variadic argument laid out: its place, the bytes of its value, the
argument, and the `va_list` cursor at which it is the next argument (the
`gp_offset` and the offset of `overflow_arg_area` before it, which
`va_arg` reading the arguments in order reaches exactly then). -/
structure VaSlot where
  place : VaPlace
  bytes : List AByte
  arg : VaArg
  gp : Nat
  ovf : Nat

/-- The layout of the variadic arguments, after the named parameters'
`gp` register bytes and `o` stack bytes: each argument's slot (`VaSlot`,
its bytes `encode`d at its type's chunk), and the size of the overflow
area. The bytes of a slot past the value (the upper half of a register
holding an `int`) are not written, so stay indeterminate (psABI §3.2.3:
their contents are undefined). `none` if an argument has no layout
here. -/
def vaLayout (T : Target) : Nat → Nat → List VaArg → Option (List VaSlot × Nat)
  | _, o, [] => some ([], o)
  | gp, o, x :: xs =>
    match vaWords T x.ty, chunkOf T x.ty with
    | some w, some c => match Mem.encode c x.val with
      | some bs =>
        let (pl, gp', o') := vaNext gp o w
        (vaLayout T gp' o' xs).map fun (r, n) => (⟨pl, bs, x, gp, o⟩ :: r, n)
      | none => none
    | _, _ => none

/-- Write the bytes `bs` at offset `off` of block `b`, if it exists. -/
def Mem.setAt (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) : Mem :=
  match m.blocks b with
  | some blk => m.update b (Mem.setBytes blk off bs)
  | none => m

/-- Install a layout in the register save area `R` and the overflow area
`O`: each argument's bytes at its place, and its unit, its type and the
cursor at which it is next (`gp_offset`, and `overflow_arg_area` as the
block `O` and an offset) recorded for the slot (`Mem.vaSlots`). -/
def Mem.vaInstall (m : Mem) (R O : BlockId) : List VaSlot → Mem
  | [] => m
  | x :: r =>
    let (b, off) := match x.place with
      | .reg o => (R, o)
      | .ovf o => (O, o)
    let m' := m.setAt b off x.bytes
    Mem.vaInstall
      { m' with vaSlots := fun b' o' =>
          if b' = b ∧ o' = off then some ⟨x.arg.unit, x.arg.ty, x.gp, O, x.ovf⟩ else m'.vaSlots b' o' }
      R O r

/-- Record that the `va_list` structure at offset `off` of block `b` is
initialised (`x = true`, by `va_start` or `va_copy`) or ended
(`Mem.vaLive`). -/
def Mem.setLive (m : Mem) (b : BlockId) (off : Nat) (x : Bool) : Mem :=
  { m with vaLive := fun b' o' => if b' = b ∧ o' = off then x else m.vaLive b' o' }

/-- The eight fragments of the pointer `p`, as a store of it writes them. -/
def ptrFrags (p : Ptr) : List AByte := (List.range 8).map fun i => .frag p i

/-- The bytes `va_start` writes into the `va_list` structure (psABI
§3.5.7): `gp_offset` and `fp_offset` past the named parameters'
registers, `overflow_arg_area` in the overflow area past the named
parameters', `reg_save_area` at the start of the register save area. -/
def vaListBytes (vf : VaFrame) : List AByte :=
  (bytesOfInt 4 vf.gp).map .int ++ (bytesOfInt 4 vf.fp).map .int ++ ptrFrags (.blk vf.ovf vf.ovfOff) ++
    ptrFrags (.blk vf.reg 0)

/-- `VaCursor m p bo oo`: the `overflow_arg_area` pointer `p` read from a
`va_list` is at offset `oo` of block `bo`. A pointer the environment
wrote as an address (`Mem.IntToPtr`) may be ambiguous, one past the end
of a block `b₁` and the start of `b₂` (an overflow area used up, and an
object after it). It is then either reading, `b₁` at its size or `b₂` at
0; the slot read (`Mem.vaSlots`) names the overflow area and so decides
which, and `va_arg` from the overflow area reads only at `b₂`, as an
access does (`Mem.Resolve`). -/
inductive VaCursor (m : Mem) (p : Ptr) : BlockId → Nat → Prop
  | blk {b o} : m.norm p = .blk b o → VaCursor m p b o
  | ambLo {b₁ b₂ i} : m.norm p = .amb b₁ b₂ i → VaCursor m p b₁ (m.blockSize b₁)
  | ambHi {b₁ b₂ i} : m.norm p = .amb b₁ b₂ i → VaCursor m p b₂ 0

/-- A `reg_save_area` that `va_start` or `va_copy` may have left: a
pointer with provenance (not null, as in a `static va_list`). -/
def VaRegOK (reg : Ptr) : Prop := ∀ x, reg ≠ .addr x

/-- The offset in `blk`, the overflow area's block, at which `va_arg`
reads a `T` of `w` eightbytes when `overflow_arg_area` is at offset `o`:
GCC rounds the address up to 16 for a 16-byte `T` (psABI §3.5.7). For a
block with an address (one the environment allocated has one), that
address is rounded; for one without, the offset, which rounds the
address in a block aligned to 16 (`Red.vaArgOvf` asks for one). -/
def vaOvfOff (blk : Block) (w o : Nat) : Nat :=
  if w = 2 then
    match blk.addr with
    | some a => roundUp16 (a + o) - a
    | none => roundUp16 o
  else o

/-- A pointer member of a `va_list` (`overflow_arg_area`,
`reg_save_area`), read: its bytes decoded as a pointer (`Decode`), or,
when they decode as none (never written), the null address. A `va_list`
that an external variadic function started may leave a member its
arguments do not need unwritten: the psABI lets a function whose named
parameters take all the registers omit the register save area. No
`va_arg` reads through the null address: `Red.vaArgReg` adds to
`reg_save_area` (`Mem.PtrAdd`, which needs provenance), `Red.vaArgOvf`
asks an `overflow_arg_area` that names a block (`VaCursor`). -/
inductive VaPtrField (m : Mem) (bs : List AByte) : Mem → Ptr → Prop
  | dec {m' q} : Mem.Decode m .ptr bs m' (.ptr q) → VaPtrField m bs m' q
  | none : (∀ m' q, ¬ Mem.Decode m .ptr bs m' (.ptr q)) → VaPtrField m bs m (.addr 0)

/-- The pointers of a `va_list` that `va_start` or `va_copy` may have
left: at least one has provenance. `va_start` leaves both pointing at
the areas, and one an external variadic function started may leave one
unwritten (`VaPtrField`), or both if it has no variadic argument (which
`Red.vaEnd` accepts by its record, `Mem.vaLive`, instead; `Red.vaCopy`
asks neither); a `static va_list` never started holds two null
pointers. -/
def VaStarted (ovf reg : Ptr) : Prop := VaRegOK reg ∨ VaRegOK ovf

/-- The `va_list` structure that `p` points to, read: the object `b` and
the offset of the structure, which must be a live object, in bounds and
aligned (`Mem.Resolve`, as for an access), and its members `gp_offset`,
read as an `unsigned int` (`Decode`), and `overflow_arg_area` and
`reg_save_area`, read as pointers (`VaPtrField`). A `gp_offset` that is
indeterminate, as before `va_start` and after `va_end`, has no value, so
there is no reading. The pointers are checked where they are used:
`va_arg` asks the one it reads through to name an area, `va_end` that
one of them has provenance (`VaStarted`) or that the structure is
recorded as initialised (`Mem.vaLive`), and `va_copy` nothing more.
`fp_offset` is not read: no argument of the SSE class has a layout yet. -/
inductive VaListGet (m : Mem) (p : Ptr) : BlockId → Nat → Mem → Nat → Ptr → Ptr → Prop
  | mk {b off blk m₁ gp m₂ ovf m₃ reg} : m.Resolve (m.norm p) vaListSize 8 b off → m.blocks b = some blk →
      Mem.Decode (m.commit p true) (.int 4 false) (Mem.getBytes blk off 4) m₁ (.int gp) →
      VaPtrField m₁ (Mem.getBytes blk (off + 8) 8) m₂ ovf →
      VaPtrField m₂ (Mem.getBytes blk (off + 16) 8) m₃ reg →
      VaListGet m p b off m₃ gp.toNat ovf reg

/-- Block `b` is the environment's (not a unit's): the register save area
or overflow area of a `va_list` that an external variadic function
started and passed to a function of the units (C11 7.16p3), whose slots
the semantics has no record of (`Mem.vaSlots`), as the environment's
writes give only bytes. `va_arg` reads such a slot without the order and
type checks: a refinement. -/
def VaEnvArea (m : Mem) (b : BlockId) : Prop := ∃ blk, m.blocks b = some blk ∧ blk.owner ≠ .unit

/-! ### The type check of `va_arg` (C11 7.16.1.1p2) -/

/-- The unsigned type corresponding to a promoted signed integer type
(C11 6.2.5p6), `__int128` included. -/
def vaCorrUnsigned : IntKind → Option IntKind
  | .int => some .uint
  | .long => some .ulong
  | .llong => some .ullong
  | .int128 => some .uint128
  | _ => none

/-- A pointer to unqualified `void`. -/
def isVoidPtr : CType → Bool
  | .pointer (.mk .void q _) => q == {}
  | _ => false

/-- A pointer to an unqualified character type (C11 6.2.5p15). -/
def isCharPtr : CType → Bool
  | .pointer (.mk (.int .char) q _) | .pointer (.mk (.int .schar) q _) | .pointer (.mk (.int .uchar) q _) =>
      q == {}
  | _ => false

/-- The alignment the target's layout gives an object of type `t`, with
the unit's composite table `cs`: unlike `objAlign`, which has one only
for the types whose values the semantics models, also of floating and
complex types of every kind (`long double`), atomic types (their
recorded alignment) and arrays of any length (their element's). None for
an enumerated type (whose compatible type the table does not give),
`void`, a function type or an incomplete structure or union. -/
def layoutAlign (T : Target) (cs : Array Composite) : CType → Option Nat
  | .int k => some (T.intLayout k).align
  | .pointer _ => some T.pointer.align
  | .nullptr => some T.pointer.align
  | .float k => some (T.floatLayout k).align
  | .complex k => some (T.complexLayout k).align
  | .atomic _ _ a => some a
  | .array (.mk t _ _) _ => layoutAlign T cs t
  | .composite c => compAlign cs c
  | _ => none

/-- `VaInexact L u t`: the type `t`, as unit `u` writes it, names, at
any depth (through pointers, arrays, function types, atomic types and the
members of the structures and unions of `u`'s table), a type whose compatibility
across units `tyCompatIn` decides more strictly than C17 6.2.7p1: an
enumerated type (never related to its compatible integer type, though
6.7.2.2p4 makes them compatible: `enum E *` and `unsigned *`), a
pointed-to, element or member type with an alignment from an aligned
typedef (which `qtCompatIn` compares with the qualifiers, though it is
not one: `AI *` and `int *` for `typedef int AI
__attribute__((aligned(8)))`), or a structure with a flexible array
member (whose flag `CompMatch` compares, though `char data[]` and `char
data[1]` as last members are compatible, 6.7.6.2p6), or a structure or
union with a member, not a bit-field, whose recorded alignment is below
its type's (`layoutAlign`), as only GCC's `packed` makes it (an
alignment specifier cannot lower it, 6.7.5p4): `memberMatch` compares
that alignment, as it stands for an alignment specifier, though `packed`
is none (`union U { int x; int y; }` and the same with `x` packed). Unions, atomic,
complex and variable length array types are compared as C17 6.2.7p1
asks (docs/C-SEMANTICS.md, *Type compatibility*), so they need no case
here. -/
inductive VaInexact (L : Linked) (u : Nat) : CType → Prop
  | enum {e} : VaInexact L u (.enum e)
  | aligned {t q} : (t = .pointer q ∨ ∃ n, t = .array q n) → q.quals.align ≠ 0 → VaInexact L u t
  | pointer {q} : VaInexact L u q.ty → VaInexact L u (.pointer q)
  | array {q n} : VaInexact L u q.ty → VaInexact L u (.array q n)
  | atomic {t s a} : VaInexact L u t → VaInexact L u (.atomic t s a)
  | ret {f} : VaInexact L u f.ret.ty → VaInexact L u (.function f)
  | param {f q} : q ∈ f.params → VaInexact L u q.ty → VaInexact L u (.function f)
  | member {c cs mem} : (L.comps u)[c]? = some cs → mem ∈ cs.members.toList → VaInexact L u mem.type.ty →
      VaInexact L u (.composite c)
  | flexible {c cs} : (L.comps u)[c]? = some cs → cs.hasFlexibleArray = true → VaInexact L u (.composite c)
  | memberAligned {c cs mem} : (L.comps u)[c]? = some cs → mem ∈ cs.members.toList → mem.type.quals.align ≠ 0 →
      VaInexact L u (.composite c)
  | memberPacked {c cs mem al} : (L.comps u)[c]? = some cs → mem ∈ cs.members.toList → mem.bitField = none →
      layoutAlign L.target (L.comps u) mem.type.ty = some al → mem.align < al → VaInexact L u (.composite c)

/-- `va_arg(ap, T)` in unit `u'` may read the argument of type `t` that
the call from unit `u` passed, when the value read is `v` (C11 7.16.1.1p2):
`T` is compatible with `t` (across the units, `Linked.CompatTy`), or one
of the two exceptions holds: one is a signed integer type and the other
the corresponding unsigned type, and the value is representable in both;
or one is a pointer to `void` and the other a pointer to a character type.
C17 says "pointer to void" and "pointer to a character type", so the
pointed-to types are unqualified (C23 allows qualified versions too).
Otherwise the behaviour is undefined. `T` arrives without its top-level
qualifiers and `_Atomic` (the frontend's `unqualNonAtomic`), so a
`va_arg(ap, const int)` of an `int` argument, undefined in C17 (6.7.3p10),
is defined here: a deviation the frontend induces (docs/C-SEMANTICS.md).

A model choice: two pointer types either of which names an enumerated
type or an aligned typedef's type, or a structure with a flexible array
member, also through the members of a structure or union (`VaInexact`),
always agree. `tyCompatIn` decides their compatibility more strictly
than C17 6.2.7p1 (enumerated types never with their compatible integer
types, the alignment with the qualifiers, the flexible array member's
flag), so it would make undefined a read that C defines (`enum E *`
read as `unsigned *`, `AI *` as `int *`, or `struct S *` for a `struct
S` with such a member, passed from one unit and read in another). Such
a read is defined here instead, also when the pointed-to types are not
compatible (a refinement), as GCC's is: a pointer loaded from its
eightbyte. -/
def VaArgOK (L : Linked) (u : Nat) (t : CType) (u' : Nat) (T : CType) (v : Val) : Prop :=
  L.CompatTy u u' t T ∨
  (∃ k k' x, ((t = .int k ∧ T = .int k') ∨ (t = .int k' ∧ T = .int k)) ∧ vaCorrUnsigned k = some k' ∧
    v = .int x ∧ InRange L.target k x ∧ InRange L.target k' x) ∨
  (isVoidPtr t = true ∧ isCharPtr T = true) ∨ (isCharPtr t = true ∧ isVoidPtr T = true) ∨
  (∃ q q', t = .pointer q ∧ T = .pointer q' ∧ (VaInexact L u t ∨ VaInexact L u' T))

end VerifiedCC.C
