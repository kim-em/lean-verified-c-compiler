/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Mem
import LeanCFrontend.Check.WellTyped

/-!
# Types shared by the intermediate languages

Milestone-3 skeleton (`docs/design/COMPILER-ARCH.md`, *Intermediate
languages*). These are the types every target-neutral intermediate
language (`IR.Lc`, `IR.Cfg`) shares: scalar types, typed temporaries,
stack slots, symbol references and signatures.

Temporaries carry their type in their own type (`Temp t`), so an
expression or instruction that mixes types is unrepresentable and
well-typedness is structural (PLAN.md, *The compiler*: typed
intermediate languages, restricted by construction).

Owner: lane A (lowering). Changes are announced to lanes B, C and D,
which build on these types.
-/

namespace VerifiedCC.IR

/-- Integer widths, in bits. -/
inductive Bits where
  | b8 | b16 | b32 | b64
  deriving DecidableEq, Repr, Inhabited

/-- The number of bits. -/
def Bits.n : Bits → Nat
  | .b8 => 8 | .b16 => 16 | .b32 => 32 | .b64 => 64

/-- The number of bytes. -/
def Bits.bytes (w : Bits) : Nat := w.n / 8

/-- Scalar types of the intermediate languages. An integer type has a
width and a signedness, so that the values the C semantics gives it (a
mathematical integer representable in the type, `C.Val.int`) are its
values unchanged: the target-neutral languages reuse the C semantics'
values and memory (`C.Val`, `C.Mem`). Pointers are 64-bit, as on every
planned target (x86-64, AArch64). A floating type is a format of the C
semantics (`C.FFmt`: binary32 for `float`, binary64 for `double`), whose
values are the C semantics' bit patterns (`C.Val.f32`, `C.Val.f64`;
docs/design/FLOATS.md, F14). -/
inductive Sty where
  | int (w : Bits) (signed : Bool)
  | ptr
  /-- A floating type of format `f` (the floats slice). -/
  | flt (f : C.FFmt)
  deriving DecidableEq, Repr, Inhabited

/-- The number of bits of a value of the floating format: its bit
pattern's. -/
@[reducible] def _root_.VerifiedCC.C.FFmt.bits : C.FFmt → Nat
  | .f32 => 32
  | .f64 => 64

/-- A floating type (the floats slice). -/
def Sty.isFlt : Sty → Bool
  | .flt _ => true
  | _ => false

/-- C's `int` on the targets of this project. -/
abbrev Sty.cint : Sty := .int .b32 true

/-- `ptrdiff_t` and `intptr_t`: the type of pointer offsets. -/
abbrev Sty.offset : Sty := .int .b64 true

/-- `size_t`: the type of the byte counts of dynamic allocations
(milestone 9, docs/design/VLA.md section 4.1). -/
abbrev Sty.size : Sty := .int .b64 false

/-- A temporary of type `t`. Temporaries are function-local and
unbounded; they are not memory: their addresses cannot be taken. -/
structure Temp (t : Sty) where
  idx : Nat
  deriving DecidableEq, Repr

/-- A temporary of some type. -/
abbrev ATemp := Σ t : Sty, Temp t

/-- A stack slot: one automatic object of a function (a parameter or a
block-scope object), numbered within the function. In the block memory
each live instance of a slot is a block of the C semantics; after the
memory bridge it is a fixed range of the function's frame. -/
abbrev SlotId := Nat

/-- The declaration of a slot: the object's size and alignment in bytes,
from the frontend's layout. Its block is `object true`, as in the C
semantics; which of its bits may be modified is its declared type's
(`type`, `C.Block.ConstAt`: C17 6.7.3p6; its initialisation,
`Instr.init`, is no modification). -/
structure SlotDecl where
  id : SlotId
  size : Nat
  align : Nat
  /-- The object is in C17 6.3.2.1p2's case, as `C.regLikeIn` takes it
  (named, not a parameter, with no alignment or initialiser, never
  addressed nor assigned to), which its block records
  (`C.Block.regLike`): a character read of its indeterminate byte
  gives an indeterminate value, not a picked one (`C.Mem.LoadChar`). -/
  regLike : Bool := false
  /-- The object's declared type, which its block records (`C.Block.ty`)
  with the function's tables (`ObjTables.declTy`). -/
  type : LeanCFrontend.Ast.QualType := .mk .void {} none
  deriving DecidableEq, Repr

/-- The tables that interpret a function's slot types: the target and
its unit's composite and enum tables (`C.ObjType`, without the type and
the unit). -/
structure ObjTables where
  target : LeanCFrontend.Target := LeanCFrontend.Target.x86_64_linux
  comps : Array LeanCFrontend.Ast.Composite := #[]
  enums : Array LeanCFrontend.Ast.EnumInfo := #[]

instance : Repr ObjTables where
  reprPrec _ _ := "⟨tables⟩"

/-- The declared type `t` of a block allocated by an activation of unit
`u` (the C semantics' `C.Linked.declTy u t` when the tables are unit
`u`'s: for a parameter, the callee's unit, as in the C semantics). -/
def ObjTables.declTy (tb : ObjTables) (u : Nat) (t : LeanCFrontend.Ast.QualType) : C.DeclTy :=
  .declared { target := tb.target, unit := u, comps := tb.comps, enums := tb.enums, type := t }

/-- The instance of a variable length array's type template `t` for the
evaluated dimensions `ds` (ruling Q-D, docs/design/SUBOBJECT-PTR.md and
docs/design/VLA.md section 4.1): each variable length of `t` (a hole,
`.variable _`, whatever its bound's name) becomes the next dimension of
`ds`, a constant length, through the places C's `snapLens` reaches
(pointers, array elements, atomic types, function return types), an
array's own length before its element's, so `int a[n][m]` takes `[n,
m]`; the dimensions left over. `none` if a dimension is negative or
missing. -/
def dynInstLens : LeanCFrontend.Ast.CType → List Int → Option (LeanCFrontend.Ast.CType × List Int)
  | .pointer (.mk t q w), ds => (dynInstLens t ds).map fun (t', ds') => (.pointer (.mk t' q w), ds')
  | .array (.mk t q w) (.variable _), ds =>
      match ds with
      | d :: ds => if 0 ≤ d then (dynInstLens t ds).map fun (t', ds') => (.array (.mk t' q w) (.fixed d.toNat), ds') else none
      | [] => none
  | .array (.mk t q w) l, ds => (dynInstLens t ds).map fun (t', ds') => (.array (.mk t' q w) l, ds')
  | .atomic t sz al, ds => (dynInstLens t ds).map fun (t', ds') => (.atomic t' sz al, ds')
  | .function (.mk (.mk t q w) ps v pr), ds =>
      (dynInstLens t ds).map fun (t', ds') => (.function (.mk (.mk t' q w) ps v pr), ds')
  | t, ds => some (t, ds)

/-- The instance of the template `t` for exactly the dimensions `ds`
(`dynInstLens`, every dimension used). -/
def dynInst (t : LeanCFrontend.Ast.QualType) (ds : List Int) : Option LeanCFrontend.Ast.QualType :=
  match t with
  | .mk c q w =>
    match dynInstLens c ds with
    | some (c', []) => some (.mk c' q w)
    | _ => none

/-- The tables as a frontend program, for its layout functions
(`sizeOfTy` reads only the composite and enum tables). -/
def ObjTables.prog (tb : ObjTables) : LeanCFrontend.Ast.Program :=
  { target := "", composites := tb.comps, enums := tb.enums, globals := #[], functions := #[], strings := #[] }

/-- The exact size of the type `t` in the tables `tb`, in the frontend's
layout (`sizeOfTy`): for a template instantiated with the saved bounds
(every hole `dynInstLens` traverses, see `DynDecl`) in the activation's
unit's tables, C's `vlaExact` of the declared type (`vlaExact`
multiplies the array lengths, as `sizeOfTy` does for constant ones,
down to `sizeOfTy` of the element). -/
def ObjTables.exact (tb : ObjTables) (t : LeanCFrontend.Ast.QualType) : Option Nat :=
  LeanCFrontend.Check.sizeOfTy tb.target tb.prog t.ty

/-- The type snapshot of a dynamic slot's instance with template `t`,
dimensions `ds` and canonical byte size `sz`: the instance of `t`
(`dynInst`), provided `sz` is its exact size (the checked fact `n =
vlaExact template dims` of ruling Q-D; C's `VlaSizeOk`, but for the
`PTRDIFF_MAX` cap, which the IR does not ask). -/
def dynSnap (tb : ObjTables) (t : LeanCFrontend.Ast.QualType) (ds : List Int) (sz : Int) :
    Option LeanCFrontend.Ast.QualType := do
  let t' ← dynInst t ds
  let e ← tb.exact t'
  if sz = e then some t' else none

/-- `unsigned char[•]`, a byte array with one variable length: the
default template of a dynamic slot, whose one dimension is its size in
bytes. -/
def DynDecl.bytes : LeanCFrontend.Ast.QualType :=
  .mk (.array (.mk (.int .uchar) {} none) (.variable "")) {} none

/-- `unsigned char[n]`, the instance of `DynDecl.bytes` for `[n]`. -/
def DynDecl.bytesOf (n : Nat) : LeanCFrontend.Ast.QualType :=
  .mk (.array (.mk (.int .uchar) {} none) (.fixed n)) {} none

/-- The declaration of a dynamic slot (milestone 9, docs/design/VLA.md
section 4.1): a variable length array, whose instances `Lc.Stmt.dynAlloc`
and `Cfg.Inst.dynAlloc` allocate at run time with a computed size. It
has no static size; its alignment is `DynDecl.align`, 16: the alignment
V10 admits (the System V AMD64 ABI asks at least 16 of a variable length
array; C's `vlaAlign al` is `max al 16`, so more for a stricter element
or `_Alignas`, which V10 leaves out of the admitted slice), and its
block is `object true`, as C's. Its `type` is the declared type's
template, with the variable lengths as holes (ruling Q-D): an
allocation instantiates it with its evaluated dimensions (`dynSnap`)
and installs the instance as the block's declared type, so which of its
bytes may be modified (`const`) and which are volatile are the
instance's. The instance is C's `vlaTy` of the declaration when the
function's tables and unit are the C unit's and the dimensions supply
the saved bound of every hole `dynInstLens` traverses,
holes that do not affect the byte size included (`int (*a[m])[n]`'s
`n`): C's `VlaSizeOk` alone fixes only the size-relevant bounds. The
lowering of VLA objects establishes that (docs/design/VLA.md, PR 3).
The block is then C's where also C's alignment is V10's 16
(`C.vlaAlign al = 16`, `allocDyn_vla`; an `_Alignas(32)` array's is
not). A function keeps its dynamic slots apart
from its static ones (`Lc.Func.dyns`, `Cfg.Func.dyns`). -/
structure DynDecl where
  id : SlotId
  /-- The declared type's template (default: `DynDecl.bytes`). -/
  type : LeanCFrontend.Ast.QualType := DynDecl.bytes
  deriving DecidableEq, Repr

/-- The alignment of every dynamic slot's instance: V10's 16 (the ABI's
minimum, which the admitted slice never exceeds). -/
def DynDecl.align : Nat := 16

/-- The declaration of dynamic slot `s` (the first with its identifier). -/
def dynDecl (decls : List DynDecl) (s : SlotId) : Option DynDecl := decls.find? (·.id == s)

/-- A reference to a symbol of the translation unit: an object or a
function with external linkage (`internal = false`, one entity across the
linked program) or internal linkage (`internal = true`, this unit's own;
emission qualifies the label by the unit's tag so that labels stay
distinct across a link, docs/design/LINKING.md). -/
structure SymRef where
  name : String
  internal : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- A function signature: parameter types and the result type (`none`
for `void`), and which of them are pointers to functions: the parameters
at the positions where `fnParams` is `true` (by position, `false` past
its end) and, with `fnRet`, the result. The environment's values of
those are read as C reads a pointer to a function type
(`C.OfAbi.funPtr`, `Mem.IntToFunPtr`: the function exposed at exactly
that address if there is one, else the bare address, such as the null
pointer), not as a pointer to an object or to `void` (`C.OfAbi.ptr`,
`Mem.IntToPtr`); see `AbiTy`.

Signatures are compared literally. An internal call and a call of a
non-variadic declaration need the whole signature equal (the internal
calls' checks, `Lc.DeclSigOK`). A call of a variadic declaration needs
the declaration's parameters a prefix of the call's, equal results and
result marks, and the declaration's `fnParams` equal to the call's taken
at the declaration's parameter count (`Lc.DeclSigOK`); the marks of the
trailing arguments are not compared. So where they are compared, two
signatures that differ only in marks that mean nothing (a `false`
written out where the other omits it, a mark on a type other than
`ptr`, `fnRet` with no pointer result) differ, and the call is undefined
in the IR. The IR is stricter there than C, never laxer. Lowering emits one canonical form (`Lower.sigOf?`): a
mark for every parameter, `true` exactly at the pointers to functions,
and `fnRet` exactly for such a result. Compatible prototyped C types
get equal marks (`Proof.Common.map_isFnPtr_compatIn`), so the calls it
emits through them match. The strictness therefore never makes an
admitted program less defined: the intake takes prototyped function
types, and a type without a prototype only for a definition of the
unit (of any linkage), called directly when called without one, at the definition's entry type
(`Slice.checkFunction`, `Slice.unprotoCallOk`, `Slice.defType`), or for a
declaration with no parameter list of a result with no mark, called
directly with no argument, at `T (void)` (`Slice.unprotoDeclOk`,
`Slice.unprotoCallOk`; its declaration lowers as variadic,
`Lower.declVariadic`, so it fixes only the result); since fn-ptr F3e it also takes a pointer
to a function type without a prototype (`T (*)()`) as an object's type, subject to the checks on each operation (`p == 0` is admitted; `p + 1` is not),
and a call through such a pointer only
with pointers to object types or to `void` as arguments, at which an internal definition the call has a C call
step to has the call's signature (`Proof.Lower.call_sig_ptr`), and, for an external call whose C check succeeds,
the IR's check against each lowered declaration holds (`Proof.Common.extSigOK_of_extCallOK_ptr`), and for an admitted call the IR's check is
proved from C's (`Proof.Common.extSigOK_of_extCallOK` for an external
call; the simulation for an internal one, from C's compatibility check
for a prototyped definition and, for a call of a definition without a
prototype, whose entry signature C's check of the two source types does
not fix, from `Slice.CallDefOK` and `call_sig_def` for a direct call
without a prototype, from C's argument check `ArgsOK` and
`call_sig_old` for a prototyped call from another unit, and from `ArgsOK`
and `call_sig_noArg` for a call with no argument through `T f();` of
another unit's definition), so a call C17 accepts as
compatible passes it when C enters the callee (a `CallStep`): the
signature check is never why such a call steps to `wrong`. Source compatibility alone does
not fix the number of arguments (6.5.2.2p6): through `int pick();`,
compatible with another unit's `int pick(int (*)(void))` (6.7.6.3p15),
the intake admits only a call with no argument, whose empty signature
differs from the definition's; C has no `CallStep` entering it
(`ArgsOK`), and the ready call steps to `wrong` (`Step.callUB`). The lowered `int pick();` declaration is a
result-only prefix (`Lower.declVariadic`), which another unit's
prototyped call agrees with. -/
structure Sig where
  params : List Sty
  ret : Option Sty
  fnParams : List Bool := []
  fnRet : Bool := false
  /-- For a call through a variadic function type, the C types of its
  trailing arguments, past the type's named parameters, after the default
  argument promotions (C17 6.5.2.2p7): what a call into a variadic
  definition of the units records for each variadic argument
  (`C.VaArg.ty`, `IR.VaEntry`). Empty for every other signature, a
  definition's or a declaration's included. -/
  vaTys : List LeanCFrontend.Ast.CType := []
  /-- The call is through a variadic prototype (Lower's `vaCallOf`), even
  one passing no trailing argument (`vaTys = []`): its caller keeps the
  outgoing argument area, where a variadic definition of the units it
  enters has its overflow area (`Cfg.Func.callsOut`). `false` for every
  other signature, a definition's or a declaration's included. -/
  va : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- How a `load` reads (`Instr.load`, `LoadAt`): `plain` at its type's
chunk (`Mem.Load`); `char`, a read that may pick an indeterminate byte
(`Mem.LoadV`): a read through a character type, which the IR type alone
does not tell apart from a `_Bool`'s, or at a wide chunk (an integer
type wider than a byte, `float`, `double`, an object pointer since
#839, `Chunk.wide`), which the
IR type alone does not tell apart from a plain read at its chunk; `fnPtr`, a read of a pointer
to a function type, at `fnChunk` of its chunk (a `Mem.LoadV`, which
picks first since #839), which is C's
function-pointer chunk for the IR type `ptr` and its own chunk for any
other type (`Chunk.fnPtr`: a
whole pointer's bytes read as that pointer, `Mem.Decode.fnWhole`; other
bytes, once their fragments are revealed, that spell an integer
designate the function exposed at that address if there is one, else
the bare address, `Mem.Decode.fnInts`; bytes that still spell none read
as `.mixed`, `Mem.Decode.fnIndet`), which the IR type `ptr` alone does
not tell apart from a pointer to an object or to `void` (`Chunk.ptr`);
`entry`, the read a function with volatile parameters makes on entry of
a volatile parameter's bound value (C's `paramRead` in `volEntry`, with
no event, `C.EntryRead`): read as `char` is (a `Mem.LoadV`), and valid
only at one of the activation's slots, where `NoVolHit` is not asked
(`LoadOk`). The `entry` marker is for an ordinary `load` only
(`Instr.load`, `InstrStep.load`); a `vload` of kind `entry` has no step
(`VolInstrStep.load`). -/
inductive LoadKind where
  | plain
  | char
  | fnPtr
  | entry
  deriving DecidableEq, Repr, Inhabited

/-- An IR type at the ABI boundary, where a value comes from the
environment (a parameter of a call in, the result of an external call):
the type, and whether it is a pointer to a function type (`fn`, a
property of the type, so a null pointer to a function is marked too). At
`ty = ptr` a marked value is read by `Mem.IntToFunPtr`, as C's
`OfAbi.funPtr`, whatever the address, and an unmarked one by
`Mem.IntToPtr`, as `OfAbi.ptr`; integers and floating values are read as
their type says, the mark ignored. The mark means nothing for a type other than `ptr`. -/
structure AbiTy where
  ty : Sty
  fn : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Types at the ABI boundary, marked by position (`false` past the end
of `fns`). -/
def abiTys (ts : List Sty) (fns : List Bool) : List AbiTy :=
  ts.zipIdx.map fun (t, i) => ⟨t, fns.getD i false⟩

/-- The types of marked types are the types. -/
@[simp] theorem abiTys_ty (ts : List Sty) (fns : List Bool) : (abiTys ts fns).map (·.ty) = ts := by
  simp only [abiTys, List.map_map]
  exact List.zipIdx_map_fst 0 ts

/-- **The temp entry parameter's types** (Quake Q5 PR R0): a function
may receive its first argument at the ABI boundary in a temporary `x`
rather than a parameter slot (`Lc.Func.resParam`, `Cfg.Func.resParam`),
of any type: its type, before the slot parameters'. The planned use is
the hidden pointer of a result returned in memory (psABI §3.2.3), the
first INTEGER argument. -/
def resTys (r : Option ATemp) : List Sty := r.toList.map (·.1)

/-- The arguments the slot parameters bind: those after the temp entry
parameter's (`resTys`). -/
def slotArgs {α : Type} (r : Option ATemp) (vs : List α) : List α := vs.drop r.toList.length

@[simp] theorem resTys_none : resTys none = [] := rfl
@[simp] theorem resTys_some (x : ATemp) : resTys (some x) = [x.1] := rfl
@[simp] theorem slotArgs_none {α : Type} (vs : List α) : slotArgs none vs = vs := rfl
@[simp] theorem slotArgs_some {α : Type} (x : ATemp) (vs : List α) : slotArgs (some x) vs = vs.drop 1 := rfl

@[simp] theorem slotArgs_nil {α : Type} (r : Option ATemp) : slotArgs r ([] : List α) = [] := by
  simp [slotArgs]

theorem slotArgs_map {α β : Type} (f : α → β) (r : Option ATemp) (vs : List α) :
    slotArgs r (vs.map f) = (slotArgs r vs).map f := by
  simp [slotArgs, List.map_drop]

/-- The result of a signature at the ABI boundary (`Sig.fnRet`). -/
def Sig.abiRet (s : Sig) : Option AbiTy := s.ret.map fun t => ⟨t, s.fnRet⟩

/-- The type of the marked result is the result type. -/
@[simp] theorem Sig.abiRet_ty (s : Sig) : s.abiRet.map (·.ty) = s.ret := by
  unfold Sig.abiRet; cases s.ret <;> rfl

/-- Block labels of the graph-shaped languages. -/
abbrev Label := Nat

end VerifiedCC.IR
