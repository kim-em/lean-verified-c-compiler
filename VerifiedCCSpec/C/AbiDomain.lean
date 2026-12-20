/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Value

/-!
# The domain of the ABI relation (decision 50)

`Abi.AbiMatch` (`Target/X64/Abi.lean`) covers calls whose parameters and
result are scalars of the slice: integers, enumerations and pointers
(class INTEGER), and `float` and `double` (class SSE), atomic or not,
and, for a call in, a structure result returned in memory (`retInMem`),
whose hidden address crosses as an INTEGER argument and result.
This file is the one place the domain is stated (docs/design/ABI-MATCH.md,
section 4): `SigCovered .outbound` for a call out, through the callee's
type, and `DefCovered` for a call in, through the definition it reaches
(its parameters are the body's). Each new case of `AbiMatch` widens them
in the same change.

Coverage has a direction (section 8). A call *in* to one of our
definitions takes no `va_list` parameter, because the environment started
such a list and our model has no cursor for it (Q4). A call *out* may
pass one, as `vprintf` takes it. An outbound call may be variadic
(`printf`). An inbound one cannot, since a variadic definition is no call
target (`CallInTarget`).

The C semantics' environment rules (`EnvViolation`) make a call in to a
definition the environment may call (`CallInTarget`) that is not
`DefCovered` a violation with its own event (`Event.callInUncovered`);
where `CallInTarget` fails, a call in is the no-target violation
instead, with any arguments (`CallInShape`), if its operations are
admissible (a read that disagrees with memory before any violation makes
any response impossible, `EnvViolation`). They also read the shapes of the values the
environment passes (`AbiShape`, `tyShape`): a response whose values do
not have the shapes of the callee's incoming list (`inShapes`: its
parameters', after a result returned in memory's address) or the
pending call's result is impossible, not a violation, so that the source cannot choose
an ill-shaped response that the ABI relation would match to any machine
state (section 4, the shape rule). The compiler refuses a call out of a
type that is not `SigCovered .outbound` (PR C2).
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

/-- The direction of a call across the boundary. -/
inductive Dir where
  /-- The environment calls one of our definitions. -/
  | inbound
  /-- Our code calls the environment. -/
  | outbound
  deriving DecidableEq, Repr

/-- The shape of an ABI value: its class and width in bits (INTEGER,
`int`; SSE, `sse`), or a structure or union's byte count (`agg`). -/
inductive AbiShape where
  | int (w : Nat)
  | sse (w : Nat)
  | agg (n : Nat)
  deriving DecidableEq, Repr

/-- The shape of an ABI value. An argument the environment did not pass
(`AbiVal.unread`) has the shape of the slot it stands for. -/
def AbiVal.shape : AbiVal → AbiShape
  | .mk w _ => .int w
  | .sse w _ => .sse w
  | .agg bs => .agg bs.length
  | .unread isSse w => if isSse then .sse w else .int w

/-- The shape of the ABI value of type `t`, with the unit's tables `cs`
and `es`, if it has one: the one `OfAbi` reads. An integer type of
`abiInt`, of its width, `_Bool`, of 8 bits, and a pointer, of 64 bits,
are INTEGER; a `float` or `double` is SSE of its format's width (`abiFmt`;
`long double` has none); a structure or union is its size in bytes; a
complete enumerated type is its compatible integer type (`ToAbi.enum`).
Other types (`void`, arrays, functions, `long double`, atomic types,
which the callers strip with `CType.nonAtomic`) have none. -/
def tyShape (T : Target) (cs : Array Composite) (es : Array EnumInfo) (t : CType) : Option AbiShape :=
  let int (k : IntKind) : Option AbiShape :=
    if k = .bool then some (.int 8) else if k.isBits then none else (abiWidth T (.int k)).map .int
  match t with
  | .int k => int k
  | .pointer _ => some (.int 64)
  | .float k =>
    match abiFmt T k with
    | some .f32 => some (.sse 32)
    | some .f64 => some (.sse 64)
    | none => none
  | .composite c => (objSize T cs (.composite c)).map .agg
  | .enum e =>
    match es[e]? with
    | some info => if info.complete then int info.compatible else none
    | none => none
  | _ => none

/-- An integer type with an INTEGER ABI value (`abiWidth`). A bit-field
width type (`IntKind.bits`) is none: no ABI value is read as one
(`OfAbi`). -/
def abiInt (T : Target) (k : IntKind) : Bool := !k.isBits && (abiWidth T (.int k)).isSome

/-- A parameter or result type of the slice's ABI, as its value crosses
the boundary (`ToAbi`, `OfAbi`): an integer type of `abiInt` or a
pointer type (INTEGER), a floating type with an SSE format (`abiFmt`;
`long double` has none), or a complete enumerated type of the enum table
`es`, as its compatible integer type (`ToAbi.enum`). An atomic type is
its non-atomic type, which the boundary converts (`CType.nonAtomic`). -/
def abiScalar (T : Target) (es : Array EnumInfo) (t : CType) : Bool :=
  match t.nonAtomic with
  | .int k => abiInt T k
  | .pointer _ => true
  | .float k => (abiFmt T k).isSome
  | .enum e =>
    match es[e]? with
    | some info => info.complete && abiInt T info.compatible
    | none => false
  | _ => false

/-- The type `__va_list_tag *`, which a `va_list` parameter has after
adjustment (C17 6.7.6.3p7; psABI §3.5.7): a pointer to the built-in
`va_list` structure, composite 0, which the frontend creates before any
declaration (`LeanCFrontend.Elab.initState`) with the tag `__va_list_tag`. A
structure the program declares with that tag is another composite, and a
pointer to it is an ordinary parameter. -/
def isVaListParam (cs : Array Composite) : CType → Bool
  | .pointer q =>
    match q.ty with
    | .composite 0 => (cs[0]?.bind (·.tag)) == some "__va_list_tag"
    | _ => false
  | _ => false

/-- An enumerated type. -/
def isEnum : CType → Bool
  | .enum _ => true
  | _ => false

/-- The result type `r` is covered: `void`, or a scalar of the slice. -/
def RetCovered (T : Target) (es : Array EnumInfo) (r : QualType) : Bool :=
  match r.ty with
  | .void => true
  | t => abiScalar T es t

/-- **A result returned in memory** (psABI §3.2.3, class MEMORY): on
System V x86-64 (`Target.vaList = .sysvX86_64`, as `CallStep.internalVa`
tells the target), a structure of the unit's table `cs`, complete, of
more than 16 bytes (more than two eightbytes, none of class SSEUP: the
types have no vector members). The caller provides the space for the
value and passes its address as if it were the first argument, in
`%rdi`; the callee stores the value there and returns the address, in
`%rax`. So the C semantics takes the address as the first argument of a
call in to such a definition, when it is covered (`retInMem` satisfies
only the result's part of `DefCovered`: a by-value structure parameter,
say, still leaves it uncovered, a `callInUncovered`), and, at a return
with a value, returns
it as an INTEGER result (`Step.callIn`, `InArgs.mem`, `Step.retOutMem`;
a definition that reaches its `}` returns any INTEGER bits and stores
nothing, `Step.retOutMemMissing`), and the ABI relation
sees only scalars. This is the part of the MEMORY class the semantics
supports, not the whole class: a union, and a structure of at most 16
bytes, are not, though the psABI puts some there (a union of more than
16 bytes, a structure with an unaligned member); no other type is. They
are outside the domain (`DefCovered`; the register classification is a
later step). A return with a value also needs the type's padding layout
(`PadStore`), which a member of no layout there, an enumeration, say,
lacks (`Step.retOutMem`; #972); a fallthrough does not
(`Step.retOutMemMissing`). AArch64, when AAPCS64 classifies the result as
indirect (not, say, a homogeneous aggregate of three `double`s, which
returns in `v0`–`v2`), passes the address in `x8`, which is no argument
register: a later branch of its own (docs/design/AARCH64.md). -/
def retInMem (T : Target) (cs : Array Composite) : CType → Bool
  | .composite c =>
    T.vaList == .sysvX86_64 &&
      match cs[c]? with
      | some d => !d.isUnion && d.complete && decide (16 < d.size)
      | none => false
  | _ => false

/-- **The calls `AbiMatch` covers through the type `ft`** in direction
`d`. The result is covered (`RetCovered`), and every parameter is a
scalar of the slice (`abiScalar`). The type has a prototype: without one,
`params` does not list what a call out passes (it may pass a structure
through `int f()`, C17 6.5.2.2p6). A call in is not variadic and takes no
`va_list`, atomic or not.

This is the check of the type only. A call out's unnamed arguments
(`...`) are not in it: the C semantics puts one of no ABI value outside
the domain itself, a `long double` (`noAbiTy`) or a structure or union
(`VarAggs`). The gate for a call in is `DefCovered`, which reads the
definition's parameters. -/
def SigCovered (d : Dir) (T : Target) (cs : Array Composite) (es : Array EnumInfo) : FunType → Bool
  | .mk r ps v p =>
    RetCovered T es r && p &&
    ps.all (fun p => abiScalar T es p.ty && (d == .outbound || !isVaListParam cs p.ty.nonAtomic)) &&
    (d == .outbound || !v)

/-- **A definition a call in covers.** Its result is covered or returned
in memory (`retInMem`: the call in passes its address first), it is not
variadic, and each parameter its body binds is covered: the type the
caller passes (`Param.incoming`, the promoted type for a K&R definition)
is a scalar of the slice, neither it nor the declared type is a `va_list`
(atomic or not), and the declared type is no enumerated type, atomic or
not, as no rule binds one (`EnumParams`). The parameters are the body's,
not the type's: the type can be an earlier compatible declaration's
(`int cb(enum E);` then `int cb(int x) {...}`, or the other way round),
or have no prototype (a K&R definition, or `int cb() {...}`, C17
6.7.6.3p14, which binds nothing), and a call in passes what the body
takes. A K&R parameter whose recorded passed type is an atomic type the
promotions change (`promoChanges`: `_Atomic float`, `_Atomic short`, ...)
is not covered: the pinned frontend records the atomic type there, not
the promoted one (6.5.2.2p6; docs/C-SEMANTICS.md, *Frontend gap*,
kim-em/lean-c-frontend#143), so its ABI value would be misread. One the
promotions leave alone (`_Atomic int`, `_Atomic(int *)`) is covered, as
`Linked.WF.knrProto` distinguishes them. -/
def DefCovered (T : Target) (cs : Array Composite) (es : Array EnumInfo) (ft : FunType) (body : FunctionBody) :
    Bool :=
  (match ft with | .mk r _ v _ => (RetCovered T es r || retInMem T cs r.ty) && !v) &&
  body.params.toList.all (fun q =>
    abiScalar T es q.incoming.ty &&
    !isVaListParam cs q.incoming.ty.nonAtomic && !isVaListParam cs q.var.type.ty.nonAtomic &&
    !isEnum q.var.type.ty.nonAtomic && !(body.knr && q.incoming.ty.isAtomic && promoChanges q.incoming.ty))

end VerifiedCC.C
