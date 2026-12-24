/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.Slice
import VerifiedCCSpec.C.Program
import VerifiedCCSpec.C.Step

/-!
# `Bounds`: the first slice's bounds on parameter counts, object sizes and alignments

`docs/design/COMPILER-ARCH.md`, *Lowering* (`Bounds`): every function
type the unit defines, declares and uses (calls, or takes the address of
in an initialiser), or calls has at most 22 parameters of class
INTEGER (`maxParams`) and eight of class SSE (`float`, `double`;
`Slice.sseTy`, `Slice.maxSseArgs`), counted apart, and every
object the unit defines, or declares and uses, is smaller than `2 ^ 62`
bytes, as is its flattened initialiser; and every global object's
alignment, declarations included, used or not, is a positive power of
two (`alignPow2`, C17 6.2.8p4: no valid program has another, but the
frontend's `WellTyped` does not say so).

Justification: the slice passes the first six arguments of class
INTEGER in the integer argument registers of the System V AMD64 ABI
(`rdi`, `rsi`, `rdx`, `rcx`, `r8`, `r9`) and the rest in eightbytes on
the stack, at `[rsp + 8, ...)` when the callee is entered, and every
argument of class SSE (a `float` or `double`) in a vector argument
register, `%xmm0`-`%xmm7` (psABI §3.2.3; the classes are counted
apart), where the ABI relation places them (`AbiMatch`'s `ArgsAt` and
`ArgsInAt`); an SSE argument on the stack is not compiled. A caller
stores its stack arguments in its 128-byte outgoing argument area
(`Open.argWindow`), at most sixteen, so a call passes at most 22
INTEGER arguments, and eight SSE ones, the bounds of a variadic call's arguments too
(`Slice.maxCallArgs`, `Slice.checkVaArgs`, `Typed.callArity`). The bound
on parameters is the same, so that every call of a function of the units
can pass all of them, directly or through a pointer to a function (whose
call type `Bounds.checkNode` bounds too). It is a limit of this verified subset, not one of
C17's translation limits: C17 5.2.4.1p1 asks that an implementation
translate and execute at least one program with 127 parameters in one
function definition and 127 arguments in one call, among its other
minima, which the subset does not claim to meet. A
call of a foreign function with more than six fixed INTEGER parameters
is refused at the link (its arity, `Link.LinkError.arity`, counts the
INTEGER ones), and one with more than eight SSE ones by the image check
(`ImageCheck.sseProblems`). The object size bound is
an implementation limit (C17 5.2.4.1 allows translation limits; no object
can exceed the address space, x86-64 user space being `2 ^ 47` bytes):
emission's sizes and padding are 63-bit assembler operands. Nothing else
is bounded: frame sizes and displacements have a general lowering, and
symbol distances are premises on the link (PLAN.md, *Totality*).

Like `Slice.InSlice`, `Bounds` is a named, decidable source predicate
of the totality theorem, checkable independently of the compiler: `check`
lists every function type that breaks it, with its position.

Owner: lane A.
-/

namespace VerifiedCC.Frontend.Bounds

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.Frontend.Slice (Rejection)

/-- The largest number of parameters of class INTEGER of the slice: as
many as a call passes (`Slice.maxCallArgs`, 22: six in registers and
sixteen on the stack); `Slice.maxSseArgs` bounds those of class SSE. -/
def maxParams : Nat := Slice.maxCallArgs

/-- A rejection of a function type with too many parameters of either
register class (`Slice.intCount`, `Slice.sseCount`): more than
`maxParams` INTEGER or `Slice.maxSseArgs` SSE ones (the INTEGER count
includes the types outside the slice, which have their own refusals:
`Slice.intCount`). `hidden` INTEGER arguments are counted with them: the
address of the result object of a definition whose result is returned in
memory (`C.retInMem`, psABI §3.2.3: the first INTEGER argument). -/
def tooMany (loc : SrcPos) (what : String) (f : FunType) (hidden : Nat := 0) : Array Rejection :=
  if Slice.intCount f.params + hidden ≤ maxParams ∧ Slice.sseCount f.params ≤ Slice.maxSseArgs then #[] else
    #[{ id := "bounds.params", loc := some loc,
        message := s!"{what} has {Slice.intCount f.params + hidden} parameters of class INTEGER{if hidden > 0 then " (including the address of the memory result)" else ""} and {Slice.sseCount f.params} of class SSE; the slice passes at most {maxParams} (six in registers and the rest on the stack) and {Slice.maxSseArgs} (all in registers)" }]

mutual
/-- The calls of an expression whose function type has too many
parameters. -/
def checkExpr : Expr → Array Rejection
  | .mk node _ _ loc => checkNode loc node

def checkNode (loc : SrcPos) : ExprNode → Array Rejection
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .atomicFence _ | .atomicSignalFence _ | .labelAddr .. => #[]
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e
  | .atomicLoad e _ _ => checkExpr e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
      checkExpr a ++ checkExpr b
  | .cond c a b | .vmPtrAdd c a b _ | .vmPtrDiff c a b | .atomicCompareExchange c a b _ _ _ _ _
  | .vmPtrCompoundAssign c a b _ =>
      checkExpr c ++ checkExpr a ++ checkExpr b
  -- A call without a prototype, at the arguments' types (`Slice.callType`).
  | .call fn args fty _ => tooMany loc "a call" (if fty.prototyped then fty else Slice.callType fty args) ++
      checkExpr fn ++ checkArgs args
  | .builtin _ args _ _ => checkArgs args
  | .compoundLit _ _ | .stmtExpr _ _ _ => #[]

def checkArgs : Array Expr → Array Rejection
  | ⟨es⟩ => checkExprList es

def checkExprList : List Expr → Array Rejection
  | [] => #[]
  | e :: es => checkExpr e ++ checkExprList es
end

def checkInitStep : InitStep → Array Rejection
  | .store _ v => checkExpr v
  | _ => #[]

mutual
/-- The calls of a statement whose function type has too many
parameters. -/
def checkStmt : Stmt → Array Rejection
  | .expr e =>
    match _h : Stmt.voidStmtExpr? (.expr e) with
    | some body => checkStmts body
    | none => checkExpr e
  | .init _ steps => steps.foldl (fun acc st => acc ++ checkInitStep st) #[]
  | .block _ body => checkStmts body
  | .ite c t e => checkExpr c ++ checkStmt t ++ checkStmt e
  | .while c b | .doWhile b c | .switch c b => checkExpr c ++ checkStmt b
  | .for c s b _ => (c.map checkExpr).getD #[] ++ (s.map checkExpr).getD #[] ++ checkStmt b
  | .case _ _ s | .default s | .label _ s => checkStmt s
  | .ret (some e) | .computedGoto e => checkExpr e
  | .vlaBound _ e | .vlaAlloc _ e _ => checkExpr e
  | .vlaExit _ j => checkStmt j
  | .asm _ outs ins => checkArgs outs ++ checkArgs ins
  | .ret none | .null | .goto _ | .break | .continue | .vlaFree _ | .vmDecl _ | .vmStatic ..
  | .pragma _ => #[]
  termination_by s => sizeOf s
  decreasing_by all_goals first | exact VerifiedCC.Frontend.Stmt.voidStmtExpr?_sizeOf _h | decreasing_tactic

def checkStmts : Array Stmt → Array Rejection
  | ⟨ss⟩ => checkStmtList ss
  termination_by ss => sizeOf ss

def checkStmtList : List Stmt → Array Rejection
  | [] => #[]
  | s :: ss => checkStmt s ++ checkStmtList ss
  termination_by ss => sizeOf ss
end

/-- The largest object size of the first slice, exclusive. -/
def maxObjSize : Nat := 2 ^ 62

/-- The length in bytes of an item of a flattened initialiser. -/
def itemLen : DataItem → Nat
  | .zeros n => n
  | .int w _ => w
  | .float32 _ => 4
  | .float64 _ => 8
  | .float80 _ | .float128 _ => 16
  | .addr _ _ | .labelAddr _ _ => 8

/-- The levels `volShape` looks through (the compiler's `constCoverFuel`). -/
def volShapeFuel : Nat := 256

/-- **The shapes of the objects with a volatile part that the compiler
lowers** (volatile part (c), c-2c): an integer or pointer scalar, or an
array of a fixed length of such types, to any depth below `fuel` (at
`volShapeFuel`, at most 255 arrays). It looks at the spine and the
scalar's constructor only, not at qualifiers nor the scalar's kind
(the slice's `volObjTy` asks those, and admits no pointer or `_Bool`). No structure or union, array of
unknown or variable length, or enumerated, floating, complex or atomic
scalar. The compiler's gate on a global with a volatile part
(`Compile.volScopeB`) is this predicate
(`Proof.Lower.volShape_eq_volScopeB`). -/
def volShape : Nat → QualType → Bool
  | 0, _ => false
  | f + 1, .mk (.array e (.fixed _)) _ _ => volShape f e
  | _ + 1, .mk (.int _) _ _ => true
  | _ + 1, .mk (.pointer _) _ _ => true
  | _ + 1, _ => false

/-- An object the unit defines, or declares and uses (as `Lower.unit`
keeps it), that is too large: its type's size, or its initialiser's
length, at least `maxObjSize`; or that has a volatile part
(`C.hasVolatile`) of a shape the compiler does not lower (`volShape`:
volatile part (c), c-2c, lowers volatile integer and pointer scalars and
fixed arrays of them; the open process's volatile ranges, `Open.volsOf`,
are those objects'). -/
def checkGlobal (p : Program) (g : GlobalVar) : Array Rejection :=
  if g.status != .declaration || (VerifiedCC.C.usedSyms p).contains g.symbol then
    (if VerifiedCC.C.hasVolatile g.type && !volShape volShapeFuel g.type then
      #[{ id := "bounds.volatile", loc := some g.loc,
          message := s!"the global '{g.name}' has a volatile part of a shape the compiler does not lower (only volatile non-enumerated integer and pointer scalars and arrays of fixed length of them, at most 255 array levels)" }]
     else #[]) ++
    (if (VerifiedCC.C.objSize Target.x86_64_linux p.composites p.enums g.type.ty).all (· < maxObjSize) then #[] else
      #[{ id := "bounds.size", loc := some g.loc,
          message := s!"the global '{g.name}' is of 2^62 bytes or more, beyond the slice's objects" }]) ++
    (match g.init with
     | some i => if (i.flat.toList.map itemLen).sum < maxObjSize then #[] else
        #[{ id := "bounds.size", loc := some g.loc,
            message := s!"the initialiser of the global '{g.name}' is of 2^62 bytes or more, beyond the slice's objects" }]
     | none => #[])
  else #[]

/-- Every global object of the unit, declarations included, used or not,
has a positive power-of-two alignment (C17 6.2.8p4: every valid
alignment is a nonnegative integral power of two; an object's is
positive), so that the startup block of an object the units only
declare has an alignment that every declaration's divides
(`C.InitBlock.objEnv`): the largest. No valid program is rejected, but
the frontend's `WellTyped` says nothing of alignments, so this is a
named source restriction here rather than a typing fact of `Typed`
(PR 21's fourth review: an unused declaration of alignment 3 was an
internal error). -/
def alignPow2 (p : Program) : Bool :=
  p.globals.toList.all fun g => decide (0 < g.align) && 2 ^ Nat.log2 g.align == g.align

/-- A global whose alignment is not a positive power of two
(`alignPow2`). -/
def checkAlign (g : GlobalVar) : Array Rejection :=
  if decide (0 < g.align) && 2 ^ Nat.log2 g.align == g.align then #[] else
    #[{ id := "bounds.align", loc := some g.loc,
        message := s!"the global '{g.name}' has alignment {g.align}, not a positive power of two (C17 6.2.8p4)" }]

/-- Every function type the unit defines (with its body's calls), or
declares and uses, that has more than `maxParams` INTEGER (a definition's
result address returned in memory counted, `tooMany`) or eight SSE parameters, every object it defines, or declares and
uses, that is too large, and every global whose alignment is not a
positive power of two. -/
def check (p : Program) : Array Rejection :=
  p.functions.foldl (fun acc f =>
    match f.body with
    | some b => acc ++ tooMany f.loc s!"the function '{f.name}'" (Slice.defType f b)
        (if VerifiedCC.C.retInMem Target.x86_64_linux p.composites p.enums f.type.ret.ty then 1 else 0) ++
        checkStmt b.body
    | none =>
      -- A declaration the unit uses (as `Lower.unit` keeps it), whether
      -- called or not: an initialiser may take its address.
      if (VerifiedCC.C.usedSyms p).contains f.symbol then
        acc ++ tooMany f.loc s!"the function '{f.name}'" f.type
      else acc) #[] ++
  p.globals.toList.foldl (fun acc g => acc ++ checkGlobal p g) #[] ++
  p.globals.toList.foldl (fun acc g => acc ++ checkAlign g) #[]

end VerifiedCC.Frontend.Bounds

namespace VerifiedCC.Frontend

/-- **`Bounds`**, the first slice's bounds as a source predicate: no
function the unit defines, or declares and uses, and no call in it, has
more than 22 INTEGER (`Bounds.maxParams`) or eight SSE parameters, no object it defines, or declares and uses, nor the
initialiser of one, is of `2 ^ 62` bytes or more, and every global's
alignment is a positive power of two (`Bounds.alignPow2`). -/
def Bounds (p : LeanCFrontend.Ast.Program) : Prop := (Bounds.check p).isEmpty = true

instance (p : LeanCFrontend.Ast.Program) : Decidable (Bounds p) := inferInstanceAs (Decidable (_ = true))

end VerifiedCC.Frontend
