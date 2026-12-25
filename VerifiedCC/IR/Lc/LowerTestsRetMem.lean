/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc.LowerTests
import VerifiedCC.IR.Cfg.Live
import VerifiedCC.Compile.Ssa

/-!
# Tests of the lowering of a structure result returned in memory

Quake Q5 PR C1b-ii-b (`Lower.func`, `Lower.retMem`): a definition whose
result `C.retInMem` puts in memory (in the model, a non-union structure
of more than 16 bytes; psABI §3.2.3 puts more in memory, such as one with
unaligned members, which the model does not cover) is lowered with
`Lower.resTemp` as its temp entry parameter (`Lc.Func.resParam`), which
receives the result object's address before the slot parameters, with no
slot for it, and a pointer result. No code of the body writes
`Lower.resTemp`, which the returns read: `return x;` copies `x`
into the result object and returns the object's address; the return to
the environment exposes the stored pointer fragments
(`Lc.Func.resBytes`, `Cfg.RetExpose`), the code does not.

Most tests lower one definition, without the source predicates
(`Lower.func`, which takes `funcMem` for them); others lower the whole
unit without them (`Lower.unit`) and with them (`Compile.lower`, which
admits it since Quake Q5 PR 4).

Owner: lane A.
-/

namespace VerifiedCC.IR.Lc.LowerTestsRetMem

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile
open VerifiedCC.IR.Lc.LowerTests

/-- The definition `f` of a parsed source. -/
def defOf (src : String) (f : String) : Option (Program × FunctionDecl × FunctionBody) :=
  match parse src with
  | .error _ => none
  | .ok p => match p.functions.toList.find? (fun d => d.name == f && d.body.isSome) with
    | some d => d.body.map fun b => (p, d, b)
    | none => none

/-- The lowering of the definition `f` of a source, without the source
predicates, with `funcMem` for a result returned in memory;
`none` if the source has no such definition. -/
def lowerOf (src : String) (f : String) : Option (Except CompileError Lc.Func) :=
  (defOf src f).map fun (p, d, b) => Lower.func Target.x86_64_linux p.view d b

/-- The lowered definition, if the lowering succeeds. -/
def funcOf (src : String) (f : String) : Option Lc.Func := (lowerOf src f).bind (·.toOption)

/-- The definition's result is returned in memory (`C.retInMem`). -/
def inMem (src : String) (f : String) : Option Bool :=
  (defOf src f).map fun (p, d, _) => C.retInMem Target.x86_64_linux p.composites p.enums d.type.ret.ty

/-- The lowering failed with an internal error (`CompileError.internal`). -/
def internalErr : Option (Except CompileError Lc.Func) → Bool
  | some (.error (.internal _ _)) => true
  | _ => false

/-- The lowering failed (the source has the definition). -/
def failed : Option (Except CompileError Lc.Func) → Bool
  | some (.error _) => true
  | _ => false

/-- Some load of the statement, from any address, writes `resTemp`. -/
def loadsRes : Lc.Stmt → Bool
  | .instr (.load (t := .ptr) ⟨0⟩ _ _ _) => true
  | .seq a b | .ite _ a b => loadsRes a || loadsRes b
  | .block b | .loop b | .scope _ b | .label _ b | .case _ _ _ b | .dflt _ b | .switch _ b
  | .dynExit _ b => loadsRes b
  | _ => false

/-- The returns through the result object, in order: for each, the slot
the copy reads, its size and padding, if the copy writes and the return
gives `resTemp`; `none` for one that does not. -/
def memRets : Lc.Stmt → List (Option (Nat × Nat × List Nat))
  | .seq (.instr (.copy d s n pad)) (.ret (some r)) =>
    match d, s, r with
    | .temp ⟨0⟩, .slot x, ⟨.ptr, .temp ⟨0⟩⟩ => [some (x, n, pad)]
    | _, _, _ => [none]
  | .instr (.copy ..) | .instr (.exposeFrags ..) | .ret (some _) => [none]
  | .seq a b | .ite _ a b => memRets a ++ memRets b
  | .block b | .loop b | .scope _ b | .label _ b | .case _ _ _ b | .dflt _ b | .switch _ b
  | .dynExit _ b => memRets b
  | _ => []

/-- The temporaries a lowered statement writes (`Cfg.instrDef`, and
`alloca`'s). -/
def sets : Lc.Stmt → List Nat
  | .instr i => match Cfg.instrDef i with
    | some ⟨_, x⟩ => [x.idx]
    | none => []
  | .alloca x _ => [x.idx]
  | .seq a b | .ite _ a b => sets a ++ sets b
  | .block b | .loop b | .scope _ b | .label _ b | .case _ _ _ b | .dflt _ b | .switch _ b
  | .dynExit _ b => sets b
  | _ => []

/-- A 24-byte structure, returned in memory, from a local. -/
def src₁ : String :=
  "struct S { long a, b, c; }; struct S f(long x) { struct S s; s.a = x; s.b = 2; s.c = 3; return s; }"

-- The signature: the result object's address first, and back.
#guard (funcOf src₁ "f").map (·.sig.params) = some [.ptr, .int .b64 true]
#guard (funcOf src₁ "f").map (·.sig.ret) = some (some .ptr)
#guard (funcOf src₁ "f").map (·.sig.fnParams) = some [false, false]
#guard (funcOf src₁ "f").map (·.sig.fnRet) = some false
-- A function-pointer parameter keeps its marker after the hidden pointer.
#guard (funcOf "struct S { long a, b, c; }; struct S f(long (*g)(long)) { struct S s; s.a = g(1); \
    s.b = 2; s.c = 3; return s; }" "f").map (·.sig.fnParams) = some [false, true]
-- The address is received in `resTemp`, the temp entry parameter; the
-- slot parameters are those of the source, and the slots are exactly the
-- source's objects, `x` (0) and `s` (1): no slot holds the address.
#guard (funcOf src₁ "f").map (·.resParam) = some (some ⟨.ptr, ⟨0⟩⟩)
#guard (funcOf src₁ "f").map (·.params) = some [(0, .int .b64 true)]
#guard (funcOf src₁ "f").map (fun fn => fn.slots.map (fun d => (d.id, d.size, d.align))) =
  some [(0, 8, 8), (1, 24, 8)]
#guard (funcOf src₁ "f").map (·.paramTys) = some [.ptr, .int .b64 true]
-- The body: no load into `resTemp`; `return s;` a copy of `s`'s 24
-- bytes into the result object and the return of its address, with no
-- exposure in the code: the definition records the result's 24 bytes
-- (`Lc.Func.resBytes`), whose fragments only a return to the
-- environment exposes (`Cfg.RetExpose`).
#guard (funcOf src₁ "f").map (fun fn => loadsRes fn.body) = some false
#guard (funcOf src₁ "f").map (fun fn => memRets fn.body) = some [some (1, 24, [])]
#guard (funcOf src₁ "f").map (fun fn => (tags fn.body).drop ((tags fn.body).length - 3)) = some
  ["copy 24", "ret value", "end"]
#guard (funcOf src₁ "f").map (fun fn => (tags fn.body).contains "exposeFrags 24") = some false
#guard (funcOf src₁ "f").map (·.resBytes) = some (some 24)
-- The recorded size is the result's own: 40 bytes for a structure of
-- five `long`s; none for a scalar pointer result, returned in a
-- register. The middle end keeps it (`middleFunc_resBytes`).
def srcB : String := "struct B { long a, b, c, d, e; }; struct B f(void) { struct B s; s.a = 1; return s; }"
#guard (funcOf srcB "f").map (·.resBytes) = some (some 40)
#guard (funcOf srcB "f").map (fun fn => (middleFunc fn).resBytes) = some (some 40)
#guard (funcOf src₁ "f").map (fun fn => (middleFunc fn).resBytes) = some (some 24)
def srcPtr : String := "long *g(long *p) { return p; }"
#guard (funcOf srcPtr "g").map (·.sig.ret) = some (some .ptr)
#guard (funcOf srcPtr "g").map (·.resBytes) = some none
#guard (funcOf srcPtr "g").map (fun fn => (middleFunc fn).resBytes) = some none

-- The lowered definition is well formed (`Lc.Func.check`: the temp
-- entry parameter's type is the signature's first, the returns are of
-- the pointer result).
#guard (funcOf src₁ "f").map (·.check) = some true

-- The definition is `Typed` at either flag (`Typed.defRetMemOk`, and
-- `return s;` is `Typed.retMem`'s): with its result in memory
-- (`C.retInMem`), the premises under which the lowering succeeds with
-- that check (`Proof.Lower.funcMem_ok`).
#guard (defOf src₁ "f").map (fun (p, d, b) =>
  (Frontend.Typed.func Target.x86_64_linux p d b false, Frontend.Typed.func Target.x86_64_linux p d b true)) =
  some (true, true)

-- With a `double` parameter: lowered at the flag (`floats`), with the
-- check, and refused without it.
def srcFlt : String :=
  "struct S { long a, b, c; }; struct S f(double x) { struct S s; s.a = 1; return s; }"
#guard inMem srcFlt "f" = some true
#guard (defOf srcFlt "f").map (fun (p, d, b) =>
  ((Lower.func Target.x86_64_linux p.view d b true).toOption.map (·.check), (Lower.func Target.x86_64_linux p.view d b false).isOk)) =
  some (some true, false)
#guard (defOf srcFlt "f").map (fun (p, d, b) =>
  (Lower.func Target.x86_64_linux p.view d b true).toOption.map (·.sig.params)) = some (some [.ptr, .flt .f64])

-- The body writes no `resTemp` (temporary 0), with calls, conditions
-- and a second return; each return copies its own
-- object, `t` (slot 2) then `s` (slot 1).
def src₂ : String :=
  "struct S { long a, b, c; }; long g(long); struct S f(long x) { struct S s, t; s.a = g(x) + 1; \
   t.a = x ? g(2) : 3; if (x > 4) return t; return s; }"
#guard (funcOf src₂ "f").map (fun fn => (sets fn.body).contains 0) = some false
#guard (funcOf src₂ "f").map (fun fn => decide ((sets fn.body).length > 0)) = some true
#guard (funcOf src₂ "f").map (fun fn => memRets fn.body) = some [some (2, 24, []), some (1, 24, [])]
#guard (funcOf src₂ "f").map (·.check) = some true

-- A structure of 16 bytes or less (two `long`s, below `C.retInMem`'s
-- cutoff) is not returned in memory: no temp entry parameter is added, and the
-- lowering refuses the structure result (outside the lowering's types,
-- `sigOf?`).
def src₁₆ : String := "struct T { long a, b; }; struct T f(void) { struct T t; t.a = 1; t.b = 2; return t; }"
#guard inMem src₁₆ "f" = some false
#guard failed (lowerOf src₁₆ "f")

-- Only an automatic object's value is returned: `*p` and a global are refused.
#guard failed (lowerOf "struct S { long a, b, c; }; struct S f(struct S *p) { return *p; }" "f")
#guard failed (lowerOf "struct S { long a, b, c; }; struct S g; struct S f(void) { return g; }" "f")

-- A variadic definition is refused, as an internal error.
def srcVa : String :=
  "struct S { long a, b, c; }; struct S f(long x, ...) { struct S s; s.a = x; s.b = 2; s.c = 3; return s; }"
#guard inMem srcVa "f" = some true
#guard internalErr (lowerOf srcVa "f")

-- A structure with padding: the copy zeroes the padding bytes (`aggPad`),
-- also those of an array's elements.
#guard (funcOf "struct P { char c; long a, b; }; struct P f(void) { struct P p; p.c = 1; p.a = 2; p.b = 3; return p; }"
  "f").map (fun fn => memRets fn.body) = some [some (0, 24, [1, 2, 3, 4, 5, 6, 7])]
#guard (funcOf "struct I { char c; long d; }; struct S { struct I a[2]; }; struct S f(void) { struct S s; \
    s.a[0].c = 1; s.a[0].d = 2; s.a[1].c = 3; s.a[1].d = 4; return s; }"
  "f").map (fun fn => memRets fn.body) =
  some [some (0, 32, [1, 2, 3, 4, 5, 6, 7, 17, 18, 19, 20, 21, 22, 23])]

-- A function falling off its end without a return: the body's empty
-- scope, with the pointer result (`C.Step.retOutMemMissing` gives any
-- INTEGER bits), and no slot at all.
def srcEnd : String := "struct S { long a, b, c; }; struct S f(void) { }"
#guard (funcOf srcEnd "f").map (fun fn => tags fn.body) = some ["scope []", "end"]
#guard (funcOf srcEnd "f").map (·.sig.ret) = some (some .ptr)
#guard (funcOf srcEnd "f").map (·.resParam) = some (some ⟨.ptr, ⟨0⟩⟩)
#guard (funcOf srcEnd "f").map (fun fn => (fn.slots.length, fn.params.length)) = some (0, 0)

-- The unit's lowering takes `funcMem` too; the compiler's lowering,
-- with the intake, admits the unit since Quake Q5 PR 4 (`Compile.lower`'s
-- `sourceCheck`, `Slice.retMemDefOk`).
#guard (match parse src₁ with
  | .ok p => match Lower.unit Target.x86_64_linux p with
    | .error _ => false
    | .ok q => q.funcs.map (fun fn => (fn.sig.params, fn.sig.ret, fn.resParam, fn.slots.length)) =
        [([.ptr, .int .b64 true], some .ptr, some ⟨.ptr, ⟨0⟩⟩, 2)]
  | .error _ => false)
#guard (match parse srcEnd with
  | .ok p => (Compile.lower p).isOk
  | .error _ => false)

-- Other definitions are lowered by `funcScalar`: no temp entry
-- parameter, temporaries from 0.
def srcScalar : String := "long f(long x) { long y = x + 1; return y; }"
#guard (funcOf srcScalar "f").map (·.params) = some [(0, .int .b64 true)]
#guard ((lowerOf srcScalar "f").bind (·.toOption)).map (fun fn => toString (repr fn)) =
  ((defOf srcScalar "f").map fun (p, d, b) => Lower.funcScalar Target.x86_64_linux p.view d b).bind
    (fun r => r.toOption.map fun fn => toString (repr fn))
#guard (funcOf srcScalar "f").map (fun fn => (sets fn.body).contains 0) = some true
#guard (funcOf srcScalar "f").map (fun fn => fn.slots.length) = some 2
#guard (funcOf srcScalar "f").map (·.resParam) = some none
#guard (funcOf srcScalar "f").map (·.resBytes) = some none
-- The tables, which `repr` does not show, of a unit with a structure.
def srcScalarT : String := "struct T { long a, b; }; long g(struct T *p) { return p->b; }"
#guard ((lowerOf srcScalarT "g").bind (·.toOption)).map (fun fn =>
    (fn.tables.target.name, toString (repr fn.tables.comps), toString (repr fn.tables.enums))) =
  ((defOf srcScalarT "g").map fun (p, _, _) =>
    (Target.x86_64_linux.name, toString (repr p.composites), toString (repr p.enums)))
#guard (defOf srcScalarT "g").map (fun (p, _, _) => decide (0 < p.composites.size)) = some true

-- Source positions: the body's nodes are not all at one line (a
-- nonuniformity check; it does not say which node is at which line).
#guard (funcOf "struct S { long a, b, c; };\nstruct S f(void) {\n  struct S s;\n  s.a = 1;\n  return s;\n}"
  "f").map (fun fn => decide ((fn.pos.map (·.line)).eraseDups.length > 1)) = some true

end VerifiedCC.IR.Lc.LowerTestsRetMem
