/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc.LowerTests

/-!
# Tests of the lowering of a structure result returned in memory

Quake Q5 PR C1b-ii-b (`Lower.func`, `Lower.retMem`): a definition whose
result `C.retInMem` puts in memory (a structure of more than 16 bytes,
psABI §3.2.3) is lowered with the result slot (`Lower.resSlot`) as its
first parameter, after every object of the source, and a pointer result;
its body loads the slot into `Lower.resTemp` on entry and sets no other
use of that temporary; `return x;` copies `x` into the result object,
exposes the stored pointer fragments and returns the object's address.

The intake still refuses these definitions (until PR C1b-ii-b's fourth
PR), and the unit's lowering takes `funcMem` only once the proofs cover
it (`Lower.func`'s `sret`), so the tests lower one definition with
`sret`, without the source predicates.

Owner: lane A.
-/

namespace VerifiedCC.IR.Lc.LowerTestsRetMem

open LeanCFrontend VerifiedCC.IR VerifiedCC.Compile
open VerifiedCC.IR.Lc.LowerTests

/-- The lowered definition `f` of a source, without the source
predicates, with `funcMem` for a result returned in memory (`sret`). -/
def funcOf (src : String) (f : String) : Option Lc.Func :=
  match parse src with
  | .error _ => none
  | .ok p => match p.functions.toList.find? (fun d => d.name == f && d.body.isSome) with
    | some d => match d.body with
      | some b => (Lower.func Target.x86_64_linux p d b (sret := true)).toOption
      | none => none
    | none => none

/-- The same, as the unit's lowering (`Lower.unit`) gives it, without `sret`. -/
def unitFuncOf (src : String) (f : String) : Option Lc.Func :=
  match parse src with
  | .error _ => none
  | .ok p => match Lower.unit Target.x86_64_linux p with
    | .ok u => u.funcs.find? (·.name.name == f)
    | .error _ => none

/-- A 24-byte structure, returned in memory, from a local. -/
def src₁ : String :=
  "struct S { long a, b, c; }; struct S f(long x) { struct S s; s.a = x; s.b = 2; s.c = 3; return s; }"

-- The signature: the result object's address first, and back.
#guard (funcOf src₁ "f").map (·.sig.params) = some [.ptr, .int .b64 true]
#guard (funcOf src₁ "f").map (·.sig.ret) = some (some .ptr)
#guard (funcOf src₁ "f").map (·.sig.fnParams) = some [false, false]
-- The result slot is slot 2, after `x` (0) and `s` (1), the first parameter.
#guard (funcOf src₁ "f").map (·.params) = some [(2, .ptr), (0, .int .b64 true)]
#guard (funcOf src₁ "f").map (fun fn => fn.slots.map (fun d => (d.id, d.size, d.align))) =
  some [(0, 8, 8), (1, 24, 8), (2, 8, 8)]
#guard (funcOf src₁ "f").map (fun fn => match fn.slots.getLast?.map (·.type) with
  | some (.mk (.pointer (.mk (.composite _) _ _)) q none) => !q.const && !q.volatile
  | _ => false) = some true
-- The body: the slot loaded on entry; `return s;` a copy of the 24 bytes,
-- the exposure of their fragments, and the return of the address.
#guard (funcOf src₁ "f").map (fun fn => (tags fn.body).take 2) = some ["load VerifiedCC.IR.Sty.ptr", "scope [1]"]
#guard (funcOf src₁ "f").map (fun fn => (tags fn.body).drop ((tags fn.body).length - 4)) = some
  ["copy 24", "exposeFrags 24", "ret value", "end"]

-- The lowered definition is well formed (`Lc.Func.check`: the result
-- slot is declared, the returns are of the pointer result).
#guard (funcOf src₁ "f").map (·.check) = some true

/-- The temporaries a lowered statement sets. -/
def sets : Lc.Stmt → List Nat
  | .instr (.set x _) | .instr (.load x _ _ _) | .instr (.ptrAdd x ..) | .instr (.ptrCmp x ..)
  | .instr (.ptrToInt x _) | .instr (.intToPtr x _) | .instr (.ptrTruth x _) => [x.idx]
  | .instr (.call (some d) ..) => [d.2.idx]
  | .seq a b | .ite _ a b => sets a ++ sets b
  | .block b | .loop b | .scope _ b | .label _ b | .case _ _ _ b | .dflt _ b | .switch _ b
  | .dynExit _ b => sets b
  | _ => []

/-- The body's code after the entry load. -/
def afterEntry : Lc.Stmt → Lc.Stmt
  | .seq _ b => b
  | s => s

-- The body past the entry load sets no `resTemp` (temporary 0), with
-- calls, conditions and a second return.
def src₂ : String :=
  "struct S { long a, b, c; }; long g(long); struct S f(long x) { struct S s, t; s.a = g(x) + 1; \
   t.a = x ? g(2) : 3; if (x > 4) return t; return s; }"
#guard (funcOf src₂ "f").map (fun fn => (sets (afterEntry fn.body)).contains 0) = some false
#guard (funcOf src₂ "f").map (fun fn => decide ((sets (afterEntry fn.body)).length > 0)) = some true
#guard (funcOf src₂ "f").map (fun fn => (tags fn.body).filter (· == "copy 24")) = some ["copy 24", "copy 24"]
#guard (funcOf src₂ "f").map (·.check) = some true

-- A structure of 16 bytes or less is not returned in memory: no result
-- slot is added, and the lowering refuses the structure result (outside
-- the lowering's types, `sigOf?`).
#guard (funcOf "struct T { long a, b; }; struct T f(void) { struct T t; t.a = 1; t.b = 2; return t; }" "f").isNone

-- A structure with padding: the copy zeroes the padding bytes (`aggPad`).
#guard (funcOf "struct P { char c; long a, b; }; struct P f(void) { struct P p; p.c = 1; p.a = 2; p.b = 3; return p; }"
  "f").map (fun fn => (tags fn.body).filter (·.startsWith "copy")) = some ["copy 24 pad [1, 2, 3, 4, 5, 6, 7]"]

-- A function falling off its end without a return: the entry load and the
-- body's empty scope.
#guard (funcOf "struct S { long a, b, c; }; struct S f(void) { }" "f").map (fun fn => tags fn.body) =
  some ["load VerifiedCC.IR.Sty.ptr", "scope []", "end"]

-- Without `sret` (the unit's lowering, until the proofs cover `funcMem`),
-- such a definition is not lowered.
#guard (unitFuncOf src₁ "f").isNone

-- Other definitions are unchanged: no result slot, temporaries from 0.
#guard (funcOf "long f(long x) { return x + 1; }" "f").map (·.params) = some [(0, .int .b64 true)]

end VerifiedCC.IR.Lc.LowerTestsRetMem
