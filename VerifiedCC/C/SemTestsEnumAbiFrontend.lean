/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsEnumAbi
import VerifiedCC.C.SemTestsSmallGapsFrontend

/-!
# Enumerated types at the boundary, at the frontend

The enum entries of `SemTestsEnumAbi.enums` are the frontend's: the
pinned frontend gives `enum u { A, B }` the compatible type `unsigned
int`, `enum s { M = -1 }` the type `int`, and a packed `enum c { C = 200 }`
the type `unsigned char`, as GCC chooses them (C17 6.7.2.2p4 leaves the
choice to the implementation); a C23 fixed underlying type is the
compatible type as written (`frontend_enum_compatible`). A function
declared `enum u get(void);` has the result type of the enumerated type's
entry (`frontend_enum_result`), which `OfAbi.enum` reads through that
entry. The checks run in the interpreter when the file is elaborated
(`run_tac`), so a failure is an error inside the test.
-/

namespace VerifiedCC.C.SemTestsEnumAbiFrontend

open Lean Elab Tactic
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTestsSmallGapsFrontend (parse)

/-- The compatible types of the program's enum entries, in order. -/
def compatOf (mode src : String) : Except String (List IntKind) :=
  match parse mode src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => .ok (p.enums.toList.map (·.compatible))

/-- The compatible types and completeness flags of the program's enum
entries, in order. -/
def completeOf (mode src : String) : Except String (List (IntKind × Bool)) :=
  match parse mode src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => .ok (p.enums.toList.map fun i => (i.compatible, i.complete))

/-- The result type of the function `get` and its parameters' types. -/
def getSig (src : String) : Except String (CType × List CType) :=
  match parse "" src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "get") with
    | some d => .ok (d.type.ret.ty, d.type.params.map (·.ty))
    | none => .error "no function get"

def expectOk {α : Type} [BEq α] [Repr α] (r : Except String α) (want : α) : TacticM Unit :=
  match r with
  | .ok a => unless a == want do throwError m!"got {repr a}, want {repr want}"
  | .error e => throwError m!"{e}"

theorem frontend_enum_compatible : True := by
  run_tac do
    expectOk (compatOf ""
      "enum u { A, B }; enum s { M = -1 }; enum __attribute__((packed)) c { C = 200 }; enum x { X = 5 }; enum p;")
      [.uint, .int, .uchar, .uint, .uint]
    expectOk (compatOf "" "enum __attribute__((packed)) w { W = 65536 };") [.uint]
    expectOk (compatOf "c23" "enum f : long { F };") [.long]
  trivial

/-- `SemTestsEnumAbi.enums` has these compatible types. -/
theorem enums_compatible :
    SemTestsEnumAbi.enums.toList.map (·.compatible) = [.uint, .int, .uchar, .uint, .uint] := rfl

/-- The completeness flag that `OfAbi.enum`, `ToAbi.enum` and
`ToAbiRet.missingEnum` ask (`EnumInfo.complete`): an enumeration with
its list is complete, and so is a C23 forward declaration with a fixed
underlying type (`enum e : unsigned int;`, C23 6.7.2.2p5), while a GNU
forward declaration (`enum p;`) is not, though both entries record
`unsigned int`. -/
theorem frontend_enum_complete : True := by
  run_tac do
    expectOk (completeOf "" "enum u { A, B }; enum p;") [(.uint, true), (.uint, false)]
    expectOk (completeOf "c23" "enum e : unsigned int;") [(.uint, true)]
  trivial

/-- `SemTestsEnumAbi.enums` has these completeness flags. -/
theorem enums_complete :
    SemTestsEnumAbi.enums.toList.map (·.complete) = [true, true, true, true, false] := rfl

theorem frontend_enum_result : True := by
  run_tac do
    expectOk (getSig "enum u { A, B }; enum s { M = -1 }; enum u get(enum s x);")
      (.enum 0, [.enum 1])
  trivial

/-- Whether `f`'s first statement is a call with one argument that is
itself a call of enumerated type `enum e`, with no conversion between
(the operand `SemTestsEnumAbi.take_enum_step` assumes). -/
def callOfCallShape (e : Nat) (src : String) : Except String Bool := do
  let ss ← SemTestsSmallGapsFrontend.stmtsOf "" src
  match ss with
  | .expr (.mk (.call _ args _ _) _ _ _) :: _ => match args.toList with
    | [.mk (.call _ _ _ _) aty _ _] => return aty.ty == .enum e
    | _ => return false
  | _ => return false

/-- **`take(get())` at the frontend**: for `void take(enum u)` and `enum u
get(void)`, the argument of `take` is the call of `get`, of type `enum
u`, with no conversion inserted. -/
theorem frontend_take_get : True := by
  run_tac do
    expectOk (callOfCallShape 0
      "enum u { A, B }; void take(enum u); enum u get(void); void f(void) { take(get()); }") true
  trivial

end VerifiedCC.C.SemTestsEnumAbiFrontend
