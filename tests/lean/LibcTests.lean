/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Libc.Glibc

/-!
# Tests of the contract libraries (#238)

`Libc.Library` (`VerifiedCCSpec/C/Libc/Library.lean`): checking, disjoint
composition, rebasing of a library's types into a home unit's tables, and
agreement of every unit's declaration. Fixtures:
* two libraries whose type tables give `struct S` different indices
  (1 and 0), composed for a unit in which it is entry 2;
* the glibc library checked against its header unit, and its
  `struct _IO_FILE` (an index of glibc's table) rebased into a unit in
  which it is entry 0, incomplete;
* refusals: a unit's own definition of a library symbol (function or
  object), a used type that no unit has, a home where a by-value
  structure is incomplete, a disagreeing declaration in
  either link order, libraries that are not disjoint, an entry whose type
  is not the header's, and an entry that sets `Contract.type`;
* an entry that no unit declares, which is not installed.
-/

namespace VerifiedCC.LibcTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.C.Libc

def pos : SrcPos := { file := "lib.c", line := 1, col := 1, offset := 0 }

def intT : QualType := .mk (.int .int) {} none
def longT : QualType := .mk (.int .long) {} none

/-- `struct tag { int a; }`, complete. -/
def compInt (tag : String) : Composite :=
  { tag := some tag, isUnion := false, members := #[{ name := some "a", type := intT, offset := 0, align := 4 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }

/-- `struct tag { long a; }`, complete. -/
def compLong (tag : String) : Composite :=
  { tag := some tag, isUnion := false, members := #[{ name := some "a", type := longT, offset := 0, align := 8 }],
    size := 8, align := 8, complete := true, hasFlexibleArray := false, packed := false }

/-- `struct tag;`, incomplete. -/
def compInc (tag : String) : Composite :=
  { tag := some tag, isUnion := false, members := #[], size := 0, align := 1, complete := false,
    hasFlexibleArray := false, packed := false }

/-- `int name(struct (entry c) *)`. -/
def ptrFun (c : Nat) : FunType := .mk intT [.mk (.pointer (.mk (.composite c) {} none)) {} none] false true

/-- A declaration of the external function `name` of type `t`. -/
def decl (name : String) (t : FunType) : FunctionDecl :=
  { name := name, symbol := name, type := t, linkage := .external, definition := .none,
    isInline := false, noreturn := false, loc := pos }

def prog (cs : Array Composite) (fs : Array FunctionDecl) : Program :=
  { target := "x86_64-linux", composites := cs, enums := #[], globals := #[], functions := fs, strings := #[] }

def link (us : List Program) : Linked := { target := Target.x86_64_linux, profile := fun _ => Profile.base, units := us }

/-- A contract that only marks its entry: its precondition is `False`, so
the tests can tell installed contracts from `Contract.any`. -/
def marked : Contract := { pre := fun _ _ _ _ => False }

/-- Library A: `struct T` at 0, `struct S` at 1, and `int fa(struct S *)`. -/
def libA : Library :=
  { header := prog #[compInt "T", compInt "S"] #[decl "fa" (ptrFun 1)],
    entries := [{ sym := "fa", ty := ptrFun 1, knr := true, contract := marked }] }

/-- Library B: `struct S` at 0, and `int fb(struct S *)`. -/
def libB : Library :=
  { header := prog #[compInt "S"] #[decl "fb" (ptrFun 0)],
    entries := [{ sym := "fb", ty := ptrFun 0, contract := marked }] }

/-- The unit: `struct Q`, `struct R`, `struct S` at 2, declaring both. -/
def unitU : Program := prog #[compInt "Q", compLong "R", compInt "S"] #[decl "fa" (ptrFun 2), decl "fb" (ptrFun 2)]

/-- The installed type of `sym`, if the build succeeds. -/
def installed (libs : List Library) (L : Linked) (sym : String) : Option (Option (Nat × FunType)) :=
  (build libs L).map fun f => (f sym).type

/-! ### Checking -/

example : libA.check = true := by decide
example : libB.check = true := by decide
example : Disjoint [libA, libB] = true := by decide
-- Not disjoint: two entries for `fa`.
example : Disjoint [libA, libA] = false := by decide
example : installed [libA, libA] (link [unitU]) "fa" = none := by decide
-- An entry whose type is not the header's: `int fa(struct T *)` for a header `int fa(struct S *)`.
example : ({ libA with entries := [{ sym := "fa", ty := ptrFun 0, contract := marked }] } : Library).check = false := by
  decide
-- An entry that sets `Contract.type` itself.
example : ({ libA with entries := [{ sym := "fa", ty := ptrFun 1, contract := { marked with type := some (0, ptrFun 1) } }] } : Library).check = false := by
  decide

/-! ### Rebasing: different indices in each library and in the unit -/

example : installed [libA, libB] (link [unitU]) "fa" = some (some (0, ptrFun 2)) := by decide
example : installed [libA, libB] (link [unitU]) "fb" = some (some (0, ptrFun 2)) := by decide
-- The libraries' order does not matter.
example : installed [libB, libA] (link [unitU]) "fa" = some (some (0, ptrFun 2)) := by decide
-- The installed contract is the entry's (its `knr`, which only `fa`'s entry sets).
example : ((build [libA, libB] (link [unitU])).map fun f => (f "fa").knr) = some true := by decide

-- Every other function has `Contract.any`.
example : installed [libA, libB] (link [unitU]) "g" = some none := by decide

-- An incomplete `struct S` in the home is compatible with the library's.
def unitInc : Program := prog #[compInc "S"] #[decl "fa" (ptrFun 0)]
example : installed [libA] (link [unitInc]) "fa" = some (some (0, ptrFun 0)) := by decide

-- The home is the first unit that hosts the type: unit 1 here, as unit 0 has no `struct S`.
def unitNoS : Program := prog #[compInt "Q"] #[decl "fa" (.mk intT [] false false)]
example : installed [libA] (link [unitNoS, unitU]) "fa" = some (some (1, ptrFun 2)) := by decide

/-! ### Refusals -/

-- A used type that no unit has: `int fa();` declared, no unit with `struct S`.
example : installed [libA] (link [unitNoS]) "fa" = none := by decide
-- A unit that completes `struct S` differently (`long a`), in either order.
def unitLongS : Program := prog #[compLong "S"] #[decl "fa" (ptrFun 0)]
example : installed [libA] (link [unitU, unitLongS]) "fa" = none := by decide
example : installed [libA] (link [unitLongS, unitU]) "fa" = none := by decide
-- The home's incomplete `struct S` does not hide that disagreement.
example : installed [libA] (link [unitInc, unitLongS]) "fa" = none := by decide

-- A structure taken by value must be complete in the home (`byValComplete`, as `ExtDefOK` asks).
def valFun (c : Nat) : FunType := .mk intT [.mk (.composite c) {} none] false true
def libV : Library :=
  { header := prog #[compInt "S"] #[decl "fv" (valFun 0)],
    entries := [{ sym := "fv", ty := valFun 0, contract := marked }] }
example : libV.check = true := by decide
example : installed [libV] (link [prog #[compInc "S"] #[decl "fv" (valFun 0)]]) "fv" = none := by decide
example : installed [libV] (link [prog #[compInc "S"] #[decl "fv" (valFun 0)], prog #[compInt "S"] #[decl "fv" (valFun 0)]])
    "fv" = some (some (1, valFun 0)) := by decide

-- A unit that defines a library symbol with external linkage (C17 7.1.3p2) is refused,
-- whether or not its type agrees.
def body0 : FunctionBody := { params := #[], locals := #[], knr := false, body := .block #[] #[] }
def defn (name : String) (t : FunType) : FunctionDecl := { decl name t with definition := .external, body := some body0 }
example : installed [libA] (link [prog #[compInt "S"] #[defn "fa" (ptrFun 0)]]) "fa" = none := by decide
example : installed [libA] (link [unitU, prog #[compInt "S"] #[defn "fa" (ptrFun 0)]]) "fa" = none := by decide
example : installed [Glibc.lib] (link [prog #[] #[defn "putchar" putcharTy]]) "putchar" = none := by decide
-- An object of that name, defined, is refused too; declared only, it installs nothing (no call designates an object).
def objG (name : String) (defined : Bool) : GlobalVar :=
  { name := name, symbol := name, type := intT, linkage := .external,
    status := if defined then .definition else .declaration, threadLocal := false, align := 4,
    readOnly := false, loc := pos }
example : installed [Glibc.lib] (link [{ prog #[] #[] with globals := #[objG "putchar" true] }]) "putchar" = none := by decide
example : installed [Glibc.lib] (link [{ prog #[] #[] with globals := #[objG "putchar" false] }]) "putchar" = some none := by decide

/-! ### Entries no unit declares are not installed -/

def unitNone : Program := prog #[] #[]
example : installed [libA] (link [unitNone]) "fa" = some none := by decide

/-! ### The glibc library -/

example : Glibc.lib.check = true := by decide

-- `putchar`'s type names no structure type, so its home is unit 0.
def unitPutchar : Program := prog #[] #[decl "putchar" putcharTy]
example : installed [Glibc.lib] (link [unitNone, unitPutchar]) "putchar" = some (some (0, putcharTy)) := by decide

/-- glibc's `fputs`, `int fputs(const char *restrict, FILE *restrict)`, as its header unit declares it. -/
def fputsTy : FunType := ((Glibc.header.functions.toList.find? (·.symbol == "fputs")).map (·.type)).getD (.mk intT [] false false)

/-- glibc's `struct _IO_FILE`'s index in the library's table. -/
def ioFile : Option Nat := Glibc.header.composites.toList.findIdx? (·.tag == some "_IO_FILE")

-- It is not entry 0 there.
example : ioFile ≠ some 0 := by decide

/-- A test library with glibc's header unit and an `fputs` entry. -/
def libFputs : Library := { header := Glibc.header, entries := [{ sym := "fputs", ty := fputsTy, contract := marked }] }

example : libFputs.check = true := by decide

/-- `fputs` with the stream type of entry 0: glibc's `int fputs(const char *, FILE *)`
(the parameters' own `restrict` is not part of the function type, C17 6.7.6.3p15),
its `FILE` spelling kept. -/
def fputsAt0 : FunType :=
  .mk intT [.mk (.pointer (.mk (.int .char) { const := true } none)) {} none,
    .mk (.pointer (.mk (.composite 0) {} (some "FILE"))) {} none] false true

-- The header's type is that, with glibc's index.
example : fputsTy = .mk intT [.mk (.pointer (.mk (.int .char) { const := true } none)) {} none,
    .mk (.pointer (.mk (.composite 6) {} (some "FILE"))) {} none] false true := by decide
example : ioFile = some 6 := by decide

-- Rebased into a unit whose `struct _IO_FILE` is entry 0, incomplete.
def unitFile : Program := prog #[compInc "_IO_FILE"] #[decl "fputs" fputsAt0]
example : installed [libFputs] (link [unitFile]) "fputs" = some (some (0, fputsAt0)) := by decide

end VerifiedCC.LibcTests
