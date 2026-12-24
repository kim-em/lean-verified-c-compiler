/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import IntakeLeanHUnit
import VerifiedCCSpec.Frontend.Slice

/-!
# The intake of a lean.h unit, in the kernel (issue #933)

The unit `IntakeLeanH.program` includes `<lean/lean.h>`: 1531 functions,
650 of them definitions, all but `lffi_fnv1a_word` the headers' helpers,
and 882 after the intake. `Slice.intake`'s loops over the unit's
top-level arrays run over their lists, each of which the kernel walks
once per loop. Over the arrays themselves (`Array.foldl`,
`Array.filter`, `Array.any`, `Array.contains`, the definitions of `Arr`
below) the kernel reads element `i` by walking `i` cells, and `intake_ok` took 89 to 104 s and 21 GB in the kernel; it now
takes about 2 s and 1.2 GB. The kernel's heartbeat limit makes a return
to the quadratic loops a failure here (a deterministic timeout), not
only a slow build: `intake_ok` needs at most 5000 of `maxHeartbeats`'s
units now and `intake_keeps` at most 3500, and with all of `Arr`'s loops
over the arrays both exceed 10000, the limit. That is measured for the
loops together: the unit has no file-scope `asm` statement, no other name
of a symbol, two pragmas, one global, four strings, and a kept definition
that refers to no global symbol, so the loops over those, or the lookup
in the references, alone going back to the arrays would not show here:
`OneArray` below checks the loops over the pragmas, the globals, the
other names and the strings one at a time (not the lookup in the
references, whose cost is that of the kept definitions' references,
which a unit built for the case would have to supply).
-/

namespace IntakeLeanHTests

open VerifiedCC.Frontend.Slice IntakeLeanH

/-- The post-intake unit. -/
def unit : LeanCFrontend.Ast.Program := (intake (systemFiles.contains ·) program).1

set_option maxHeartbeats 10000 in
/-- **The intake rejects nothing.** -/
theorem intake_ok : (intake (systemFiles.contains ·) program).2 = #[] := by decide +kernel

set_option maxHeartbeats 10000 in
/-- The intake keeps 882 of the 1531 functions, `lffi_fnv1a_word` among
them. -/
theorem intake_keeps : program.functions.size = 1531 ∧ unit.functions.size = 882 ∧
    (unit.functions.toList.filter (·.symbol == "lffi_fnv1a_word")).length = 1 := by
  decide +kernel

/-! ## The same intake over the arrays

`Slice.intake` before issue #933 ran its loops over the arrays
themselves. These are those definitions, and the theorems that they are
`Slice`'s: the results are the same, and what changed is the cost of
reducing them in the kernel (compiled code converts each array to its
list once per loop). -/

namespace Arr

open LeanCFrontend.Ast VerifiedCC

/-- `Slice.checkD72` over the arrays. -/
def checkD72Arr (p : Program) (used : String → Bool) : Result :=
  p.globals.foldl (fun acc g =>
    if g.status != .declaration || used g.symbol then
      match g.init with
      | some i => (VerifiedCC.C.staticScalars i.typed).foldl (fun acc e => acc ++ d72Expr p.composites (confinedParam p) e) acc
      | none => acc
    else acc) ok ++
  p.functions.foldl (fun acc f =>
    match f.body with
    | some b => acc ++ d72Stmt p.composites p.enums (confinedParam p) (Stmt.addrLocals b.body) b.body
    | none => acc) ok ++
  p.functions.foldl (fun acc f => acc ++ checkRedeclShape f) ok ++
  checkTwins p used ++ checkEnumTwins p ++ checkEnumFnSites p used

/-- `Slice.checkComps` over the arrays. -/
def checkCompsArr (p : Program) (used : String → Bool) (floats : Bool := false) : Result :=
  p.globals.foldl (fun acc g =>
    if g.status != .declaration || used g.symbol then acc ++ compGlobal p.composites p.enums p.functions g else acc) ok ++
  p.functions.foldl (fun acc f => acc ++ compFunction p.composites p.enums p.functions f floats) ok ++
  checkLinkReach p used

/-- `Slice.fenvPragmas` over the array. -/
def fenvPragmasArr : Bool → Program → Result
  | false, _ => ok
  | true, p => p.pragmas.foldl (fun acc d =>
      if isFenvAccess d.text then acc ++ reject "slice.fenv" d.loc
          "#pragma STDC FENV_ACCESS with floating types is outside the slice"
      else acc) ok

/-- `Slice.checkAt` over the arrays. -/
def checkAtArr (floats : Bool) (p : Program) : Array Rejection :=
  let tgtMsg := s!"the program was elaborated for '{p.target}', not '{targetName}'"
  let tgt : Result := if p.target == targetName then fenvPragmasArr floats p else
    { rejections := #[{ id := "slice.target", message := tgtMsg }] }
  let defs₀ : Result :=
    p.globals.foldl (fun acc g => if g.status == .declaration then acc else acc ++ checkGlobal p.enums g floats ++ checkGlobalEnumStr p.composites p.enums g) ok ++
    p.functions.foldl (fun acc f =>
      if f.body.isSome || f.definition != .none then acc ++ checkFunction p.enums f floats (retMemDefOk p f) ++ checkCovered p f ++ checkVaUses p f else acc) ok
  let usedAll : List String := C.usedSyms p ++ defs₀.refs.toList
  let defs : Result := defs₀ ++
    p.functions.foldl (fun acc f => acc ++ checkStaticDecl usedAll f) ok
  let used (s : String) : Bool := defs.refs.contains s
  let decls : Result :=
    p.globals.foldl (fun acc g =>
      if g.status == .declaration && used g.symbol then acc ++ checkGlobal p.enums g floats ++ checkGlobalEnumStr p.composites p.enums g else acc) ok ++
    p.functions.foldl (fun acc f =>
      if f.body.isNone && f.definition == .none && used f.symbol then acc ++ checkFunction p.enums f floats else acc) ok
  let asms : Result := p.fileAsms.foldl (fun acc a =>
    acc ++ reject "slice.asm" a.loc "a file-scope asm statement is outside the slice") ok ++
    (p.functions ++ p.sharedFunctions).foldl (fun acc f => acc ++ checkNoreturn p f) ok
  let strs : Array Rejection := checkStrings p
  tgt.rejections ++ asms.rejections ++ defs.rejections ++ decls.rejections ++
    (checkCompsArr p used floats).rejections ++ (strs ++ (checkD72Arr p used).rejections) ++
    (checkIncomplete p).rejections ++ (checkMayAlias p).rejections ++ (checkVolMembers p).rejections ++
    (checkVaTag p).rejections

/-- `Slice.prune` over the arrays. -/
def pruneArr (sys : String → Bool) (p : Program) : Program :=
  let refsOf (f : FunctionDecl) : List String :=
    funRefs f ++ (p.sharedFunctions.toList.filter (·.symbol == f.symbol)).flatMap funRefs
  let grefsOf (g : GlobalVar) : List String :=
    globalRefs g ++ match g.labelOwner with
      | some o => ((p.functions.toList ++ p.sharedFunctions.toList).filter (·.name == o)).map (·.symbol)
      | none => []
  let roots := (p.functions.toList.filter (!funPrunable sys ·)).flatMap refsOf ++
    (p.globals.toList.filter (!globalPrunable sys ·)).flatMap grefsOf
  let cs := (p.functions.toList.filter (funPrunable sys)).map (fun f => (f.symbol, refsOf f)) ++
    (p.globals.toList.filter (globalPrunable sys)).map (fun g => (g.symbol, grefsOf g))
  let kept := reachable cs roots
  let fs := p.functions.filter fun f => !funPrunable sys f || kept.contains f.symbol
  let gs := p.globals.filter fun g => !globalPrunable sys g || kept.contains g.symbol
  let sfs := p.sharedFunctions.filter fun f => fs.any (·.symbol == f.symbol)
  let sgs := p.sharedGlobals.filter fun g => gs.any (·.symbol == g.symbol)
  let strs := if p.strings.isEmpty then [] else
    fs.toList.flatMap funStrs ++ sfs.toList.flatMap funStrs ++ gs.toList.flatMap globalStrs
  { p with
    functions := fs
    globals := gs
    sharedFunctions := sfs
    sharedGlobals := sgs
    strings := p.strings.filter fun d => strs.contains d.symbol }

theorem prune_eq (sys : String → Bool) (p : Program) : pruneArr sys p = prune sys p := by
  simp only [prune, pruneArr]
  congr 1 <;> apply Array.ext' <;> simp only [Array.toList_filter, ← Array.any_toList]
  all_goals rfl

theorem fenvPragmas_eq (floats : Bool) (p : Program) : fenvPragmasArr floats p = fenvPragmas floats p := by
  cases floats <;> simp [fenvPragmas, fenvPragmasArr]

theorem checkD72_eq (p : Program) (used : String → Bool) : checkD72Arr p used = checkD72 p used := by
  simp only [checkD72, checkD72Arr, Array.foldl_toList]
  rfl

theorem checkComps_eq (p : Program) (used : String → Bool) (floats : Bool) :
    checkCompsArr p used floats = checkComps p used floats := by
  simp only [checkComps, checkCompsArr, Array.foldl_toList]

theorem checkAt_eq (floats : Bool) (p : Program) : checkAtArr floats p = checkAt floats p := by
  simp only [checkAt, defsCheck, checkAtArr, checkComps_eq, checkD72_eq, fenvPragmas_eq,
    Array.foldl_toList, Array.contains_toList]
  rw [show p.functions.toList ++ p.sharedFunctions.toList = (p.functions ++ p.sharedFunctions).toList from
    (Array.toList_append ..).symm, Array.foldl_toList]

/-- **The intake is the one over the arrays.** -/
theorem intake_eq (sys : String → Bool) (p : Program) :
    intake sys p = (pruneArr sys p, checkAtArr true (pruneArr sys p)) := by
  simp only [intake, check, prune_eq, checkAt_eq]

end Arr

/-! ## One array at a time

The unit above has few pragmas, globals and other names of a symbol, so
these cases check the loops over each alone, on the post-intake unit
with no functions, globals, strings or pragmas and 3000 of one kind of
element: a pragma (`fenvPragmas`), a global (the definitions' part of
`checkAt` and `checkComps`), and another name of a function's symbol
(the `_Noreturn` part of `checkAt`, and `prune`); and `prune`'s loops
over many globals, over the other names of one kept function's symbol,
over many kept functions for one other name, over the other names of a
global's symbol, and over many string literals of which one is
designated. Over the arrays (`Arr`), each exceeds the heartbeat limit,
measured when the cases were written (the `prune` ones also at sixteen
times it), and so does each of the two cases of one other name after
2999 kept definitions of another symbol with only `prune`'s lookup among
the kept definitions (`fs.any`, `gs.any`) over an array; over the lists
each is within it. The loop over file-scope
`asm` statements shows no such difference at sizes the kernel reduces
(each `asm` statement is a rejection, whose appending dominates), nor
does `checkAt` over the other names of a global's symbol (it has no loop
over them). -/

namespace OneArray

open LeanCFrontend.Ast

/-- The post-intake unit with no functions, globals, strings or
pragmas. -/
def base : Program := { unit with functions := #[], globals := #[], strings := #[], pragmas := #[] }

set_option maxHeartbeats 5000 in
/-- 3000 pragmas, none `FENV_ACCESS`: no rejection. -/
theorem pragmas_ok :
    (checkAt true { base with pragmas := Array.replicate 3000 { text := "once", loc := default } }).size = 0 := by
  decide +kernel

set_option maxHeartbeats 5000 in
/-- 3000 copies of the unit's global: no rejection. -/
theorem globals_ok : (checkAt true { base with globals := Array.replicate 3000 program.globals[0]! }).size = 0 := by
  decide +kernel

set_option maxHeartbeats 5000 in
/-- 3000 other names of a function's symbol, of no function the unit
defines: no rejection, and `prune` keeps none. -/
theorem shared_ok :
    let p := { base with sharedFunctions := Array.replicate 3000 program.functions[0]! }
    (checkAt true p).size = 0 ∧ (prune (systemFiles.contains ·) p).sharedFunctions.size = 0 := by
  decide +kernel


/-- A function of the unit, without its body, under the symbol `f`: kept
by `prune` (only a definition is a candidate), and short to compare. -/
def declF : FunctionDecl :=
  { (unit.functions.filter (·.body.isSome))[0]! with symbol := "f", name := "f", body := none }

/-- The unit's global (`signgam`, of no system header: kept), defined,
with an initialiser holding the address of the literal `lit`. -/
def litGlobal : GlobalVar :=
  { unit.globals[0]! with status := .definition, init := some { typed := default, flat := #[.addr "lit" 0] } }

/-- A one-byte string literal. -/
def lit : StringData := { symbol := "lit", elem := .char, units := #[0] }

set_option maxHeartbeats 5000 in
/-- 3000 copies of the unit's global: `prune` keeps them all. -/
theorem prune_globals :
    (prune (systemFiles.contains ·) { base with globals := Array.replicate 3000 program.globals[0]! }).globals.size =
      3000 := by
  decide +kernel

set_option maxHeartbeats 5000 in
/-- 3000 other names of the symbol of one kept function: `prune` keeps
them all. -/
theorem prune_shared_one_kept :
    (prune (systemFiles.contains ·)
      { base with functions := #[declF], sharedFunctions := Array.replicate 3000 declF }).sharedFunctions.size =
      3000 := by
  decide +kernel

set_option maxHeartbeats 5000 in
/-- One other name of a symbol among 3000 kept functions of it: `prune`
keeps it. -/
theorem prune_shared_many_kept :
    (prune (systemFiles.contains ·)
      { base with functions := Array.replicate 3000 declF, sharedFunctions := #[declF] }).sharedFunctions.size =
      1 := by
  decide +kernel

/-- 2999 kept functions of the symbol `g`, then `declF`. -/
def lastF : Array FunctionDecl := (Array.replicate 2999 { declF with symbol := "g", name := "g" }).push declF

set_option maxHeartbeats 5000 in
/-- One other name of `f` after 2999 kept functions of another symbol:
`prune`'s lookup of it among the kept functions reaches the last, and
keeps it. -/
theorem prune_shared_last_kept :
    (prune (systemFiles.contains ·)
      { base with functions := lastF, sharedFunctions := #[declF] }).sharedFunctions.size = 1 := by
  decide +kernel

/-- 2999 kept globals of the symbol `h`, then the unit's global. -/
def lastG : Array GlobalVar := (Array.replicate 2999 { unit.globals[0]! with symbol := "h", name := "h" }).push unit.globals[0]!

set_option maxHeartbeats 5000 in
/-- One other name of the unit's global after 2999 kept globals of
another symbol: `prune` keeps it. -/
theorem prune_shared_global_last_kept :
    (prune (systemFiles.contains ·)
      { base with globals := lastG, sharedGlobals := #[unit.globals[0]!] }).sharedGlobals.size = 1 := by
  decide +kernel

set_option maxHeartbeats 5000 in
/-- 3000 other names of the kept global's symbol: `prune` keeps them
all. -/
theorem prune_shared_globals :
    (prune (systemFiles.contains ·)
      { base with globals := #[unit.globals[0]!],
                  sharedGlobals := Array.replicate 3000 unit.globals[0]! }).sharedGlobals.size = 3000 := by
  decide +kernel

set_option maxHeartbeats 5000 in
/-- 3000 literals no definition designates, and one the kept global's
initialiser does: `prune` keeps that one only. -/
theorem prune_strings :
    (prune (systemFiles.contains ·)
      { base with globals := #[litGlobal],
                  strings := (Array.replicate 3000 { lit with symbol := "unref" }).push lit }).strings.toList.map
      (·.symbol) = ["lit"] := by
  decide +kernel

end OneArray

end IntakeLeanHTests
