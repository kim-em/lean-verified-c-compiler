/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Open
import VerifiedCC.C.SymsFast

/-!
# The interface of linked C units, computed once (untrusted)

The trusted `C.unitSyms`, `C.Linked.syms` and `Target.Open.ifaceOf`
(`VerifiedCCSpec/C/Program.lean`, `VerifiedCCSpec/Target/X64/Open.lean`)
are written for reading, not speed:

* `unitSyms` evaluates `usedSyms P`, a walk over every function body of
  the unit, once per global and once per function of the unit;
* `Linked.syms` ends in a quadratic `dedup`;
* `objsOf` and `objAlignsOf` evaluate `S.syms` once per external global
  that no unit defines, and every global's `objDefs` scans every unit;
* `extNamesOf` scans every unit for the definitions of each external
  function (`funDefs`), and evaluates `usedSyms P` once per function
  that no unit defines.

On a link of a few thousand declarations (nauty's dreadnaut, eleven
units) that took the link about 1100 s. The functions here compute the
same values with each of these computed once, as hash sets, and the
`@[csimp]` lemmas below prove each equal to its spec definition, so the
compiled code of every module that imports this one runs the fast
versions. A `@[csimp]` lemma only changes the code compiled after it is
in scope: the driver modules that call these (`Driver/CUnit.lean`,
`Driver/CLinkCheck.lean`) import this module. Nothing here is trusted
and no statement mentions these functions.
-/

namespace VerifiedCC.Target.OpenFast

open VerifiedCC.C.SymsFast (setOf setOf_contains)
open LeanCFrontend.Ast

/-! ## The definitions of the link, as sets of names -/

/-- The names of the objects with external linkage that some unit
defines (`C.Linked.objDefs` of `⟨none, n⟩` is nonempty). -/
def objDefNames (S : C.Linked) : Std.HashSet String :=
  setOf (S.units.flatMap fun P => P.globals.toList.filterMap fun g =>
    if g.linkage = .external ∧ (g.status != .declaration) = true then some g.symbol else none)

/-- The names of the functions with external linkage that some unit
defines (`C.Linked.funDefs` of `⟨none, n⟩` is nonempty). -/
def funDefNames (S : C.Linked) : Std.HashSet String :=
  setOf (S.units.flatMap fun P => P.functions.toList.filterMap fun f =>
    if f.linkage = .external ∧ f.body.isSome then some f.symbol else none)

theorem symOf_eq_none (u : Nat) (name n : String) (l : Linkage) :
    C.symOf u name l = ⟨none, n⟩ ↔ l = .external ∧ name = n := by
  unfold C.symOf
  split <;> simp_all

theorem keepFirstCommon_isEmpty : ∀ l : List (Nat × GlobalVar),
    (C.keepFirstCommon l).isEmpty = l.isEmpty
  | [] => rfl
  | _ :: _ => rfl

theorem zipIdx_exists {β : Type} (us : List β) (p : β → Prop) :
    (∃ a b, (a, b) ∈ us.zipIdx ∧ p a) ↔ ∃ P ∈ us, p P := by
  constructor
  · rintro ⟨a, b, h, hp⟩
    exact ⟨a, List.fst_mem_of_mem_zipIdx h, hp⟩
  · rintro ⟨P, hP, hp⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP
    exact ⟨us[i], i, List.mem_zipIdx_iff_getElem?.2 (by simp [hi]), hp⟩

theorem objDefs_ne (S : C.Linked) (n : String) :
    (S.objDefs ⟨none, n⟩).isEmpty = false ↔
      ∃ P ∈ S.units, ∃ g ∈ P.globals.toList, g.linkage = .external ∧ g.symbol = n ∧ (g.status != .declaration) = true := by
  rw [C.Linked.objDefs, keepFirstCommon_isEmpty, List.isEmpty_eq_false_iff_exists_mem]
  simp [C.Linked.objDecls, C.Linked.unitsOf, symOf_eq_none]
  constructor
  · rintro ⟨_, g, ⟨i, P, ⟨P', i', hm, h1, h2⟩, ⟨hg, hl, hs⟩, rfl⟩, hd⟩
    subst h1 h2
    exact ⟨P', List.fst_mem_of_mem_zipIdx hm, g, hg, hl, hs, hd⟩
  · rintro ⟨P, hP, g, hg, hl, hs, hd⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP
    exact ⟨i, g, ⟨i, S.units[i], ⟨S.units[i], i, List.mem_zipIdx_iff_getElem?.2 (by simp [hi]), rfl, rfl⟩,
      ⟨hg, hl, hs⟩, rfl⟩, hd⟩

theorem objDefNames_contains (S : C.Linked) (n : String) :
    (objDefNames S).contains n = true ↔
      ∃ P ∈ S.units, ∃ g ∈ P.globals.toList, g.linkage = .external ∧ g.symbol = n ∧ (g.status != .declaration) = true := by
  rw [objDefNames, setOf_contains]
  simp
  constructor
  · rintro ⟨P, hP, g, hg, ⟨hl, hd⟩, rfl⟩
    exact ⟨P, hP, g, hg, hl, rfl, hd⟩
  · rintro ⟨P, hP, g, hg, hl, rfl, hd⟩
    exact ⟨P, hP, g, hg, ⟨hl, hd⟩, rfl⟩

theorem isEmpty_eq_not {b c : Bool} (h : b = false ↔ c = true) : b = !c := by
  cases b <;> cases c <;> simp_all

theorem objDefs_isEmpty (S : C.Linked) (n : String) :
    (S.objDefs ⟨none, n⟩).isEmpty = !(objDefNames S).contains n :=
  isEmpty_eq_not ((objDefs_ne S n).trans (objDefNames_contains S n).symm)

theorem funDefs_ne (S : C.Linked) (n : String) :
    (S.funDefs ⟨none, n⟩).isEmpty = false ↔
      ∃ P ∈ S.units, ∃ f ∈ P.functions.toList, f.linkage = .external ∧ f.symbol = n ∧ f.body.isSome = true := by
  rw [List.isEmpty_eq_false_iff_exists_mem]
  simp [C.Linked.funDefs, C.Linked.funDecls, C.Linked.unitsOf, symOf_eq_none]
  constructor
  · rintro ⟨_, _, _, _, f, ⟨i, P, ⟨P', i', hm, h1, h2⟩, ⟨hf, hl, hs⟩, rfl⟩, b, hb, -⟩
    subst h1 h2
    exact ⟨P', List.fst_mem_of_mem_zipIdx hm, f, hf, hl, hs, by simp [hb]⟩
  · rintro ⟨P, hP, f, hf, hl, hs, hb⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hb
    exact ⟨i, f, b, i, f, ⟨i, S.units[i], ⟨S.units[i], i, List.mem_zipIdx_iff_getElem?.2 (by simp [hi]), rfl, rfl⟩,
      ⟨hf, hl, hs⟩, rfl⟩, b, hb, rfl, rfl, rfl⟩

theorem funDefNames_contains (S : C.Linked) (n : String) :
    (funDefNames S).contains n = true ↔
      ∃ P ∈ S.units, ∃ f ∈ P.functions.toList, f.linkage = .external ∧ f.symbol = n ∧ f.body.isSome = true := by
  rw [funDefNames, setOf_contains]
  simp
  constructor
  · rintro ⟨P, hP, f, hf, ⟨hl, hb⟩, rfl⟩
    exact ⟨P, hP, f, hf, hl, rfl, hb⟩
  · rintro ⟨P, hP, f, hf, hl, rfl, hb⟩
    exact ⟨P, hP, f, hf, ⟨hl, hb⟩, rfl⟩

theorem funDefs_isEmpty (S : C.Linked) (n : String) :
    (S.funDefs ⟨none, n⟩).isEmpty = !(funDefNames S).contains n :=
  isEmpty_eq_not ((funDefs_ne S n).trans (funDefNames_contains S n).symm)

/-! ## `Target.Open.ifaceOf` -/

open VerifiedCC.Target.Open

/-- `Open.extNamesOf`, with the link's function definitions and each
unit's used symbols computed once. -/
def extNamesFast (S : C.Linked) : List Label :=
  let defs := funDefNames S
  S.units.flatMap fun P =>
    let used := setOf (C.usedSyms P)
    P.functions.toList.filterMap fun f =>
      if f.linkage == .external && !defs.contains f.symbol && used.contains f.symbol then
        some f.symbol
      else none

/-- `Open.objsOf`, with the link's object definitions and symbols
computed once. -/
def objsFast (S : C.Linked) : List (Label × Nat × Nat) :=
  let defs := objDefNames S
  let syms := setOf S.syms
  S.units.flatMap fun P => P.globals.toList.filterMap fun g =>
    if g.linkage == .external && !defs.contains g.symbol && syms.contains ⟨none, g.symbol⟩ then
      (C.objSize S.target P.composites g.type.ty).map fun n => (g.symbol, n, g.align)
    else none

/-- `Open.objAlignsOf`, with the link's object definitions and symbols
computed once. -/
def objAlignsFast (S : C.Linked) : List (Label × Nat) :=
  let defs := objDefNames S
  let syms := setOf S.syms
  S.units.flatMap fun P => P.globals.toList.filterMap fun g =>
    if g.linkage == .external && !defs.contains g.symbol && syms.contains ⟨none, g.symbol⟩ &&
        (C.objSize S.target P.composites g.type.ty).isNone then
      some (g.symbol, g.align)
    else none

/-- `Open.ifaceOf` from the fast parts (`volsOf` looks at `usedSyms`
only for the volatile globals, and stays the spec's). -/
def ifaceOfFast (S : C.Linked) (tags : List String) : Iface :=
  { extNames := extNamesFast S, objs := objsFast S, objAligns := objAlignsFast S, vols := volsOf S tags }

@[csimp] theorem ifaceOf_eq_fast : @ifaceOf = @ifaceOfFast := by
  funext S tags
  simp only [ifaceOf, ifaceOfFast, extNamesOf, extNamesFast, objsOf, objsFast, objAlignsOf, objAlignsFast,
    setOf_contains, objDefs_isEmpty, funDefs_isEmpty]

end VerifiedCC.Target.OpenFast
