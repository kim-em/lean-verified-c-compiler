/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean

/-!
The constants a theorem's *statement* depends on (PLAN.md, *The correctness
theorems*; docs/design/HYGIENE.md, *Statement dependencies*).

Starting from the theorem's type, collect every constant it mentions and
close under:
- a definition or opaque constant: the constants of its type and its value;
- an inductive type: its type, its constructors and the other types of its
  mutual block; a constructor or recursor: its type and its inductive type;
- an axiom or `Quot` primitive: its type.

The listing starts with the theorem itself, as `NAME statement
FINGERPRINT MODULE`, the fingerprint a structural hash of its universe
parameters and its type only, never its proof (PR 10, second review): a
change to the statement that keeps the same constants, say an added
hypothesis identical to the conclusion, changes this line. Other theorems
are not followed and not listed: by proof irrelevance no proof
contributes to what a statement means, so the listing does not change when
a proof does. Every other constant reached is listed, one per line, as
`NAME KIND FINGERPRINT MODULE`, sorted by name. A definition the statement
uses (a `Prop`-valued statement definition, say) is fingerprinted by its
type and its body, like every other listed definition. The fingerprint is a
structural hash of the constant's type and (for definitions) value, so a
changed definition body changes the file even when the set of names does
not. Binder names and metadata do not contribute to the hash; proofs that
occur inside definition bodies (termination arguments, subtype witnesses) do,
so a changed proof inside a definition is reported too, which errs on the
safe side.

**Elided bodies.** A statement of the form "if `compile P = .ok out` then
`out` refines `P`" is about whatever function `compile` is: its meaning, in
terms of the semantics, does not depend on how `compile` computes. So the
compiler's entry point is listed with kind `elided`, by name and the
fingerprint of its type only, and its body is not followed. The elided
constants are named in a committed file (`--elide=FILE`, lines
`THEOREM CONSTANT`, `#` comments), per theorem, itself under review: eliding a semantic definition would hide
it from this check. That the hypothesis `compile P = .ok out` is satisfiable
is the totality theorem's business, not this check's. An elided constant
may occur only in the statement itself and in other elided types: if a
listed definition uses it, its body matters and the listing fails.

Usage:
`lake env lean --run scripts/StatementDeps.lean OUTDIR MODULES [--elide=FILE] NAME...`,
where `MODULES` is a comma-separated list of modules to import. Writes
`OUTDIR/NAME.txt` for each theorem `NAME`.
-/

open Lean

def kindOf : ConstantInfo → String
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

def hashNames (ns : List Name) : UInt64 := ns.foldl (fun h n => mixHash h (hash n)) 7

/-- Structural fingerprint of a constant. -/
def fingerprint (ci : ConstantInfo) : UInt64 :=
  let base := mixHash (hashNames ci.levelParams) (hash ci.type)
  match ci with
  | .defnInfo d => mixHash base (hash d.value)
  | .opaqueInfo d => mixHash base (hash d.value)
  | .inductInfo i =>
    mixHash base (mixHash (hashNames i.ctors) (mixHash (hash i.numParams) (hash i.numIndices)))
  | .ctorInfo c => mixHash base (mixHash (hash c.induct) (hash c.cidx))
  | _ => base

/-- The constants that `ci` refers to, for the closure (empty for theorems). -/
def successors (ci : ConstantInfo) : Array Name :=
  match ci with
  | .thmInfo _ => #[]
  | .defnInfo d => d.type.getUsedConstants ++ d.value.getUsedConstants
  | .opaqueInfo d => d.type.getUsedConstants ++ d.value.getUsedConstants
  | .inductInfo i => i.type.getUsedConstants ++ i.ctors.toArray ++ i.all.toArray
  | .ctorInfo c => c.type.getUsedConstants.push c.induct
  | .recInfo r => r.type.getUsedConstants ++ r.all.toArray
  | .axiomInfo a => a.type.getUsedConstants
  | .quotInfo q => q.type.getUsedConstants

def hex16 (h : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 h.toNat)
  String.ofList (List.replicate (16 - s.length) '0') ++ s

/-- The listing for theorem `thm`, or an error. -/
def depsOf (env : Environment) (elide : NameSet) (thm : Name) : Except String (Array String) := do
  -- A theorem's statement is its type. A statement not yet proved is a
  -- definition of it (`Main/Correctness.lean`, `…Statement : Prop`, or a
  -- function to `Prop` of its parameters): its type and value. The
  -- definition itself is not listed.
  let (start, tfp) ← match env.find? thm with
    | some (.thmInfo t) => pure (t.type.getUsedConstants, mixHash (hashNames t.levelParams) (hash t.type))
    | some (.defnInfo d) =>
      if (d.type.getForallBody).isProp then
        pure (d.type.getUsedConstants ++ d.value.getUsedConstants,
          mixHash (mixHash (hashNames d.levelParams) (hash d.type)) (hash d.value))
      else throw s!"{thm} is a definition, but not of a statement (its type does not end in Prop)"
    | _ => throw s!"{thm} is not a theorem, or the definition of a statement, in the imported modules"
  let mut seen : NameSet := {}
  let mut work : Array Name := start
  let mut out : Array (String × String) := #[]
  while h : work.size > 0 do
    let n := work[work.size - 1]
    work := work.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw s!"{thm}: constant {n} not found"
    if ci matches .thmInfo _ then continue
    let mod := match env.getModuleIdxFor? n with
      | some i => toString (env.header.moduleNames[i.toNat]!)
      | none => "(current)"
    if elide.contains n then
      unless ci matches .defnInfo _ do throw s!"elided constant {n} is not a definition"
      let fp := mixHash (hashNames ci.levelParams) (hash ci.type)
      out := out.push (toString n, s!"{n} elided {hex16 fp} {mod}")
      work := work ++ ci.type.getUsedConstants
    else
      out := out.push (toString n, s!"{n} {kindOf ci} {hex16 (fingerprint ci)} {mod}")
      let succ := successors ci
      -- An elided body may matter only where the statement itself uses it.
      if let some e := succ.find? elide.contains then
        throw s!"elided constant {e} is used by {n}, so its body is part of the statement's meaning"
      work := work ++ succ
  let sorted := out.qsort (fun a b => a.1 < b.1)
  let tmod := match env.getModuleIdxFor? thm with
    | some i => toString (env.header.moduleNames[i.toNat]!)
    | none => "(current)"
  -- The statement itself: its type, not its proof.
  return #[s!"{thm} statement {hex16 tfp} {tmod}"] ++ sorted.map (·.2)

unsafe def main (args : List String) : IO UInt32 := do
  let outDir :: mods :: names := args
    | IO.eprintln "usage: StatementDeps OUTDIR MODULES [--elide=FILE] NAME..."; return 2
  let (opts, names) := names.partition (·.startsWith "--")
  let mut elide : NameMap NameSet := {}
  for o in opts do
    let some file := o.dropPrefix? "--elide=" | IO.eprintln s!"statement-deps: unknown option {o}"; return 2
    for l in (← IO.FS.lines file.toString) do
      let l := (l.splitOn "#").head!.trimAscii.toString
      if l.isEmpty then continue
      let [t, c] := (l.splitOn " ").filter (· ≠ "")
        | IO.eprintln s!"statement-deps: {file}: malformed line: {l}"; return 2
      elide := elide.insert t.toName (((elide.find? t.toName).getD {}).insert c.toName)
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let imports := (mods.splitOn ",").toArray.map fun m => { module := m.toName }
  let env ← importModules imports {} (loadExts := true)
  for (t, cs) in elide do
    unless names.contains (toString t) do
      IO.eprintln s!"statement-deps: elision for {t}, which is not listed"; return 1
    for c in cs do
      unless env.contains c do IO.eprintln s!"statement-deps: elided constant {c} not found"; return 1
  IO.FS.createDirAll outDir
  let mut ok := true
  for s in names do
    match depsOf env ((elide.find? s.toName).getD {}) s.toName with
    | .error e => IO.eprintln s!"statement-deps: {e}"; ok := false
    | .ok lines =>
      let header := s!"# Constants the statement of {s} depends on (scripts/StatementDeps.lean).\n\
        # NAME KIND FINGERPRINT MODULE; the first line is the statement itself (its type).\n\
        # Changes need human review (PLAN.md, *Ground rules*).\n"
      IO.FS.writeFile (System.FilePath.mk outDir / s!"{s}.txt")
        (header ++ "\n".intercalate lines.toList ++ "\n")
      IO.println s!"statement-deps: {s}: the statement and {lines.size - 1} constants"
  return if ok then 0 else 1
