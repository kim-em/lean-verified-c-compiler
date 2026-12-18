import Lean
open Lean

/-!
# What a module adds to the parser and elaborator (scripts/mutation_check.py)

`lake env lean --run scripts/mutation_env.lean MODE OUT M₁ M₂ …` imports the modules
`Mᵢ` and writes to the file OUT one JSON object, `{"modules": {…}}`: for every module in
their import closure, an object with

* `imports`: its direct imports;
* `import_flags`: each of them with its `public` (`exported`), `all` and `meta` flags;
* `entries`: what it adds to the extensions that change how later text parses or
  elaborates: the parser extension (tokens, syntax kinds, categories, parsers), the
  macro and elaborator attributes, the `initialize`/`builtin_initialize`
  registrations;
* `namespaces`: the namespaces it declares that are no declaration's name (`open N`, `open scoped N` and the like
  resolve a name among them, so adding one can switch which scoped syntax a later file
  activates);
* `syntax_constants`: its constants whose type is a parser, a macro or an elaborator
  (a `local` one leaves no exported entry, but its constant is still in the module);
* `parsers`: those of them that are compiled parser code (`compiledParserTypes`);
* `roots`: those constants and the declarations its entries name (none for Lean's own
  modules);
* `reach`: for each root, an object
  with `modules`, the modules holding a constant its code can reach, and `hash`, a hash
  of those constants' names, types and values (`reach`).

MODE `test` names test modules, built: it refuses one that is a `module` file, since
Lean elaborates such a file over only what its imports export, not over the whole
closure imported here. MODE `imports` names a test's imports, in its header's order (the
recheck of a mutant, whose test has no `.olean`). The modules are imported in the order
given.

The environment is imported without `loadExts`, so no module's initializers or
attribute handlers run here. scripts/mutation_check.py refuses a mutation of a module
`M` when such code, in `M` or in a module between `M` and the named test, can reach `M`
(docs/design/MUTATIONS.md, *How it runs*).
-/

/-- Types whose constants are parsers, macros or elaborators (a `local` handler is found
by its type: it leaves no exported entry). -/
def syntaxTypes : List Name := [
  ``Lean.ParserDescr, ``Lean.TrailingParserDescr, ``Lean.Parser.Parser,
  ``Lean.Parser.TrailingParser, ``Lean.Macro, ``Lean.Elab.Term.TermElab,
  ``Lean.Elab.Command.CommandElab, ``Lean.Elab.Tactic.Tactic, ``Lean.Elab.Do.DoElab,
  ``Lean.Elab.Do.ControlInfoHandler, ``Lean.Elab.Term.Quotation.Precheck,
  ``Lean.Elab.Command.InductiveElabDescr, ``Lean.Elab.Tactic.Try.TryTactic,
  ``Lean.Elab.Tactic.Grind.GrindTactic, ``Lean.Elab.Tactic.Grind.SymSimprocElab,
  ``Lean.Elab.Tactic.Grind.SymDischargerElab, ``Lean.Elab.Tactic.Grind.SymDSimprocElab]

/-- Types of compiled parser code (not a `ParserDescr`, which is data Lean's own code
interprets): such code runs while a later file is parsed and can read the environment by
a name it holds as data, which `reach` does not follow. -/
def compiledParserTypes : List Name := [``Lean.Parser.Parser, ``Lean.Parser.TrailingParser]

def behavior : Parser.LeadingIdentBehavior → String
  | .default => "default"
  | .symbol => "symbol"
  | .both => "both"

/-- A parser-extension entry, and the declaration it names, if any. -/
def parserEntry : Parser.ParserExtension.OLeanEntry → String × Option Name
  | .token t => (s!"token {t}", none)
  | .kind k => (s!"kind {k}", none)
  | .category c d b => (s!"category {c} {d} {behavior b}", some d)
  | .parser c d leading ft prio => (s!"parser {c} {d} {leading} {prio} {ft}", some d)

/-- A keyed attribute's entries in module `i`, and their handlers. -/
def keyedEntries {γ : Type} (label : String) (a : KeyedDeclsAttribute γ) (env : Environment)
    (i : ModuleIdx) : Array (String × Option Name) :=
  (a.ext.ext.getModuleEntries env i).map fun
    | .global e => (s!"{label} {e.key} {e.declName}", some e.declName)
    | .scoped ns e => (s!"{label} scoped {ns} {e.key} {e.declName}", some e.declName)

/-- The module's entries in each extension that can change how a later file parses or
elaborates, one string each, with the declarations they name (handlers, parsers,
initializers). -/
def entries (env : Environment) (i : ModuleIdx) : Array (String × Option Name) :=
  (Parser.parserExtension.ext.getModuleEntries env i).map (fun
    | .global e => parserEntry e
    | .scoped ns e => let (s, d) := parserEntry e; (s!"scoped {ns} {s}", d))
  ++ keyedEntries "macro" Elab.macroAttribute env i
  ++ keyedEntries "term_elab" Elab.Term.termElabAttribute env i
  ++ keyedEntries "command_elab" Elab.Command.commandElabAttribute env i
  ++ keyedEntries "tactic" Elab.Tactic.tacticElabAttribute env i
  ++ keyedEntries "doElem_elab" Elab.Do.doElemElabAttribute env i
  ++ keyedEntries "doElem_control_info" Elab.Do.controlInfoElemAttribute env i
  ++ keyedEntries "quot_precheck" Elab.Term.Quotation.precheckAttribute env i
  ++ keyedEntries "inductive_elab" Elab.Command.inductiveElabAttr env i
  ++ keyedEntries "try_tactic" Elab.Tactic.Try.tryTacticElabAttribute env i
  ++ keyedEntries "grind_tactic" Elab.Tactic.Grind.grindTacElabAttribute env i
  ++ keyedEntries "sym_simproc" Elab.Tactic.Grind.symSimprocElabAttribute env i
  ++ keyedEntries "sym_discharger" Elab.Tactic.Grind.symDischargerElabAttribute env i
  ++ keyedEntries "sym_dsimproc" Elab.Tactic.Grind.symDSimprocElabAttribute env i
  ++ (regularInitAttr.ext.getModuleEntries env i).map (fun (f, g) => (s!"init {f} {g}", some f))
  ++ (regularInitAttr.ext.getModuleEntries env i).map (fun (_, g) => ("", some g))
  ++ (builtinInitAttr.ext.getModuleEntries env i).map (fun (f, g) => (s!"builtin_init {f} {g}", some f))
  ++ (builtinInitAttr.ext.getModuleEntries env i).map (fun (_, g) => ("", some g))

/-- Names Lean generates under a declaration `foo` (its equations, recursors, matchers,
proofs and the like), which a change of `foo`'s body or uses alone can add or remove. -/
def generated (c : Name) : Bool :=
  c.isInternalDetail || match c with
    | .str _ s => ["eq_def", "eq_unfold", "induct", "mutual_induct", "splitter", "fun_cases", "below",
        "brecOn", "binductionOn", "ibelow", "casesOn", "recOn", "rec", "noConfusion", "noConfusionType",
        "ctorIdx", "sizeOf_spec", "inj", "injEq"].contains s
    | _ => false

/-- The namespaces module `i` declares (`Lean.namespacesExt`'s entries, which are names;
the extension itself is private to Lean, so it is found by name among the registered
ones), but those whose only constants of the module under them are `generated` (a
declaration `foo` is a namespace once `foo.match_1` exists) and private ones. A
namespace declared with no constant under it, or one that is also a declaration's name,
or one whose name starts with `_`, is kept. -/
unsafe def namespaceEntries (env : Environment) (i : ModuleIdx) : IO (Array Name) := do
  let some ext := (← persistentEnvExtensionsRef.get).find?
      (privateToUserName ·.name == `Lean.namespacesExt)
    | throw (IO.userError "mutation_env.lean: no extension Lean.namespacesExt is registered")
  -- For each proper prefix of a constant of the module: whether a constant under it is
  -- not `generated`.
  let mut under : Std.HashMap Name Bool := {}
  for c in env.header.moduleData[i]!.constNames do
    let g := generated c
    let mut p := c.getPrefix
    while !p.isAnonymous do
      under := under.insert p (under.getD p false || !g)
      p := p.getPrefix
  return (ext.getModuleEntries env i).filterMap fun e =>
    let n : Name := unsafeCast e
    if isPrivateName n || under.get? n == some false then none else some n

/-- Lean's own modules, which no module of the repository or its packages can change. -/
def isCore (n : Name) : Bool :=
  n.getRoot matches `Init | `Std | `Lean | `Lake

/-- The modules holding a constant that the code of `n` can reach: `n`'s value, and
what that value uses, transitively, stopping at Lean's own modules. A `partial`
definition's `_unsafe_rec` and an `implemented_by` target are followed too. With them,
a hash of every reached constant's name, type and value, so that a mutant whose elaboration
gives one of them another value (a parser chosen by a tactic, say) is seen even when no
reference changes. -/
def reach (env : Environment) (n : Name) : NameSet × UInt64 := Id.run do
  let mut seen : NameSet := {}
  let mut mods : NameSet := {}
  let mut vals : Array (Name × UInt64) := #[]
  let mut todo := #[n]
  while h : todo.size > 0 do
    let c := todo.back
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some idx := env.getModuleIdxFor? c | continue
    let m := env.header.moduleNames[idx.toNat]!
    if isCore m then continue
    mods := mods.insert m
    let some ci := env.find? c | continue
    vals := vals.push (c, mixHash (hash ci.type) ((ci.value? (allowOpaque := true)).map hash |>.getD 0))
    if let some v := ci.value? (allowOpaque := true) then
      todo := todo ++ v.getUsedConstants
    todo := todo.push (c ++ `_unsafe_rec)
    if let some t := Compiler.getImplementedBy? env c then todo := todo.push t
  let sorted := vals.qsort (fun a b => a.1.quickLt b.1)
  return (mods, sorted.foldl (fun h (c, v) => mixHash h (mixHash (hash c) v)) 7)

def strs (a : Array String) : Json := Json.arr (a.map Json.str)

unsafe def main (args : List String) : IO UInt32 := do
  let mode :: out :: mods := args
    | throw (IO.userError "usage: mutation_env.lean (test|imports) OUT MODULE...")
  unless mode == "test" || mode == "imports" do
    throw (IO.userError s!"mutation_env.lean: the mode is `test` or `imports`, not `{mode}`")
  initSearchPath (← findSysroot)
  if mode == "test" then
    -- Lean elaborates a non-module file over its whole import closure (`.private`), the
    -- level imported here; a `module` file sees only what its imports export.
    for m in mods do
      let (d, _) ← readModuleData (← findOLean m.toName)
      if d.isModule then
        throw (IO.userError s!"the test module {m} is a `module` file: this check imports a test's closure as \
          Lean does for a file that is not one (docs/design/MUTATIONS.md, *How it runs*)")
  -- In the order given, duplicates kept: for a constant two modules declare alike, the
  -- order decides which declaration is kept and which module it is attributed to.
  let env ← importModules (mods.toArray.map fun a => ({ module := a.toName } : Import)) {}
  let mut res : Array (String × Json) := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let name := env.header.moduleNames[i]
    let d := env.header.moduleData[i]!
    let cs := d.constants.filterMap fun c =>
      if syntaxTypes.contains c.type.getAppFn.constName then some c.name else none
    let es := entries env i
    let named := es.filterMap (·.2) |>.filter (!·.isAnonymous)
    let roots := if isCore name then #[] else
      (cs ++ named).foldl (fun (a : Array Name) r => if a.contains r then a else a.push r) #[]
    let parsers := if isCore name then #[] else d.constants.filterMap fun c =>
      if compiledParserTypes.contains c.type.getAppFn.constName then some c.name else none
    let rs := roots.map fun r =>
      let (ms, hv) := reach env r
      (r.toString, Json.mkObj [("modules", strs (ms.toList.toArray.map (·.toString))), ("hash", Json.str (toString hv))])
    res := res.push (name.toString, Json.mkObj [
      ("imports", strs (d.imports.map (·.module.toString))),
      ("import_flags", strs (d.imports.map fun im => s!"{im.module} exported={im.isExported} all={im.importAll} meta={im.isMeta}")),
      ("entries", strs (es.filterMap fun (s, _) => if s.isEmpty then none else some s)),
      ("namespaces", strs (((← namespaceEntries env i).map (·.toString)).qsort (· < ·))),
      ("syntax_constants", strs (cs.map (·.toString))),
      ("parsers", strs (parsers.map (·.toString))),
      ("roots", strs (roots.map (·.toString))),
      ("reach", Json.mkObj rs.toList)])
  IO.FS.writeFile out (Json.mkObj [("modules", Json.mkObj res.toList)]).compress
  return 0
