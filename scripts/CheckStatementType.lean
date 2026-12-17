/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean

/-!
Statement-type check for the proved main theorems
(scripts/main-proved.txt): each named theorem's type is, syntactically,
the constant of its statement definition applied to the compiler the
theorems are about (`S C`, no other arguments, no universe levels), and
that definition is a definition of type `T → Prop`; or, for a statement
of type `Prop`, the statement constant alone. So a proved theorem states
exactly its committed statement (which scripts/statement-deps.sh tracks)
of the committed compiler.

The compiler `C` is named by scripts/main-compiler.txt (`--compiler=`),
with the driver link (docs/TRUST.md, *The compiler the theorems are
about*):
* `C`'s definition is exactly `fun o p => Except.map F (E o p)`, where `E`
  is the compiler's entry point (`--entry=`) and `F` the projection that
  forgets the compiler-side fields of its output (`--forget=`);
* the driver's compile function `D` (`--driver=`) computes `E`'s result,
  and the driver's emission function `T` (`--emit=`) prints `D`'s result:
  the theorems `--driver-eq=` and `--emit-eq=` have exactly the types
  that the committed texts `--driver-stmt=` and `--emit-stmt=` elaborate
  to (PR #96's first review: that `D` merely mentions `E` said nothing
  about what it returns). Each text must be an equation of the committed
  shape (`eqShape`, PR #96's second review): binders that are no
  hypotheses, no `let` and no metadata, the left side the function
  applied to exactly its binders in order, the right side `W f (G args)`
  or `G args` with `W` `Except.map` or `Except.mapError`, `G` the function
  it is about (`E` for `D`, `D` for `T`), `G`'s last argument the last
  binder (for `T`, `args` exactly the binders), and every binder used on
  the right. Their axioms are checked with the main theorems';
* the executable's code reaches the compiler only through `D`: from its
  `main` (Lean's unqualified `main`, which must be a constant of the
  executable's root module `--exe-module=`, which check-axioms.sh reads
  from the lakefile's `lean-cc`; PR #96's third review: the manifest
  cannot name a helper), following the
  values of the definitions it uses (and their `implemented_by` and
  `_unsafe_rec` implementations), no constant of the compiler's code
  modules (`--pipeline=`, module prefixes, comma-separated, except the
  data modules `--data=`), nor `E` or `C` wherever they are defined, is
  reached other than through `D` or a listed
  check that produces no object (`--allow=`), and `D` is reached; and the
  normal emission path (`--emit-path=`, `compileToAsm`) reaches `T`.
  From every module initialiser outside the toolchain's (`initRoots`),
  which runs before `main`, the first rule holds: no such constant is
  reached other than through `D` or a listed check (an initialiser need
  not reach `D` or `T`; Codex round 6 on PR #206). That the emission path's IO
  writes what `T` returns is not checked (a reference check cannot see
  data flow; docs/TRUST.md), nor are `@[csimp]` replacements followed
  (each is a theorem `f = g`, so `g` computes what `f` does).

Usage: `lake env lean --run scripts/CheckStatementType.lean MODULES
[--compiler=C --entry=E --forget=F --driver=D --driver-eq=T --driver-stmt=TEXT
--emit=T --emit-eq=T --emit-stmt=TEXT --emit-path=P --exe-module=M
--pipeline=P,... --data=P,... --allow=N,...] NAME STATEMENT [NAME STATEMENT]...`,
where `MODULES` is a comma-separated list of modules to import.
-/

open Lean

def pairs : List String → Option (List (String × String))
  | [] => some []
  | n :: s :: rest => ((n, s) :: ·) <$> pairs rest
  | [_] => none

/-- The value of the option `--key=` among `args`, and the other arguments. -/
def takeOpt (key : String) (args : List String) : Option String × List String :=
  let p := s!"--{key}="
  match args.find? (·.startsWith p) with
  | some a => (some (toString (a.drop p.length)), args.filter (· != a))
  | none => (none, args)

/-- Is `e` exactly `fun o p => Except.map F (E o p)` (any binder names and
types, any implicit arguments of `Except.map`)? -/
def isForgetOf (e : Expr) (entry forget : Name) : Bool :=
  match e with
  | .lam _ _ (.lam _ _ b _) _ =>
    b.getAppFn.isConstOf ``Except.map && b.getAppNumArgs == 5 &&
      b.getArg! 3 == .const forget [] && b.getArg! 4 == mkApp2 (.const entry []) (.bvar 1) (.bvar 0)
  | _ => false

/-- The type the term `s` elaborates to in `env` (no namespaces open, no
auto-bound implicits), as a `Prop`, or the error. -/
def elabStmt (env : Environment) (s : String) : IO (Except String Expr) := do
  match Parser.runParserCategory env `term s "<main-compiler.txt>" with
  | .error e => return .error e
  | .ok stx =>
    let act : Elab.TermElabM Expr := do
      let e ← Elab.Term.elabTerm stx (some (.sort .zero))
      Elab.Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      if e.hasMVar then throwError "the statement has holes"
      return e
    let opts : Options := (({} : Options).setBool `autoImplicit false).setBool `relaxedAutoImplicit false
    let ctx : Core.Context := { fileName := "<main-compiler.txt>", fileMap := default, options := opts }
    try
      let (e, _) ← (act.run' {} |>.run' {}).toIO ctx { env }
      return .ok e
    catch ex => return .error (toString ex)

/-- Run `act` in `env`. -/
def runMeta (env : Environment) (act : MetaM α) : IO (Except String α) := do
  let ctx : Core.Context := { fileName := "<main-compiler.txt>", fileMap := default }
  try
    let (a, _) ← (act.run' {}).toIO ctx { env }
    return .ok a
  catch ex => return .error (toString ex)

/-- Why the statement `stmt` is not an equation of the committed shape,
if it is not (see the module docs): `∀ xs, F xs = W f (G args)` or
`∀ xs, F xs = G args`, no binder a hypothesis, no `let` or metadata
anywhere, `G`'s last argument the last binder (with `forward`, `args`
exactly `xs`), and every binder used on the right. -/
def eqShape (F G : Name) (forward : Bool) (stmt : Expr) : MetaM (Option String) := do
  if (stmt.find? fun e => e.isLet || e.isMData).isSome then return some "it has a `let` or metadata"
  Meta.forallTelescope stmt fun xs body => do
    for x in xs do
      if ← Meta.isProp (← Meta.inferType x) then return some "it has a hypothesis"
    let some (_, lhs, rhs) := body.eq? | return some "it is not an equation"
    unless lhs.getAppFn.isConstOf F && lhs.getAppArgs == xs do
      return some s!"its left side is not {F} applied to exactly its arguments"
    let inner := if (rhs.isAppOfArity ``Except.map 5 || rhs.isAppOfArity ``Except.mapError 5) then rhs.appArg! else rhs
    unless inner.getAppFn.isConstOf G do
      return some s!"its right side is not {G}'s result (or Except.map/Except.mapError of it)"
    let args := inner.getAppArgs
    if forward then
      unless args == xs do return some s!"{G} is not applied to exactly the arguments"
    else
      unless args.back? == xs.back? do return some s!"{G}'s last argument is not the last argument"
    for x in xs do
      unless rhs.containsFVar x.fvarId! do return some "an argument is not used on the right side"
    return none

/-- The code of `c`: the constants its value uses, and its
`implemented_by` and `_unsafe_rec` implementations (what the compiled
executable runs instead). -/
def codeRefs (env : Environment) (c : Name) : Array Name :=
  let v := match env.find? c with
    | some (.defnInfo d) => d.value.getUsedConstants
    | some (.opaqueInfo d) => d.value.getUsedConstants
    | _ => #[]
  v ++ (Compiler.getImplementedBy? env c).toArray ++
    (if env.contains (c ++ `_unsafe_rec) then #[c ++ `_unsafe_rec] else #[])

/-- From `root`, not descending into `stop`: a constant of `bad` reached,
with the path to it, if one is; and whether `goal` is reached. -/
def reach (env : Environment) (root : Name) (stop : Name → Bool) (bad : Name → Bool) (goal : Name) :
    Option (List Name) × Bool := Id.run do
  let mut parent : NameMap Name := {}
  let mut seen : NameSet := ({} : NameSet).insert root
  let mut work : Array Name := #[root]
  let mut found := false
  while h : work.size > 0 do
    let c := work.back
    work := work.pop
    if c == goal then found := true
    if stop c then continue
    if bad c then
      let mut path := [c]
      let mut x := c
      for _ in [0:seen.size] do
        let some p := parent.find? x | break
        path := p :: path; x := p
      return (some path, found)
    for r in codeRefs env c do
      unless seen.contains r do
        seen := seen.insert r; parent := parent.insert r c; work := work.push r
  return (none, found)

/-- The modules `root` imports, transitively, with itself. A module is
marked when it is queued, so each is queued once and the walk takes at
most one step per module of the environment, every one of them visited
(Codex round 2 on PR #206: marked when popped, a shared import queued
again for each importer used up the steps before later imports). -/
def importClosure (env : Environment) (root : Name) : Std.HashSet Name := Id.run do
  let mut idx : Std.HashMap Name Nat := {}
  for h : i in [0:env.header.moduleNames.size] do idx := idx.insert env.header.moduleNames[i] i
  let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert root
  let mut todo := [root]
  for _ in [0:env.header.moduleNames.size + 1] do
    match todo with
    | [] => break
    | m :: rest =>
      todo := rest
      if let some i := idx[m]? then
        if let some d := env.header.moduleData[i]? then
          for imp in d.imports do
            unless seen.contains imp.module do
              seen := seen.insert imp.module
              todo := imp.module :: todo
  return seen

/-- Is `ty` a function type, read through the definitions its head names
(`abbrev Unary := Nat → Nat`; Codex round 5 on PR #206), a few levels
deep (conservatively not, when that does not end): a closed `unsafe`
definition of such a type is a function, which its module's initialiser
does not call. -/
def isFunType (env : Environment) (ty : Expr) : Bool := Id.run do
  let mut t := ty
  for _ in [0:32] do
    match t.consumeMData with
    | .forallE .. => return true
    -- `let T := Nat; T → T` (Codex round 6 on PR #206).
    | .letE _ _ v b _ => t := b.instantiate1 v
    | e =>
      match e.getAppFn with
      | .const n ls =>
        match env.find? n with
        | some (.defnInfo v) =>
          if v.levelParams.length != ls.length then return false
          t := (v.value.instantiateLevelParams v.levelParams ls).beta e.getAppArgs
        | _ => return false
      | _ => return false
  return false

/-- The code the executable runs when it starts, before `main` (issue
#110: a native edge `main`'s code does not show), in the modules the
executable's root module `root` imports (`importClosure`) but the
toolchain's own (`toolchain`: those found under Lean's sysroot, which
cannot reach this repository's code; Codex round 4 on PR #206: by where
a module is, not by its name): the functions an `initialize` or
`builtin_initialize` declaration runs, and its closed `unsafe`
definitions and `unsafe opaque` values. A module's initialiser also computes its other closed
definitions, but a safe definition is pure (`implemented_by` and foreign
implementations are refused by `audit.sh` in this repository's modules;
a dependency's native implementations are trusted, not audited,
`docs/TRUST.md`), so what it computes has no
effect unless `main` or a root here (an initialiser that runs an action
before `main`) uses it, which `reach` from `main` and from those roots
sees (Codex round 24 on PR #206); an
`unsafe` one may run an action (`unsafeBaseIO`) as it is computed (Codex
round 4 on PR #206). A proof-only module's initialiser never runs in the
executable. -/
def initRoots (env : Environment) (root : Name) (toolchain : Name → Bool) : Array Name := Id.run do
  let mods := importClosure env root
  let mut out := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    if toolchain m || !mods.contains m then continue
    for attr in [regularInitAttr, builtinInitAttr] do
      for (decl, fn) in attr.ext.getModuleEntries env i do
        out := out.push (if fn.isAnonymous then decl else fn)
    if let some d := env.header.moduleData[i]? then
      for c in d.constNames do
        match env.find? c with
        | some (.defnInfo v) =>
          if v.safety == .unsafe && !(isFunType env v.type) then out := out.push c
        -- An `unsafe opaque` value is computed at startup too (Codex round
        -- 6 on PR #206).
        | some (.opaqueInfo v) =>
          if v.isUnsafe && !(isFunType env v.type) then out := out.push c
        | _ => pure ()
  return out

unsafe def main (args : List String) : IO UInt32 := do
  let usage := "usage: CheckStatementType MODULES [--compiler=C --entry=E --forget=F --driver=D --driver-eq=T --driver-stmt=TEXT --emit=T --emit-eq=T --emit-stmt=TEXT --emit-path=P --exe-module=M --pipeline=P,... --data=P,... --allow=N,...] NAME STATEMENT..."
  let mod :: rest := args | IO.eprintln usage; return 2
  let (compiler, rest) := takeOpt "compiler" rest
  let (entry, rest) := takeOpt "entry" rest
  let (forget, rest) := takeOpt "forget" rest
  let (driver, rest) := takeOpt "driver" rest
  let (driverEq, rest) := takeOpt "driver-eq" rest
  let (driverStmt, rest) := takeOpt "driver-stmt" rest
  let (emit, rest) := takeOpt "emit" rest
  let (emitEq, rest) := takeOpt "emit-eq" rest
  let (emitStmt, rest) := takeOpt "emit-stmt" rest
  let (emitPath, rest) := takeOpt "emit-path" rest
  let (exeModule, rest) := takeOpt "exe-module" rest
  let (pipeline, rest) := takeOpt "pipeline" rest
  let (data, rest) := takeOpt "data" rest
  let (allow, rest) := takeOpt "allow" rest
  let some ps := pairs rest | IO.eprintln usage; return 2
  if ps.isEmpty then IO.eprintln "check-statement-type: no theorem"; return 2
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let imports := (mod.splitOn ",").toArray.map fun m => { module := m.toName }
  let env ← importModules imports {} (loadExts := true)
  let mut ok := true
  -- The driver link: the compiler is the entry point with the
  -- compiler-side fields forgotten, the driver computes the entry
  -- point's result, and the executable reaches the compiler only through
  -- the driver.
  if let some c := compiler then
    let (some e, some f, some d, some deq, some dstmt, some t, some teq, some tstmt, some tpath, some exe, some exeMod, some pipe) :=
        (entry, forget, driver, driverEq, driverStmt, emit, emitEq, emitStmt, emitPath, some "main", exeModule, pipeline)
      | IO.eprintln "check-statement-type: --compiler needs --entry, --forget, --driver, --driver-eq, --driver-stmt, --emit, --emit-eq, --emit-stmt, --emit-path, --exe-module and --pipeline"; return 2
    match env.find? c.toName with
    | some (.defnInfo cd) =>
      if cd.levelParams.isEmpty && isForgetOf cd.value e.toName f.toName then
        IO.println s!"'{c}' is '{e}' with '{f}'"
      else
        IO.eprintln s!"check-statement-type: {c} is not exactly `fun o p => Except.map {f} ({e} o p)`"; ok := false
    | _ => IO.eprintln s!"check-statement-type: {c} is not a definition of {mod}"; ok := false
    -- The driver's and the emission's equations: the committed text,
    -- elaborated, is of the committed shape and is the theorem's type.
    for (fn, inner, fwd, thm, txt, what) in
        [(d, e, false, deq, dstmt, "what the driver computes"), (t, d, true, teq, tstmt, "what the driver emits")] do
      match env.find? fn.toName with
      | some (.defnInfo _) => pure ()
      | _ => IO.eprintln s!"check-statement-type: {fn} is not a definition of {mod}"; ok := false; continue
      match ← elabStmt env txt with
      | .error err => IO.eprintln s!"check-statement-type: the statement of {what} does not elaborate: {err}"; ok := false
      | .ok want =>
        match ← runMeta env (eqShape fn.toName inner.toName fwd want) with
        | .error err => IO.eprintln s!"check-statement-type: the statement of {what}: {err}"; ok := false
        | .ok (some why) =>
          IO.eprintln s!"check-statement-type: the statement of {what} is not of the committed shape: {why}"; ok := false
        | .ok none =>
          match env.find? thm.toName with
          | some (.thmInfo ti) =>
            if ti.levelParams.isEmpty && ti.type == want then IO.println s!"'{thm}' states {what} from '{inner}'"
            else IO.eprintln s!"check-statement-type: the type of {thm} is not the statement {txt}"; ok := false
          | _ => IO.eprintln s!"check-statement-type: {thm} is not a theorem of {mod}"; ok := false
    -- The executable's code reaches the compiler only through the driver.
    let prefixes (o : Option String) : List Name :=
      ((o.getD "").splitOn ",").filter (· ≠ "") |>.map (·.toName)
    let pipeMods := prefixes (some pipe); let dataMods := prefixes data
    -- An empty pipeline would make the reachability check vacuous (PR
    -- #96's fourth review).
    if pipeMods.isEmpty then
      IO.eprintln s!"check-statement-type: the pipeline names no module (--pipeline={pipe})"; ok := false
    let allowed := prefixes allow
    let modOf (n : Name) : Option Name := (env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!)
    -- The entry point and the compiler are forbidden wherever they live
    -- (issue #110: moved out of the pipeline's modules, a direct call of
    -- the entry point would otherwise pass).
    let inPipe (n : Name) : Bool := n == e.toName || n == c.toName || match modOf n with
      | some m => pipeMods.any (·.isPrefixOf m) && !dataMods.any (·.isPrefixOf m)
      | none => false
    let stop (n : Name) : Bool := n == d.toName || allowed.contains n
    unless env.contains tpath.toName do
      IO.eprintln s!"check-statement-type: the emission path {tpath} is not a constant of {mod}"; ok := false
    if !env.contains exe.toName then
      IO.eprintln s!"check-statement-type: the executable's {exe} is not a constant of {mod}"; ok := false
    else if modOf exe.toName != some exeMod.toName then
      IO.eprintln s!"check-statement-type: the executable's {exe} is not a constant of its root module {exeMod} (it is {(modOf exe.toName).getD .anonymous}'s)"; ok := false
    else
      for a in allowed do
        unless env.contains a do IO.eprintln s!"check-statement-type: the allowed check {a} is not a constant of {mod}"; ok := false
      match reach env exe.toName stop inPipe d.toName with
      | (some path, _) =>
        IO.eprintln s!"check-statement-type: the executable reaches the compiler other than through {d}: {" → ".intercalate (path.map toString)}"; ok := false
      | (none, false) =>
        IO.eprintln s!"check-statement-type: the executable's {exe} does not reach {d}"; ok := false
      | (none, true) => IO.println s!"'{exe}' reaches the compiler only through '{d}'{if allowed.isEmpty then "" else s!" (and the checks {allowed})"}"
      -- The module initialisers run too, before `main` (issue #110).
      -- The toolchain's modules: those whose `.olean` is under the sysroot.
      let sysLib := ((← findSysroot) / "lib" / "lean").toString
      let mut tool : Std.HashSet Name := {}
      for m in importClosure env exeMod.toName do
        if let some p ← (try some <$> findOLean m catch _ => pure none) then
          if p.toString.startsWith (sysLib ++ "/") then tool := tool.insert m
      for r in initRoots env exeMod.toName tool.contains do
        if let (some path, _) := reach env r stop inPipe d.toName then
          IO.eprintln s!"check-statement-type: a module initialiser reaches the compiler other than through {d}: {" → ".intercalate (path.map toString)}"; ok := false
      match reach env exe.toName (fun _ => false) (fun _ => false) tpath.toName with
      | (_, false) => IO.eprintln s!"check-statement-type: the executable's {exe} does not reach the emission path {tpath}"; ok := false
      | _ => pure ()
      match reach env tpath.toName (· == t.toName) (fun _ => false) t.toName with
      | (_, false) => IO.eprintln s!"check-statement-type: the emission path {tpath} does not reach {t}"; ok := false
      | _ => IO.println s!"'{tpath}' emits through '{t}'"
  for (sn, ss) in ps do
    let n := sn.toName; let s := ss.toName
    let some (.thmInfo t) := env.find? n
      | IO.eprintln s!"check-statement-type: {n} is not a theorem of {mod}"; ok := false; continue
    let some (.defnInfo d) := env.find? s
      | IO.eprintln s!"check-statement-type: {s} is not a definition of {mod}"; ok := false; continue
    unless d.levelParams.isEmpty && t.levelParams.isEmpty do
      IO.eprintln s!"check-statement-type: {n} or {s} has universe parameters"; ok := false; continue
    match compiler with
    | some c =>
      let isPred := match d.type with
        | .forallE _ _ (.sort .zero) _ => true
        | _ => false
      unless isPred do
        IO.eprintln s!"check-statement-type: {s} is not a definition of a predicate of a compiler (T → Prop)"; ok := false; continue
      if t.type == .app (.const s []) (.const c.toName []) then
        IO.println s!"'{n}' states {s} {c}"
      else
        IO.eprintln s!"check-statement-type: the type of {n} is not {s} {c}"; ok := false
    | none =>
      unless d.type == .sort .zero do
        IO.eprintln s!"check-statement-type: {s} is not a definition of a Prop"; ok := false; continue
      if t.type == .const s [] then
        IO.println s!"'{n}' states {s}"
      else
        IO.eprintln s!"check-statement-type: the type of {n} is not {s}"; ok := false
  return if ok then 0 else 1
