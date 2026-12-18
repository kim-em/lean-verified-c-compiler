/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Frontend
import LeanCFrontend.Pinned

/-!
# The intake of a frozen AST (docs/LVCC-COMPILE.md, *Frozen units*)

A frozen unit is a program the frontend elaborated in a pinned
environment (`include_c`'s `Embed.Included`: the program and its
`Pinned.Record`), compiled without its source (docs/design/IMAGE-CHECK.md,
section 5). Its intake is the source path's (`Driver.frontendSliceFull`)
as far as the AST suffices: the frontend's `WellTyped` checker, the
pruning of unused system-header definitions (`Slice.prune`, which also
drops the other names of the symbols it removes and the string literal
objects no kept definition designates, whatever the classification), the checker
again on the pruned unit, and the intake's decision (`Compile.sourceCheck`).
The checks that need source text, tokens or the preprocessor are not run
(IMAGE-CHECK.md section 5, *Checks*), and neither is the elaboration:
that the program is the pinned elaboration's, under the manifest's
profile, is the inputs' account.

`Slice.prune` takes a classification of locations' files. A frozen unit's
is the **interim classification** (IMAGE-CHECK.md section 5), a function
of the manifest and the record alone, so it replays exactly
(`systemFiles`):

* the *included files* are the primary file and the paths the record
  shows found by an inclusion directive's search (`FileQuery.find` of
  `#include`, `#include_next` or `#import`: `includeOps`; a hit whose
  body an include guard skipped included). The resource and existence
  queries (`#embed`, `__has_embed`, `__has_include`, `__has_include_next`,
  `#pragma GCC dependency`) are no evidence of a header's inclusion
  role. The rules below range over the included files only;
* the role of an included file is that of the search entry it was found
  through: system for a root with `system`, user otherwise;
* a file found beside its includer (a quoted include resolved from the
  includer's directory, whose result can be in another directory:
  `"sub/b.h"` or `"../other/b.h"`) is system only if its includer is, and the record names the
  hit, not the includer: any included file of that directory may be it
  (the hit itself when its lookup path is in that directory: not
  `sys/sub/b.h`, found as `"sub/b.h"` from `sys/`). The files that may be user are a least
  fixed point, seeded with the files with a user role and the beside
  hits of a directory with no included file, and closed under being
  found beside one; of the rest, the system files are those a chain of
  beside hits reaches from a file found through a system entry. So
  quoted siblings of a system header that include one another, and a
  header that includes itself inside its include guard, are system; a
  beside hit no system entry leads to is not;
* the primary file (`Record.main`) is user;
* the roles are the lookup roles: a user-root header that
  `#pragma GCC system_header` makes a system header, and the files it
  includes beside itself, stay user (their definitions kept); and,
  conversely, a GNU linemarker without the flag `3` in a system header,
  which makes the pinned preprocessor treat it as user code until
  another directive changes the status,
  leaves its lookup role, and so the roles of the files it then includes
  beside itself, unchanged: the other rules here (a conflicting role, the
  identity vetoes) still decide whether those files are system, and one
  they leave system can lose unused definitions the source path keeps
  (docs/LVCC-COMPILE.md, *Frozen units*, states the limitation);
* a path the record names with conflicting roles, or whose role it does
  not show (an unrecognised `#line` or GNU linemarker name, whatever the
  marker's system flag, a file found by no recorded search), is user (a
  `#line` or linemarker naming a recorded system lookup path makes
  its definitions that file's: docs/LVCC-COMPILE.md, *Frozen units*,
  states the limitation);
* the system set is a set of recorded lookup spellings, and a location
  is system only if its file name is one of them, spelled the same (a
  location spelled `sys/h.h` is user when only `<./h.h>` was found, even
  if the record maps `sys/./h.h` to that file's identity); the
  `identity` observations decide which lookup paths stay in the set: a
  lookup path is system only if every included path of its canonical
  identity is (a path found only by a resource or existence query,
  `__has_include("../sys/h.h")` say, is left out of the included paths,
  though the record shows it and its identity), and no file with the primary file's
  identity is, nor, when the record lacks the identity of either, one
  with its bytes (the record keeps their digests). A file these
  rules make user is no includer's system evidence: the fixed point is
  recomputed with it user until no rule removes another.

User is the conservative answer: `Slice.prune` decides by the location
of each prunable entry, so an entry whose representative location is a
user file's is never pruned, and where the classification cannot tell,
the definition is kept and the intake only prunes less. (That protects
the location the predicate is applied to, not every location of an
entry: `Slice.prune` reads an entry's representative location,
`loc.file`, and the frontend keeps the others in `declLocs`, so a
declaration in a user file sharing its entry with a system-located
representative goes with it: an internal object tentatively defined in a system header
and again in a user file, `static int x;` in both, is one entry whose
`loc` is the header's, while one the user file defines with an
initializer, `static int x = 1;`, has the user file's (C17 6.9.2p1-2); a
symbol's other C names go with its entry.)
-/

namespace Driver.FrozenIntake

open LeanCFrontend

/-- The canonical text of a manifest (`Manifest.toJson.render`), whose
SHA-256 is the digest a record names (`Manifest.digest`). -/
def manifestText (m : Pinned.Manifest) : String := m.toJson.render

/-- A role a record's search shows for a found path. -/
inductive Role where
  /-- Found through a search entry of the manifest, system or not. -/
  | entry (system : Bool)
  /-- Found beside its includer: the quoted name resolved from the
  includer's directory `dir` (with its final `/`), the result possibly in
  another directory. -/
  | beside (dir : String)
  /-- The primary file, or a search whose path the classification cannot
  place. -/
  | user
  deriving BEq, Repr, Inhabited

/-- The role of the found path `f` of a search for the name `n` of the
manifest `m`, with the includer's directory `dir` (a quoted search's,
as the record names it) and the search list's start `start`: beside its
includer when the name joined to `dir` is `f`, else the first search
entry from `start` that gives it, else none it can tell (`user`; an
absolute name too). Which searches count is `roles`'s filter
(`includeOps`). -/
def roleOf (m : Pinned.Manifest) (n : String) (dir : Option String) (start : Nat) (f : String) : Role :=
  let entries := (m.roots.filter (·.search))
  if n.startsWith "/" then .user else
  match dir with
  | some d =>
    if InternalCpp.joinPath d n == f then .beside d else fromEntries entries
  | none => fromEntries entries
where
  fromEntries (entries : Array Pinned.Root) : Role :=
    match ((List.range entries.size).drop start).find? fun i =>
        InternalCpp.joinPath entries[i]!.name n == f with
    | some i => .entry entries[i]!.system
    | none => .user

/-- The searches that include the file they find, and so are evidence of
its role: `#include`, `#include_next` and `#import`. -/
def includeOps : List String := ["#include", "#include_next", "#import"]

/-- The roles the record `r` shows for each path it names as included
(`includeOps`), with the primary file's (`user`). -/
def roles (m : Pinned.Manifest) (r : Pinned.Record) : Std.HashMap String (Array Role) := Id.run do
  let mut out : Std.HashMap String (Array Role) := {}
  out := out.insert r.main #[.user]
  for e in r.events do
    if let .query (.find op n _ d s (some f)) := e then
      if includeOps.contains op then
        out := out.insert f ((out.getD f #[]).push (roleOf m n d s f))
  return out

/-- The lookup paths the record `r` maps to a canonical identity
(`Event.identity`), each to its first recorded identity. A path without
an identity observation has no entry; `systemFiles`'s `idOf` takes such
a path as its own identity. -/
def identities (r : Pinned.Record) : Std.HashMap String String := Id.run do
  let mut out : Std.HashMap String String := {}
  for e in r.events do
    if let .identity p c := e then
      if !out.contains p then out := out.insert p c
  return out

/-- The SHA-256 of each path the record `r` shows read. -/
def reads (r : Pinned.Record) : Std.HashMap String String := Id.run do
  let mut out : Std.HashMap String String := {}
  for e in r.events do
    if let .read p (some h) := e then
      if !out.contains p then out := out.insert p h
  return out

/-- **The interim classification**: the lookup paths whose definitions are
system ones (the module docstring), sorted. Every other name, of a file
or not, is user. -/
def systemFiles (m : Pinned.Manifest) (r : Pinned.Record) : Array String := Id.run do
  let rs := roles m r
  let paths := rs.toArray.map (·.1)
  -- The files of the directory `d` (with its final `/`) the record names
  -- are the includers a beside-includer hit can have (itself included
  -- when its lookup path is in `d`, for a header that includes itself
  -- inside its include guard; a hit `"sub/b.h"` from `sys/` is not in
  -- `sys/`). The fixed points ask only whether some file of `d` is in a
  -- set, so they compare directories (`dirsOf`), each pass linear in the
  -- record, not files of `d` one by one.
  let dirsOf (ps : Array String) : Std.HashSet String :=
    ps.foldl (fun s p => s.insert (InternalCpp.dirOf p)) {}
  let pathDirs := dirsOf paths
  let ids := identities r
  let idOf (p : String) : String := ids.getD p p
  let rd := reads r
  let mainId := idOf r.main
  let mainSha := rd.get? r.main
  -- The paths that may have been included as user ones, a least fixed
  -- point: a path not `allowed`, one with no role, a user role or a user
  -- entry, or found beside an includer that may be user (a file of its
  -- directory) or that the record does not show (none). The
  -- system paths are the rest that a chain of beside hits reaches from a
  -- system entry: every inclusion of one comes through a system entry, or
  -- from an includer beside it that is itself one (the record names each
  -- hit, not its includer), and some inclusion of it does start at a
  -- system entry. This takes the record's lookup history as complete,
  -- as a pinned run records it (each file's first inclusion a recorded
  -- lookup): a file with no recorded way in is neither seeded nor
  -- reached, and is not taken as a possible user includer
  -- (docs/LVCC-COMPILE.md, *The classification*).
  let systemOf (allowed : Std.HashSet String) : Std.HashSet String := Id.run do
    let mut user : Std.HashSet String := Std.HashSet.ofArray <| paths.filter fun p =>
      let ps := rs.getD p #[]
      !allowed.contains p || ps.isEmpty || ps.any fun
        | .entry b => !b
        | .beside d => !pathDirs.contains d
        | .user => true
    for _ in [0:paths.size + 1] do
      let u := user
      let userDirs := dirsOf (paths.filter u.contains)
      let next := paths.filter fun p =>
        !u.contains p && (rs.getD p #[]).any fun
          | .beside d => userDirs.contains d
          | _ => false
      if next.isEmpty then break
      user := next.foldl (·.insert ·) user
    let cand := paths.filter (!user.contains ·)
    let mut reached : Std.HashSet String := Std.HashSet.ofArray <| cand.filter fun p =>
      (rs.getD p #[]).any (· == .entry true)
    for _ in [0:paths.size + 1] do
      let r := reached
      let reachedDirs := dirsOf (cand.filter r.contains)
      let next := cand.filter fun p =>
        !r.contains p && (rs.getD p #[]).any fun
          | .beside d => reachedDirs.contains d
          | _ => false
      if next.isEmpty then break
      reached := next.foldl (·.insert ·) reached
    return reached
  -- The vetoes, through the identities (`idOf`: a path's recorded
  -- identity, or the path itself without one); they remove lookup
  -- spellings, and `Slice.prune` tests a location's file name against
  -- the spellings left. A canonical identity is system
  -- only if every path of it is, and it is not the primary file's: its
  -- identity, or, when the record lacks either file's identity, its bytes
  -- (two files with known, distinct identities and equal bytes are
  -- distinct files, and the header's is system). A vetoed path is removed from `allowed` and
  -- the fixed point recomputed, so that a file it alone made system (a
  -- quoted child) is not left system; each pass removes a path or stops.
  let mut allowed : Std.HashSet String := Std.HashSet.ofArray paths
  let mut sys := systemOf allowed
  for _ in [0:paths.size + 1] do
    let s := sys
    let userIds : Std.HashSet String :=
      Std.HashSet.ofArray ((paths.filter (!s.contains ·)).map idOf) |>.insert mainId
    let vetoed := paths.filter fun p =>
      s.contains p && (userIds.contains (idOf p) ||
        ((ids.get? p).isNone || (ids.get? r.main).isNone) &&
        (match mainSha, rd.get? p with
         | some a, some b => a == b
         | _, _ => false))
    if vetoed.isEmpty then break
    allowed := vetoed.foldl (·.erase ·) allowed
    sys := systemOf allowed
  let out := paths.filter sys.contains
  return out.qsort (· < ·)

/-- A checker error with its location, where the checker gives one. -/
def checkMessage (e : Check.CheckError) : String :=
  match e.loc with
  | some l => s!"{l}: {e.msg}"
  | none => e.msg

/-- The frozen program `p` pruned (`intake`'s first part: the target, the
checker on `p`, and the pruning by the interim classification), without
the checks of the pruned unit. -/
def pruned (what : String) (m : Pinned.Manifest) (r : Pinned.Record) (p : Ast.Program) :
    Except String Ast.Program := do
  unless p.target == Target.x86_64_linux.name && Target.sameFacts m.target Target.x86_64_linux do
    throw s!"{what}: the program and the manifest must be for the target {Target.x86_64_linux.name} (the target the compiler and its theorems fix)"
  if let .error e := Check.checkWellTyped Target.x86_64_linux p then
    throw s!"{what}: the frontend's checker rejects the program ({checkMessage e})"
  let sys := Std.HashSet.ofArray (systemFiles m r)
  return VerifiedCC.Frontend.Slice.prune sys.contains p

/-- The checks of a pruned unit `q` (`intake`'s last part): the checker
again, and the intake's decision. -/
def checkPruned (what : String) (q : Ast.Program) : Except String Unit := do
  if let .error e := Check.checkWellTyped Target.x86_64_linux q then
    throw s!"{what}: the frontend's checker rejects the unit after pruning its system-header definitions the reference scan found unused ({checkMessage e}); this is a bug in lean-cc's intake"
  if let .error e := VerifiedCC.Compile.sourceCheck q then throw (intakeMessage what e)

/-- The post-intake unit of the frozen program `p` with the intake inputs
`m` and `r` (the module docstring), checked as the source path checks its
intake, or why it is not one. `what` names the program in diagnostics. -/
def intake (what : String) (m : Pinned.Manifest) (r : Pinned.Record) (p : Ast.Program) :
    Except String Ast.Program := do
  let q ← pruned what m r p
  checkPruned what q
  return q

end Driver.FrozenIntake
