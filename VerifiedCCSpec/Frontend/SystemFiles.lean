/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontend.Pinned
import VerifiedCCSpec.Frontend.Slice

/-!
# The system files of a frozen unit (docs/LVCC-COMPILE.md, *Frozen units*)

A frozen unit is a program the frontend elaborated in a pinned
environment, as `include_c` gives it (`Embed.Included`: the program and
its `Pinned.Record`), and its intake is the slice intake
(`Slice.intake`) with the system files of this module (`isSystem`, and
`intake` here). The driver's frozen path (`Driver.FrozenIntake`) shares
the classification and the pruning (`systemFiles`, `Slice.prune`). Its
decision is its own: target and typing gates before them, and the
compiler's source checks (`Compile.sourceCheck`: bounds, names, typing,
scoping) after.

The classifier (`systemFiles` and its helpers) is over lists and the
frontend's records, and its own definitions use structural recursion
only (tests/lean/FrozenKernelTests.lean checks that none is defined by
well-founded recursion), so that the kernel reduces it on a frozen unit's
literal, for a consumer that states a property of a frozen unit's intake.
The string operations it calls are core Lean's and the frontend's
(`String.startsWith`, and `InternalCpp.joinPath`, which uses `endsWith`).
Some of those are defined by well-founded recursion, and the kernel
reduces them on the paths of the unit tested. `intake` wraps `Slice.intake`, whose
pruning uses well-founded recursion (`Slice.reachable`). The kernel
still reduces it on a small unit, as `decide +kernel` shows
(tests/lean/FrozenKernelTests.lean).

`Slice.prune` takes a classification of locations' files. A frozen unit's
is the **interim classification** (docs/design/IMAGE-CHECK.md, section 5), a function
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
  `"sub/b.h"` or `"../other/b.h"`) is system only if its includer is
(taking the record's lookup history as complete: an includer path the
record neither seeds from a search entry nor reaches by beside hits
makes no file user), and the record names the
  hit, not the includer: any included file of that directory may be it
  (the hit itself when its lookup path is in that directory: not
  `sys/sub/b.h`, found as `"sub/b.h"` from `sys/`). The files that may be user are a least
  fixed point, seeded with the files with a user role and the beside
  hits of a directory with no included file, and closed under being
  found beside one; of the rest, the system files are those a chain of
  beside hits reaches from a file found through a system entry. So
  quoted siblings of a system header that include one another, and a
  system header (found through a system entry) that includes itself
  inside its include guard, are system, subject to the user-role and
  identity rules (a user header that does so stays user); a
  beside hit no system entry leads to is not;
* the primary file (`Record.main`) is user;
* the roles are the lookup roles: a user-root header that
  `#pragma GCC system_header` makes a system header, and the files it
  includes beside itself, stay user (their definitions kept); and,
  conversely, a GNU linemarker that names a file, without the flag `3`,
  in a system header,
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
* the system set is a set of recorded lookup spellings, each as
  locations name it on entry (`presumedName`: the frontend's own headers,
  looked up under `frontend/`, are named in `<cfrontend-include>/`, #290;
  a location spelled `frontend/h.h` is then user), less any name that
  an included path the rules make user also has (a root named
  `<cfrontend-include>` names its files as the frontend's headers are
  named, so such a collision makes the name user), and a location
  is system only if its file name is one of them, spelled the same (a
  location spelled `sys/h.h` is user when only `<./h.h>` was found, even
  if the record maps `sys/./h.h` to that file's identity); the
  `identity` observations decide which lookup paths stay in the set: a
  lookup path is system only if every included path of its canonical
  identity is (a path with no identity observation is its own identity,
  so a user path `usr/x.h` with none vetoes a system path the record
  maps to `usr/x.h`; a path found only by a resource or existence query,
  `__has_include("../sys/h.h")` say, is left out of the included paths,
  though the record shows it and its identity), and no file with the primary file's
  identity is, nor, when the record lacks the identity of either, one
  with its bytes: each file's first recorded digest (reads without a
  digest are skipped) is present, and the two are equal (a file with no
  digest vetoes nothing). A file these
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

namespace VerifiedCC.Frontend.SystemFiles

open LeanCFrontend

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
  deriving BEq, DecidableEq, Repr, Inhabited

/-- The directory part of a path, with its final `/` (empty for none): the
frontend's `InternalCpp.dirOf`, by characters (tests/lean/FrozenTests.lean
compares the two). -/
def dirOf (path : String) : String :=
  String.ofList (path.toList.reverse.dropWhile (· != '/')).reverse

/-- The role of the found path `f` of a search for the name `n` of the
manifest `m`, with the includer's directory `dir` (a quoted search's,
as the record names it) and the search list's start `start`: beside its
includer when the name joined to `dir` is `f`, else the first search
entry from `start` that gives it, else none it can tell (`user`; an
absolute name too). Which searches count is `finds`'s filter
(`includeOps`). -/
def roleOf (m : Pinned.Manifest) (n : String) (dir : Option String) (start : Nat) (f : String) : Role :=
  if n.startsWith "/" then .user else
  match dir with
  | some d => if InternalCpp.joinPath d n == f then .beside d else fromEntries
  | none => fromEntries
where
  fromEntries : Role :=
    match ((m.roots.toList.filter (·.search)).drop start).find? fun e =>
        InternalCpp.joinPath e.name n == f with
    | some e => .entry e.system
    | none => .user

/-- The searches that include the file they find, and so are evidence of
its role: `#include`, `#include_next` and `#import`. -/
def includeOps : List String := ["#include", "#include_next", "#import"]

/-- Each path the record `r` shows found by an inclusion directive's
search (`includeOps`), with the role the search shows, in record order. -/
def finds (m : Pinned.Manifest) (r : Pinned.Record) : List (String × Role) :=
  r.events.toList.filterMap fun
    | .query (.find op n _ d s (some f)) =>
      if includeOps.contains op then some (f, roleOf m n d s f) else none
    | _ => none

/-- `l` without its repeated elements, each kept at its first place, after
the reversed prefix `acc` (structural, so the kernel reduces it). -/
def dedupAux : List String → List String → List String
  | acc, [] => acc.reverse
  | acc, a :: as => if acc.contains a then dedupAux acc as else dedupAux (a :: acc) as

/-- `l` without its repeated elements, each kept at its first place. -/
def dedup (l : List String) : List String := dedupAux [] l

/-- The included paths: the primary file, then each path `finds` names,
once, with its roles (the primary file's `user` first). -/
def roles (m : Pinned.Manifest) (r : Pinned.Record) : List (String × List Role) :=
  let fs := finds m r
  (dedup (r.main :: fs.map (·.1))).map fun p =>
    (p, (if p == r.main then [Role.user] else []) ++ (fs.filter (·.1 == p)).map (·.2))

/-- The canonical identities the record `r` shows (`Event.identity`), as an
association list of every observation in record order, so that
`List.lookup` gives a path's first. A path with none is its own identity
(`systemFiles`'s `idOf`). -/
def identities (r : Pinned.Record) : List (String × String) :=
  r.events.toList.filterMap fun
    | .identity p c => some (p, c)
    | _ => none

/-- The SHA-256 digests of the reads the record `r` shows, as an
association list of every read with a digest in record order, so that
`List.lookup` gives a path's first available digest. -/
def reads (r : Pinned.Record) : List (String × String) :=
  r.events.toList.filterMap fun
    | .read p (some h) => some (p, h)
    | _ => none

/-- `f` applied to `x` until it gives no change (`none`), at most `fuel`
times. -/
def iterate {α : Type} (f : α → Option α) : Nat → α → α
  | 0, x => x
  | n + 1, x => match f x with
    | some y => iterate f n y
    | none => x

/-- The name the locations of a pinned unit give its file at the lookup
path `p` on entry, before any `#line` or linemarker renames it (#290): the frontend's own headers, found under the root
`Pinned.frontendRoot` (`frontend/math.h`), are presumed to be in
`Headers.presumedDir` (`<cfrontend-include>/math.h`), as the built-in
preprocessor names them in positions and the AST's files table
(`InternalCpp.Config.frontendName`, which `Env.config` sets to it, and
the frontend's include directory `frontendRoot` in a pinned run,
`Pinned.Manifest.env`); every other path is its own name. -/
def presumedName (p : String) : String :=
  let pre := Pinned.frontendRoot ++ "/"
  if p.startsWith pre then InternalCpp.joinPath Headers.presumedDir (String.ofList (p.toList.drop pre.length))
  else p

/-- **The interim classification**: the names, as locations give them
(`presumedName`), of the lookup paths whose definitions are system ones
(the module docstring), in the order of `roles`. Every other name, of a
file or not, is user. -/
def systemFiles (m : Pinned.Manifest) (r : Pinned.Record) : List String :=
  let rs := roles m r
  let paths := rs.map (·.1)
  let n := paths.length + 1
  -- The files of the directory `d` (with its final `/`) the record names
  -- are the includers a beside-includer hit can have (itself included
  -- when its lookup path is in `d`, for a header that includes itself
  -- inside its include guard; a hit `"sub/b.h"` from `sys/` is not in
  -- `sys/`). The fixed points ask only whether some file of `d` is in a
  -- set, so they compare directories.
  let pathDirs := paths.map dirOf
  let ids := identities r
  let idOf (p : String) : String := (ids.lookup p).getD p
  let rd := reads r
  let mainId := idOf r.main
  let mainSha := rd.lookup r.main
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
  let close (seed : List String) (among : List (String × List Role)) : List String :=
    iterate (fun s =>
      let ds := s.map dirOf
      match among.filter fun (p, ps) => !s.contains p && ps.any fun
          | .beside d => ds.contains d
          | _ => false with
      | [] => none
      | next => some (s ++ next.map (·.1))) n seed
  let systemOf (allowed : List String) : List String :=
    let user := close ((rs.filter fun (p, ps) =>
      !allowed.contains p || ps.isEmpty || ps.any fun
        | .entry b => !b
        | .beside d => !pathDirs.contains d
        | .user => true).map (·.1)) rs
    let cand := rs.filter (!user.contains ·.1)
    close ((cand.filter (·.2.contains (.entry true))).map (·.1)) cand
  -- The vetoes, through the identities (`idOf`: a path's recorded
  -- identity, or the path itself without one); they remove lookup
  -- spellings, and `Slice.prune` tests a location's file name against
  -- the spellings left, as locations name them (`presumedName`). A canonical identity is system
  -- only if every included lookup path of it is, and it is not the primary file's: its
  -- identity, or, when the record lacks either file's identity, its bytes
  -- (each path's first recorded digest, skipping reads without one, both
  -- present and equal). Known, distinct
  -- identities disable only the byte fallback: two such files with equal
  -- bytes are treated as distinct (hard links to one file can have
  -- distinct recorded identities), and the header's stays system unless
  -- another veto removes it. A vetoed path is removed from `allowed` and
  -- the fixed point recomputed, so that a file it alone made system (a
  -- quoted child) is not left system; each pass removes a path or stops.
  -- The state is the allowed paths with their system files
  -- (`systemOf`), so that the last pass's result is the answer.
  let vetoes (st : List String × List String) : Option (List String × List String) :=
    let (allowed, s) := st
    let userIds := mainId :: (paths.filter (!s.contains ·)).map idOf
    match paths.filter fun p =>
        s.contains p && (userIds.contains (idOf p) ||
          ((ids.lookup p).isNone || (ids.lookup r.main).isNone) &&
          (match mainSha, rd.lookup p with
           | some a, some b => a == b
           | _, _ => false)) with
    | [] => none
    | vetoed =>
      let allowed' := allowed.filter (!vetoed.contains ·)
      some (allowed', systemOf allowed')
  let sys := (iterate vetoes n (paths, systemOf paths)).2
  -- The names, as locations give them (`presumedName`). A name is system
  -- only if every included path that locations name so is: a root of the
  -- manifest named as the frontend's presumed directory (a valid root
  -- name) gives its files the names of the frontend's headers, so a user
  -- file there, or a primary file, would otherwise share a system name.
  let named := paths.map fun p => (p, presumedName p)
  dedup ((named.filter fun (p, s) => sys.contains p &&
    named.all fun (q, t) => t != s || sys.contains q).map (·.2))

/-- Whether a location's file name `f` is a system file of the frozen
unit with the manifest `m` and the record `r` (`systemFiles`), the
classification `Slice.prune` takes. -/
def isSystem (m : Pinned.Manifest) (r : Pinned.Record) (f : String) : Bool :=
  (systemFiles m r).contains f

/-- The slice intake of the frozen program `p` with the intake inputs `m`
and `r`: `Slice.intake` with the system files `isSystem m r`, the list
computed once. -/
def intake (m : Pinned.Manifest) (r : Pinned.Record) (p : Ast.Program) :
    Ast.Program × Array Slice.Rejection :=
  let sys := systemFiles m r
  Slice.intake (fun f => sys.contains f) p

end VerifiedCC.Frontend.SystemFiles
