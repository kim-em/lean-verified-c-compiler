/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Std.Data.HashSet

/-!
# The dependency file of compiled C

With `-MD` or `-MMD`, `lean-cc` writes the dependency file of a C input
from the files that lean-c-frontend's built-in preprocessor read when it
preprocessed the unit that is compiled (`Intake.reads`, `Driver/Frontend.lean`).
A host `gcc -E` pass would choose its headers with its own predefined
macros (`__OPTIMIZE__`, the GCC version, `__has_attribute`) and its own
headers in place of the frontend's (`LeanCFrontend.Headers`), so its list
could name headers the unit did not read and miss ones it did (issue
#540).

The rule is written as GCC 11's preprocessor writes it, as observed with
the host gcc (`tests/driver/flags.sh` compares the two byte for byte
where both read the same files, each once):

* the targets first (`orderTargets`): the `-MT` targets as given and the
  `-MQ` targets quoted for Make (`munge`), in GCC's order, or, when the
  user gives neither, the default target, quoted; each without its
  leading `./` (`stripDot`);
* then `:` and the dependencies: the main file, then each file read, once,
  in the order of its first read, each quoted and without its leading
  `./`. (GCC lists a header once per way it was found: `<h.h>` and
  `"inc/h.h"` of one file give it twice; the read set gives it once);
* a name starts a new line, after ` \`, when the column the line has
  reached plus the name's length in bytes would pass 72 (`appendName`; the
  space before it is not counted, as GCC counts);
* with `-MP`, a rule `NAME:` of its own for each dependency but the main
  file.

With `-MMD`, a header GCC would treat as a system header is left out
(`mmdOmitted`): GCC's manual (`-MM`) leaves out the headers found in
system header directories and those included from such a header, directly
or not. A header is left out only when every sign says so: every line
marker of the built-in preprocessor that enters it has flag `3` or enters
it from a header so entered (`markerEntries`), and every `#include`,
`#include_next` or `#import` that found it found it in a system directory
of the search list, or beside an includer in a directory where only such
headers were entered (`lookupSystem`); and the same holds of every
spelling of the file, compared by identity (its real path, as the
multiple-include optimisation compares files). An include that the
optimisation skips leaves no marker but is a lookup, so a header included
both as a system header and as a user header, by any spelling, is listed;
an `-include` file found as a user file (in the working directory, or in
a user directory of the search list, the frontend's `findPreinclude`) is
listed, entered or skipped. A file read as an `#embed` or `__has_embed`
resource is always listed, as is a file read but never entered. Where the signs fall short of GCC's rule (a header
found through the search list after `#pragma GCC system_header` in a user
header, or found beside a system header in a directory where a user
header was entered too), the header is listed where GCC would leave it
out: listing more is never stale; leaving out a header the unit read
would be.
-/

namespace Driver.DepFile

/-- A name quoted for Make, as GCC's preprocessor quotes a dependency and
an `-MQ` target: `$` is `$$`; a space or tab gets a backslash, and the
backslashes directly before it are doubled; `#` gets a backslash. Other
characters, `:` and `%` included, are kept as they are. -/
def munge (s : String) : String := Id.run do
  let mut out := ""
  let mut slashes := 0
  for c in s.toList do
    if c == '\\' then
      slashes := slashes + 1
      out := out.push c
    else
      if c == '$' then out := out.push '$'
      else if c == ' ' || c == '\t' then
        out := out.pushn '\\' (slashes + 1)
      else if c == '#' then out := out.push '\\'
      slashes := 0
      out := out.push c
  return out

/-- A name without its leading `./` components (and the slashes after
each), as GCC writes targets and dependencies: `./x.c` and `.//./x.c` are
`x.c`. -/
partial def stripDot (s : String) : String :=
  if s.startsWith "./" then stripDot ((s.drop 2).toString.dropWhile (· == '/')).toString else s

/-- The column past which GCC 11 starts a new line of a rule. -/
def maxColumn : Nat := 72

/-- Append the name `n` to a rule written up to column `col`: on a new
line (after ` \`) if it would pass `maxColumn` (counted in bytes, as GCC
counts), after a space unless it is the line's first name. -/
def appendName (acc : String × Nat) (n : String) : String × Nat :=
  let (out, col) := acc
  let w := n.utf8ByteSize
  if col == 0 then (out ++ n, w) else
    let (out, col) := if col + w > maxColumn then (out ++ " \\\n", 0) else (out, col)
    (out ++ " " ++ n, col + 1 + w)

/-- The dependency rule: the `targets` (each with whether it is quoted,
`-MQ`, or given as it is, `-MT`), in order, and the dependencies `deps`
(the main file first), with a rule of its own for each dependency but the
first under `phony` (`-MP`). -/
def rule (targets : Array (String × Bool)) (deps : Array String) (phony : Bool) : String :=
  let ts := targets.map fun (t, q) => if q then munge (stripDot t) else stripDot t
  let ds := deps.map fun d => munge (stripDot d)
  let (out, col) := ts.foldl appendName ("", 0)
  let (out, _) := ds.foldl appendName (out ++ ":", col + 1)
  let out := out ++ "\n"
  if phony then (ds.extract 1 ds.size).foldl (fun o d => o ++ d ++ ":\n") out else out

/-- The targets in GCC 11's order, from the targets the user gave
(`tgts`, each with whether it is `-MQ`, in the order given), as observed:
GCC's driver hands the preprocessor the `-MQ` targets first and then the
`-MT` ones, and the preprocessor adds each `-MT` target in the place of
the first quoted target, which moves to the end (`-MT x -MQ p -MQ q`
writes `x q p`). Each result says whether it is quoted. -/
def orderTargets (tgts : Array (String × Bool)) : Array (String × Bool) := Id.run do
  let mut out := tgts.filter (·.2)
  let mut lwm := 0
  for t in tgts.filter (!·.2) do
    if lwm < out.size then
      let lowest := out[lwm]!
      out := (out.set! lwm t).push lowest
    else out := out.push t
    lwm := lwm + 1
  return out

/-- The dependencies of the main file `main`: itself, then each file of
`reads` (with whether `-MMD` leaves it out, `mmdOmitted`) in order, once
as the rule names it (without its leading `./`), without the ones left
out under `userOnly` (`-MMD`). -/
def deps (main : String) (reads : Array (String × Bool)) (userOnly : Bool) : Array String := Id.run do
  -- Compared as the rule writes them (`stripDot`), so that `h.h` and
  -- `./h.h` give one prerequisite and one `-MP` rule, and an include of
  -- the main file none.
  let mut seen : Std.HashSet String := ({} : Std.HashSet String).insert (stripDot main)
  let mut out := #[main]
  for (p, sys) in reads do
    if userOnly && sys then continue
    if seen.contains (stripDot p) then continue
    seen := seen.insert (stripDot p)
    out := out.push p
  return out

/-- The file name of a line marker, its C escapes undone (`\\`, `\"`, and
an octal escape of up to three digits, as the built-in preprocessor writes
them), and the text after its closing quote; `none` if it has no closing
quote. -/
partial def markerName (cs : List Char) (acc : String := "") : Option (String × List Char) :=
  match cs with
  | [] => none
  | '"' :: rest => some (acc, rest)
  | '\\' :: c :: rest =>
    if '0' ≤ c && c ≤ '7' then
      let ds := (c :: rest).take 3 |>.takeWhile fun d => '0' ≤ d && d ≤ '7'
      let v := ds.foldl (fun n d => 8 * n + (d.toNat - '0'.toNat)) 0
      markerName ((c :: rest).drop ds.length) (acc.push (Char.ofNat v))
    else markerName rest (acc.push c)
  | c :: rest => markerName rest (acc.push c)

/-- A line marker `# N "file" flags`, as its file and flags, if the line
is one. -/
def parseMarker (line : String) : Option (String × List String) :=
  match line.toList with
  | '#' :: ' ' :: rest =>
    let digits := rest.takeWhile Char.isDigit
    if digits.isEmpty then none else
    match rest.drop digits.length with
    | ' ' :: '"' :: tail =>
      (markerName tail).map fun (name, after) =>
        (name, ((String.ofList after).splitOn " ").filter (· != ""))
    | _ => none
  | _ => none

/-- The entries of the built-in preprocessor's output `text` (line
markers with flag `1`), in order, each with whether it is a system entry:
the marker has flag `3`, or the file it is entered from was itself so
entered (GCC: a header included from a system header is one, directly or
not). A marker with flag `2` returns to the includer. -/
def markerEntries (text : String) : Array (String × Bool) := Id.run do
  let mut stack : Array Bool := #[false]
  let mut out : Array (String × Bool) := #[]
  for line in text.splitOn "\n" do
    if !line.startsWith "# " then continue
    let some (name, flags) := parseMarker line | continue
    if flags.contains "1" then
      let s := flags.contains "3" || stack.back?.getD false
      stack := stack.push s
      out := out.push (name, s)
    else if flags.contains "2" then
      if stack.size > 1 then stack := stack.pop
  return out

/-- An include the built-in preprocessor looked up and found
(`InternalCpp.FileQuery.find` of `#include`, `#include_next` or `#import`):
the name, whether it was quoted, the includer's directory it was first
looked for in (with its final `/`; none for an angled name and for
`#include_next`), the entry of the search list the search started at, and
the path found. -/
structure Lookup where
  name : String
  quoted : Bool
  dir : Option String
  start : Nat
  found : String
  deriving Repr, BEq, Hashable, Inhabited

/-- `dir/name`, as the built-in preprocessor spells it
(`InternalCpp.joinPath`). -/
def joinPath (dir name : String) : String :=
  if dir.isEmpty then name else if dir.endsWith "/" then dir ++ name else dir ++ "/" ++ name

/-- The directory part of a path, with its final `/` (empty for none), as
the built-in preprocessor names an includer's directory
(`InternalCpp.dirOf`). -/
def dirOf (path : String) : String :=
  match path.splitOn "/" with
  | [] | [_] => ""
  | cs => "/".intercalate cs.dropLast ++ "/"

/-- Whether a lookup found its file as a system header: the search list
`dirs` (each directory with whether it is a system one), and `sysDirs`,
the includer directories where only system headers were entered. Its
candidates are those the preprocessor tries, in order
(`InternalCpp.includeCandidates`): an absolute name as it is (not a system
one), the includer's directory (a system one if in `sysDirs`), then the
search list from `start`. One that matches none of them is not a system
one. -/
def lookupSystem (dirs : Array (String × Bool)) (sysDirs : Std.HashSet String) (l : Lookup) : Bool := Id.run do
  if l.name.startsWith "/" then return false
  if let some d := l.dir then
    if joinPath d l.name == l.found then return sysDirs.contains d
  for i in [l.start:dirs.size] do
    if joinPath dirs[i]!.1 l.name == l.found then return dirs[i]!.2
  return false

/-- The files `-MMD` leaves out of the rule of the main file `main`, from
the preprocessor's output `text`, its include lookups, the files to be
listed whatever their entries say (`listed`: the resources it read,
`#embed` and `__has_embed`, and the `-include` files found as user
files), its search list `dirs`, and `ident`, each file's identity (its
real path, as the preprocessor's multiple-include optimisation and
`#pragma once` compare files): each file entered, every entry a system one
(`markerEntries`), and no user entry, user lookup (`lookupSystem`) or
listed file of the same identity, whatever its spelling. -/
def mmdOmitted (main text : String) (lookups : Array Lookup) (listed : Std.HashSet String)
    (dirs : Array (String × Bool)) (ident : String → String := id) : Std.HashSet String := Id.run do
  let entries := markerEntries text
  -- The includer directories with a user entry (the main file's among
  -- them), and those with only system ones.
  let mut userDirs : Std.HashSet String := ({} : Std.HashSet String).insert (dirOf main)
  for (p, s) in entries do
    if !s then userDirs := userDirs.insert (dirOf p)
  let mut sysDirs : Std.HashSet String := {}
  for (p, s) in entries do
    if s && !userDirs.contains (dirOf p) then sysDirs := sysDirs.insert (dirOf p)
  -- The identities with a user sign.
  let mut user : Std.HashSet String := {}
  for p in listed do user := user.insert (ident p)
  for (p, s) in entries do
    if !s then user := user.insert (ident p)
  for l in lookups do
    if !lookupSystem dirs sysDirs l then user := user.insert (ident l.found)
  let mut out : Std.HashSet String := {}
  for (p, _) in entries do
    if !user.contains (ident p) then out := out.insert p
  return out

end Driver.DepFile
