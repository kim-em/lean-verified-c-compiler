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
where both read the same files):

* the targets first: every `-MT` target as given, then every `-MQ` target
  quoted for Make (`munge`), else the default target, quoted; each without
  its leading `./` (`stripDot`);
* then `:` and the dependencies: the main file, then each file read, in the
  order of its first read, each quoted and without its leading `./`;
* a name that would take the line past column 72 starts a new line, after
  ` \`;
* with `-MP`, a rule `NAME:` of its own for each dependency but the main
  file.

With `-MMD`, a header entered as a system header is left out, and so is
one entered from such a header, directly or not (GCC's manual, `-MM`). A
header is entered as a system header if the built-in preprocessor's line
marker that enters it has flag `3` (`systemEntries`). A file read but never
entered (an `#embed` or `__has_embed` resource) is always listed. The
inheritance follows the includer's first entry only: after a `#pragma GCC
system_header` in a header entered as a user header, a header found
beside it is entered with flag `3` (the frontend gives it the includer's
current status) and left out, but one found through the search list is
entered without it and listed, which GCC would leave out. Listing more is
never stale; leaving out a header the unit read would be.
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

/-- The targets in GCC's order: the `-MT` ones, then the `-MQ` ones, each
in the order given; `tgts` has each target with whether it is `-MQ`. -/
def orderTargets (tgts : Array (String × Bool)) : Array (String × Bool) :=
  tgts.filter (!·.2) ++ tgts.filter (·.2)

/-- The dependencies of the main file `main`: itself, then each file of
`reads` (with whether it was entered as a system header) in order, once,
without the system ones under `userOnly` (`-MMD`). -/
def deps (main : String) (reads : Array (String × Bool)) (userOnly : Bool) : Array String := Id.run do
  let mut seen : Std.HashSet String := {}
  seen := seen.insert main
  let mut out := #[main]
  for (p, sys) in reads do
    if seen.contains p then continue
    seen := seen.insert p
    if userOnly && sys then continue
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

/-- The files that the built-in preprocessor's output `text` enters (a
line marker with flag `1`) as a system header at their first entry: the
marker has flag `3`, or the file it is entered from was itself entered as
one (GCC leaves out a header included from a system header, directly or
not, under `-MM`/`-MMD`). A marker with flag `2` returns to the includer. -/
def systemEntries (text : String) : Std.HashSet String := Id.run do
  let mut stack : Array Bool := #[false]
  let mut seen : Std.HashSet String := {}
  let mut sys : Std.HashSet String := {}
  for line in text.splitOn "\n" do
    if !line.startsWith "# " then continue
    let some (name, flags) := parseMarker line | continue
    if flags.contains "1" then
      let s := flags.contains "3" || stack.back?.getD false
      stack := stack.push s
      if !seen.contains name then
        seen := seen.insert name
        if s then sys := sys.insert name
    else if flags.contains "2" then
      if stack.size > 1 then stack := stack.pop
  return sys

end Driver.DepFile
