/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Std.Data.HashSet

/-!
# The dependency file of compiled C

With `-MD` (or `-MMD`, which gives the same rule), `lean-cc` writes the dependency file of a C input
from the files that lean-c-frontend's built-in preprocessor read when it
preprocessed the unit that is compiled (`Intake.reads`, `Driver/Frontend.lean`).
A host `gcc -E` pass would choose its headers with its own predefined
macros (`__OPTIMIZE__`, the GCC version, `__has_attribute`) and its own
headers in place of the frontend's (`LeanCFrontend.Headers`), so its list
could name headers the unit did not read and miss ones it did (issue
#540).

The rule is written as GCC 11's preprocessor writes it, as observed with
the host gcc (`tests/driver/flags.sh` compares the two byte for byte
where both name the same prerequisites in the same order, with `-MD`;
the gcc controls there are `-ffreestanding`, which
reads no implicit `<stdc-predef.h>`):

* the targets first (`orderTargets`): the `-MT` targets as given and the
  `-MQ` targets quoted for Make (`munge`), in GCC's order, or, when the
  user gives neither, the default target, quoted; each without its
  leading `./` (`stripDot`);
* then `:` and the dependencies: the main file, then each file read, in
  the order of its first read, each quoted and without its leading `./`,
  each written name once (`deps`; a name equal to the main file's, as
  written, is not repeated). Names are compared as written, not as files:
  `d/h.h` and `x/../d/h.h` are two prerequisites, as they are two for
  Make. (GCC lists a header once per way it was found: `<h.h>` and
  `"inc/h.h"` of one file give it twice; the read set gives it once);
* a name but the first starts a new line, after ` \`, when the column the
  line has reached plus the name's length in bytes would pass 72
  (`appendName`; the space before it is not counted, as GCC counts, so a
  line can end at column 73);
* with `-MP`, a rule `NAME:` of its own for each dependency but the main
  file.

The quoting is GCC's and has its limits: a name with `:`, `%`, `|`, `;`
or a backslash before `#` is written as GCC writes it, which Make reads
as syntax, not as a literal name.

`-MMD` gives the rule `-MD` gives, system headers and all (`-MMD` is
read as `-MD`, `Driver.allDeps`): GCC's `-MMD` leaves out the headers
found in system header directories and those included from them, but a
dependency file that lists more is never stale, and the extra system
headers cost a build system nothing (a deliberate departure from GCC).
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
line (after ` \`) if `col` plus its length in bytes would pass
`maxColumn` (GCC's check, which leaves out the space before it), after a
space unless it is the rule's first name, which is never moved. -/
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
`reads` in order, once as the rule names it (without its leading `./`). -/
def deps (main : String) (reads : Array String) : Array String := Id.run do
  -- Compared as the rule writes them (`stripDot`), so that `h.h` and
  -- `./h.h` give one prerequisite and one `-MP` rule, and an include of
  -- the main file none.
  let mut seen : Std.HashSet String := ({} : Std.HashSet String).insert (stripDot main)
  let mut out := #[main]
  for p in reads do
    if seen.contains (stripDot p) then continue
    seen := seen.insert (stripDot p)
    out := out.push p
  return out

end Driver.DepFile
