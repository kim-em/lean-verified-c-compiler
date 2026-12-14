/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import CFrontend.Frontend

/-!
# The system headers of a preprocessed unit

The frontend's elaborator treats the files it is given as system headers
specially: it drops their warnings (`const.overflow` among them, which
the driver refuses on), and admits GNU syntax and unused inline
definitions there. The set `Syntax.parseTextFull` returns is every file
with a token flagged as in a system header (line-marker flag 3). GCC also
gives flag 3 to the tokens of a system header's macro expanded into a
user file (`# 2 "m.c" 3 4` around the `1` of `<stdbool.h>`'s `true`), so
one use of `true` made the user's `.c` file a "system header" and hid
every overflow in it: `_Bool b = true + 2147483647;` and
`int z = 2147483647 + 1;` were accepted (PR #53, review 2).

`entered` is the set the driver gives the elaborator instead: the files
that a line marker *enters* (flag 1) as a system header (flag 3). A file
on a system include path is entered so; a user file never is, whatever
macros it expands, and neither is a user header marked
`#pragma GCC system_header` (it is entered without flag 3; a return into
it from a nested include has flags `2 3`, which do not count), so its
warnings are kept and its GNU syntax checked like any user code's (a
restriction).
-/

namespace Driver.SysFiles

open CFrontend CFrontend.Syntax

/-- The flags of a line marker `# N "file" flags` (the words after the
file name's closing quote), or `none` for any other line. -/
def markerFlags (l : String) : Option (List String) :=
  match l.toList with
  | '#' :: rest =>
    match rest.dropWhile (fun c => c == ' ' || c == '\t') with
    | c :: _ =>
      if c.isDigit then
        match l.splitOn "\"" with
        | _ :: _ :: q :: qs => some (((q :: qs).getLastD "").splitOn " " |>.filter (· ≠ ""))
        | _ => none
      else none
    | [] => none
  | _ => none

/-- A line marker that enters (flag 1) a file the preprocessor flags as a
system header (flag 3). -/
def entersSysHeader (l : String) : Bool :=
  match markerFlags l with
  | some fs => fs.contains "1" && fs.contains "3"
  | none => false

/-- The system headers of the preprocessed `text`: the presumed files of
the line markers that enter a system header. The names are the lexer's
(its unescaping of the marker's file name): each such marker is lexed
again followed by one token, whose presumed file is the marker's. -/
def entered (d : Dialect) (file text : String) : Std.HashSet String :=
  let marks := (text.splitOn "\n").filter entersSysHeader
  let derived := String.intercalate "\n" (marks.flatMap fun l => [l, "x"])
  (Syntax.lex d file derived).1.foldl (fun acc t =>
    if t.kind == .ident "x" then acc.insert t.pos.file else acc) {}

end Driver.SysFiles
