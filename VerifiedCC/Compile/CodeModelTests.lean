/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc.LowerTests
import VerifiedCC.Compile.Pipeline

/-!
# Tests: the code model's emission (`Opts.codeModel`)

Under the PIC code model each external function the unit defines gets a
local alias label, and the unit's calls of its own external functions
target the alias (`callLabel`); a call of an import stays `call name`, and
a call of a static function `call tag.name`. The non-PIC and PIE models
emit the same text, with no alias.
-/

namespace VerifiedCC.Compile.CodeModelTests

/-- An import, a static function, and two external functions, `f` calling
the other three. -/
def src : String := "
int imp(int);
static int st(int x) { return x + 1; }
int g(int x) { return x * 2; }
int f(int x) { return g(x) + st(x) + imp(x); }
"

/-- `src`, compiled under the code model `cm` with tag `tag`, as the
lines of its assembly. -/
def asmOf (cm : VerifiedAsm.CodeModel) (tag : String := "u1") (s : String := src) : List String :=
  match VerifiedCC.IR.Lc.LowerTests.parse s with
  | .error e => [s!"parse error {e}"]
  | .ok p =>
    match compileUnit { unitTag := tag, profile := VerifiedCC.C.Profile.base, codeModel := cm } p with
    | .error e => [s!"compile error {reprStr e}"]
    | .ok o => o.asm.print.splitOn "\n"

/-- The label lines. -/
def labels (ls : List String) : List String := ls.filter (·.endsWith ":")

-- PIC: `g` and `f` get aliases, placed just before their labels; `st` does not.
#guard (asmOf .pic).contains ".Lvu1_1_a:" && (asmOf .pic).contains ".Lvu1_2_a:"
#guard !(asmOf .pic).contains ".Lvu1_0_a:"
#guard ((asmOf .pic).dropWhile (· != ".Lvu1_1_a:")).take 2 == [".Lvu1_1_a:", "g:"]

-- PIC: the call of the unit's own external `g` targets its alias, not `g`.
#guard (asmOf .pic).contains "\tcall .Lvu1_1_a"
#guard !(asmOf .pic).contains "\tcall g"

-- PIC: the import call stays `call imp` (its PLT entry at link time), and
-- the static call `call u1.st`.
#guard (asmOf .pic).contains "\tcall imp" && (asmOf .pic).contains "\tcall u1.st"
#guard !(asmOf .pic).any (fun l => l.startsWith "\tcall .Lv" && l != "\tcall .Lvu1_1_a")

-- Non-PIC and PIE: the same text, no alias, and `call g`.
#guard asmOf .nonPic == asmOf .pie
#guard !(labels (asmOf .pie)).any (·.endsWith "_a:") && (asmOf .pie).contains "\tcall g"
#guard (labels (asmOf .pic)).any (·.endsWith "_a:")

/-- A unit tagged `f` whose static function's label `f.localalias` sits
next to the external functions' aliases. -/
def srcD1 : String := "
static int localalias(int x) { return x; }
int a(int x) { return localalias(x) + a(x - 1); }
"

-- The labels of the PIC text are distinct, and `a`'s self-call targets its alias.
#guard (labels (asmOf .pic "f" srcD1)).Nodup && (asmOf .pic "f" srcD1).contains "\tcall .Lvf_1_a"
#guard (asmOf .pic "f" srcD1).contains "\tcall f.localalias"

end VerifiedCC.Compile.CodeModelTests
