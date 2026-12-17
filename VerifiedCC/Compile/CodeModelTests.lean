/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc.LowerTests
import VerifiedCC.Compile.Pipeline
import VerifiedCC.Target.LinkTests
import VerifiedCCSpec.Target.X64.Open

/-!
# Tests: the code model's emission (`Opts.codeModel`)

Under the PIC code model each external function the unit defines gets a
local alias label, and the unit's direct calls of its own external
functions target the alias (`callLabel`); a call of a function the unit
does not define stays `call name`, and a call of a static function
`call tag.name`. The non-PIC and PIE models emit the same text, with no
alias. In the link model the alias is at its function's address, is no
public definition, and another unit's call of the function names it.
-/

namespace VerifiedCC.Compile.CodeModelTests

open VerifiedCC.Target VerifiedCC.Target.Link VerifiedCC.Target.LinkTests

/-- A function the unit does not define, a static function, and two
external functions, `f` calling the other three. -/
def src : String := "
int imp(int);
static int st(int x) { return x + 1; }
int g(int x) { return x * 2; }
int f(int x) { return g(x) + st(x) + imp(x); }
"

/-- The options of a unit tagged `tag` under the code model `cm`. -/
def opts (cm : VerifiedAsm.CodeModel) (tag : String) : Opts :=
  { unitTag := tag, profile := VerifiedCC.C.Profile.base, codeModel := cm }

/-- The source `s` (by default `src`) compiled under the code model `cm`
with tag `tag`, as the lines of its assembly, or one diagnostic line. -/
def asmOf (cm : VerifiedAsm.CodeModel) (tag : String := "u1") (s : String := src) : List String :=
  match VerifiedCC.IR.Lc.LowerTests.parse s with
  | .error e => [s!"parse error {e}"]
  | .ok p =>
    match compileUnit (opts cm tag) p with
    | .error e => [s!"compile error {reprStr e}"]
    | .ok o => o.asm.print.splitOn "\n"

/-- The label lines. -/
def labels (ls : List String) : List String := ls.filter (·.endsWith ":")

/-- The two lines from `l` on. -/
def from2 (ls : List String) (l : String) : List String := (ls.dropWhile (· != l)).take 2

-- PIC: exactly `g` and `f` get aliases, each just before its label; `st` does not.
#guard (labels (asmOf .pic)).filter (·.endsWith "_a:") == [".Lvu1_1_a:", ".Lvu1_2_a:"]
#guard from2 (asmOf .pic) ".Lvu1_1_a:" == [".Lvu1_1_a:", "g:"]
#guard from2 (asmOf .pic) ".Lvu1_2_a:" == [".Lvu1_2_a:", "f:"]
#guard !(asmOf .pic).contains ".Lvu1_0_a:"

-- PIC: the call of the unit's own external `g` targets its alias, not `g`.
#guard (asmOf .pic).contains "\tcall .Lvu1_1_a"
#guard !(asmOf .pic).contains "\tcall g"

-- PIC: the call of `imp`, which the unit does not define, names `imp`, and
-- the static call `u1.st`; no other call names an alias.
#guard (asmOf .pic).contains "\tcall imp" && (asmOf .pic).contains "\tcall u1.st"
#guard !(asmOf .pic).any (fun l => l.startsWith "\tcall .Lv" && l != "\tcall .Lvu1_1_a")

-- Non-PIC and PIE: the same text, no alias, and `call g`.
#guard asmOf .nonPic == asmOf .pie
#guard !(labels (asmOf .pie)).any (·.endsWith "_a:") && (asmOf .pie).contains "\tcall g"

/-- D1's collision case: a unit tagged `f` with an external `f` and a
static `localalias`, whose label is `f.localalias`, the name a GCC-style
alias of `f` would have. -/
def srcD1 : String := "
static int localalias(int x) { return x; }
int f(int x) { if (x) return localalias(x) + f(x - 1); return 0; }
"

-- The labels of the PIC text are distinct, `f`'s self-call targets its
-- alias, and the static call `f.localalias`.
#guard (labels (asmOf .pic "f" srcD1)).Nodup && (labels (asmOf .pic "f" srcD1)).contains "f.localalias:"
#guard (asmOf .pic "f" srcD1).contains "\tcall .Lvf_1_a" && (asmOf .pic "f" srcD1).contains "\tcall f.localalias"
#guard !(asmOf .pic "f" srcD1).contains "\tcall f"

/-! ### In the link model

`src` compiled under PIC (tag `u1`, `.text` at `0x401000`) linked with a
non-PIC unit (tag `u2`, `.text` at `0x402000`) that defines `imp` and calls
`g`, and a foreign startup component. -/

/-- The second unit. -/
def src2 : String := "
int g(int);
int imp(int x) { return g(x); }
"

/-- The foreign startup component. -/
def startC : Component where
  relro := []
  foreign := true
  pieces := [opaquePiece .text 0x403000 16 [(envRetL, 0)]]
  defs := [{ name := envRetL }]

/-- The link's errors, the two units' public definitions, the second
unit's assembly, and the addresses of `g`, its alias, `imp` and `f`. -/
def mixedLink : IO (List LinkError × List String × List String × List String × List (Option Nat)) := do
  let parse (s : String) := match VerifiedCC.IR.Lc.LowerTests.parse s with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"parse: {e}")
  let comp (o : Opts) (p : CFrontend.Ast.Program) := match compileUnit o p with
    | .ok o => pure o
    | .error e => throw (IO.userError s!"compileUnit fails: {reprStr e}")
  let o1 ← comp (opts .pic "u1") (← parse src)
  let o2 ← comp (opts .nonPic "u2") (← parse src2)
  let r := link [o1.component (o1.sections.map fun _ => 0x401000),
    o2.component (o2.sections.map fun _ => 0x402000), startC] envRetL
  let addrs := match r with
    | .ok L => ["g", ".Lvu1_1_a", "imp", "f"].map (Open.addrNat L)
    | .error _ => []
  return (errors r, o1.defs.map (·.name), o2.defs.map (·.name), o2.asm.print.splitOn "\n", addrs)

open Lean Elab Tactic in
def expectEq {α : Type} [BEq α] [Repr α] (a b : α) : TacticM Unit :=
  unless a == b do throwError m!"got {repr a}, want {repr b}"

/-- The link succeeds; the alias is at `g`'s address and is no public
definition; the second unit's call of `g` names `g`; `imp` resolves to
the second unit's definition and `f` to the first's. -/
theorem mixed_link : True := by
  run_tac do
    let (es, d1, d2, asm2, addrs) ← mixedLink
    expectEq es []
    expectEq (d1.any (·.startsWith ".Lv")) false
    expectEq (d1.contains "g" && d1.contains "f" && d2.contains "imp") true
    expectEq (asm2.contains "\tcall g") true
    match addrs with
    | [some ag, some aa, some ai, some af] =>
      expectEq (aa == ag) true
      expectEq (0x402000 ≤ ai && ai < 0x403000) true
      expectEq (0x401000 ≤ af && af < 0x402000) true
    | _ => throwError m!"addresses: {repr addrs}"
  trivial

end VerifiedCC.Compile.CodeModelTests
