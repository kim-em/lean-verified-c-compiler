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

Under the PIC code model each function with external linkage the unit
defines gets a local alias label, and the unit's direct calls of its own external
functions target the alias (`callLabel`); a call of a function the unit
does not define stays `call name`, and a call of a static function
`call tag.name`. The non-PIC and PIE models emit the same text, with no
alias. In the link model the alias is at its function's address and is
neither a public definition nor exported, and another unit's call of the
function names its public symbol.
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

/-- Up to two lines from the first `l` on. -/
def from2 (ls : List String) (l : String) : List String := (ls.dropWhile (· != l)).take 2

/-- The lines of the function whose symbol label is `l`, up to its end
label. -/
def body (ls : List String) (l : String) : List String :=
  ((ls.dropWhile (· != l)).drop 1).takeWhile (fun x => !x.endsWith "_end:")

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

/-- Mutual recursion: `a`, declared first, is function 0 and `b` function
1, both external, and `a`'s call of `b` is forward in the text. -/
def srcFwd : String := "
int a(int);
int b(int x) { if (x) return a(x - 1); return 0; }
int a(int x) { if (x) return b(x - 1); return 1; }
"

-- PIC: `a`'s alias at index 0, the first function's; `a`'s forward call of
-- `b` and `b`'s call of `a` take their aliases.
#guard from2 (asmOf .pic "u1" srcFwd) ".Lvu1_0_a:" == [".Lvu1_0_a:", "a:"]
#guard from2 (asmOf .pic "u1" srcFwd) ".Lvu1_1_a:" == [".Lvu1_1_a:", "b:"]
#guard (body (asmOf .pic "u1" srcFwd) "a:").contains "\tcall .Lvu1_1_a" && !(body (asmOf .pic "u1" srcFwd) "a:").contains "\tcall .Lvu1_0_a"
#guard (body (asmOf .pic "u1" srcFwd) "b:").contains "\tcall .Lvu1_0_a" && !(body (asmOf .pic "u1" srcFwd) "b:").contains "\tcall .Lvu1_1_a"
#guard !(asmOf .pic "u1" srcFwd).contains "\tcall a" && !(asmOf .pic "u1" srcFwd).contains "\tcall b"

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

`src` compiled under PIC (tag `u1`, `.text` at `0x401000`) is linked with
a foreign startup component and:
* a second unit (tag `u2`, `.text` at `0x402000`), PIC, that defines `imp`;
* the same unit non-PIC;
* no second unit: `imp` comes from the foreign component (`0x403100`),
  which also defines a weak `g` (`0x403200`) that `u1`'s `g` preempts.

The emitter's direct calls `call l` of the linked program are read with
their placed targets (`L.addr l`). -/

/-- The second unit: a static function, `imp`, which calls `g` and the
static function, and `k`, which calls `imp` (under PIC, `imp`'s alias is
`.Lvu2_1_a`, at the same index as `g`'s `.Lvu1_1_a`). -/
def src2 : String := "
int g(int);
static int s2(int x) { return x; }
int imp(int x) { return g(x) + s2(x); }
int k(int x) { return imp(x); }
"

/-- The foreign startup component, with `imp` at `0x403100` and a weak `g`
at `0x403200` when `withImp`. -/
def startC (withImp : Bool) : Component where
  relro := []
  foreign := true
  pieces := [opaquePiece .text 0x403000 16 [(envRetL, 0)]] ++
    (if withImp then [opaquePiece .text 0x403100 16 [("imp", 0)], opaquePiece .text 0x403200 16 [("g", 0)]] else [])
  defs := [{ name := envRetL }] ++
    (if withImp then [{ name := "imp", arity := some 1 }, { name := "g", weak := true, arity := some 1 }] else [])

/-- The label of a direct call `call l`. -/
def callTarget? : Kraken.Directive _root_.Instr ConstExpr → Option String
  | .instr (.regular _ _ (.call (.rel (.sub (.label l) .after_current_instruction)) _) _) => some l
  | _ => none

/-- The emitter's direct calls `call l` of a linked program: each call's
address, its label, and its label's address. -/
def calls (L : Linked) : List (Nat × String × Option Nat) :=
  let rec go (a : Nat) : List (Kraken.Sized (Kraken.Directive _root_.Instr ConstExpr)) → List (Nat × String × Option Nat)
    | [] => []
    | d :: ds =>
      let rest := go (a + d.size) ds
      match callTarget? d.directive with
      | some l => (a, l, Open.addrNat L l) :: rest
      | none => rest
  go L.exe.startAddr.toBitVec.toNat L.exe.program

/-- A link of `src` (PIC, `u1`) with, if `second` is given, `src2` compiled
under it (`u2`), and the foreign component: its errors, the public
definitions of both units, the link's exported functions, and the linked
program's calls with the addresses of `g`, `g`'s alias, `imp`, `imp`'s
alias, `f`, `f`'s alias, `k` and `k`'s alias. -/
def linkWith (second : Option VerifiedAsm.CodeModel) :
    IO (List LinkError × List String × List String × List (Nat × String × Option Nat) × List (Option Nat)) := do
  let parse (s : String) := match VerifiedCC.IR.Lc.LowerTests.parse s with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"parse: {e}")
  let comp (o : Opts) (p : CFrontend.Ast.Program) := match compileUnit o p with
    | .ok o => pure o
    | .error e => throw (IO.userError s!"compileUnit fails: {reprStr e}")
  let o1 ← comp (opts .pic "u1") (← parse src)
  let ours ← match second with
    | some cm => do
      let o2 ← comp (opts cm "u2") (← parse src2)
      pure [(o1, 0x401000), (o2, 0x402000)]
    | none => pure [(o1, 0x401000)]
  let r := link (ours.map (fun (o, b) => o.component (o.sections.map fun _ => b)) ++ [startC second.isNone]) envRetL
  match r with
  | .ok L =>
    return ([], ours.flatMap (fun (o, _) => o.defs.map (·.name)), L.exported, calls L,
      ["g", ".Lvu1_1_a", "imp", ".Lvu2_1_a", "f", ".Lvu1_2_a", "k", ".Lvu2_2_a"].map (Open.addrNat L))
  | .error es => return (es, [], [], [], [])

open Lean Elab Tactic in
def expectEq {α : Type} [BEq α] [Repr α] (a b : α) : TacticM Unit :=
  unless a == b do throwError m!"got {repr a}, want {repr b}"

/-- The calls with label `l`, by their targets. -/
def targetsOf (cs : List (Nat × String × Option Nat)) (l : String) : List (Option Nat) :=
  (cs.filter (·.2.1 == l)).map (·.2.2)

open Lean Elab Tactic in
/-- The checks common to the three links: no `.Lv` label public or
exported, every call's label resolved, and `f`'s call of its unit's `g`
placed at `g` through `g`'s alias, with no call in `u1` naming `g`. -/
def common (ds ex : List String) (cs : List (Nat × String × Option Nat)) (ag aa af afa : Option Nat) :
    TacticM Unit := do
  expectEq (ds.any (·.startsWith ".Lv") || ex.any (·.startsWith ".Lv")) false
  expectEq (cs.all (·.2.2.isSome)) true
  expectEq (aa == ag && ag.any (fun a => 0x401000 ≤ a && a < 0x402000)) true
  expectEq (afa == af && af.isSome) true
  expectEq (targetsOf cs ".Lvu1_1_a") [ag]
  expectEq ((cs.filter (·.1 < 0x402000)).any (·.2.1 == "g")) false

/-- The calls in `u2`'s section (`0x402000` to `0x403000`) with label `l`. -/
def u2Targets (cs : List (Nat × String × Option Nat)) (l : String) : List (Option Nat) :=
  targetsOf (cs.filter fun c => 0x402000 ≤ c.1 && c.1 < 0x403000) l

/-- Both units PIC: each unit's own calls take its aliases (`k`'s call of
`imp` in `u2` lands at `imp` through `.Lvu2_1_a`), the cross-unit calls name
the public symbols, and those land at the other unit's definitions. -/
theorem pic_pic_link : True := by
  run_tac do
    let (es, ds, ex, cs, as) ← linkWith (some .pic)
    expectEq es []
    match as with
    | [ag, aa, ai, ai2, af, afa, ak, aka] =>
      common ds ex cs ag aa af afa
      expectEq (aka == ak && ak.isSome) true
      expectEq (ex.contains "g" && ex.contains "f" && ex.contains "imp" && ex.contains "k") true
      expectEq (ai2 == ai && ai.any (fun a => 0x402000 ≤ a && a < 0x403000)) true
      expectEq (u2Targets cs ".Lvu2_1_a") [ai]
      expectEq (targetsOf cs "imp") [ai]
      expectEq (u2Targets cs "g") [ag]
      expectEq (targetsOf cs "g") [ag]
      expectEq (u2Targets cs "u2.s2").length 1
    | _ => throwError m!"addresses: {repr as}"
  trivial

/-- The second unit non-PIC: it has no alias, and its own call of `imp`
names `imp`. -/
theorem pic_nonPic_link : True := by
  run_tac do
    let (es, ds, ex, cs, as) ← linkWith (some .nonPic)
    expectEq es []
    match as with
    | [ag, aa, ai, ai2, af, afa, ak, aka] =>
      common ds ex cs ag aa af afa
      expectEq (ai2, aka, ak.isSome) (none, none, true)
      expectEq (cs.any (·.2.1.startsWith ".Lvu2")) false
      expectEq (u2Targets cs "imp") [ai]
      expectEq (targetsOf cs "imp") [ai, ai]
      expectEq (targetsOf cs "g") [ag]
    | _ => throwError m!"addresses: {repr as}"
  trivial

/-- `imp` foreign: the PIC unit's call of it names `imp` and is placed at
the foreign entry, `0x403100` (`importCall_lowering`'s `Image.addr`). `g`
and its alias are at `u1`'s `g`, not at the foreign weak `g`. -/
theorem pic_foreign_link : True := by
  run_tac do
    let (es, ds, ex, cs, as) ← linkWith none
    expectEq es []
    match as with
    | [ag, aa, ai, _, af, afa, _, _] =>
      common ds ex cs ag aa af afa
      expectEq (ex.contains "imp") false
      expectEq ai (some 0x403100)
      expectEq (targetsOf cs "imp") [some 0x403100]
    | _ => throwError m!"addresses: {repr as}"
  trivial

end VerifiedCC.Compile.CodeModelTests
