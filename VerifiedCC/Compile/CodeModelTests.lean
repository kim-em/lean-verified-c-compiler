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
  { debugLines := false, debugPrefixMap := [], unitTag := tag, profile := VerifiedCC.C.Profile.base, codeModel := cm }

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
label (and a call line no expectation lists when either is missing). -/
def body (ls : List String) (l : String) : List String :=
  let r := (ls.dropWhile (· != l)).drop 1
  if !ls.contains l then ["\tcall <no label>"]
  else if !r.any (·.endsWith "_end:") then ["\tcall <no end label>"]
  else r.takeWhile (fun x => !x.endsWith "_end:")

/-- Whether `l` (with or without its colon) has the shape of an alias
label of the unit tagged `tag`: `.Lv<encTag tag>_`, a nonempty string of
decimal digits, then `_a` (the exact spellings are tested apart). -/
def isAliasOf (tag l : String) : Bool :=
  let cs := l.toList
  let cs := if cs.getLast? == some ':' then cs.dropLast else cs
  let pre := s!".Lv{Backend.X64.encTag tag}_".toList
  let n := (cs.drop pre.length).dropLast.dropLast
  cs.take pre.length == pre && cs.drop (pre.length + n.length) == ['_', 'a'] && !n.isEmpty && n.all Char.isDigit

/-- The calls in the body of the function whose symbol label is `l`, sorted. -/
def callsOf (ls : List String) (l : String) : List String :=
  ((body ls l).filter (·.startsWith "\tcall")).mergeSort (· ≤ ·)

-- PIC: exactly `g` and `f` get aliases, each just before its label; `st` does not.
#guard (labels (asmOf .pic)).filter (isAliasOf "u1") == [".Lvu1_1_a:", ".Lvu1_2_a:"]
#guard !(labels (asmOf .pic)).any (fun l => l.startsWith ".Lv" && l.endsWith "_a:" && !isAliasOf "u1" l)
#guard isAliasOf "u1" ".Lvu1_12_a:" && !isAliasOf "u1" "work_a:" && !isAliasOf "u2" ".Lvu20_1_a"
-- A tag with an escaped character: its aliases carry the encoded tag.
#guard (labels (asmOf .pic "a_b")).filter (isAliasOf "a_b") == [".Lva_5f_b_1_a:", ".Lva_5f_b_2_a:"]
-- An alias is local: it appears only as its label and as call targets
-- (no `.globl`, `.weak` or other directive names it).
#guard (asmOf .pic).all fun l => (l.splitOn ".Lvu1_1_a").length == 1 || l == ".Lvu1_1_a:" || l == "\tcall .Lvu1_1_a"
#guard (asmOf .pic).all fun l => (l.splitOn ".Lvu1_2_a").length == 1 || l == ".Lvu1_2_a:"
#guard from2 (asmOf .pic) ".Lvu1_1_a:" == [".Lvu1_1_a:", "g:"]
#guard from2 (asmOf .pic) ".Lvu1_2_a:" == [".Lvu1_2_a:", "f:"]
#guard !(asmOf .pic).contains ".Lvu1_0_a:"

-- PIC: `f`'s calls are exactly `g`'s alias, `imp` (which the unit does not
-- define) by name, and the static `u1.st`; `st` and `g` call nothing.
#guard callsOf (asmOf .pic) "f:" == ["\tcall .Lvu1_1_a", "\tcall imp", "\tcall u1.st"]
#guard callsOf (asmOf .pic) "g:" == [] && callsOf (asmOf .pic) "u1.st:" == []
#guard ((asmOf .pic).filter (·.startsWith "\tcall")).length == 3

-- Non-PIC and PIE: the same text, no alias, and `f` calls `g` by name.
#guard asmOf .nonPic == asmOf .pie
#guard !(labels (asmOf .pie)).any (fun l => l.startsWith ".Lv" && l.endsWith "_a:")
#guard callsOf (asmOf .pie) "f:" == ["\tcall g", "\tcall imp", "\tcall u1.st"]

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
#guard callsOf (asmOf .pic "u1" srcFwd) "a:" == ["\tcall .Lvu1_1_a"]
#guard callsOf (asmOf .pic "u1" srcFwd) "b:" == ["\tcall .Lvu1_0_a"]
#guard !(asmOf .pic "u1" srcFwd).contains "\tcall a" && !(asmOf .pic "u1" srcFwd).contains "\tcall b"

/-- Internal linkage inherited from an earlier `static` declaration
(C17 6.2.2p4-6): `h` gets no alias, and `f` calls it by its unit-qualified
label. -/
def srcInherit : String := "
static int h(void);
int h(void) { return 1; }
int f(void) { return h(); }
"

#guard (labels (asmOf .pic "u1" srcInherit)).filter (isAliasOf "u1") == [".Lvu1_1_a:"]
#guard (labels (asmOf .pic "u1" srcInherit)).contains "u1.h:"
#guard callsOf (asmOf .pic "u1" srcInherit) "f:" == ["\tcall u1.h"]

/-- Definitions with the `inline` specifier (C17 6.7.4p7): `g`, which a
file-scope declaration without `inline` makes an external definition
(function 0), gets an alias, which `f` (2) calls; `static inline` `s` (1)
keeps its unit-qualified label. -/
def srcInline : String := "
int g(int);
inline int g(int x) { return x + 1; }
static inline int s(int x) { return x - 1; }
int f(int x) { return g(x) + s(x); }
"

#guard (labels (asmOf .pic "u1" srcInline)).filter (isAliasOf "u1") == [".Lvu1_0_a:", ".Lvu1_2_a:"]
#guard callsOf (asmOf .pic "u1" srcInline) "f:" == ["\tcall .Lvu1_0_a", "\tcall u1.s"]

/-- An inline definition in C17 6.7.4p7's sense (every file-scope
declaration of `g` has `inline` and no storage-class specifier): refused
(`slice.function`) under every code model. -/
def srcInlineOnly : String := "
inline int g(int x) { return x + 1; }
int f(int x) { return g(x); }
"

#guard [VerifiedAsm.CodeModel.pic, .pie, .nonPic].all fun cm => match asmOf cm "u1" srcInlineOnly with
  | [l] => l.startsWith "compile error VerifiedCC.Compile.CompileError.rejected" && (l.splitOn "id := \"slice.function\"").length == 2
  | _ => false

/-- A weak function definition. D1's alias could disagree with the link
when a competing definition wins it, so the compile refuses it
(`slice.attribute`) under every code model. -/
def srcWeak : String := "
int g(void) __attribute__((weak));
int g(void) { return 7; }
int f(void) { return g(); }
"

#guard [VerifiedAsm.CodeModel.pic, .pie, .nonPic].all fun cm => match asmOf cm "u1" srcWeak with
  | [l] => l.startsWith "compile error VerifiedCC.Compile.CompileError.rejected" && (l.splitOn "id := \"slice.attribute\"").length == 2
  | _ => false

/-- Units with no function that gets an alias: data only, a static
function only, and a declaration only. -/
def srcsNoAlias : List String :=
  ["int counter = 7;\n", "static int local(void) { return 1; }\n", "int imp(int);\n"]

-- PIC compiles each, with no alias, to the PIE text; `counter` keeps its
-- label and its global binding.
#guard srcsNoAlias.all fun s =>
  let t := asmOf .pic "u1" s
  !t.any (fun l => l.startsWith "parse error" || l.startsWith "compile error") &&
    !t.any (fun l => l.startsWith ".Lv" && l.endsWith "_a:") && t == asmOf .pie "u1" s
#guard (asmOf .pic "u1" "int counter = 7;\n").contains "counter:" &&
  (asmOf .pic "u1" "int counter = 7;\n").contains "\t.globl counter"

/-- A static function calling an external one: `g` (function 0), the
static `s` (1) calling `g`, and `f` (2) calling `s`. -/
def srcStatic : String := "
int g(int x) { return x; }
static int s(int x) { return g(x); }
int f(int x) { return s(x); }
"

-- PIC: the static `s` calls `g` through `g`'s alias, whatever its own
-- linkage; `s` itself has no alias. PIE: `s` calls `g` by name.
#guard (labels (asmOf .pic "u1" srcStatic)).filter (isAliasOf "u1") == [".Lvu1_0_a:", ".Lvu1_2_a:"]
#guard callsOf (asmOf .pic "u1" srcStatic) "u1.s:" == ["\tcall .Lvu1_0_a"]
#guard callsOf (asmOf .pic "u1" srcStatic) "f:" == ["\tcall u1.s"]
#guard callsOf (asmOf .pie "u1" srcStatic) "u1.s:" == ["\tcall g"]

/-- D1's collision case: a unit tagged `f` with an external `f` and a
static `localalias`, whose label is `f.localalias`, the name a GCC-style
alias of `f` would have. -/
def srcD1 : String := "
static int localalias(int x) { return x; }
int f(int x) { if (x) return localalias(x) + f(x - 1); return 0; }
"

-- The labels of the PIC text are distinct; `f` calls itself through its
-- alias and `f.localalias` once each, and `localalias` calls nothing.
#guard (labels (asmOf .pic "f" srcD1)).Nodup && (labels (asmOf .pic "f" srcD1)).contains "f.localalias:"
#guard callsOf (asmOf .pic "f" srcD1) "f:" == ["\tcall .Lvf_1_a", "\tcall f.localalias"]
#guard callsOf (asmOf .pic "f" srcD1) "f.localalias:" == []

/-! ### In the link model

`src` compiled under PIC (tag `u1`, `.text` at `0x401000`) is linked with
a foreign startup component and:
* a second unit (tag `u2`, `.text` at `0x402000`), PIC, that defines `imp`;
* the same unit non-PIC;
* no second unit: `imp` comes from the foreign component (`0x403100`),
  which also defines a weak `g` (`0x403200`) that `u1`'s `g` preempts.

The emitter's direct calls `call l` of the linked program are read with
their placed targets (`L.addr l`). -/

/-- The second unit: the static `s2`; the external `imp`, which calls
`g` and `s2`; and the external `k`, which calls `imp` (under PIC, `imp`'s
alias is `.Lvu2_1_a`, at the same index as `g`'s `.Lvu1_1_a`). -/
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

/-- The label of a direct call `call l`, and `"?"` for a call of another
form (which the tests refuse: it has no placed target). -/
def callTarget? : Kraken.Directive _root_.Instr ConstExpr → Option String
  | .instr (.regular .W64 .W64 (.call (.rel (.sub (.label l) .after_current_instruction)) false) false) => some l
  | .instr (.regular _ _ (.call _ _) _) => some "?"
  | _ => none

/-- The calls of a linked program: each call's address, its label, and
its label's address. -/
def calls (L : Linked) : List (Nat × String × Option Nat) :=
  let rec go (a : Nat) : List (Kraken.Sized (Kraken.Directive _root_.Instr ConstExpr)) → List (Nat × String × Option Nat)
    | [] => []
    | d :: ds =>
      let rest := go (a + d.size) ds
      match callTarget? d.directive with
      | some l => (a, l, Open.addrNat L l) :: rest
      | none => rest
  go L.exe.startAddr.toBitVec.toNat L.exe.program

/-- The labels the linked program defines. -/
def progLabels (L : Linked) : List String :=
  L.exe.program.filterMap fun d => match d.directive with | .label l => some l | _ => none

/-- A link of `src` (PIC, `u1`) with, if `second` is given, `src2` compiled
under it (`u2`) and the foreign component after the units; otherwise the
foreign component (with `imp` and the weak `g`) first, then `u1`. The
link, or its errors, and the compiled units' definitions (`u1`'s, and
`u2`'s when it is given; not the foreign component's). -/
def linkWith (second : Option VerifiedAsm.CodeModel) :
    IO (Except (List LinkError) Linked × List Link.SymDef) := do
  let parse (s : String) := match VerifiedCC.IR.Lc.LowerTests.parse s with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"parse: {e}")
  let comp (o : Opts) (p : LeanCFrontend.Ast.Program) := match compileUnit o p with
    | .ok o => pure o
    | .error e => throw (IO.userError s!"compileUnit fails: {reprStr e}")
  let o1 ← comp (opts .pic "u1") (← parse src)
  let c1 := o1.component (o1.sections.map fun _ => 0x401000)
  match second with
  | some cm =>
    let o2 ← comp (opts cm "u2") (← parse src2)
    return (link [c1, o2.component (o2.sections.map fun _ => 0x402000), startC false] envRetL, o1.defs ++ o2.defs)
  | none => return (link [startC true, c1] envRetL, o1.defs)

/-- The link, or its errors, of the units `us` (each its source, its tag
and the base of all its sections, compiled under PIC: for text-only
fixtures) and the foreign component `fc`
first. -/
def linkSrcs (fc : Component) (us : List (String × String × Nat)) : IO (Except (List LinkError) Linked) := do
  let cs ← us.mapM fun (s, tag, base) => do
    let p ← match VerifiedCC.IR.Lc.LowerTests.parse s with
      | .ok p => pure p
      | .error e => throw (IO.userError s!"parse: {e}")
    match compileUnit (opts .pic tag) p with
    | .ok o => pure (o.component (o.sections.map fun _ => base))
    | .error e => throw (IO.userError s!"compileUnit fails: {reprStr e}")
  return link (fc :: cs) envRetL

/-- One C spelling, `g`, three ways (C17 6.2.2p2-6): `u1`'s static `g`,
which `fa` calls; `u2`'s public `g`, which `fb` calls; and `u3`'s
declaration of `g`, which `fc` calls. -/
def srcSA : String := "
static int g(int x) { return x + 1; }
int fa(int x) { return g(x); }
"
def srcSB : String := "
int g(int x) { return x * 2; }
int fb(int x) { return g(x); }
"
def srcSC : String := "
int g(int);
int fc(int x) { return g(x); }
"

open Lean Elab Tactic in
def expectEq {α : Type} [BEq α] [Repr α] (a b : α) : TacticM Unit :=
  unless a == b do throwError m!"got {repr a}, want {repr b}"

/-- The calls in the code from label `lo` to label `hi`, as their labels
and targets, sorted by label (a range not strictly ordered, or a label
missing, gives a call no expectation lists). -/
def callsIn (L : Linked) (lo hi : String) : List (String × Option Nat) :=
  match Open.addrNat L lo, Open.addrNat L hi with
  | some a, some b =>
    if a < b then ((calls L).filter (fun c => a ≤ c.1 && c.1 < b)).map (·.2) |>.mergeSort (·.1 ≤ ·.1)
    else [("bad range", none)]
  | _, _ => [("missing", none)]

/-- The ranges `common` checks the calls of: `u1`'s functions. -/
def u1Ranges : List (String × String) := [("f", ".Lvu1_2_end"), ("g", ".Lvu1_1_end"), ("u1.st", ".Lvu1_0_end")]

/-- The ranges of `u2`'s functions. -/
def u2Ranges : List (String × String) := [("imp", ".Lvu2_1_end"), ("k", ".Lvu2_2_end"), ("u2.s2", ".Lvu2_0_end")]

open Lean Elab Tactic in
/-- Every range of `rs` is strictly ordered, and every call of the linked
program is in exactly one of them. -/
def accounted (L : Linked) (rs : List (String × String)) : TacticM Unit := do
  let bs := rs.filterMap fun (lo, hi) => match Open.addrNat L lo, Open.addrNat L hi with
    | some a, some b => if a < b then some (a, b) else none
    | _, _ => none
  expectEq bs.length rs.length
  expectEq ((calls L).all fun c => (bs.filter fun (a, b) => a ≤ c.1 && c.1 < b).length == 1) true

/-- The alias labels of the linked program, sorted. -/
def aliasLabels (L : Linked) : List String :=
  ((progLabels L).filter fun l => l.startsWith ".Lv" && l.endsWith "_a").mergeSort (· ≤ ·)

open Lean Elab Tactic in
/-- The checks common to the three links: no `.Lv` label public or
exported, every call of the emitter's form and resolved, `g` and `f` and
their aliases in `u1`'s section at one address each, `f`'s calls exactly
`g`'s alias, `imp` and `u1.st`, and `g` and `st` calling nothing. -/
def common (L : Linked) (ds : List Link.SymDef) (ai : Option Nat) : TacticM Unit := do
  let A := Open.addrNat L
  expectEq (ds.any (·.name.startsWith ".Lv") || L.exported.any (·.startsWith ".Lv")) false
  expectEq ((calls L).all (·.2.2.isSome)) true
  expectEq (A ".Lvu1_1_a" == A "g" && (A "g").any (fun a => 0x401000 ≤ a && a < 0x402000)) true
  expectEq (A ".Lvu1_2_a" == A "f" && (A "f").any (fun a => 0x401000 ≤ a && a < 0x402000)) true
  expectEq (callsIn L "f" ".Lvu1_2_end") [(".Lvu1_1_a", A "g"), ("imp", ai), ("u1.st", A "u1.st")]
  expectEq (callsIn L "g" ".Lvu1_1_end" ++ callsIn L "u1.st" ".Lvu1_0_end") []

/-- Both units PIC: `u2`'s own calls take its aliases (`k` calls `imp`
through `.Lvu2_1_a`), `imp` calls `g` and `u2.s2` by name, and each lands
at its definition; `imp` and `k` are at their aliases' addresses. -/
theorem pic_pic_link : True := by
  run_tac do
    let (r, ds) ← linkWith (some .pic)
    match r with
    | .error es => throwError m!"link: {repr es}"
    | .ok L =>
      let A := Open.addrNat L
      common L ds (A "imp")
      expectEq (["g", "f", "imp", "k"].all L.exported.contains) true
      expectEq (A ".Lvu2_1_a" == A "imp" && (A "imp").any (fun a => 0x402000 ≤ a && a < 0x403000)) true
      expectEq (A ".Lvu2_2_a" == A "k" && (A "k").isSome) true
      expectEq (aliasLabels L) [".Lvu1_1_a", ".Lvu1_2_a", ".Lvu2_1_a", ".Lvu2_2_a"]
      expectEq (callsIn L "imp" ".Lvu2_1_end") [("g", A "g"), ("u2.s2", A "u2.s2")]
      expectEq (callsIn L "k" ".Lvu2_2_end") [(".Lvu2_1_a", A "imp")]
      expectEq (callsIn L "u2.s2" ".Lvu2_0_end") []
      accounted L (u1Ranges ++ u2Ranges)
  trivial

/-- The second unit non-PIC: it defines no alias, `k` calls `imp` by name,
and `imp` calls `g` by name; each lands at its definition. -/
theorem pic_nonPic_link : True := by
  run_tac do
    let (r, ds) ← linkWith (some .nonPic)
    match r with
    | .error es => throwError m!"link: {repr es}"
    | .ok L =>
      let A := Open.addrNat L
      common L ds (A "imp")
      expectEq (aliasLabels L) [".Lvu1_1_a", ".Lvu1_2_a"]
      expectEq ((A "imp").any (fun a => 0x402000 ≤ a && a < 0x403000)) true
      expectEq (callsIn L "imp" ".Lvu2_1_end") [("g", A "g"), ("u2.s2", A "u2.s2")]
      expectEq (callsIn L "k" ".Lvu2_2_end") [("imp", A "imp")]
      expectEq (callsIn L "u2.s2" ".Lvu2_0_end") []
      accounted L (u1Ranges ++ u2Ranges)
  trivial

/-- `imp` foreign, and a weak foreign `g` before `u1`: the target of
`f`'s call of `imp` resolves to the foreign entry, `0x403100`
(`importCall_lowering`'s `Image.addr`); `u1`'s `g` is strong, and `g` and its alias are at it, not
at the foreign `g`. -/
theorem pic_foreign_link : True := by
  run_tac do
    let (r, ds) ← linkWith none
    match r with
    | .error es => throwError m!"link: {repr es}"
    | .ok L =>
      common L ds (some 0x403100)
      expectEq (ds.filter (·.name == "g")).length 1
      expectEq (ds.any (fun d => d.name == "g" && d.weak)) false
      expectEq (L.exported.contains "imp") false
      expectEq (aliasLabels L) [".Lvu1_1_a", ".Lvu1_2_a"]
      accounted L u1Ranges
  trivial

/-- The same spelling across three PIC units: `fa`'s call takes `u1.g`,
`fb`'s takes `u2`'s alias of `g`, `fc`'s takes the public `g`; the static
and the public `g` are at distinct addresses, each in its unit's section. -/
theorem pic_static_public_link : True := by
  run_tac do
    match ← linkSrcs (startC false) [(srcSA, "u1", 0x401000), (srcSB, "u2", 0x402000), (srcSC, "u3", 0x404000)] with
    | .error es => throwError m!"link: {repr es}"
    | .ok L =>
      let A := Open.addrNat L
      expectEq ((A "u1.g").any (fun a => 0x401000 ≤ a && a < 0x402000)) true
      expectEq ((A "g").any (fun a => 0x402000 ≤ a && a < 0x403000)) true
      expectEq (A ".Lvu2_0_a" == A "g") true
      expectEq (callsIn L "fa" ".Lvu1_1_end") [("u1.g", A "u1.g")]
      expectEq (callsIn L "fb" ".Lvu2_1_end") [(".Lvu2_0_a", A "g")]
      expectEq (callsIn L "fc" ".Lvu3_0_end") [("g", A "g")]
  trivial

/-- The foreign variant: the only compiled body named `g` is `u1`'s static
one, and `fc`'s call of the public `g` resolves to the foreign `g`
(`0x403200`), while `fa`'s still takes `u1.g`. -/
theorem pic_static_foreign_link : True := by
  run_tac do
    match ← linkSrcs (startC true) [(srcSA, "u1", 0x401000), (srcSC, "u3", 0x404000)] with
    | .error es => throwError m!"link: {repr es}"
    | .ok L =>
      let A := Open.addrNat L
      expectEq ((A "u1.g").any (fun a => 0x401000 ≤ a && a < 0x402000)) true
      expectEq (callsIn L "fa" ".Lvu1_1_end") [("u1.g", A "u1.g")]
      expectEq (callsIn L "fc" ".Lvu3_0_end") [("g", some 0x403200)]
  trivial

/-- No public `g` anywhere: `fc`'s reference stays undefined, though `u1`
has a static body spelled `g` (C17 6.2.2p2-6, 6.9p5). -/
theorem pic_static_unresolved_link : True := by
  run_tac do
    match ← linkSrcs (startC false) [(srcSA, "u1", 0x401000), (srcSC, "u3", 0x404000)] with
    | .ok _ => throwError "link: accepted"
    | .error es => expectEq (es.any fun e => match e with | .undefinedRef _ "g" => true | _ => false) true
  trivial

/-! ### The code model with the optimisation level

The two are independent: under `.pic` at `-O1` a scaled index `p[i]`
is one indexed `lea` (`Rules.opt`'s ptrAddLea) and at `-O0` an `imulq`,
and the aliases are those of `-O0`. -/

/-- The source `s` compiled under the code model `cm` at the level `l`,
as the lines of its assembly, or one diagnostic line. -/
def asmAt (cm : VerifiedAsm.CodeModel) (l : OptLevel) (s : String := src) : List String :=
  match VerifiedCC.IR.Lc.LowerTests.parse s with
  | .error e => [s!"parse error {e}"]
  | .ok p =>
    match compileUnit { opts cm "u1" with optLevel := l } p with
    | .error e => [s!"compile error {reprStr e}"]
    | .ok o => o.asm.print.splitOn "\n"

/-- A scaled index. -/
def idxSrc : String := "long at(long *p, long i) { return p[i]; }"

/-- Whether a line is an indexed `lea` with scale 8. -/
def isIdxLea (l : String) : Bool := l.startsWith "\tlea" && (l.splitOn ",8)").length == 2

#guard (asmAt .pic .O1 idxSrc).any isIdxLea && !(asmAt .pic .O1 idxSrc).any (·.startsWith "\timulq")
#guard (asmAt .pic .O0 idxSrc).any (·.startsWith "\timulq") && !(asmAt .pic .O0 idxSrc).any isIdxLea
#guard (asmAt .pie .O1 idxSrc).any isIdxLea && (asmAt .nonPic .O2 idxSrc).any isIdxLea
-- The aliases do not depend on the level.
#guard (labels (asmAt .pic .O1)).filter (isAliasOf "u1") == (labels (asmAt .pic .O0)).filter (isAliasOf "u1")
#guard ((labels (asmAt .pic .O1)).filter (isAliasOf "u1")).length == 2
-- The code model's other effect, the call targets (`callLabel`: an own
-- external function by its alias, an undefined one and a static one by
-- name), is the same at both levels; the code model changes nothing
-- else in the emitted references (`hasAlias`), so a global's address is
-- `w(%rip)` at both levels, under the level's own scaled-index code.
#guard [OptLevel.O0, .O1].all fun l => callsOf (asmAt .pic l) "f:" == ["\tcall .Lvu1_1_a", "\tcall imp", "\tcall u1.st"]

/-- A scaled index into a global array the unit defines. -/
def idxGlobSrc : String := "long w[4];\nlong at(long i) { return w[i]; }"

#guard (asmAt .pic .O1 idxGlobSrc).any (·.startsWith "\tlea w(%rip), ") && (asmAt .pic .O1 idxGlobSrc).any isIdxLea
  && !(asmAt .pic .O1 idxGlobSrc).any (·.startsWith "\timulq")
#guard (asmAt .pic .O0 idxGlobSrc).any (·.startsWith "\tlea w(%rip), ") && (asmAt .pic .O0 idxGlobSrc).any (·.startsWith "\timulq")
  && !(asmAt .pic .O0 idxGlobSrc).any isIdxLea

/-- The compiler API's default level is `-O0` (`Opts.optLevel`): options
that leave it out select no optional rule. -/
example : ({ debugLines := false, debugPrefixMap := [], unitTag := "u", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic } : Opts).optLevel = .O0 := rfl
example : Backend.X64.rulesFor ({ debugLines := false, debugPrefixMap := [], unitTag := "u", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic } : Opts) = [] := rfl

end VerifiedCC.Compile.CodeModelTests
