/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Lower
import VerifiedCCSpec.Frontend.Typed
import LeanCFrontend.Frontend

/-!
# Tests of the lowering (`Compile/Lower.lean`)

Build-time tests, on C sources parsed and elaborated by the frontend
(without the external preprocessor, so the sources have no directives):

* the shape of the lowered code for each construct: the instructions in
  the chosen evaluation order (left to right, a call's arguments before
  the call), structured control flow (`loop`, `block`, `exit`), scopes,
  initialisations;
* the source predicates: a unit outside the slice or with a
  function of 23 parameters is rejected with its reasons (`Slice`,
  `Bounds`);
* the intake corpus (`tests/intake/accept` and `tests/intake/reject`)
  is checked in `SliceCorpusTests`, a module of a fixture library
  (lakefile.toml).

Owner: lane A.
-/

namespace VerifiedCC.IR.Lc.LowerTests

open LeanCFrontend VerifiedCC.IR VerifiedCC.Compile

/-- Parse and elaborate a C source without preprocessing. -/
def parse (src : String) : Except String Ast.Program :=
  let opts : Options := {}
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "test.c" src
  if ds.any (·.severity == .error) then .error s!"parse: {(ds.map (·.render)).toList}" else
  let (p, ds) := Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error s!"elaborate: {(ds.map (·.render)).toList}" else .ok p

/-- Lower a C source. -/
def lowerSrc (src : String) : Except String Lc.Unit :=
  match parse src with
  | .error e => .error e
  | .ok p => match lower p with
    | .ok u => .ok u
    | .error (.rejected rs) => .error s!"rejected {(rs.map (·.id)).toList}"
    | .error (.internal _ m) => .error s!"internal: {m}"

/-- The rejection identifiers of a C source, or `[]` if it lowers. -/
def rejections (src : String) : List String :=
  match parse src with
  | .error e => [e]
  | .ok p => match lower p with
    | .error (.rejected rs) => (rs.map (·.id)).toList
    | _ => []

/-- A tag for each instruction and control construct, in order. -/
def Instr.tag : Instr → String
  | .set _ (.bin op _ _) => s!"set {reprStr op}"
  | .set _ (.shift op _ _) => s!"set {reprStr op}"
  | .set _ (.cmp op _ _) => s!"set {reprStr op}"
  | .set _ (.conv _) => "set conv"
  | .set _ (.un op _) => s!"set {reprStr op}"
  | .set _ (.lnot _) => "set lnot"
  | .set _ (.fconst _) => "set fconst"
  | .set _ (.fneg _) => "set fneg"
  | .set _ (.fcmp op _ _) => s!"set fcmp {reprStr op}"
  | .set _ (.ftruth _) => "set ftruth"
  | .set _ (.itof _) => "set itof"
  | .set _ (.ftoi _) => "set ftoi"
  | .set _ _ => "set"
  | .load (t := t) _ _ _ c => s!"load {reprStr t}{match c with | .char => " char" | .fnPtr => " fnptr" | .plain => "" | .entry => " entry"}"
  | .store (t := t) _ _ _ => s!"store {reprStr t}"
  | .init (t := t) _ _ _ => s!"init {reprStr t}"
  | .ptrAdd _ _ _ sc _ => s!"ptrAdd {sc}"
  | .ptrCmp _ op _ _ => s!"ptrCmp {reprStr op}"
  | .ptrDiff _ _ _ sc => s!"ptrDiff {sc}"
  | .ptrToInt .. => "ptrToInt"
  | .intToPtr .. => "intToPtr"
  | .ptrTruth .. => "ptrTruth"
  | .copy _ _ n pad => s!"copy {n}{if pad.isEmpty then "" else s!" pad {pad}"}"
  | .call _ (.direct f) _ args => s!"call {f.name}/{args.length}"
  | .call .. => "call indirect"
  | .farith _ op _ _ => s!"farith {reprStr op}"
  | .fconv .. => "fconv"
  | .vload (t := t) .. => s!"vload {reprStr t}"
  | .vstore (t := t) .. => s!"vstore {reprStr t}"
  | .ptrAddDyn _ _ _ sub _ => s!"ptrAddDyn {sub}"
  | .ptrDiffDyn .. => "ptrDiffDyn"
  | .aload (t := t) .. => s!"aload {reprStr t}"
  | .astore (t := t) .. => s!"astore {reprStr t}"
  | .armw (t := t) op .. => s!"armw {reprStr op} {reprStr t}"
  | .afence o => s!"afence {reprStr o}"
  | .asfence o => s!"asfence {reprStr o}"
  | .vaStart _ => "vaStart"
  | .vaEnd _ => "vaEnd"
  | .vaCopy _ _ => "vaCopy"
  | .vaArg .. => "vaArg"
  | .bfload .. => "bfload"
  | .bfstore .. => "bfstore"

def tags : Lc.Stmt → List String
  | .skip => []
  | .instr i => [Instr.tag i]
  | .seq a b => tags a ++ tags b
  | .ite _ a b => ["ite"] ++ tags a ++ ["else"] ++ tags b ++ ["fi"]
  | .block b => ["block"] ++ tags b ++ ["end"]
  | .loop b => ["loop"] ++ tags b ++ ["end"]
  | .exit n => [s!"exit {n}"]
  | .scope ss b => [s!"scope {ss}"] ++ tags b ++ ["end"]
  | .ret none => ["ret"]
  | .ret (some _) => ["ret value"]
  | .label l b => [s!"label {l}"] ++ tags b
  | .case l lo hi b => [s!"case {l} {lo} {hi}"] ++ tags b
  | .dflt l b => [s!"default {l}"] ++ tags b
  | .goto l _ => [s!"goto {l}"]
  | .switch _ b => ["switch"] ++ tags b ++ ["end"]
  | .trap => ["trap"]
  | .dynAlloc s _ _ => [s!"dynAlloc {s}"]
  | .dynFree ss => [s!"dynFree {ss}"]
  | .dynExit ss j => [s!"dynExit {ss}"] ++ tags j
  | .alloca .. => ["alloca"]
  | .callMem .. => ["callMem"]
  | .endFull => ["endFull"]

/-- The tags of function `f` of a lowered source. -/
def bodyTags (src : String) (f : String) : List String :=
  match lowerSrc src with
  | .ok u => match u.funcs.find? (·.name.name == f) with
    | some fn => tags fn.body
    | none => ["no function"]
  | .error e => [e]

/-- The same, for a source outside the slice that the lowering
handles: without the source predicates (`Lower.unit`). -/
def bodyTagsAny (src : String) (f : String) : List String :=
  match parse src with
  | .error e => [e]
  | .ok p => match Lower.unit Target.x86_64_linux p with
    | .ok u => match u.funcs.find? (·.name.name == f) with
      | some fn => tags fn.body
      | none => ["no function"]
    | .error e => [reprStr e]

/-- The same, for a source of the floats slice: the lowering at
`floats` (`Lower.unit … true`), without the source predicates, which
refuse floating types (`Slice.check`, `Typed.check`). -/
def bodyTagsF (src : String) (f : String) : List String :=
  match parse src with
  | .error e => [e]
  | .ok p => match Lower.unit Target.x86_64_linux p true with
    | .ok u => match u.funcs.find? (·.name.name == f) with
      | some fn => tags fn.body
      | none => ["no function"]
    | .error e => [reprStr e]

/-- The shape of an expression: its operators and operands, with each
temporary `t` and each integer constant `c`. -/
def eShape {t : Sty} : Expr t → String
  | .temp _ => "t"
  | .const _ => "c"
  | .fconst b => s!"fconst {b.toNat}"
  | .ftruth a => s!"ftruth({eShape a})"
  | .lnot a => s!"lnot({eShape a})"
  | .conv a => s!"conv({eShape a})"
  | .cmp _ a b => s!"cmp({eShape a}, {eShape b})"
  | .fcmp _ a b => s!"fcmp({eShape a}, {eShape b})"
  | .fneg a => s!"fneg({eShape a})"
  | .itof a => s!"itof({eShape a})"
  | .ftoi a => s!"ftoi({eShape a})"
  | _ => "e"

/-- The conditions of a statement's branches and the values of its
`set`s, in order. -/
def shapes : Lc.Stmt → List String
  | .instr (.set _ e) => [s!"set {eShape e}"]
  | .ite c a b => [s!"ite {eShape c}"] ++ shapes a ++ shapes b
  | .seq a b => shapes a ++ shapes b
  | .block b | .loop b | .scope _ b | .label _ b | .case _ _ _ b | .dflt _ b | .switch _ b => shapes b
  | _ => []

/-- An expression with its temporaries (`t0`, `t1`, …; `k` a constant). -/
def eNum {t : Sty} : Expr t → String
  | .temp x => s!"t{x.idx}"
  | .const _ => "k"
  | .fconst b => s!"f{b.toNat}"
  | .itof a => s!"itof({eNum a})"
  | .ftoi a => s!"ftoi({eNum a})"
  | _ => "e"

/-- The flow of values through the instructions: what each defines from
what, and what is stored and returned. -/
def flow : Lc.Stmt → List String
  | .instr (.set x e) => [s!"t{x.idx} := {eNum e}"]
  | .instr (.load x _ _ _) => [s!"t{x.idx} := load"]
  | .instr (.store _ v _) => [s!"store {eNum v}"]
  | .instr (.farith x op a b) =>
    let o := match op with | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div"
    [s!"t{x.idx} := farith {o} {eNum a} {eNum b}"]
  | .instr (.fconv x a) => [s!"t{x.idx} := fconv {eNum a}"]
  | .instr (.call (some ⟨_, x⟩) (.direct g) _ _) => [s!"t{x.idx} := call {g.name}"]
  | .ret (some ⟨_, e⟩) => [s!"ret {eNum e}"]
  | .seq a b => flow a ++ flow b
  | .block b | .scope _ b => flow b
  | _ => []

/-- The same, for function `f` of a source of the floats slice, lowered
at `floats`. -/
def bodyFlowF (src : String) (f : String) : List String :=
  match parse src with
  | .error e => [e]
  | .ok p => match Lower.unit Target.x86_64_linux p true with
    | .ok u => match u.funcs.find? (·.name.name == f) with
      | some fn => flow fn.body
      | none => ["no function"]
    | .error e => [reprStr e]

/-- The same, for function `f` of a source of the floats slice, lowered
at `floats`. -/
def bodyShapesF (src : String) (f : String) : List String :=
  match parse src with
  | .error e => [e]
  | .ok p => match Lower.unit Target.x86_64_linux p true with
    | .ok u => match u.funcs.find? (·.name.name == f) with
      | some fn => shapes fn.body
      | none => ["no function"]
    | .error e => [reprStr e]

/-- The `whole` hints of the `ptrAdd`s of a statement, in order. -/
def wholes : Lc.Stmt → List (Option Nat)
  | .instr (.ptrAdd _ _ _ _ w) => [w]
  | .seq a b | .ite _ a b => wholes a ++ wholes b
  | .block b | .loop b | .scope _ b | .label _ b | .case _ _ _ b | .dflt _ b | .switch _ b => wholes b
  | _ => []

/-- The same, for function `f` of a lowered source. -/
def bodyWholes (src : String) (f : String) : List (Option Nat) :=
  match lowerSrc src with
  | .ok u => match u.funcs.find? (·.name.name == f) with
    | some fn => wholes fn.body
    | none => []
  | .error _ => []

/- A member access commits an ambiguous base by the size of the whole
structure (`Red.member`), also at offset 0; pointer arithmetic commits
by its offset. -/
#guard bodyWholes "struct s { int a; long b; }; long f(struct s *p) { return p->a + p->b; }" "f" =
  [some 16, some 16]
#guard bodyWholes "int f(int *p) { return *(p + 1); }" "f" = [none]

/-! ### Expressions: one instruction per operator, left to right -/

/- `x + 1`: read `x`, add, return. -/
#guard bodyTags "int f(int x) { return x + 1; }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char", "set VerifiedCC.IR.IntBin.add",
   "ret value", "end"]

/- A call's arguments are evaluated left to right, before the call; the
call's result is returned. -/
#guard bodyTags "int g(int, int); int f(int a, int b) { return g(b - a, a); }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char",
   "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char", "set VerifiedCC.IR.IntBin.sub",
   "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char", "call g/2", "ret value", "end"]

/- `a - b` of two pointers (C17 6.5.6p9): both operands, then one
`ptrDiff` scaled by the element size, of type `ptrdiff_t` (`Sty.offset`);
for a 12-byte structure the scale is 12, and the result converts to `int`
by a separate conversion. -/
#guard bodyTags "long f(int *a, int *b) { return a - b; }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.ptr char", "load VerifiedCC.IR.Sty.ptr char", "ptrDiff 4", "ret value", "end"]
#guard bodyTags "struct t { int a, b, c; }; int f(struct t *a, struct t *b) { return b - a; }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.ptr char", "load VerifiedCC.IR.Sty.ptr char", "ptrDiff 12", "set conv", "ret value",
   "end"]

/- `a && b`: the second operand only if the first is true, normalised to
0 or 1; `a || b` symmetrically. -/
#guard bodyTags "int f(int a, int b) { return a && b; }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char", "ite",
   "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char", "set VerifiedCC.IR.Cmp.ne", "else", "set", "fi",
   "ret value", "end"]
#guard bodyTags "int f(int a, int b) { return a || b; }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char", "ite", "set", "else",
   "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char", "set VerifiedCC.IR.Cmp.ne", "fi",
   "ret value", "end"]

/- `c ? a : b` evaluates exactly one of `a` and `b` into one temporary. -/
#guard bodyTags "int f(int c, int a, int b) { return c ? a : b; }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char", "ite",
   "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char", "set", "else",
   "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char", "set", "fi", "ret value", "end"]

/- Pointers: `*p` loads the pointer, then the `int`; `p + 2` converts the
index to `ptrdiff_t` and scales by 4; `p - 1` negates it; comparison of
pointers is `ptrCmp`; branching on a pointer takes its truth value. -/
#guard bodyTags "int f(int *p) { return *p; }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.ptr char", "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char",
   "ret value", "end"]
#guard bodyTags "int *f(int *p) { return p + 2; }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.ptr char", "set conv", "ptrAdd 4", "ret value", "end"]
#guard bodyTags "int *f(int *p) { return p - 1; }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.ptr char", "set conv", "set VerifiedCC.IR.IntUn.neg", "ptrAdd 4", "ret value",
   "end"]
#guard bodyTags "int f(int *p, int *q) { return p == q; }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.ptr char", "load VerifiedCC.IR.Sty.ptr char", "ptrCmp VerifiedCC.IR.Cmp.eq",
   "ret value", "end"]
#guard bodyTags "int f(int *p) { if (p) return 1; return 0; }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.ptr char", "ptrTruth", "ite", "ret value", "else", "fi", "ret value", "end"]

/- Assignments: the address first, then the value, then the store;
`x += y` reads `x` once; postfix `++` returns the old value and stores
the new one. -/
#guard bodyTags "void f(int *p, int y) { *p = y; }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.ptr char", "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char",
   "store VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true", "end"]
#guard bodyTags "void f(int x, int y) { x += y; }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char",
   "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char", "set conv", "set VerifiedCC.IR.IntBin.add",
   "set conv", "store VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true", "end"]
#guard bodyTags "int f(int x) { return x++; }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char", "set conv",
   "set VerifiedCC.IR.IntBin.add", "set conv", "store VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true",
   "ret value", "end"]
#guard bodyTags "void f(int *p) { p++; }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.ptr char", "ptrAdd 4", "store VerifiedCC.IR.Sty.ptr", "end"]
#guard bodyTags "int *f(int *p) { return p += 2; }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.ptr char", "set conv", "ptrAdd 4", "store VerifiedCC.IR.Sty.ptr",
   "ret value", "end"]

/-! ### Statements -/

/- `while`: a loop whose test leaves it with `exit 0`, the body a block
with its own scope. -/
#guard bodyTags "void f(int n) { while (n) { int t = n; n = t - 1; } }" "f" =
  ["scope []", "loop", "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char", "ite", "else", "exit 0", "fi",
   "block", "scope [1]", "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char",
   "init VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true",
   "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char", "set VerifiedCC.IR.IntBin.sub",
   "store VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true", "end", "end", "end", "end"]

/- `break` leaves the body's block and the loop (`exit 1`), `continue`
the body's block (`exit 0`), also from inside an `if` (outside the first
slice, but lowered). -/
#guard bodyTagsAny "void f(int n) { while (n) { if (n) break; continue; } }" "f" =
  ["scope []", "loop", "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char", "ite", "else", "exit 0", "fi",
   "block", "scope []", "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char", "ite", "exit 1", "else", "fi",
   "exit 0", "end", "end", "end", "end"]

/- `do` tests after the body, `for` before it and steps after it. -/
#guard bodyTagsAny "void f(int n) { do n--; while (n); }" "f" =
  ["scope []", "loop", "block", "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char", "set conv",
   "set VerifiedCC.IR.IntBin.sub", "set conv", "store VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true", "end",
   "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char", "ite", "else", "exit 0", "fi", "end", "end"]
#guard bodyTagsAny "void g(void); void f(int n) { for (; n; n = 0) g(); }" "f" =
  ["scope []", "loop", "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char", "ite", "else", "exit 0", "fi",
   "block", "call g/0", "end", "store VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true", "end", "end"]

/- Initialisation of an array: the element stores in layout order (at
their offsets), zero initialisation of the rest by integer zeros, the
omitted elements together, by a loop (`Lower.initGroups`). -/
#guard bodyTags "void f(void) { int a[3] = {5}; }" "f" =
  ["scope [0]", "init VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true", "ptrAdd 1", "set", "loop", "ite", "else",
   "exit 0", "fi", "ptrAdd 4", "init VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) false",
   "set VerifiedCC.IR.IntBin.add", "end", "end"]
#guard (bodyTags "void f(void) { int a[4096] = {5}; }" "f").length = (bodyTags "void f(void) { int a[3] = {5}; }" "f").length
-- Codex round 3 on PR #51: `{ .a = { 1 } }` of a `char a[16384]` member
-- is no larger than of a `char a[16]` one (it was a store per element).
#guard (bodyTags "struct S { char a[16384]; }; void f(void) { struct S v = { .a = {1} }; }" "f").length =
  (bodyTags "struct S { char a[16]; }; void f(void) { struct S v = { .a = {1} }; }" "f").length

/- The zeroing of a structure or union before its initialisers
(`C.initPre`): a loop over its bytes (`zeroLoop`), whose code does not
grow with the object; then the initialisers. -/
#guard bodyTags "struct s { int a; char c; }; void f(void) { struct s v = {1}; }" "f" =
  ["scope [0]", "set", "loop", "ite", "else", "exit 0", "fi", "ptrAdd 1",
   "init VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b8) false", "set VerifiedCC.IR.IntBin.add", "end",
   "init VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true", "ptrAdd 1",
   "init VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b8) false", "end"]
#guard (bodyTags "struct s { int a; char c[1000]; }; void f(void) { struct s v = {1}; }" "f").length =
  (bodyTags "struct s { int a; char c[10]; }; void f(void) { struct s v = {1}; }" "f").length

/- The slots: parameters first, then the locals, with their sizes and
alignments; an array of at least 16 bytes (`a`) has 16 (`C.localAlign`,
System V AMD64 ABI §3.1.2). -/
#guard (match lowerSrc "int f(int x, int *p) { int a[5]; int *q; return x; }" with
  | .ok u => u.funcs.map (fun fn => (fn.params.map (·.1), fn.slots.map fun d => (d.id, d.size, d.align)))
  | .error _ => []) = [([0, 1], [(0, 4, 4), (1, 8, 8), (2, 20, 16), (3, 8, 8)])]

/- A `const` object (outside the slice, but lowered): its slot keeps its
`const` declared type, which makes its block's bits read-only as the C
semantics' (`C.Block.ConstAt`), and its initialiser is an `init`
(`Mem.Initialise`, which a `const` object admits), not a `store`; a
`const` parameter's slot is `const` too, and the other objects' are not. -/
#guard (match parse "int f(const int p, int q) { const int c = p; int d = c; const int a[2] = {1}; return d; }" with
  | .ok prog => match Lower.unit Target.x86_64_linux prog with
    | .ok u => u.funcs.map fun fn => fn.slots.map fun d => (d.id, C.constObj d.type)
    | .error _ => []
  | .error _ => []) = [[(0, true), (1, false), (2, true), (3, false), (4, true)]]
#guard bodyTagsAny "int f(void) { const int c = 1; return c; }" "f" =
  ["scope [0]", "init VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true",
   "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char", "ret value", "end"]

/- Symbols: in the C semantics' order (globals, then functions), with
their linkage; a tentative definition is zero-initialised; a declared
function is a declaration, a defined one a function. -/
#guard (match lowerSrc "int h(void); static int s; int t = 3; int main(void) { return h() + s + t; }" with
  | .ok u => (u.syms.map fun r => (r.name, r.internal), u.globals.map fun g => (g.name.name, g.init.isSome),
      u.decls.map (·.name.name), u.funcs.map (·.name.name))
  | .error _ => ([], [], [], [])) =
  ([("s", true), ("t", false), ("h", false), ("main", false)], [("s", true), ("t", true)], ["h"], ["main"])

/- An unused declaration is no symbol of the linked program (`C.unitSyms`
leaves it out), so the lowering leaves it out of the unit's symbols too:
block `i` of the startup memory is the same symbol for both. -/
#guard (match lowerSrc "int unused(void); int used(void); int main(void) { return used(); }" with
  | .ok u => u.syms.map fun r => (r.name, r.internal)
  | .error _ => []) = [("used", false), ("main", false)]

/- Nor is it a declaration of the unit (`Lower.unit`'s `decls`, as
`unitRefs`): an unused prototype from a header does not reach the unit's
interface with the environment; a used one does. -/
#guard (match lowerSrc "int unused(void); int used(void); int main(void) { return used(); }" with
  | .ok u => u.decls.map (·.name.name)
  | .error _ => ["error"]) = ["used"]


/-! ### The source predicates -/

/- Outside the first slice: rejected with the slice's reasons. -/
#guard rejections "int f(int n) { goto l; { int x = 1; l: return x + n; } }" = ["slice.jump-init"]
#guard rejections "int f(int n) { int i = 0; { l: ; int x; if (i) return x; x = n; i = 1; goto l; } }" = ["slice.goto-back"]
-- Back to a label past the declaration of `x` (no initialiser): the jump
-- does not reach it again (C17 6.8p3), so it is in the slice.
#guard rejections "int f(int n) { int x; int i = 0; l: x = n + i; if (i++ < 3) goto l; return x; }" = []
#guard (match lowerSrc "int f(int n) { int x; int i = 0; l: x = n + i; if (i++ < 3) goto l; return x; }" with
  | .ok _ => true
  | .error _ => false)
#guard rejections "int f(int n) { if (n) goto l; n = 3; l: return n; }" = []
-- (`s` is a structure and its initialiser names it, so `slice.init-order`
-- too: `Slice.compSelfUseAt?`.)
#guard rejections "struct S { int x; }; int f(int n) { { l: ; struct S s = { n ? s.x + 1 : 41 }; if (!n) { n = 1; goto l; } return s.x; } }" = ["slice.init-order", "slice.goto-reinit"]
-- The escaping shape of docs/design/CONCURRENCY.md 1.4 N8(c): the address is published, and padding follows `c`.
#guard rejections "struct S { char c; int x; }; void publish(struct S *p); int f(int n) { { l: ; struct S s = { 1, 2 }; publish(&s); if (!n) { n = 1; goto l; } return s.x; } }" = ["slice.goto-reinit"]
#guard rejections "struct S { char c; int x; }; void publish(struct S *p); int f(int n) { goto l; { m: ; struct S s = { 1, 2 }; l: publish(&s); if (!n) { n = 1; goto m; } return s.x; } }" = ["slice.jump-init", "slice.goto-reinit"]
-- (The second value reads `a`, which the semantics may do before the
-- store of `n`, `Step.initEarly`, so `slice.init-order` too:
-- `Slice.selfReadAt?`.)
#guard rejections "int f(int n) { { l: ; int a[2] = { n, n ? a[0] : 1 }; if (!n) { n = 1; goto l; } return a[1]; } }" = ["slice.init-order", "slice.goto-reinit"]
#guard rejections "int f(int n) { { l: ; int x = n ? x + 1 : 41; if (!n) { n = 1; goto l; } return x; } }" = []

/- A `switch` is in the slice, but not a `case` label reached past the
initialiser of an object in scope there: the jump would skip it, which
leaves the object's padding unset (PR #51 relies on every initialised
local aggregate having its padding zeroed). -/
#guard rejections "int f(int n) { switch (n) { default: ; } return n; }" = []
#guard rejections "int f(int n) { switch (n) { int x = 1; case 1: return x; } return 0; }" =
  ["slice.jump-init"]
#guard rejections "int f(int n) { switch (n) { case 1: { int x = 1; return x; } default: ; } return 0; }" = []
#guard rejections "int f(int n) { switch (n) { { int x = 1; case 1: return x; } } return 0; }" =
  ["slice.jump-init"]
#guard rejections "int f(int n) { switch (n) { int x; case 1: x = 1; return x; } return 0; }" = []
#guard rejections "int f(int n) { int x = 1; switch (n) { case 1: return x; } return 0; }" = []

/- 23 parameters: rejected by `Bounds`, at the definition and at the
call; 22 are accepted, six in registers and the rest on the stack, as are
seven. -/
#guard rejections "int g(int a, int b, int c, int d, int e, int f, int h) { return a; }
  int k(void) { return g(1, 2, 3, 4, 5, 6, 7); }" = []
#guard rejections "int g(int a, int b, int c, int d, int e, int f) { return a; }" = []
#guard rejections "int g(int a0, int a1, int a2, int a3, int a4, int a5, int a6, int a7, int a8, int a9,
  int a10, int a11, int a12, int a13, int a14, int a15, int a16, int a17, int a18, int a19, int a20,
  int a21) { return a21; }
  int k(void) { return g(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21); }" = []
#guard rejections "int g(int a0, int a1, int a2, int a3, int a4, int a5, int a6, int a7, int a8, int a9,
  int a10, int a11, int a12, int a13, int a14, int a15, int a16, int a17, int a18, int a19, int a20,
  int a21, int a22) { return a22; }
  int k(void) { return g(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22); }" =
  ["bounds.params", "bounds.params"]

/-! ### The typing facts `lower` checks (`Typed.check`)

Each case changes an elaborated program the frontend accepts into one it
would not produce, which `Typed.check` (and so `lower`) must refuse. -/

/-- Change the function bodies' outermost statements. -/
def onBody (f : Ast.Stmt → Ast.Stmt) (p : Ast.Program) : Ast.Program :=
  { p with functions := p.functions.map fun d => { d with body := d.body.map fun b => { b with body := f b.body } } }

/-- Change the expressions of the top-level `return`s. -/
def onRet (g : Ast.Expr → Ast.Expr) : Ast.Stmt → Ast.Stmt
  | .block ls b => .block ls (b.map fun | .ret (some e) => .ret (some (g e)) | s => s)
  | s => s

def typedAfter (src : String) (f : Ast.Program → Ast.Program) : Option Bool :=
  (parse src).toOption.map fun p => Frontend.Typed.check (f p)

def setConst (v : Int) : Ast.Expr → Ast.Expr
  | .mk (.intConst _) ty c l => .mk (.intConst v) ty c l
  | e => e

-- An `int` constant must be a value of `int` (C11 6.4.4.1p5).
#guard typedAfter "int f(void) { return 7; }" (onBody (onRet (setConst 2147483647))) = some true
#guard typedAfter "int f(void) { return 7; }" (onBody (onRet (setConst 2147483648))) = some false
#guard typedAfter "int f(void) { return 7; }" (onBody (onRet (setConst (-2147483649)))) = some false

/-- An "integer" conversion (here an assignment conversion) applied to
the returned value, of the same type. -/
def wrapAssign : Ast.Expr → Ast.Expr
  | e@(.mk _ ty c l) => .mk (.conv .assign e false false []) ty c l

-- Integer conversions convert integers only, not pointers.
#guard typedAfter "int f(int x) { return x; }" (onBody (onRet wrapAssign)) = some true
#guard typedAfter "int *f(int *p) { return p; }" (onBody (onRet wrapAssign)) = some false

/-- The first local of the first nested block of a body. -/
def innerLocal : Ast.Stmt → Option String
  | .block _ b => b.findSome? fun | .block ls _ => ls[0]? | _ => none
  | _ => none

/-- The returned object renamed to the inner block's local. -/
def retInner (p : Ast.Program) : Ast.Program :=
  onBody (fun s => match innerLocal s with
    | some x => onRet (fun
        | .mk (.conv k (.mk (.var (.local _)) t c l) false false _) ty c' l' => .mk (.conv k (.mk (.var (.local x)) t c l) false false []) ty c' l'
        | e => e) s
    | none => s) p

-- A named automatic object is referred to only in its scope (C11 6.2.1p4).
#guard typedAfter "int f(void) { int y = 0; { int x = 1; } return y; }" id = some true
#guard typedAfter "int f(void) { int y = 0; { int x = 1; } return y; }" retInner = some false

-- The unit's function symbols are distinct: no declaration of `f` besides
-- its definition (the C semantics finds the first, the lowering the
-- definition).
#guard typedAfter "int f(void) { return 7; }" id = some true
#guard typedAfter "int f(void) { return 7; }"
  (fun p => { p with functions := p.functions.map ({ · with body := none }) ++ p.functions }) = some false

/-! ### The programs of `tests/intake` -/

/-- The C semantics' symbols of a unit (`C.unitSyms`), as references. -/
def cSyms (p : Ast.Program) : List (String × Bool) :=
  (C.unitSyms 0 p).map fun s => (s.name, s.unit.isSome)

/-- Whether `src` has a line that is a preprocessing directive: past
blanks, a `#`, then blanks and a letter (the directive's name). A line
marker (`# 1 "f.h" 1 3`), which preprocessed text keeps, is not one,
nor a comment line that starts with an issue number (`#808)`). -/
def hasDirective (src : String) : Bool :=
  (src.splitOn "\n").any fun l =>
    match l.toList.dropWhile Char.isWhitespace with
    | '#' :: rest => match rest.dropWhile (fun c => c == ' ' || c == '\t') with
      | c :: _ => c.isAlpha
      | [] => false
    | _ => false

/-- The C files under `dir`, at any depth, sorted by path: the files
lakefile.toml's `input_dir` of `dir` hashes (`System.FilePath.walkDir`,
filtered on the extension `c`; issue #1109): the same set of files, so
that a reader's trace has every file it reads. -/
def cFilesUnder (dir : System.FilePath) : IO (Array System.FilePath) := do
  let ps ← (← dir.walkDir).filterM fun p => return p.extension == some "c" && !(← p.isDir)
  return ps.qsort (toString · < toString ·)

/-! ### A null pointer constant of pointer type -/

/-- `int *`. -/
def intPtrTy : Ast.QualType := .mk (.pointer (.mk (.int .int) {} none)) {} none

def pos0 : SrcPos := ⟨"t.c", 0, 0, 0⟩

/-- The local pointer `p` (slot 0), read. -/
def readP : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local "p")) intPtrTy .lvalue pos0) false false []) intPtrTy .rvalue pos0

def ctxP : Lower.ECtx := { T := Target.x86_64_linux, P := default, slotOf := fun x => if x = "p" then some 0 else none }

/-- The value of `nullToPointer` of an expression, as the lowering gives it. -/
def nullOf (e : Ast.Expr) : Option String :=
  match ((Lower.rvalue ctxP (.mk (.conv .nullToPointer e false false []) intPtrTy .rvalue pos0)).run {}) with
  | .ok (some ⟨.ptr, .null⟩, _) => some "null"
  | .ok (some ⟨.ptr, .temp x⟩, _) => some s!"temp {x.idx}"
  | _ => none

-- A pointer operand of `nullToPointer` is kept, as `C.Conv.nullPtr` keeps
-- it (not replaced by the null pointer); an integer operand gives null.
#guard nullOf readP == some "temp 0"
#guard nullOf (.mk (.intConst 0) (.mk (.int .int) {} none) .rvalue pos0) == some "null"

/-! ### `void` expressions have no value (`Typed`)

A `void` `?:` and a `void` comma lower to no result, and a null pointer
constant of no result to null; the C semantics gives `?:` and `,` the
value of the chosen operand (`C.Red.valR`), and keeps a pointer through
`nullToPointer` (`C.Conv.nullPtr`). So `Typed` admits a `void` `?:` only
with `void` operands (C17 6.5.15p3), a `void` comma only with a `void`
right operand (6.5.17p2), and a null pointer constant only of a value
(6.3.2.3p3, 6.3.2.2p1). -/

/-- `void`. -/
def voidTy : Ast.QualType := .mk .void {} none

/-- A function whose only object is the pointer `p`. -/
def ctxPv : Frontend.Typed.Ctx :=
  { P := default, vars := [{ name := "p", type := intPtrTy, align := 8, loc := pos0 }] }

/-- `(void)p`. -/
def voidP : Ast.Expr := .mk (.conv .toVoid readP false false []) voidTy .rvalue pos0

def condV (a b : Ast.Expr) : Ast.Expr := .mk (.cond readP a b) voidTy .rvalue pos0
def commaV (b : Ast.Expr) : Ast.Expr := .mk (.comma readP b) voidTy .rvalue pos0
def nullP (e : Ast.Expr) : Ast.Expr := .mk (.conv .nullToPointer e false false []) intPtrTy .rvalue pos0

def typed (e : Ast.Expr) : Bool := Frontend.Typed.expr ctxPv e

/-! String steps (the strings slice) and `Typed.initStep` (see there):
`char s[3] = "ok"` and `char s[2] = "ab"` (the null dropped) are typed;
for the steps refused below see `Typed.initStep` and `Slice.strArrOk`. -/

def chArr (n : Nat) (q : Ast.Quals := {}) : Ast.QualType := .mk (.array (.mk (.int .char) q none) (.fixed n)) {} none

theorem typed_string_step :
    (Frontend.Typed.initStep ctxPv (chArr 3) (.string #[] #[111, 107, 0] 3) = true ∧
      Frontend.Typed.initStep ctxPv (chArr 2) (.string #[] #[97, 98, 0] 2) = true) ∧
    (Frontend.Typed.initStep ctxPv (chArr 3) (.string #[] #[97, 0] 1) = false ∧
      Frontend.Typed.initStep ctxPv (chArr 2) (.string #[] #[97, 98, 99, 0] 2) = false ∧
      Frontend.Typed.initStep ctxPv (chArr 3) (.string #[] #[97, 0] 3) = false ∧
      Frontend.Typed.initStep ctxPv (chArr 2) (.string #[] #[97, 98, 0] 3) = false ∧
      Frontend.Typed.initStep ctxPv (chArr 3 { volatile := true }) (.string #[] #[97, 0] 2) = false) := by
  decide +kernel

/-- The bytes a string step stores before its zero fill: the copied
units, each in its width, little-endian (`Lower.strData`), and the sizes
of the stores of 23 bytes (`Lower.pieceLen`: 8, 8, 4, 2, 1). -/
theorem string_step_bytes :
    Lower.strData 2 #[0x1234, 0x7a, 0] 2 = [0x34, 0x12, 0x7a, 0] ∧
      [23, 15, 7, 3, 1].map Lower.pieceLen = [8, 8, 4, 2, 1] := by
  decide +kernel

-- Arrays initialised from string literals lower; an automatic volatile
-- one's string step is refused by `compInitStep` (`slice.volatile`, the
-- third volatile flip's N1; the object itself is admitted).
#guard (lowerSrc "int f(void) { char s[] = \"ok\"; char t[2] = \"ab\"; char u[8] = \"xy\"; return s[0] + t[1] + u[7]; }").toBool
#guard rejections "int f(void) { volatile char s[3] = \"ab\"; return 0; }" = ["slice.volatile"]
-- Rows of an array of arrays, through a member (the type itself in the
-- slice): refused by the string step's `rowsOnPath`, `slice.init`.
#guard rejections "struct R { char m[2][4]; }; int f(void) { struct R r = {{\"ab\", \"cd\"}}; return 0; }" = ["slice.init", "slice.init"]

-- `p ? p : p` at type `void`, alone or as a null pointer constant
-- (whose lowering, null, would differ from the C semantics' `p`), is
-- rejected, and so is `p ? (void)p : p`; `p ? (void)p : (void)p` is
-- accepted.
theorem typed_voidCond_operands :
    (typed (condV readP readP) = false ∧ typed (nullP (condV readP readP)) = false) ∧
    (typed (condV voidP readP) = false ∧ typed (condV readP voidP) = false) ∧
    (typed (condV voidP voidP) = true) := by decide

-- `(p, p)` at type `void` is rejected, and so is `p ? (p, p) : (void)p`
-- with that comma; `(p, (void)p)` is accepted.
theorem typed_voidComma_right :
    (typed (commaV readP) = false ∧ typed (condV (commaV readP) voidP) = false) ∧
    (typed (nullP (commaV readP)) = false ∧ typed (commaV voidP) = true) := by decide

-- A null pointer constant of a `void` expression is rejected; of a
-- pointer or of `0` it is accepted.
theorem typed_null_of_value :
    (typed (nullP voidP) = false ∧ typed (nullP (condV voidP voidP)) = false) ∧
    (typed (nullP readP) = true ∧ typed (nullP (.mk (.intConst 0) (.mk (.int .int) {} none) .rvalue pos0)) = true) := by
  decide

-- The frontend's `void` conditionals and commas are `Typed`.
#guard typedAfter "void g(void); void f(int c, int *p) { c ? g() : (void)p; c ? (void)0 : g(); (c, g()); }" id =
  some true

/-! ### The conversions of a compound assignment (`Typed.compoundConv`)

C17 6.5.16.2p3: `E1 op= E2` converts `E1` by the usual arithmetic
conversions (by the integer promotions for a shift) and the result as if
by assignment. A `toBool` conversion would make the C semantics compute
a truth value where the lowering converts by `convTo`. -/

/-- `int`. -/
def intTy : Ast.QualType := .mk (.int .int) {} none

/-- A function whose objects are the `int`s `x` and `y`. -/
def ctxXY : Frontend.Typed.Ctx :=
  { P := default, vars := [{ name := "x", type := intTy, align := 4, loc := pos0 },
                           { name := "y", type := intTy, align := 4, loc := pos0 }] }

/-- `x op= y`, with the conversion kinds `c₁` (to the computation type)
and `c₂` (back). -/
def compoundXY (op : Ast.ArithOp) (c₁ c₂ : Ast.ConvKind) : Ast.Expr :=
  .mk (.compoundAssign op (.signed 32) (.mk (.var (.local "x")) intTy .lvalue pos0)
    (.mk (.conv .lvalue (.mk (.var (.local "y")) intTy .lvalue pos0) false false []) intTy .rvalue pos0) intTy c₁ c₂ false)
    intTy .rvalue pos0

def compoundTyped (op : Ast.ArithOp) (c₁ c₂ : Ast.ConvKind) : Bool :=
  Frontend.Typed.expr ctxXY (compoundXY op c₁ c₂)

-- The frontend's compound assignments (`+=` by the usual arithmetic
-- conversions, `<<=` by the integer promotions, back as if by
-- assignment) are accepted; a `toBool` or pointer conversion, or a result
-- conversion other than assignment's, is rejected.
theorem typed_compound_conv :
    (compoundTyped .add .usualArith .assign = true ∧ compoundTyped .shl .intPromotion .assign = true) ∧
    (compoundTyped .add .toBool .assign = false ∧ compoundTyped .add .usualArith .toBool = false) ∧
    (compoundTyped .add .pointerToInt .assign = false ∧ compoundTyped .add .usualArith .cast = false) := by
  decide

-- The frontend's compound assignments are `Typed`.
#guard typedAfter "void f(int x, int y) { x += y; x <<= y; x %= y; }" id = some true


/-! ### `const` objects

A `const` object's block is read-only in the C semantics by its declared
type (`C.Block.ConstAt`), and its initialiser is an initialisation
(`Mem.Initialise`), which a `const` object admits. The lowering gives its
slot the object's type (`SlotDecl.type`, so that `AllocSlots` allocates
the same block) and lowers its initialiser to an `init`, not a `store`
(which would be undefined on a `const` object). -/

def cintTy : Ast.QualType := .mk (.int .int) { const := true } none

/-- `int f(void) { const int c = 1; int d; }`. -/
def constBody : Ast.FunctionBody :=
  { params := #[], locals := #[{ name := "c", type := cintTy, align := 4, loc := pos0 },
      { name := "d", type := intTy, align := 4, loc := pos0 }],
    body := .block #["c", "d"] #[.init "c" #[.store #[] (.mk (.intConst 1) intTy .rvalue pos0)]] }

def constFn : Ast.FunctionDecl :=
  { name := "f", symbol := "f", type := .mk intTy [] false true, linkage := .external, definition := .external,
    isInline := false, noreturn := false, body := some constBody, loc := pos0 }

/-- The stores and initialisations of a statement, in order. -/
def writes : Lc.Stmt → List Bool
  | .instr (.store ..) => [false]
  | .instr (.init ..) => [true]
  | .seq a b | .ite _ a b => writes a ++ writes b
  | .block b | .loop b | .scope _ b => writes b
  | _ => []

theorem lower_const_local :
    (match Lower.func Target.x86_64_linux (default : Ast.Program).view constFn constBody with
      | .ok fn => (fn.slots.map (C.constObj ·.type), writes fn.body)
      | .error _ => ([], [])) = ([true, false], [true]) := by
  decide +kernel

/-! ### A result that is a function pointer

Outside the slice (`Slice.checkFunType`) for now, but lowered: the
signature marks it (`Sig.fnRet`), so that a value the environment returns
is read as C reads a pointer to a function (`Cfg.OfAbi.fnPtr`). A pointer
to an object is lowered unmarked. -/

def retPtrFn (pointee : Ast.QualType) : Ast.FunctionDecl :=
  { constFn with name := "h", symbol := "h", type := .mk (.mk (.pointer pointee) {} none) [] false true }

def nullBody : Ast.FunctionBody := { params := #[], locals := #[], body := .null }

def lowers (f : Ast.FunctionDecl) : Option Bool :=
  match Lower.func Target.x86_64_linux (default : Ast.Program).view f nullBody with
  | .ok fn => some fn.sig.fnRet
  | .error _ => none

theorem lower_fnptr_ret :
    (lowers (retPtrFn (.mk (.function (.mk intTy [] false true)) {} none)), lowers (retPtrFn intTy)) =
      (some true, some false) := by
  decide +kernel

/-! ### Builtins (milestone 4)

The byte swaps and bit counts are in the slice, each lowered to one `set`
of a tree of `unsigned long` operations (`Compile.BitOps`); so is
`__builtin_unreachable`, lowered to no code (C's node has no step: it is
undefined); `__builtin_trap`, lowered to `trap`; and the overflow-checking
builtins, lowered to `set`s of two-word `unsigned long` arithmetic (eleven
for `__builtin_add_overflow` and `__builtin_sub_overflow`, fifteen for
`__builtin_mul_overflow`) and the store (`Compile.Overflow`); and
`__builtin_memcpy` of a constant size from 0 to 4096 (`Slice.memcpyLen?`:
an integer literal, possibly converted, or `sizeof`), whose value is
discarded, lowered to one `copy`.
`__builtin_expect`, `__builtin_constant_p` and offsetof are elaborated
away by the frontend. The other builtins (the varargs and floating ones)
are rejected. -/

#guard bodyTags "int f(unsigned x) { return __builtin_popcount(x); }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) false char", "set conv", "ret value", "end"]
#guard bodyTags "void f(int x) { if (x) __builtin_unreachable(); }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char", "ite", "else", "fi", "end"]
#guard rejections "unsigned long f(unsigned x, unsigned long y) { return __builtin_popcountl(y) +
  __builtin_clz(x) + __builtin_ctzll(y) + __builtin_bswap32(x) + __builtin_bswap16(x) + __builtin_bswap64(y); }" = []
#guard rejections "int f(int x) { return __builtin_expect(x, 1) + __builtin_constant_p(x) +
  __builtin_offsetof(struct { int a; int b; }, b); }" = []
#guard rejections "void f(void) { __builtin_trap(); }" = []
#guard bodyTags "void f(int x) { if (x) __builtin_trap(); }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char", "ite", "trap", "else", "fi", "end"]
-- `__builtin_memcpy`: a literal size (`int`, converted to `size_t`), an
-- `unsigned long` literal and `sizeof` are accepted, each lowered to one
-- `copy`; a size that is not a constant, or above 4096, is rejected, as is
-- a destination that is not converted from a pointer of the slice.
#guard rejections "void f(char *p, char *q) { __builtin_memcpy(p, q, 1); }" = []
#guard bodyTags "void f(char *p, char *q) { __builtin_memcpy(p, q, 13); }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.ptr char", "load VerifiedCC.IR.Sty.ptr char", "copy 13", "end"]
#guard (bodyTags "void f(int *p, long *q) { __builtin_memcpy(p, q, 0); __builtin_memcpy(p, q, 4096UL);
  __builtin_memcpy(q, p, sizeof *q); }" "f").filter (·.startsWith "copy") = ["copy 0", "copy 4096", "copy 8"]
#guard rejections "void f(char *p, char *q, unsigned long n) { __builtin_memcpy(p, q, n); }" = ["slice.expr"]
#guard rejections "void f(char *p, char *q) { __builtin_memcpy(p, q, 4097); }" = ["slice.expr"]
#guard rejections "void f(char *p, char *q) { __builtin_memcpy(p, q, 4096 + 1); }" = ["slice.expr"]
-- The pattern is on the operand as the frontend gives it: an in-range
-- constant expression is refused too, while an enumeration constant, which
-- the frontend gives as an integer constant, is accepted.
#guard rejections "void f(char *p, char *q) { __builtin_memcpy(p, q, 1 + 1); }" = ["slice.expr"]
#guard rejections "void f(char *p, char *q) { __builtin_memcpy(p, q, _Alignof(int)); }" = ["slice.expr"]
#guard rejections "void f(char *p, char *q) { __builtin_memcpy(p, q, (unsigned)4); }" = ["slice.expr"]
#guard (bodyTags "enum { N = 4 }; void f(char *p, char *q) { __builtin_memcpy(p, q, N); }" "f").filter
  (·.startsWith "copy") = ["copy 4"]
#guard (bodyTags "void f(char *p, char *q) { for (__builtin_memcpy(p, q, 5); 0;) ; }" "f").filter
  (·.startsWith "copy") = ["copy 5"]
#guard rejections "void f(char *p, char *q) { __builtin_memcpy(p, q, -1); }" = ["slice.expr"]
-- A structure assignment's copy carries the structure's padding offsets
-- (`Compile.aggPad`), which the copy zeroes; `__builtin_memcpy`'s none.
#guard (bodyTags "struct s { char c; int a; } x, y; void f(void) { x = y; }" "f").filter
  (·.startsWith "copy") = ["copy 8 pad [1, 2, 3]"]
#guard (bodyTags "struct s { char c; int a; }; void f(struct s *p) { *p = *p; }" "f").filter
  (·.startsWith "copy") = ["copy 8 pad [1, 2, 3]"]
#guard (bodyTags "struct s { double d; unsigned char a[4081]; } x, y; void f(void) { x = y; }" "f").filter
  (·.startsWith "copy") = ["copy 4096 pad [4089, 4090, 4091, 4092, 4093, 4094, 4095]"]
#guard rejections "struct s { double d; unsigned char a[4081]; } x, y; void f(void) { x = y; }" = []
#guard (rejections "void f(void *p, char *q) { __builtin_memcpy(p, q, 1); }").contains "slice.expr"
-- A `void *` source is converted to `const void *`, and accepted.
#guard (bodyTags "void f(char *p, void *q) { __builtin_memcpy(p, q, 1); }" "f").filter
  (·.startsWith "copy") = ["copy 1"]
-- Its value (of type `void *`) is admitted only where it is discarded: as
-- a statement, the third clause of a `for`, the operand of a cast to
-- `void`, or the left operand of a comma. A use of it is rejected.
#guard (bodyTags "void f(char *p, char *q, int n) { (void)__builtin_memcpy(p, q, 2);
  (__builtin_memcpy(p, q, 3), n); for (; n; __builtin_memcpy(p, q, 4)) n--; }" "f").filter
  (·.startsWith "copy") = ["copy 2", "copy 3", "copy 4"]
#guard rejections "void f(char *p, char *q) { if (__builtin_memcpy(p, q, 4)) ; }" = ["slice.expr"]
#guard rejections "void f(char *p, char *q) { __builtin_memcpy(p, __builtin_memcpy(p, q, 4), 4); }" =
  ["slice.expr"]
#guard rejections "char *f(char *p, char *q) { return __builtin_memcpy(p, q, 4); }" = ["slice.expr"]
-- A comma whose right operand is the copy, its value compared here.
#guard rejections "void f(char *p, char *q, int n) { n = (n, __builtin_memcpy(p, q, 4)) != 0; }" =
  ["slice.expr"]
-- Also when the comma's own value is discarded (C17 6.8.3p2): the rule is on the copy's
-- immediate position (`Slice.checkExpr` passes `discarded` to a comma's
-- left operand only).
#guard rejections "void f(char *p, char *q) { (0, __builtin_memcpy(p, q, 4)); }" = ["slice.expr"]
#guard rejections "int f(int a, int b) { int r; return __builtin_add_overflow(a, b, &r); }" = []
#guard bodyTags "int f(int a, int b) { int r; return __builtin_add_overflow(a, b, &r); }" "f" =
  ["scope [2]", "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char",
   "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char", "set conv", "set VerifiedCC.IR.IntBin.sub", "set conv",
   "set VerifiedCC.IR.IntBin.sub", "set VerifiedCC.IR.IntBin.add", "set conv", "set VerifiedCC.IR.IntBin.add",
   "set conv", "set conv", "set VerifiedCC.IR.IntBin.sub", "set conv",
   "store VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true", "set conv", "ret value", "end"]
#guard rejections "int f(long a, unsigned char b) { short r; return __builtin_sub_overflow(a, b, &r); }" = []
#guard (lowerSrc "int f(int a, int b) { int r; return __builtin_mul_overflow(a, b, &r); }").toBool
#guard (lowerSrc "int f(unsigned long a, long b) { unsigned char r; return __builtin_mul_overflow(a, b, &r); }").toBool
-- A multiplication's fifteen `set`s, then its store (and the result's conversion).
#guard ((bodyTags "int f(int a, int b) { int r; return __builtin_mul_overflow(a, b, &r); }" "f").filter
  (·.startsWith "set")).length = 16
#guard (bodyTags "int f(int a, int b) { int r; return __builtin_mul_overflow(a, b, &r); }" "f").contains
  "store VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true"
#guard (rejections "int f(double x) { return __builtin_fabs(x) > 1; }").contains "slice.expr"

/-- `unsigned int`. -/
def uintTy : Ast.QualType := .mk (.int .uint) {} none

def bi (b : Ast.Builtin) (args : Array Ast.Expr) (q : Ast.QualType) : Ast.Expr := .mk (.builtin b args "" false) q .rvalue pos0

/-- `int`. -/
def intT : Ast.QualType := .mk (.int .int) {} none

def uZero : Ast.Expr := .mk (.intConst 0) uintTy .rvalue pos0
def iZero : Ast.Expr := .mk (.intConst 0) intT .rvalue pos0

-- A byte swap or bit count of an unsigned operand of its width, of the
-- operand's type (a byte swap) or `int` (a count), and
-- `__builtin_unreachable()` and `__builtin_trap()` of type `void`, are
-- `Typed`; a signed operand, another width or result type (`int` for
-- `__builtin_trap()`), and the other builtins are not.
theorem typed_bit_builtins :
    ((typed (bi (.popcount 32) #[uZero] intT), typed (bi (.bswap 32) #[uZero] uintTy),
        (typed (bi .unreachable #[] voidTy))) = (true, true, true)) ∧
    ((typed (bi (.popcount 64) #[uZero] intT), typed (bi (.clz 32) #[iZero] intT),
        (typed (bi (.bswap 32) #[uZero] intT))) = (false, false, false)) ∧
    ((typed (bi (.ctz 32) #[uZero] uintTy), typed (bi (.bswap 16) #[uZero] uintTy),
        (typed (bi .trap #[] intT))) = (false, false, false)) ∧
    (typed (bi .trap #[] voidTy) = true) := by
  decide

/-- `_Bool`. -/
def boolT : Ast.QualType := .mk (.int .bool) {} none

-- An overflow-checking addition, subtraction or multiplication of two
-- integers into `*p`, `p` a pointer to `int`, of type `_Bool`, is
-- `Typed`; another result type, or an integer for `p`, is not.
theorem typed_overflow_builtins :
    ((typed (bi (.overflow .add) #[iZero, uZero, readP] boolT), (typed (bi (.overflow .sub) #[uZero, iZero, readP] boolT)),
        (typed (bi (.overflow .mul) #[iZero, iZero, readP] boolT))) = (true, true, true)) ∧
    ((typed (bi (.overflow .mul) #[iZero, iZero, readP] intT), typed (bi (.overflow .add) #[iZero, iZero, readP] intT),
        (typed (bi (.overflow .add) #[iZero, iZero, iZero] boolT))) = (false, false, false)) := by
  decide

/-- `_Bool *` and `volatile int *`. -/
def boolPtrTy : Ast.QualType := .mk (.pointer boolT) {} none
def vintPtrTy : Ast.QualType := .mk (.pointer (.mk (.int .int) { volatile := true } none)) {} none

/-- A function whose objects are `p` (`int *`), `bp` (`_Bool *`) and `vp`
(`volatile int *`). -/
def ctxOvf : Frontend.Typed.Ctx :=
  { P := default, vars := [{ name := "p", type := intPtrTy, align := 8, loc := pos0 },
    { name := "bp", type := boolPtrTy, align := 8, loc := pos0 },
    { name := "vp", type := vintPtrTy, align := 8, loc := pos0 }] }

/-- The value of the pointer `x` of type `t`. -/
def readQ (x : String) (t : Ast.QualType) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue pos0) false false []) t .rvalue pos0

-- The object of an overflow-checking builtin is of an unqualified
-- integer type of the slice other than `_Bool`: `int *` is `Typed`, but
-- `_Bool *` (which GCC also refuses) and `volatile int *` (which GCC
-- accepts, but whose store would be a volatile access) are not.
theorem typed_overflow_targets :
    ((Frontend.Typed.expr ctxOvf (bi (.overflow .add) #[iZero, iZero, readQ "p" intPtrTy] boolT)),
      (Frontend.Typed.expr ctxOvf (bi (.overflow .add) #[iZero, iZero, readQ "bp" boolPtrTy] boolT)),
      (Frontend.Typed.expr ctxOvf (bi (.overflow .sub) #[iZero, iZero, readQ "vp" vintPtrTy] boolT))) =
      (true, false, false) := by
  decide

/-! ### `__builtin_trap()`

The lowering gives the statement `trap` (`Lc.Stmt.trap`, which the
linearisation ends its block with and the emission compiles to `ud2`). -/

/-- `void f(void) { __builtin_trap(); }`. -/
def trapBody : Ast.FunctionBody :=
  { params := #[], locals := #[], body := .block #[] #[.expr (bi .trap #[] voidTy)] }

def trapFn : Ast.FunctionDecl :=
  { name := "f", symbol := "f", type := .mk voidTy [] false true, linkage := .external, definition := .external,
    isInline := false, noreturn := false, body := some trapBody, loc := pos0 }

theorem lower_trap :
    (match Lower.func Target.x86_64_linux (default : Ast.Program).view trapFn trapBody with
      | .ok fn => (tags fn.body).contains "trap"
      | .error _ => false) = true := by
  decide +kernel

/-! ### The lowered byte swaps and bit counts

The value of the lowered tree (`Compile.BitOps.bitExpr?`) of a constant
operand, at each builtin and width. -/

def X0 : Cfg.Ctx := { sym := fun _ => none, slot := fun _ => none }

def bitVal (b : Ast.Builtin) {w : Bits} (x : BitVec w.n) : Option Int :=
  match BitOps.bitExpr? b (Expr.const (w := w) (s := false) x) with
  | some r => IR.asInt (r.2.eval X0 Cfg.Temps.init)
  | none => none

def bitVals : List (Option Int) :=
  [bitVal (.clz 32) (w := .b32) 1, bitVal (.clz 32) (w := .b32) 0x12345678, bitVal (.clz 64) (w := .b64) 1,
    (bitVal (.ctz 32) (w := .b32) 8), (bitVal (.ctz 64) (w := .b64) (2 ^ 63)), (bitVal (.ctz 32) (w := .b32) 1),
    (bitVal (.popcount 32) (w := .b32) 0x12345678), (bitVal (.popcount 64) (w := .b64) (2 ^ 64 - 1)),
    (bitVal (.bswap 16) (w := .b16) 0x1234), (bitVal (.bswap 32) (w := .b32) 0x12345678),
    (bitVal (.bswap 64) (w := .b64) 0x0102030405060708)]

theorem lower_bit_values :
    bitVals = [some 31, some 3, some 63, some 3, some 63, some 0, some 13, some 64, some 0x3412, some 0x78563412,
      some 0x0807060504030201] := by
  decide +kernel

/-! ### The lowered overflow-checking builtins

The stored value and the result of the lowered `set`s
(`Compile.Overflow.sets`) on constant operands, run in turn from
temporary 0: at each width and signedness of the object, across the
64-bit cases that need the high word. -/

/-- Run `x := e` for each `⟨t, e⟩`, into the temporaries from `n`. -/
def runSets : Nat → List AExpr → Cfg.Temps → Option Cfg.Temps
  | _, [], ρ => some ρ
  | n, ⟨t, e⟩ :: es, ρ => (e.eval X0 ρ).bind fun v => runSets (n + 1) es (ρ.set ⟨t, ⟨n⟩⟩ v)

/-- The stored value and the result of `o` on `x` and `y` into `.int wk sk`. -/
def ovfRun (o : Ast.OverflowOp) {wa : Bits} (sa : Bool) (x : BitVec wa.n) {wb : Bits} (sb : Bool) (y : BitVec wb.n)
    (wk : Bits) (sk : Bool) : Option (Int × Int) :=
  match Overflow.sets o (Expr.const (s := sa) x) (Expr.const (s := sb) y) wk sk 0 with
  | some es => match runSets 0 es Cfg.Temps.init with
    | some ρ => match ρ ⟨.int wk sk, ⟨Overflow.rkOff o⟩⟩, ρ ⟨.int .b8 false, ⟨Overflow.rkOff o + 3⟩⟩ with
      | .int r, .int f => some (r, f)
      | _, _ => none
    | none => none
  | none => none

theorem lower_ovf_values :
    [ovfRun .add (wa := .b32) true 0x7fffffff (wb := .b32) true 1 .b32 true,
      ovfRun .add (wa := .b32) true 5 (wb := .b32) true 1 .b32 true,
      ovfRun .sub (wa := .b32) false 0 (wb := .b32) false 1 .b32 false,
      ovfRun .sub (wa := .b32) true 1 (wb := .b32) true 2 .b32 false,
      ovfRun .add (wa := .b64) false (2 ^ 64 - 1) (wb := .b64) false (2 ^ 64 - 1) .b64 false,
      ovfRun .add (wa := .b64) false (2 ^ 64 - 1) (wb := .b64) true (2 ^ 64 - 1) .b64 false,
      ovfRun .add (wa := .b64) false (2 ^ 64 - 1) (wb := .b64) true (2 ^ 63) .b64 true,
      ovfRun .add (wa := .b64) false (2 ^ 64 - 1) (wb := .b32) false 0 .b64 true,
      ovfRun .sub (wa := .b64) true (2 ^ 63) (wb := .b64) false (2 ^ 64 - 1) .b64 false,
      ovfRun .sub (wa := .b64) true (2 ^ 63) (wb := .b64) true (2 ^ 63) .b64 false,
      ovfRun .sub (wa := .b64) true 1 (wb := .b64) false (2 ^ 64 - 1) .b64 true,
      ovfRun .add (wa := .b32) true 32767 (wb := .b32) true 1 .b16 true,
      ovfRun .add (wa := .b32) true 250 (wb := .b32) true 6 .b8 false,
      ovfRun .sub (wa := .b32) true 255 (wb := .b32) true 0 .b8 false] =
    [some (-2147483648, 1), some (6, 0), some (4294967295, 1), some (4294967295, 1),
      some (2 ^ 64 - 2, 1), some (2 ^ 64 - 2, 0), some (2 ^ 63 - 1, 0), some (-1, 1),
      some (2 ^ 63 + 1, 1), some (0, 0), some (2, 1), some (-32768, 1), some (0, 1), some (255, 0)] := by
  decide +kernel

/-- The lowered multiplication run on constants: at the 32-bit edges, a
full 128-bit product of two `unsigned long` maxima (whose high word is
nonzero but whose low word fits), products with each operand negative,
and an exact product that fits only an unsigned type. -/
theorem lower_ovf_mul_values :
    [ovfRun .mul (wa := .b32) true 65536 (wb := .b32) true 65536 .b32 true,
      ovfRun .mul (wa := .b32) true 46341 (wb := .b32) true 46340 .b32 true,
      ovfRun .mul (wa := .b32) true 0xffffffff (wb := .b32) true 0x80000000 .b32 true,
      ovfRun .mul (wa := .b64) false (2 ^ 64 - 1) (wb := .b64) false (2 ^ 64 - 1) .b64 false,
      ovfRun .mul (wa := .b64) true (2 ^ 63) (wb := .b64) true (2 ^ 64 - 1) .b64 true,
      ovfRun .mul (wa := .b64) true (2 ^ 63) (wb := .b64) true (2 ^ 64 - 1) .b64 false,
      ovfRun .mul (wa := .b64) false (2 ^ 64 - 1) (wb := .b64) true (2 ^ 64 - 1) .b64 true,
      ovfRun .mul (wa := .b64) false (2 ^ 32) (wb := .b64) false (2 ^ 32) .b64 false,
      ovfRun .mul (wa := .b64) false (2 ^ 32 - 1) (wb := .b64) false (2 ^ 32 + 1) .b64 false,
      ovfRun .mul (wa := .b64) true (2 ^ 64 - 2 ^ 31) (wb := .b64) true (2 ^ 32) .b64 true,
      ovfRun .mul (wa := .b32) true (2 ^ 32 - 3) (wb := .b32) true 5 .b32 false,
      ovfRun .mul (wa := .b64) true (2 ^ 63) (wb := .b64) true (2 ^ 63) .b64 false,
      ovfRun .mul (wa := .b64) true (2 ^ 64 - 1) (wb := .b64) true (2 ^ 64 - 1) .b64 false,
      ovfRun .mul (wa := .b32) true 200 (wb := .b32) true 2 .b8 false] =
    [some (0, 1), some (2147441940, 0), some (-2147483648, 1), some (1, 1),
      some (-2 ^ 63, 1), some (2 ^ 63, 0), some (1, 1), some (0, 1),
      some (2 ^ 64 - 1, 0), some (-2 ^ 63, 0), some (2 ^ 32 - 15, 1), some (0, 1),
      some (1, 0), some (144, 1)] := by
  decide +kernel

/-! ### Loops, `break` and `continue` (`Typed`)

The condition of `do` and of `for` is scalar (C17 6.8.5p2), and a `for`
may omit it; the step of a `for` is a typed expression of any type, and
the bodies are typed. `break` and `continue` are inside a loop (6.8.6.2p1,
6.8.6.3p1; the frontend rejects them elsewhere, and `Typed.jumps` checks
it, for the proofs: `Cont.breakOut` and `Cont.continueAt` find the loop,
and `Lower.stmt` its exit). -/

def stmtOk (s : Ast.Stmt) : Bool := Frontend.Typed.stmt ctxPv intTy s

theorem typed_loop_conds :
    (stmtOk (.doWhile .null readP), stmtOk (.doWhile .null voidP)) = (true, false) ∧
    (stmtOk (.for (some readP) (some voidP) .null .none), stmtOk (.for (some voidP) none .null .none),
      stmtOk (.for none none .null .none)) = (true, false, true) := by
  decide +kernel

theorem typed_loop_parts :
    (stmtOk (.doWhile (.expr (nullP voidP)) readP), stmtOk (.doWhile .null (nullP voidP)),
      stmtOk (.for (some (nullP voidP)) none .null .none),
      stmtOk (.for none (some (nullP voidP)) .null .none), stmtOk (.for none none (.expr (nullP voidP)) .none)) =
      (false, false, false, false, false) := by
  decide +kernel

/-- `stmtOk` with `floats`, the arms `Typed.check` uses. -/
def stmtOkF (s : Ast.Stmt) : Bool := Frontend.Typed.stmt ctxPv intTy s true

/-- `1.0`, a floating condition (C17 6.2.5p21, 6.8.5p2). -/
def oneF : Ast.Expr := .mk (.floatConst (.binary64 0x3FF0000000000000)) (.mk (.float .double) {} none) .rvalue pos0

theorem typed_loop_conds_flt :
    (stmtOkF (.doWhile .null readP), stmtOkF (.doWhile .null oneF), stmtOkF (.doWhile .null voidP)) =
      (true, true, false) ∧
    (stmtOkF (.for (some readP) (some voidP) .null .none), stmtOkF (.for (some oneF) none .null .none),
      stmtOkF (.for (some voidP) none .null .none), stmtOkF (.for none none .null .none)) =
      (true, true, false, true) := by
  decide +kernel

theorem typed_loop_parts_flt :
    (stmtOkF (.doWhile (.expr (nullP voidP)) readP), stmtOkF (.doWhile .null (nullP voidP)),
      stmtOkF (.for (some (nullP voidP)) none .null .none),
      stmtOkF (.for none (some (nullP voidP)) .null .none), stmtOkF (.for none none (.expr (nullP voidP)) .none)) =
      (false, false, false, false, false) ∧
    -- A floating body and step are typed with floats too.
    (stmtOkF (.doWhile (.expr oneF) readP), stmtOkF (.for none (some oneF) .null .none),
      stmtOkF (.for none none (.expr oneF) .none)) = (true, true, true) := by
  decide +kernel

theorem typed_jumps :
    (Frontend.Typed.jumps false false .break, Frontend.Typed.jumps false false .continue,
      Frontend.Typed.jumps false false (.block #[] #[.null, .break]),
      Frontend.Typed.jumps false false (.ite readP .null .continue)) = (false, false, false, false) ∧
    (Frontend.Typed.jumps false false (.for none none (.block #[] #[.break, .continue]) .none),
      Frontend.Typed.jumps false false (.doWhile (.ite readP .break .continue) readP),
      Frontend.Typed.jumps false false (.while readP .break)) = (true, true, true) ∧
    -- `break` leaves a `switch`, but `continue` needs a loop around it.
    (Frontend.Typed.jumps false false (.switch readP (.default .break)),
      Frontend.Typed.jumps false false (.switch readP (.case 1 1 .continue)),
      Frontend.Typed.jumps false false (.while readP (.switch readP (.default .continue))),
      Frontend.Typed.jumps true true (.switch readP (.block #[] #[.case 1 1 .break, .continue]))) =
      (true, false, true, true) := by
  decide

/-- `0`, an `int` constant: a condition that uses no object. -/
def zeroC : Ast.Expr :=
  .mk (.intConst 0) (.mk (.int .int) {} none) .rvalue pos0

/-- `0L`, a `long` constant. -/
def zeroL : Ast.Expr :=
  .mk (.intConst 0) (.mk (.int .long) {} none) .rvalue pos0

/-- A `switch` (C17 6.8.4.2) is typed when its controlling expression
has an integer type (not a pointer, 6.8.4.2p1), its body is typed, and
each of its `case` values is a value of that type (`constOk`; those of a
nested `switch` are that one's). Both endpoints of a GNU range are
checked: one below `INT_MIN` is refused though the other is in range.
A `case` of a nested `long` switch is that switch's, so a value that fits
`long` but not the outer `int` is accepted there, and refused directly
in the outer one; and the other way round, an inner `int` switch's case
is checked against `int` inside an outer `long` one. These are
constructed ASTs: the frontend converts case constants to the promoted
controlling type before `Typed.stmt` sees them (docs/C-SEMANTICS.md),
so in C source `case 2147483648L` of an `int` switch is accepted, as
`INT_MIN`; a value out of range here is one left unconverted. -/
theorem typed_switch :
    (stmtOk (.switch zeroC (.case 1 1 .null)), stmtOk (.switch readP (.default .null)),
      stmtOk (.switch zeroC (.case (-2147483648) 2147483647 .null)),
      stmtOk (.switch zeroC (.case 1 2147483648 .null)), stmtOk (.switch zeroC (.default (.expr voidP))),
      stmtOk (.switch zeroC (.switch zeroC (.case 1 1 .null)))) =
      (true, false, true, false, true, true) ∧
    stmtOk (.switch zeroC (.default (.expr (nullP voidP)))) = false ∧
    (stmtOk (.switch zeroC (.case (-2147483649) 0 .null)),
      stmtOk (.switch zeroC (.switch zeroL (.case 2147483648 2147483648 .null))),
      stmtOk (.switch zeroC (.block #[] #[.switch zeroL (.case 4294967296 4294967296 .null),
        .case 2147483648 2147483648 .null])),
      stmtOk (.switch zeroL (.switch zeroC (.case 2147483648 2147483648 .null)))) =
      (false, true, false, false) := by
  decide +kernel

/-- A bit-field width type (`IntKind.bits`, the frontend's type of a
bit-field member read) is no operand type of a byte swap or bit count,
even at a width the builtin takes: it is no slice type
(`Slice.intKindOk`). -/
theorem typed_bit_operand_bits :
    Frontend.Typed.bitOperandOk 32 (some (.int (.bits false 32))) = false := by
  decide

/-- The labels of the statements outside the slice are none, also of the
jump a `vlaExit` wraps (`C.seek` does not enter it). -/
theorem typed_labels_vlaExit :
    Frontend.Typed.labelNames (.vlaExit #[] (.label "L" .null)) = [] := by
  decide

/-- The labels of a function body are distinct and every `goto` names
one of them, wherever the label is (`Typed.labelsOk`); the statement of
a label is typed (`Typed.stmt`). -/
theorem typed_labels :
    (Frontend.Typed.labelsOk (.block #[] #[.goto "L", .label "L" .null]),
      Frontend.Typed.labelsOk (.goto "L"),
      Frontend.Typed.labelsOk (.block #[] #[.label "L" .null, .label "L" .null]),
      Frontend.Typed.labelsOk (.block #[] #[.while readP (.label "L" .null), .goto "L"])) =
      (true, false, false, true) ∧
    (stmtOk (.label "L" .null), stmtOk (.label "L" (.expr (nullP voidP))), stmtOk (.goto "L")) =
      (true, false, true) := by
  decide +kernel

/-- The condition, the step and the body of a loop are scoped
(`Typed.stmtScoped`), also the body alone of a `do` loop with a
constant condition. -/
theorem typed_loop_scoped :
    (Frontend.Typed.stmtScoped [] (.doWhile .null readP), Frontend.Typed.stmtScoped [] (.for (some readP) none .null .none),
      Frontend.Typed.stmtScoped [] (.for none (some readP) .null .none),
      Frontend.Typed.stmtScoped [] (.for none none (.expr readP) .none),
      Frontend.Typed.stmtScoped [] (.doWhile (.expr readP) zeroC),
      Frontend.Typed.stmtScoped [] (.doWhile .null zeroC),
      Frontend.Typed.stmtScoped ["p"] (.for (some readP) (some readP) (.doWhile (.expr readP) readP) .none)) =
      (false, false, false, false, false, true, true) := by
  decide +kernel

/-- `int f(void) { body }`. -/
def jumpBody (body : Ast.Stmt) : Ast.FunctionBody := { params := #[], locals := #[], body }

theorem typed_func_jumps :
    (Frontend.Typed.func Target.x86_64_linux default constFn (jumpBody (.block #[] #[.break])),
      Frontend.Typed.func Target.x86_64_linux default constFn (jumpBody (.for none none (.block #[] #[.break]) .none))) =
      (false, true) := by
  decide +kernel

/-! ### The unit's declarations

`Lower.unit` keeps a declared function only if the unit uses it (as
`unitRefs`): an unused prototype from a header is no part of the unit's
interface. -/

/-- The prototype `int name(void);`. -/
def protoFn (name : String) : Ast.FunctionDecl :=
  { name, symbol := name, type := .mk intTy [] false true, linkage := .external, definition := .external,
    isInline := false, noreturn := false, body := none, loc := pos0 }

/-- `int unused(void); int used(void); void *p = (void *)&used;`, built
directly (the frontend's run does not reduce in the kernel). -/
def usedPtr : Ast.GlobalVar :=
  { name := "p", symbol := "p", type := .mk (.pointer intTy) {} none, linkage := .external,
    status := .definition, threadLocal := false, align := 8,
    init := some (Ast.GlobalInit.mk default #[.addr "used" 0] none 0), loc := pos0 }

def declsProg : Ast.Program :=
  { target := "x86_64-linux", composites := #[], enums := #[], strings := #[],
    functions := #[protoFn "unused", protoFn "used"], globals := #[usedPtr] }

theorem lower_unused_decl :
    (match Lower.unit Target.x86_64_linux declsProg with
      | .ok u => u.decls.map (·.name.name)
      | .error _ => ["error"]) = ["used"] := by
  decide

/-! ### `const` declarations

A declaration of a `const` object is read-only in the lowered unit (so
that a foreign definition in `.rodata` satisfies it), as a `const`
definition the frontend places read-only is; a declaration that is not
`const`, and an ordinary (not common) tentative `const` definition the
frontend does not flag,
keep the frontend's flag. -/

def constDecl (status : Ast.DefStatus) (ty : Ast.QualType) : Ast.GlobalVar :=
  { name := "y", symbol := "y", type := ty, linkage := .external, status, threadLocal := false, align := 4,
    loc := pos0 }

theorem lower_const_decl :
    ((Lower.global Target.x86_64_linux #[] #[] (constDecl .declaration cintTy)).toOption.map (·.readOnly),
      (Lower.global Target.x86_64_linux #[] #[] (constDecl .declaration intTy)).toOption.map (·.readOnly),
      (Lower.global Target.x86_64_linux #[] #[] (constDecl .tentative cintTy)).toOption.map (·.readOnly)) =
      (some true, some false, some false) := by
  decide

/-- Only a `const` object is read-only: the frontend's placement flag on a
definition whose type is not `const` (writable in C: no bit of it is `C.ConstAt`) is
ignored, so the object is not placed in `.rodata`; on a `const`
definition it is kept. -/
theorem lower_readonly_nonconst :
    ((Lower.global Target.x86_64_linux #[] #[] { constDecl .definition intTy with readOnly := true }).toOption.map
        (·.readOnly),
      (Lower.global Target.x86_64_linux #[] #[] { constDecl .definition cintTy with readOnly := true }).toOption.map
        (·.readOnly)) =
      (some false, some true) := by
  decide

/-- `struct { enum E e; }`, whose member's size `objSize` does not give,
so that `Compile.constCovered` cannot find a leaf for its bits, and
`struct { int i; }`, which it covers. -/
def enumStruct : Ast.Composite :=
  { tag := none, isUnion := false,
    members := #[{ name := some "e", type := .mk (.enum 0) {} none, offset := 0, align := 4 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }

def intStruct : Ast.Composite :=
  { tag := none, isUnion := false,
    members := #[{ name := some "i", type := intTy, offset := 0, align := 4 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }

/-- A `const` definition the frontend places read-only keeps the flag
only when `Compile.constCovered` finds every bit of it `const`: `const
struct { enum E e; }` is lowered writable, `const struct { int i; }`
read-only. -/
theorem lower_readonly_covered :
    ((Lower.global Target.x86_64_linux #[enumStruct] #[]
        { constDecl .definition (.mk (.composite 0) { const := true } none) with readOnly := true }).toOption.map
        (·.readOnly),
      (Lower.global Target.x86_64_linux #[intStruct] #[]
        { constDecl .definition (.mk (.composite 0) { const := true } none) with readOnly := true }).toOption.map
        (·.readOnly)) =
      (some false, some true) := by
  decide +kernel

/-- A common definition (`GlobalVar.isCommonDef`) of a `const` type is
refused (an error here; its code, `lower.const-common`, is checked by
`lower_const_common_ids`), whether
`Compile.constCovered` covers its type (`const int`) or not (`const
struct { enum E e; }`); an `int` common is lowered writable and marked
`common`. -/
theorem lower_const_common :
    ((Lower.global Target.x86_64_linux #[enumStruct] #[]
        { constDecl .tentative (.mk (.composite 0) { const := true } none) with readOnly := true, common := true }).toOption.map
        (fun g => (g.readOnly, g.common)),
      (Lower.global Target.x86_64_linux #[] #[] { constDecl .tentative cintTy with common := true }).toOption.map
        (fun g => (g.readOnly, g.common)),
      (Lower.global Target.x86_64_linux #[] #[] { constDecl .tentative intTy with common := true }).toOption.map
        (fun g => (g.readOnly, g.common))) =
      (none, none, some (false, true)) := by
  decide +kernel

/-- The outcome of lowering a global: its rejection identifiers, `["ok"]`
if it lowers, or `["internal"]` on an internal error. -/
def globalIds (cs : Array Ast.Composite) (g : Ast.GlobalVar) : List String :=
  match Lower.global Target.x86_64_linux cs #[] g with
  | .error (.rejected rs) => (rs.map (·.id)).toList
  | .error (.internal _ _) => ["internal"]
  | .ok _ => ["ok"]

/-- The `const` common refusal comes before the volatile and size checks,
so `lower.const-common` is the diagnostic for a `const volatile int`
common and for a `const enum E` common (to which `C.objSize`, the
lowering's size query, gives no size: a limitation of that query, as C17
6.7.2.2p4 gives an enumerated type a compatible integer type), as for
`const int`, `const int[2]`, `int *const` and `const struct { enum E e; }`
commons; a common of `const int *` (a pointer to `const`, itself not
`const`) or of `int` lowers. -/
theorem lower_const_common_ids :
    [globalIds #[] { constDecl .tentative (.mk (.int .int) { const := true, volatile := true } none) with common := true },
      globalIds #[] { constDecl .tentative (.mk (.enum 0) { const := true } none) with common := true },
      globalIds #[] { constDecl .tentative cintTy with common := true },
      globalIds #[] { constDecl .tentative (.mk (.array (.mk (.int .int) { const := true } none) (.fixed 2)) {} none) with
        common := true },
      globalIds #[] { constDecl .tentative (.mk (.pointer intTy) { const := true } none) with common := true },
      globalIds #[enumStruct] { constDecl .tentative (.mk (.composite 0) { const := true } none) with
        readOnly := true, common := true },
      globalIds #[] { constDecl .tentative (.mk (.pointer cintTy) {} none) with common := true },
      globalIds #[] { constDecl .tentative intTy with common := true }] =
      [["lower.const-common"], ["lower.const-common"], ["lower.const-common"], ["lower.const-common"],
        ["lower.const-common"], ["lower.const-common"], ["ok"], ["ok"]] := by
  decide +kernel

/-! ### Globals of positive size

`Typed` asks every global object to have a positive size (C17
6.7.6.2p1: an array's length is greater than zero, so `int a[0]` is a
constraint violation): the startup memory's blocks of the units' objects
then have positive sizes (`objPos_init`). -/

def arrTy (n : Nat) : Ast.QualType := .mk (.array intTy (.fixed n)) {} none

/-- A unit whose only declaration is `int a[n];`. -/
def arrGlobal (n : Nat) : Ast.GlobalVar where
  name := "a"
  symbol := "a"
  type := arrTy n
  linkage := .external
  status := .tentative
  threadLocal := false
  align := 4
  loc := pos0

def arrUnit (n : Nat) : Ast.Program := { (default : Ast.Program) with globals := #[arrGlobal n] }

theorem typed_global_size :
    (Frontend.Typed.check (arrUnit 0), Frontend.Typed.check (arrUnit 1)) = (false, true) := by
  decide

/-- A unit whose only declaration is the object `a`, declared (not
defined) with type `t`, and unused. -/
def declUnit (t : Ast.QualType) : Ast.Program :=
  { (default : Ast.Program) with globals := #[{ arrGlobal 0 with type := t, status := .declaration }] }

def ldoubleTy : Ast.QualType := .mk (.float .longDouble) {} none

/-- PR 21's first review: the size requirement is on the objects the unit
defines or uses (as `Lower.unit` keeps them), not on an unused
declaration, which gets no startup block and is not lowered: an unused
declaration of type `long double` or `int[]` (no `C.sizeOf`), or even
`int[0]`, is `Typed`; a definition of type `long double` is not. (The C
sources, through the frontend and `compileUnit`, are
`tests/intake/accept/unused-ldouble.c` and `unused-incomplete.c`, which
`Compile.PipelineTests` compiles.) -/
theorem typed_unused_decl_unsized :
    (Frontend.Typed.check (declUnit ldoubleTy), Frontend.Typed.check (declUnit (.mk (.array intTy .incomplete) {} none)),
      Frontend.Typed.check (declUnit (arrTy 0)),
      Frontend.Typed.check { (default : Ast.Program) with globals := #[{ arrGlobal 0 with type := ldoubleTy }] }) =
      (true, true, true, false) := by
  decide

-- From the frontend: `int a[0]` (if it elaborates) is not `Typed`, `int a[1]` is.
#guard (typedAfter "int a[0]; int f(void) { return 0; }" id).getD false = false
#guard typedAfter "int a[1]; int f(void) { return a[0]; }" id = some true

/-! Every global's alignment, declarations included and used or not, is a
positive power of two (`Bounds.alignPow2`, C17 6.2.8p4; PR 21's fourth
review moved it from `Typed`: it is a rejection, `bounds.align`, not
an internal error), so that the
startup block of an object the units only declare has an alignment every
declaration's divides (`C.InitBlock.objEnv`). The frontend never gives
alignment 3, so the unit is built by hand: a defined `int a[1]` of
alignment 2 and an unused declaration (no definition) of `int b[1]` of alignment
`al`. -/

def alignUnit (al : Nat) : Ast.Program :=
  { (default : Ast.Program) with
    globals := #[{ arrGlobal 1 with align := 2 },
      { arrGlobal 1 with name := "b", symbol := "b", status := .declaration, align := al }] }

theorem typed_align_pow2 :
    ((Frontend.Bounds.check (alignUnit 3)).map (·.id), (Frontend.Bounds.check (alignUnit 0)).map (·.id),
      (Frontend.Bounds.check (alignUnit 4)).map (·.id), (Frontend.Bounds.check (alignUnit 16)).map (·.id)) =
      (#["bounds.align"], #["bounds.align"], #[], #[]) := by
  decide +kernel

/-- The unused declaration of alignment 3 is `Typed` (a typing fact of
the frontend's `WellTyped` would not exclude it), and the intake rejects
it as a source restriction, not as an internal error (PR 21's fourth
review). -/
theorem align3_rejected_not_internal :
    (Frontend.Typed.check (alignUnit 3),
      match Compile.sourceCheck (alignUnit 3) with
      | .error (.rejected rs) => rs.toList.any (·.id == "bounds.align")
      | _ => false) = (true, true) := by
  decide +kernel

-- The frontend's units have power-of-two alignments.
#guard typedAfter "_Alignas(16) int a[1]; int f(void) { return a[0]; }" id = some true

/-! Integration J: a used foreign declaration is prototyped, or has no
parameter list and is not variadic (`int used();`, `Typed.check`); a
call through a source type without a prototype passes no argument
(`Slice.unprotoCallOk`), and the call's type the lowering uses,
`Slice.callType`, prototyped either way, is checked by `Typed.funTypeOk`; for
`Proof.Lower.decls_proto` and `Proof.Common.extSigOK_of_extCallOK`.
Dropping the prototype by hand from a declaration with a parameter makes
the unit not `Typed`. (A direct call without a prototype of a static
K&R definition of the unit is `Typed`, through `Slice.unprotoCallOk`.) -/

def unproto : Ast.FunType → Ast.FunType
  | .mk r ps v _ => .mk r ps v false

def unprotoDecls (p : Ast.Program) : Ast.Program :=
  { p with functions := p.functions.map fun f => if f.body.isNone then { f with type := unproto f.type } else f }

def unprotoCallE : Ast.Expr → Ast.Expr
  | .mk (.call fn args fty gen) ty c l => .mk (.call fn args (unproto fty) gen) ty c l
  | e => e

/-- `declsProg` with the declaration `name` unprototyped (`int name();`). -/
def declsUnproto (name : String) : Ast.Program :=
  { declsProg with functions := declsProg.functions.map fun f =>
      if f.name == name then { f with type := unproto f.type } else f }

/-- `declsProg` with the declaration `name` given one `int` parameter
and no prototype, as no declarator writes it (`int name(int)` without a
prototype). -/
def declsUnprotoParam (name : String) : Ast.Program :=
  { declsProg with functions := declsProg.functions.map fun f =>
      if f.name == name then { f with type := .mk intTy [intTy] false false } else f }

/-- `declsProg` with the declaration `name` given an ellipsis and no
prototype, no parameter list (a synthetic type no declarator writes). -/
def declsUnprotoVa (name : String) : Ast.Program :=
  { declsProg with functions := declsProg.functions.map fun f =>
      if f.name == name then { f with type := .mk intTy [] true false } else f }

/-- A used declaration is prototyped or has no parameter list and no
ellipsis (`Typed.checkAt`): `int used();` is accepted, and the synthetic
`int used(int)` without a prototype is not (unused, it is); the
ellipsis case is `typed_decl_unproto_va`'s. -/
theorem typed_decl_proto :
    (Frontend.Typed.check declsProg, Frontend.Typed.check (declsUnproto "used"),
      Frontend.Typed.check (declsUnproto "unused"), Frontend.Typed.check (declsUnprotoParam "used"),
      Frontend.Typed.check (declsUnprotoParam "unused")) = (true, true, true, false, true) := by
  decide +kernel

/-- The lowered declaration of a used `int used();` fixes no parameter
and is variadic (`Lower.declVariadic`: its prefix is empty), where a
used `int used(void);` has no parameter and is not. -/
theorem lower_decl_unproto_variadic :
    (match Lower.unit Target.x86_64_linux (declsUnproto "used"), Lower.unit Target.x86_64_linux declsProg with
      | .ok u, .ok u' => (u.decls.map fun d => (d.name.name, d.sig.params.isEmpty, d.variadic),
          u'.decls.map fun d => (d.name.name, d.sig.params.isEmpty, d.variadic))
      | _, _ => ([], [])) = ([("used", true, true)], [("used", true, false)]) := by
  decide +kernel

theorem typed_decl_unproto_va :
    (Frontend.Typed.check (declsUnprotoVa "used"), Frontend.Typed.check (declsUnprotoVa "unused")) =
      (false, true) := by
  decide +kernel

/-- `declsProg` with the declaration `name` given one `int` parameter,
variadic if `v` (`int name(int, ...)`, C17 6.7.6.3: a parameter before
the ellipsis). -/
def declsVariadic (v : Bool) (name : String) : Ast.Program :=
  { declsProg with functions := declsProg.functions.map fun f =>
      if f.name == name then { f with type := match f.type with | .mk r _ _ p => .mk r [intTy] v p } else f }

/-- A used declaration may be variadic (`Typed.check`; a call of it is
typed at its own signature, `Slice.callType`), as an unused one may, and
the used one with the same fixed parameter and no ellipsis is accepted. -/
theorem typed_decl_variadic :
    (Frontend.Typed.check (declsVariadic true "used"), Frontend.Typed.check (declsVariadic true "unused"),
      Frontend.Typed.check (declsVariadic false "used")) = (true, true, true) := by
  decide +kernel

/-- `Typed.callArity`: a call through `int g(int, ...)` passes at least
its named argument and at most `Slice.maxCallArgs` in all; a call
through a non-variadic prototyped type passes exactly its parameters
(without a prototype, the call type `Slice.callType` has the arguments'
types as its parameters, and agreement with the definition is
`Slice.defType`'s). -/
theorem typed_callArity :
    let i0 : Ast.Expr := .mk (.intConst 0) intTy .rvalue { file := "t.c", line := 1, col := 1 }
    let va : Ast.FunType := .mk intTy [intTy] true true
    (Frontend.Typed.callArity va #[], Frontend.Typed.callArity va #[i0], Frontend.Typed.callArity va (Array.replicate 22 i0),
      Frontend.Typed.callArity va (Array.replicate 23 i0),
      Frontend.Typed.callArity (.mk intTy [intTy] false true) #[i0],
      Frontend.Typed.callArity (.mk intTy [intTy] false true) #[i0, i0]) =
    (false, true, true, false, true, false) := by
  decide +kernel

/-- `Typed.callArity` counts a variadic call's arguments per register
class: 22 `int`s and eight named `double`s pass, a ninth `double` or a
23rd `int` does not. -/
theorem typed_callArity_per_class :
    let i0 : Ast.Expr := .mk (.intConst 0) intTy .rvalue { file := "t.c", line := 1, col := 1 }
    let dQ : Ast.QualType := .mk (.float .double) {} none
    let d0 : Ast.Expr := .mk (.intConst 0) dQ .rvalue { file := "t.c", line := 1, col := 1 }
    (Frontend.Typed.callArity (.mk intTy (List.replicate 8 dQ) true true) (Array.replicate 8 d0 ++ Array.replicate 22 i0),
      Frontend.Typed.callArity (.mk intTy (List.replicate 9 dQ) true true) (Array.replicate 9 d0),
      Frontend.Typed.callArity (.mk intTy [dQ] true true) (#[d0] ++ Array.replicate 23 i0)) =
    (true, false, false) := by
  decide +kernel

theorem typed_funType_proto :
    (Frontend.Typed.funTypeOk #[] (.mk intTy [] false true), Frontend.Typed.funTypeOk #[] (.mk intTy [] false false)) =
      (true, false) := by
  decide

-- From the frontend: a used declaration without a prototype is not
-- `Typed`; an unused one is.
#guard typedAfter "int g(int); int f(void) { return g(1); }" id = some true
#guard typedAfter "int g(int); int f(void) { return g(1); }" unprotoDecls = some false
#guard typedAfter "int g(int); int f(void) { return 1; }" unprotoDecls = some true
-- A call through a type without a prototype of a foreign function is not
-- `Typed`.
#guard typedAfter "int g(int); int f(void) { return g(1); }" (onBody (onRet unprotoCallE)) = some false

/-! StartBlocksPiece: a used declaration has a function type of the slice
(`Typed.usedDeclsOk`), so that `Lower.unit` keeps it in `decls` (with
`sigOf?` of its type) and the startup block of a function the
environment defines is a declaration of the lowered units. -/

/-- `declsProg` with the declaration `name` taking an `__int128`,
outside the lowering's types (`Lower.styOf?`). -/
def declsI128 (name : String) : Ast.Program :=
  { declsProg with functions := declsProg.functions.map fun f =>
      if f.name == name then { f with type := .mk f.type.ret [.mk (.int .int128) {} none] false true } else f }

theorem typed_usedDecl_slice :
    (Frontend.Typed.usedDeclsOk declsProg, Frontend.Typed.check (declsI128 "used"),
      Frontend.Typed.check (declsI128 "unused")) = (true, false, true) := by
  decide +kernel

/-! Lane A22: a call's function type is compatible with the callee's
declaration in the unit (`Typed.calleeCompat`, C17 6.5.2.2p2, p9;
6.7.6.3p15), so that the lowered direct call has its declaration's
signature, or, for a variadic declaration, extends its parameters with
the same result (`Emit.callDeclared`); a direct call without a
prototype of a static K&R definition lowers at its call type
(`Slice.callType`), compatible with the definition's entry type
(`Slice.defType`). -/

/-- The callee `g`, decayed, in `int g(void);`'s unit. -/
def calleeG : Ast.Expr :=
  .mk (.conv .functionDecay (.mk (.var (.global "g")) (.mk (.function (.mk intTy [] false true)) {} none)
    .lvalue pos0) false false []) (.mk (.pointer (.mk (.function (.mk intTy [] false true)) {} none)) {} none) .rvalue pos0

def ctxG : Frontend.Typed.Ctx := { P := { declsProg with functions := #[protoFn "g"] }, vars := [] }

theorem typed_callee_compat :
    (Frontend.Typed.calleeCompat ctxG (.mk intTy [] false true) calleeG,
      Frontend.Typed.calleeCompat ctxG (.mk (.mk (.pointer intTy) {} none) [] false true) calleeG,
      Frontend.Typed.calleeCompat ctxG (.mk intTy [intTy] false true) calleeG,
      Frontend.Typed.calleeCompat { ctxG with P := declsProg } (.mk intTy [] false true) calleeG) =
      (true, false, false, false) := by
  decide

/-- A function pointer `fp` of type `int (*)(int)` (fn-ptr F3a), as a value. -/
def fnPtrTyI : LeanCFrontend.Ast.QualType := .mk (.pointer (.mk (.function (.mk intTy [intTy] false true)) {} none)) {} none
def calleeFp : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local "fp")) fnPtrTyI .lvalue pos0) false false []) fnPtrTyI .rvalue
    pos0

/-- A call through a function pointer (fn-ptr F3a) is through its
pointee's type (`Typed.fnPtrTo`), not another (of another arity, or
variadic; `typed_fnptr_callee_types`: of the same arity), and `Typed`'s object
pointer predicates exclude it (`isPtr`, `qIsPtr`) where `isFnPtrE`
admits it. -/
theorem typed_fnptr_callee :
    (Frontend.Typed.calleeCompat ctxG (.mk intTy [intTy] false true) calleeFp,
      Frontend.Typed.calleeCompat ctxG (.mk intTy [] false true) calleeFp,
      Frontend.Typed.calleeCompat ctxG (.mk intTy [intTy] true true) calleeFp,
      Frontend.Typed.isPtr #[] calleeFp, Frontend.Typed.qIsPtr #[] fnPtrTyI, Frontend.Typed.isFnPtrE #[] calleeFp) =
      (true, false, false, false, false, true) := by
  decide +kernel

/-- The pointer to `int (void)` that `g` decays to. -/
def fnPtrTyV : LeanCFrontend.Ast.QualType := .mk (.pointer (.mk (.function (.mk intTy [] false true)) {} none)) {} none
def convG (dst : Ast.QualType) : Ast.Expr := .mk (.conv .pointerToPointer calleeG false false []) dst .rvalue pos0
def addrG (ty : Ast.QualType) : Ast.Expr :=
  .mk (.addrOf (.mk (.var (.global "g")) (.mk (.function (.mk intTy [] false true)) {} none) .lvalue pos0)) ty .rvalue pos0

/-- A conversion between two pointers to functions is `Typed` (fn-ptr
F3b-i, C17 6.3.2.3p8), one to `void *` is not; `&g` at a pointer to a
function is, at `g`'s slice type only (as `g`'s decay). `Typed` does not
check the C type of the result exactly (its object-pointer arm takes the
result types `qIsPtr` recognises, slice object pointers and `void *`, so
a function-pointer result of the wrong slice type is refused, as here):
`WellTyped` does. -/
theorem typed_fnptr_conv_addr :
    (Frontend.Typed.expr ctxG (convG fnPtrTyI), Frontend.Typed.expr ctxG (convG (.mk (.pointer (.mk .void {} none)) {} none)),
      Frontend.Typed.expr ctxG (addrG fnPtrTyV), Frontend.Typed.expr ctxG (addrG fnPtrTyI)) =
      (true, false, true, false) := by
  decide +kernel

/-- A `void *` value, the null pointer constant converted, is `Typed`;
its conversion to a pointer to a function is not, a refusal by type
(`Typed.node'` needs both ends to be pointers to functions), though C17
converts this null pointer (6.3.2.3p4; of a non-null value it is no C17
conversion, p1, p8). -/
def nullV : Ast.Expr :=
  .mk (.conv .nullToPointer (.mk (.intConst 0) intTy .rvalue pos0) false false [])
    (.mk (.pointer (.mk .void {} none)) {} none) .rvalue pos0
theorem typed_voidptr_to_fnptr :
    (Frontend.Typed.expr ctxG nullV,
      Frontend.Typed.expr ctxG (.mk (.conv .pointerToPointer nullV false false []) fnPtrTyV .rvalue pos0)) =
      (true, false) := by
  decide +kernel

/-- Nor through a function type of the same arity with another parameter
or result type (`int (long)`, `long (int)`). -/
theorem typed_fnptr_callee_types :
    (Frontend.Typed.calleeCompat ctxG (.mk intTy [.mk (.int .long) {} none] false true) calleeFp,
      Frontend.Typed.calleeCompat ctxG (.mk (.mk (.int .long) {} none) [intTy] false true) calleeFp) =
      (false, false) := by
  decide +kernel

/-- A function pointer to `int (int, ..., int)` with `n` parameters, as a
value. -/
def fnPtrTyN (n : Nat) : LeanCFrontend.Ast.QualType :=
  .mk (.pointer (.mk (.function (.mk intTy (List.replicate n intTy) false true)) {} none)) {} none
def calleeFpN (n : Nat) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local "fp")) (fnPtrTyN n) .lvalue pos0) false false []) (fnPtrTyN n) .rvalue
    pos0

/-- `Typed`'s own bound on a call through a function pointer
(`Slice.maxCallArgs`): 22 parameters pass, 23 do not. -/
theorem typed_fnptr_callee_bound :
    (Frontend.Typed.calleeCompat ctxG (.mk intTy (List.replicate 22 intTy) false true) (calleeFpN 22),
      Frontend.Typed.calleeCompat ctxG (.mk intTy (List.replicate 23 intTy) false true) (calleeFpN 23)) =
      (true, false) := by
  decide +kernel

/-- A function pointer to `double (double, ..., double)` with `n`
parameters, as a value (fn-ptr F3c). -/
def fnPtrTyD (n : Nat) : LeanCFrontend.Ast.QualType :=
  .mk (.pointer (.mk (.function (.mk (.mk (.float .double) {} none) (List.replicate n (.mk (.float .double) {} none))
    false true)) {} none)) {} none
def calleeFpD (n : Nat) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local "fp")) (fnPtrTyD n) .lvalue pos0) false false []) (fnPtrTyD n) .rvalue
    pos0

/-- A function pointer to `int (int, ..., int, double)` with `n`
`int`s, as a value. -/
def fnPtrTyID (n : Nat) : LeanCFrontend.Ast.QualType :=
  .mk (.pointer (.mk (.function (.mk intTy (List.replicate n intTy ++ [.mk (.float .double) {} none]) false true)) {} none))
    {} none
def calleeFpID (n : Nat) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local "fp")) (fnPtrTyID n) .lvalue pos0) false false []) (fnPtrTyID n) .rvalue
    pos0

/-- `Typed`'s bound on the SSE parameters of a call through a function
pointer (fn-ptr F3c, `Slice.maxSseArgs`): 8 `double`s pass, 9 do not;
and its total bound counts both classes: 21 `int`s and a `double` pass,
22 and a `double` do not. -/
theorem typed_fnptr_callee_sse :
    (Frontend.Typed.calleeCompat ctxG (.mk (.mk (.float .double) {} none) (List.replicate 8 (.mk (.float .double) {} none))
        false true) (calleeFpD 8),
      Frontend.Typed.calleeCompat ctxG (.mk (.mk (.float .double) {} none) (List.replicate 9 (.mk (.float .double) {} none))
        false true) (calleeFpD 9),
      Frontend.Typed.calleeCompat ctxG (.mk intTy (List.replicate 21 intTy ++ [.mk (.float .double) {} none]) false true)
        (calleeFpID 21),
      Frontend.Typed.calleeCompat ctxG (.mk intTy (List.replicate 22 intTy ++ [.mk (.float .double) {} none]) false true)
        (calleeFpID 22)) =
      (true, false, true, false) := by
  decide +kernel

/-- A function pointer to the variadic `int (int, ...)`, as a value
(fn-ptr F3d). -/
def fnPtrTyVa : LeanCFrontend.Ast.QualType :=
  .mk (.pointer (.mk (.function (.mk intTy [intTy] true true)) {} none)) {} none
def calleeFpVa : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local "fp")) fnPtrTyVa .lvalue pos0) false false []) fnPtrTyVa .rvalue pos0

/-- A call through a pointer to a variadic function (fn-ptr F3d) is
through its pointee's type, variadic: not through the non-variadic type
with the same named parameters, nor the other way round (C17 6.7.6.3p15:
not compatible). -/
theorem typed_fnptr_callee_va :
    (Frontend.Typed.calleeCompat ctxG (.mk intTy [intTy] true true) calleeFpVa,
      Frontend.Typed.calleeCompat ctxG (.mk intTy [intTy] false true) calleeFpVa,
      Frontend.Typed.calleeCompat ctxG (.mk intTy [intTy] true true) (calleeFpN 1)) =
      (true, false, false) := by
  decide +kernel

/-- The declarations of a unit with every parameter made `int *`. -/
def ptrParamDecls (p : Ast.Program) : Ast.Program :=
  { p with functions := p.functions.map fun f => if f.body.isNone then
      { f with type := match f.type with
        | .mk r ps v pr => .mk r (ps.map fun _ => .mk (.pointer intTy) {} none) v pr } else f }

-- From the frontend: a call through its declaration's type is `Typed`; a
-- call whose type (`int (int)`) is not compatible with the declaration's
-- (`int (int *)`) is not.
#guard typedAfter "int g(int); int f(void) { return g(1); }" ptrParamDecls = some false
#guard typedAfter "int g(int *); int f(int *p) { return g(p); }" id = some true

/-! Lane A22: an unused object declaration is no global of the lowered
unit (as `unitRefs` and `decls`: it is no symbol of the linked program,
and `C.Linked.WF` says nothing of it); a used one and a definition are. -/

/-- A declaration of the object `int name` (no definition). -/
def declInt (name : String) : Ast.GlobalVar :=
  { name, symbol := name, type := intTy, linkage := .external, status := .declaration, threadLocal := false,
    align := 4, loc := pos0 }

/-- Declarations of the objects `int unusedX` and `int usedY`, and `void *p = (void *)&usedY;`. -/
def objDeclsProg : Ast.Program :=
  { target := "x86_64-linux", composites := #[], enums := #[], strings := #[], functions := #[],
    globals := #[declInt "unusedX", declInt "usedY",
      { usedPtr with init := some (Ast.GlobalInit.mk default #[.addr "usedY" 0] none 0) }] }

theorem lower_unused_obj_decl :
    (match Lower.unit Target.x86_64_linux objDeclsProg with
      | .ok u => u.globals.map (·.name.name)
      | .error _ => ["error"]) = ["usedY", "p"] := by
  decide

/-! ### The bytes of a union its initialiser does not set

`union w { unsigned char c; unsigned i; }; void f(void) { union w v = { 7 }; }`:
C leaves the bytes of `v.i` beyond `v.c` unspecified; the lowering zeroes
the whole union first (`C.initPre`, as `C.Step.initAgg` does), so `v.i`
is 7. The loop (`zeroLoop`) counts from 0, stores a zero of one byte at
each of the 4 offsets, by steps of 1; then `v.c` is initialised. -/

namespace UnionZero

def ucharTy : Ast.QualType := .mk (.int .uchar) {} none
def uintTy : Ast.QualType := .mk (.int .uint) {} none

def unionW : Ast.Composite :=
  { tag := none, isUnion := true,
    members := #[{ name := some "c", type := ucharTy, offset := 0, align := 1 },
      { name := some "i", type := uintTy, offset := 0, align := 4 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }

def prog : Ast.Program := { (default : Ast.Program) with composites := #[unionW] }

def body : Ast.FunctionBody :=
  { params := #[], locals := #[{ name := "v", type := .mk (.composite 0) {} none, align := 4, loc := pos0 }],
    body := .block #["v"] #[.init "v" #[.store #[.member 0 0] (.mk (.intConst 7) ucharTy .rvalue pos0)]] }

def fn : Ast.FunctionDecl :=
  { name := "f", symbol := "f", type := .mk voidTy [] false true, linkage := .external, definition := .external,
    isInline := false, noreturn := false, body := some body, loc := pos0 }

/-- The value of a constant. -/
def cInt? : {t : Sty} → IR.Expr t → Option Int
  | _, .const (s := s) v => some (constVal s v)
  | _, _ => none

/-- The zeroing loops of a statement (`zeroBody`): the bound of the
counter, the size of the elements, the value stored, the step. -/
def zeroLoops : Lc.Stmt → List (Option Int × Nat × Option Int × Option Int)
  | .loop (.seq (.ite (.cmp _ _ k) _ _)
      (.seq (.instr (.ptrAdd _ _ _ es _)) (.seq (.instr (.init _ v _)) (.instr (.set _ (.bin _ _ c)))))) =>
      [(cInt? k, es, cInt? v, cInt? c)]
  | .seq a b | .ite _ a b => zeroLoops a ++ zeroLoops b
  | .block b | .loop b | .scope _ b => zeroLoops b
  | _ => []

/-- The constants the statement's `set`s assign, and its `init`s store. -/
def consts : Lc.Stmt → List Int × List Int
  | .instr (.set _ e) => ((cInt? e).toList, [])
  | .instr (.init _ e _) => ([], (cInt? e).toList)
  | .seq a b | .ite _ a b => (((consts a).1 ++ (consts b).1), ((consts a).2 ++ (consts b).2))
  | .block b | .loop b | .scope _ b => consts b
  | _ => ([], [])

/-- `struct s { int x; int a[4]; }`, and `struct s v = { 1 };`: the
zeroing of the whole structure, then the store of `x`, then the zeroing
of `a` by its four elements of four bytes. -/
def structS : Ast.Composite :=
  { tag := none, isUnion := false,
    members := #[{ name := some "x", type := intTy, offset := 0, align := 4 },
      { name := some "a", type := .mk (.array intTy (.fixed 4)) {} none, offset := 4, align := 4 }],
    size := 20, align := 4, complete := true, hasFlexibleArray := false, packed := false }

def progS : Ast.Program := { (default : Ast.Program) with composites := #[structS] }

def bodyS : Ast.FunctionBody :=
  { params := #[], locals := #[{ name := "v", type := .mk (.composite 0) {} none, align := 4, loc := pos0 }],
    body := .block #["v"] #[.init "v" #[.store #[.member 0 0] (.mk (.intConst 1) intTy .rvalue pos0),
      .zero #[.member 0 1]]] }

def fnS : Ast.FunctionDecl := { fn with body := some bodyS }

/-- `struct t { char a[64]; }`, and `struct t v = { .a = { 1 } };`: the
frontend's steps store `a[0]` and zero each of `a[1]`, ..., `a[63]`. -/
def structT : Ast.Composite :=
  { tag := none, isUnion := false,
    members := #[{ name := some "a", type := .mk (.array ucharTy (.fixed 64)) {} none, offset := 0, align := 1 }],
    size := 64, align := 1, complete := true, hasFlexibleArray := false, packed := false }

def progT : Ast.Program := { (default : Ast.Program) with composites := #[structT] }

def bodyT : Ast.FunctionBody :=
  { params := #[], locals := #[{ name := "v", type := .mk (.composite 0) {} none, align := 1, loc := pos0 }],
    body := .block #["v"] #[.init "v" (#[.store #[.member 0 0, .element 0] (.mk (.intConst 1) ucharTy .rvalue pos0)] ++
      ((List.range 63).map fun i => Ast.InitStep.zero #[.member 0 0, .element (i + 1)]).toArray)] }

def fnT : Ast.FunctionDecl := { fn with body := some bodyT }

end UnionZero

theorem lower_union_zero :
    (match Lower.func Target.x86_64_linux UnionZero.prog.view UnionZero.fn UnionZero.body with
      | .ok fn => (UnionZero.zeroLoops fn.body, UnionZero.consts fn.body)
      | .error _ => ([], [], [])) = ([(some 4, 1, some 0, some 1)], [0], [0, 7]) := by
  decide +kernel

/-- The zeroing of an array member is by its elements. -/
theorem lower_array_zero :
    (match Lower.func Target.x86_64_linux UnionZero.progS.view UnionZero.fnS UnionZero.bodyS with
      | .ok fn => (UnionZero.zeroLoops fn.body, UnionZero.consts fn.body)
      | .error _ => ([], [], [])) = ([(some 20, 1, some 0, some 1), (some 4, 4, some 0, some 1)], [0, 0], [0, 1, 0]) := by
  decide +kernel

/-- **The implicit zeros of a partly initialised array member** (Codex
round 3 on PR #51), one step for each omitted element, are one loop
(`Lower.initGroups`): after the zeroing of the whole structure, the store
of `a[0]` and a loop of 63 one-byte zeros, with no store per element
(the code does not grow with the array). -/
theorem lower_zero_run :
    (match Lower.func Target.x86_64_linux UnionZero.progT.view UnionZero.fnT UnionZero.bodyT with
      | .ok fn => (UnionZero.zeroLoops fn.body, UnionZero.consts fn.body)
      | .error _ => ([], [], [])) = ([(some 64, 1, some 0, some 1), (some 63, 1, some 0, some 1)], [0, 0], [0, 1, 0]) := by
  decide +kernel

/-! ### The floats slice behind its flag (floats PR 3b-1)

The lowering of floating expressions, at `floats` (`Lower.unit … true`,
`bodyTagsF`). `lower` refuses them: the source predicates are pinned off
the floats slice (`Slice.check`, `Typed.check`), and so is the lowering's
own flag (`Lower.unit`'s default). -/

/- Arithmetic is `farith`, left to right; a constant is an operand. -/
#guard bodyTagsF "double f(double x, double y) { return x * y + 1.0; }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.flt (VerifiedCC.C.FFmt.f64) char", "load VerifiedCC.IR.Sty.flt (VerifiedCC.C.FFmt.f64) char",
   "farith VerifiedCC.IR.FBin.mul", "farith VerifiedCC.IR.FBin.add", "ret value", "end"]
/- Comparison is `fcmp`, at the operands' format. -/
#guard bodyTagsF "int f(float x) { return x > 0.5f; }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.flt (VerifiedCC.C.FFmt.f32) char", "set fcmp VerifiedCC.IR.Cmp.gt", "ret value", "end"]
/- Conversions: between the formats `fconv`, to and from integers `ftoi`
and `itof`. -/
#guard bodyTagsF "float f(double x) { return (float)x; }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.flt (VerifiedCC.C.FFmt.f64) char", "fconv", "ret value", "end"]
#guard bodyTagsF "double f(float x) { return x; }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.flt (VerifiedCC.C.FFmt.f32) char", "fconv", "ret value", "end"]
#guard bodyTagsF "int f(double x) { return (int)x; }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.flt (VerifiedCC.C.FFmt.f64) char", "set ftoi", "ret value", "end"]
#guard bodyTagsF "double f(long i) { return i; }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b64) true char", "set itof", "ret value", "end"]
/- Truth values (`ftruth`, an operand of the branch, `!` and the
conversion to `_Bool`), negation `fneg`. -/
#guard bodyTagsF "int f(double x) { if (x) return 1; return !x; }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.flt (VerifiedCC.C.FFmt.f64) char", "ite", "ret value", "else", "fi",
   "load VerifiedCC.IR.Sty.flt (VerifiedCC.C.FFmt.f64) char", "set lnot", "ret value", "end"]
#guard bodyTagsF "_Bool f(double x) { return x; }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.flt (VerifiedCC.C.FFmt.f64) char", "set conv", "ret value", "end"]
#guard bodyTagsF "int f(double x) { return x && 1; }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.flt (VerifiedCC.C.FFmt.f64) char", "ite", "set VerifiedCC.IR.Cmp.ne", "else", "set",
   "fi", "ret value", "end"]
/- The operands: the truth value of a floating operand is `ftruth` of it
(never an `ftoi`, which would take `0.5` to `0`), in a branch's
condition, under `!`, before the conversion to `_Bool`, and as either
operand of `&&` and `||`. -/
#guard bodyShapesF "int f(double x) { if (x) return 1; return !x; }" "f" = ["ite ftruth(t)", "set lnot(ftruth(t))"]
#guard bodyShapesF "_Bool f(double x) { return x; }" "f" = ["set conv(cmp(ftruth(t), c))"]
#guard bodyShapesF "int f(double x, float y) { return x && y; }" "f" = ["ite ftruth(t)", "set ftruth(t)", "set c"]
#guard bodyShapesF "int f(double x, float y) { return x || y; }" "f" = ["ite ftruth(t)", "set c", "set ftruth(t)"]
#guard bodyShapesF "int f(void) { double h = 0.5; return !h; }" "f" = ["set lnot(ftruth(t))"]
#guard bodyTagsF "double f(double x) { return -x; }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.flt (VerifiedCC.C.FFmt.f64) char", "set fneg", "ret value", "end"]
/- Compound assignment at the floating computation type, converting the
right operand first and the result back to the object's type; postfix
`++` adds `1.0`. -/
#guard bodyTagsF "double f(double d) { d += 2; return d++; }" "f" =
  ["scope []", "set itof", "load VerifiedCC.IR.Sty.flt (VerifiedCC.C.FFmt.f64) char", "fconv", "farith VerifiedCC.IR.FBin.add",
   "fconv", "store VerifiedCC.IR.Sty.flt (VerifiedCC.C.FFmt.f64)", "load VerifiedCC.IR.Sty.flt (VerifiedCC.C.FFmt.f64) char",
   "farith VerifiedCC.IR.FBin.add", "store VerifiedCC.IR.Sty.flt (VerifiedCC.C.FFmt.f64)", "ret value", "end"]
/- A `float` lvalue computed in `double`: widened, added in binary64,
narrowed, and the narrowed value both stored and the result
(C17 6.3.1.8, 6.5.16.2p3). -/
#guard bodyFlowF "float f(float x, double y) { return x += y; }" "f" =
  ["t0 := load", "t1 := load", "t2 := fconv t1", "t3 := farith add t2 t0", "t4 := fconv t3", "store t4", "ret t4"]

/- The controlling expression of each loop is `ftruth` of a floating
operand (`loopTest`). -/
#guard (bodyShapesF "int f(double x) { while (x) x = x - 1.0; return 0; }" "f").contains "ite ftruth(t)"
#guard (bodyShapesF "int f(double x) { do x = x - 1.0; while (x); return 0; }" "f").contains "ite ftruth(t)"
#guard (bodyShapesF "int f(double x) { for (; x; x = x - 1.0) ; return 0; }" "f").contains "ite ftruth(t)"

/-- The initial data of global `g` of a source of the floats slice,
lowered at `floats`. -/
def globalInitF (src : String) (g : String) : Option (Array Ast.DataItem) :=
  match parse src with
  | .error _ => none
  | .ok p => match Lower.unit Target.x86_64_linux p true with
    | .ok u => (u.globals.find? (·.name.name == g)).bind (·.init)
    | .error _ => none

/- A global's floating initialiser keeps its bits: `-0.0` in binary64 and
the least binary32 subnormal. -/
#guard (globalInitF "double g = -0.0;" "g").map (·.toList) = some [.float64 0x8000000000000000]
#guard (globalInitF "float g = 0x1p-149f;" "g").map (·.toList) = some [.float32 0x00000001]

/- A floating condition choosing between a `float` and a `double` call:
`ftruth` of the condition, each call in its own arm, the `float` one
widened to the result's `double` (C17 6.5.15p3, p5). -/
#guard bodyShapesF "float g(void); double h(void); double f(double c) { return c ? g() : h(); }" "f" =
  ["ite ftruth(t)", "set t", "set t"]
#guard bodyTagsF "float g(void); double h(void); double f(double c) { return c ? g() : h(); }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.flt (VerifiedCC.C.FFmt.f64) char", "ite", "call g/0", "fconv", "set", "else",
   "call h/0", "set", "fi", "ret value", "end"]

/- Postfix `++` returns the value loaded, prefix `++` the sum stored, of
`1.0` in the object's format (`--` subtracts it)
(C17 6.5.2.4p2, 6.5.3.1p2); `x += g()` loads `x` after the call, as the
integer compound assignment does (the call may store to `x`). -/
#guard bodyFlowF "double f(double d) { return d++; }" "f" = ["t0 := load", "t1 := farith add t0 f4607182418800017408", "store t1", "ret t0"]
#guard bodyFlowF "float f(float d) { return d--; }" "f" =
  ["t0 := load", "t1 := farith sub t0 f1065353216", "store t1", "ret t0"]
#guard bodyFlowF "double f(double d) { return ++d; }" "f" = ["t0 := load", "t1 := farith add t0 f4607182418800017408", "store t1", "ret t1"]
#guard bodyFlowF "double x; double g(void) { x = 2.0; return 1.0; } double f(void) { x += g(); return x; }" "f" =
  ["t0 := call g", "t1 := load", "t2 := fconv t1", "t3 := farith add t2 t0", "t4 := fconv t3", "store t4", "t5 := load",
   "ret t5"]
#guard bodyTagsF "int f(int i) { i *= 2.5; return i; }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char", "set itof", "farith VerifiedCC.IR.FBin.mul",
   "set ftoi", "store VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true",
   "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char", "ret value", "end"]
/- Division keeps its operands' order: `x / y` divides `x` by `y`. -/
#guard bodyFlowF "float f(float x, float y) { return x / y; }" "f" =
  ["t0 := load", "t1 := load", "t2 := farith div t0 t1", "ret t2"]

/-- The signature of the declaration `g` of a source of the floats slice,
lowered at `floats`. -/
def declSigF (src : String) (g : String) : Option Sig :=
  match parse src with
  | .error _ => none
  | .ok p => match Lower.unit Target.x86_64_linux p true with
    | .ok u => (u.decls.find? (·.name.name == g)).map (·.sig)
    | .error _ => none

/- A used declaration of floating signature is kept, with it. -/
#guard declSigF "double g(double); double f(float x) { return g(x); }" "g" =
  some { params := [.flt .f64], ret := some (.flt .f64), fnParams := [false] }
#guard declSigF "float g(float, int); float f(float x) { return g(x, 1); }" "g" =
  some { params := [.flt .f32, .int .b32 true], ret := some (.flt .f32), fnParams := [false, false] }

/-- The signature, and the types and operands of the arguments, of each
call of a body. -/
def callArgs : Lc.Stmt → List (Sig × List (Sty × String))
  | .instr (.call _ _ sig vs) => [(sig, vs.map fun v => (v.1, eNum v.2))]
  | .seq a b | .ite _ a b => callArgs a ++ callArgs b
  | .block b | .scope _ b | .loop b | .switch _ b => callArgs b
  | .label _ b | .case _ _ _ b | .dflt _ b | .dynExit _ b => callArgs b
  | .skip | .instr _ | .exit _ | .ret _ | .goto _ _ | .trap | .dynAlloc .. | .dynFree _ | .alloca .. | .callMem .. | .endFull => []

/-- The same, for function `f` of a source of the floats slice, lowered
at `floats`. -/
def callArgsF (src : String) (f : String) : List (Sig × List (Sty × String)) :=
  match parse src with
  | .error _ => []
  | .ok p => match Lower.unit Target.x86_64_linux p true with
    | .ok u => match u.funcs.find? (·.name.name == f) with
      | some fn => callArgs fn.body
      | none => []
    | .error _ => []

/- A call of a mixed prototype passes its arguments at the parameters'
types (C17 6.5.2.2p7): the `float` argument converted to `double` (the
`fconv`'s result `t1`, not the loaded `t0`), then the `int`, and the
call carries the signature `(double, int) -> double`; so does a call in
a `switch`'s `case`. -/
#guard callArgsF "double g(double, int); double f(float x) { return g(x, 1); }" "f" =
  [({ params := [.flt .f64, .int .b32 true], ret := some (.flt .f64), fnParams := [false, false] }, [(.flt .f64, "t1"), (.int .b32 true, "k")])]
#guard callArgsF "double g(double, int); double f(float x, int i) { switch (i) { case 0: return g(x, 1); } return 0.0; }" "f" =
  [({ params := [.flt .f64, .int .b32 true], ret := some (.flt .f64), fnParams := [false, false] }, [(.flt .f64, "t2"), (.int .b32 true, "k")])]
#guard bodyFlowF "double g(double, int); double f(float x) { return g(x, 1); }" "f" =
  ["t0 := load", "t1 := fconv t0", "t2 := call g", "ret t2"]

/- A call converts a `float` argument to the parameter's `double`. -/
#guard bodyTagsF "double g(double); double f(float x) { return g(x); }" "f" =
  ["scope []", "load VerifiedCC.IR.Sty.flt (VerifiedCC.C.FFmt.f32) char", "fconv", "call g/1", "ret value", "end"]
/- Without the flag the lowering refuses floating types; `lower`, at the
compiler's pin (`true`, #692), accepts them. -/
#guard bodyTagsAny "double f(double x) { return x; }" "f" =
  ["VerifiedCC.Compile.CompileError.internal \"lower\" \"the parameter 'x' has a type outside the lowering's\""]
#guard rejections "double f(double x) { return x; }" = []

/-- `Typed.checkAt false` and `Typed.checkAt true` of a source. -/
def typedAt (src : String) : Option (Bool × Bool) :=
  match parse src with
  | .ok p => some (Frontend.Typed.checkAt false p, Frontend.Typed.checkAt true p)
  | .error _ => none

/- The typing facts: off the floats slice (`Typed.checkAt false`), and
with it (`Typed.checkAt true`, `Typed.check`'s pin). -/
#guard typedAt "double f(double x, double y) { return x * y + 1.0; }" = some (false, true)
#guard typedAt "double g; float h = 1.5f; int f(int i) { double d = i; d += 2.0; d++; g = d; return (int)d + (h < g); }" =
  some (false, true)
#guard typedAt "double g(double); double f(float x) { return g(x); }" = some (false, true)
-- A pointer to `double` is a slice type since #869: as an address it is
-- typed off the floats slice too, and its element with it.
#guard typedAt "int f(double *p) { return 0; }" = some (true, true)
#guard typedAt "double f(double *p, int i) { return p[i] + *p; }" = some (false, true)
-- An element's value alone, with no other floating value in the function
-- (an integer result, the load discarded), against an address alone.
#guard typedAt "int f(double *p, int i) { (void)p[i]; return 0; }" = some (false, true)
#guard typedAt "double *f(double *p) { return p + 1; }" = some (true, true)
/-- `Typed.checkAt` of a source at every value of its flags, in the
order `(floats, vla, vol)` = `fff, fft, ftf, ftt, tff, tft, ttf, ttt`. -/
def typedFlags (src : String) : Option (List Bool) :=
  match parse src with
  | .ok p => some ([false, true].flatMap fun fl => [false, true].flatMap fun vl => [false, true].map fun vo =>
      Frontend.Typed.checkAt fl p vl vo)
  | .error _ => none

/- The flag `vol` (volatile part (c), c-2a-iii-0): a volatile scalar
lvalue is refused at `vol := false`, the language the compiler accepts
(`Typed.check`), and typed at `vol := true`, read and stored; at `vla
:= true` the variably modified views (`vmSlice?`) stay strict, so it is
refused there. A volatile lvalue is not read-modify-written (a compound
assignment, `++` or `--`) at any flag, a completeness limit of the first
flip of `vol` (`C.NodeInSlice`'s `l.ty.quals.volatile = false`), against
the ordinary controls. -/
#guard typedFlags "int f(volatile int *p) { return *p; }" = some [false, true, false, false, false, true, false, false]
#guard typedFlags "void f(volatile int *p) { *p = 3; }" = some [false, true, false, false, false, true, false, false]
#guard typedFlags "void f(volatile int *p) { *p += 256; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "void f(volatile int *p) { (*p)++; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "void f(volatile int *p) { --*p; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "void f(volatile int *p) { (*p)--; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "void f(volatile int *p) { *p = *p + 256; }" = some [false, true, false, false, false, true, false, false]
#guard typedFlags "void f(int *p) { *p += 256; (*p)++; --*p; (*p)--; }" = some [true, true, true, true, true, true, true, true]
#guard typedFlags "_Bool f(volatile _Bool *p) { *p = 1; return *p; }" = some [false, true, false, false, false, true, false, false]
-- A `volatile _Bool`'s compound assignment, `++` and `--` are refused,
-- as every volatile read-modify-write is (above), and `qIsBool` (at
-- `sliceAt? vol`) refuses them besides; a `volatile _Bool` parameter is
-- refused by `qIsBool` alone (`func`), against the `volatile int`
-- parameter control here; its floating compound assignment is refused as
-- any volatile one is (below).
#guard typedFlags "void f(volatile _Bool *p) { *p += 256; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "void f(volatile _Bool *p) { (*p)++; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "void f(volatile _Bool *p) { --*p; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "void f(volatile _Bool *p, double d) { *p += d; }" = some [false, false, false, false, false, false, false, false]
-- A compound assignment computed in a floating type keeps its left
-- operand strict (`nodeF`): C17 6.5.16.2p3 computes `x += 1.0` in
-- `double`, and the C semantics has no volatile step for it
-- (`Red.fcompound` takes a nonvolatile object, `C.VolRMWRedex` an integer
-- computation), through a pointer or on a direct object; the ordinary
-- `int` control is typed with the floats slice, and so is a volatile read
-- feeding floating arithmetic at `vol := true`.
#guard typedFlags "void f(volatile int *p, double d) { *p += d; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "int main(void) { static volatile int x = 0; x += 1.0; return x; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "int main(void) { static volatile int x = 0; x -= 1.0; return 0; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "int main(void) { static volatile int x = 0; x *= 2.0; return 0; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "int main(void) { static volatile int x = 0; x /= 2.0; return 0; }" = some [false, false, false, false, false, false, false, false]
-- In `float` too (C17 6.3.1.8p1), against the ordinary control.
#guard typedFlags "int main(void) { static volatile int x = 0; x += 1.0f; return 0; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "int main(void) { static int x = 0; x += 1.0f; return 0; }" = some [false, false, false, false, true, true, true, true]
-- A volatile floating `++` and `--` (`nodeF`'s `incDec`: `isFlt l` at
-- the strict view; `Red.fincDec` is nonvolatile), against the ordinary
-- `double` control, typed with the floats slice.
#guard typedFlags "int main(void) { static volatile double d = 0; d++; return 0; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "int main(void) { static volatile double d = 0; --d; return 0; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "int main(void) { static double d = 0; d++; --d; return 0; }" = some [false, false, false, false, true, true, true, true]
#guard typedFlags "void f(int *p, double d) { *p += d; }" = some [false, false, false, false, true, true, true, true]
#guard typedFlags "double f(volatile int *p, double d) { return *p + d; }" = some [false, false, false, false, false, true, false, false]
#guard typedFlags "int f(volatile _Bool b) { return b; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "int f(volatile int b) { return b; }" = some [false, true, false, false, false, true, false, false]
-- A cast's result is unqualified (C17 6.5.4p5): `(volatile _Bool)x` is
-- `toBool` to `_Bool`, at every flag.
#guard typedFlags "int f(int x) { return (volatile _Bool)x; }" = some [true, true, true, true, true, true, true, true]
/-- The type of the `toBool` conversion a `return (T)x;` elaborates to,
under its conversion to the result type. -/
def castBoolTy (src : String) : Option Ast.QualType :=
  match parse src with
  | .ok p => match (p.functions[0]?.bind (·.body.map (·.body)) : Option Ast.Stmt) with
    | some (.block _ #[.ret (some (.mk (.conv .assign (.mk (.conv .toBool _ _ _ _) bty _ _) _ _ _) _ _ _))]) => some bty
    | _ => none
  | .error _ => none
#guard castBoolTy "int f(int x) { return (volatile _Bool)x; }" = some (.mk (.int .bool) {} none)
#guard castBoolTy "" = none
-- A volatile pointer object, compound-assigned, incremented or
-- decremented (`ptrCompoundAssign`, `ptrIncDec`); a direct volatile
-- object and a volatile array element, updated (C17 6.5.16.2p3, prefix
-- 6.5.3.1p2-3, postfix 6.5.2.4p2-3): each refused at every flag. The
-- controls: the same objects read and stored directly (`p = p + 1`,
-- `x = x | 2`, `a[1] = a[1] + 1`), typed at `vol := true`; a non-volatile
-- pointer to a volatile object, incremented (its lvalue is not volatile),
-- typed at `vol := true`; the ordinary object, typed at every flag. In a
-- VLA bound the volatile `++` is refused, and the ordinary one is typed
-- at `vla := true` only.
#guard typedFlags "void f(int *a) { int *volatile p = a; p += 1; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "void f(int *a) { int *volatile p = a; p++; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "void f(int *a) { int *volatile p = a; --p; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "void f(int *a) { int *volatile p = a; p = p + 1; }" = some [false, true, false, false, false, true, false, false]
#guard typedFlags "void f(volatile int *p) { p++; p += 1; }" = some [false, true, false, false, false, true, false, false]
#guard typedFlags "void f(void) { static volatile int x = 1; ++x; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "void f(void) { static volatile int x = 1; x |= 2; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "void f(void) { static volatile int x = 1; x = x | 2; }" = some [false, true, false, false, false, true, false, false]
#guard typedFlags "void f(void) { static volatile int a[2]; a[1]++; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "void f(void) { static volatile int a[2]; a[1] = a[1] + 1; }" = some [false, true, false, false, false, true, false, false]
#guard typedFlags "void f(void) { static int x = 1; ++x; x |= 2; }" = some [true, true, true, true, true, true, true, true]
#guard typedFlags "volatile int v = 2; void f(void) { int a[v++]; (void)sizeof a; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "int v = 2; void f(void) { int a[v++]; (void)sizeof a; }" = some [false, false, true, true, false, false, true, true]
-- `__builtin_memcpy`'s pointer operands are strict (`memcpyPtrOk`): a
-- pointer to a volatile object converted to `void *` or `const void *`
-- is refused at every flag; the control is typed.
#guard typedFlags "void f(volatile int *p, int *q) { __builtin_memcpy((void *)p, q, 0); }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "void f(volatile int *p, int *q) { __builtin_memcpy(q, (const void *)p, 0); }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "void f(int *p, int *q) { __builtin_memcpy(p, q, 4); }" = some [true, true, true, true, true, true, true, true]
-- A pointer to a variable length array is a `memcpy` operand at `vla :=
-- true` (`isVPtr`), as source or destination; a volatile pointer object
-- is one at `vol := true`, its value being unqualified (C17 6.3.2.1p2).
#guard typedFlags "void f(int n, int (*a)[n], int *p) { __builtin_memcpy(p, a, 4); }" = some [false, false, true, true, false, false, true, true]
#guard typedFlags "void f(int n, int (*a)[n], int *p) { __builtin_memcpy(a, p, 4); }" = some [false, false, true, true, false, false, true, true]
#guard typedFlags "void f(int *a, int *q) { int *volatile p = a; __builtin_memcpy(q, p, 4); }" = some [false, true, false, false, false, true, false, false]
#guard typedFlags "void f(int *a, int *q) { int *volatile p = a; __builtin_memcpy(p, q, 4); }" = some [false, true, false, false, false, true, false, false]
-- A used declaration whose type points to a volatile object, with no
-- call (`usedDeclsOk` at `vol && !vla`); a volatile `++` in a GNU
-- statement expression (its `stmts`), a store typed at `vol := true`
-- and a `++` refused at every flag, against the ordinary control.
#guard typedFlags "int g(volatile int *); static int (*p)(volatile int *) = g; int main(void) { return 0; }" = some [false, true, false, false, false, true, false, false]
#guard typedFlags "int f(void) { static volatile int x = 1; ({ if (1) x = x + 1; }); return 0; }" = some [false, true, false, false, false, true, false, false]
#guard typedFlags "int f(void) { static volatile int x = 1; ({ if (1) ++x; }); return 0; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "int f(void) { static int x = 1; ({ if (1) ++x; }); return 0; }" = some [true, true, true, true, true, true, true, true]
-- A volatile read as a call's argument (`argList`), and a call whose
-- signature has pointers to volatile (C17 6.3.2.1p2, 6.5.2.2p2, p5,
-- p7); volatile reads in a `for`, `do`, `while` and `if` condition and
-- in a `switch` condition and labelled body, and volatile stores in a
-- `for` step, a `do` and a `while` body and both arms of an `if`; a `--`
-- in a `for` step is refused, at every flag.
#guard typedFlags "int g(int); int f(void) { static volatile int v = 1; return g(v); }" = some [false, true, false, false, false, true, false, false]
#guard typedFlags "volatile int *g(volatile int *); volatile int *f(volatile int *p) { return g(p); }" = some [false, true, false, false, false, true, false, false]
#guard typedFlags "int f(void) { static volatile int v = 2; for (; v; v = v - 1) { do { v = v - 1; } while (v); } return 0; }" = some [false, true, false, false, false, true, false, false]
#guard typedFlags "int f(void) { static volatile int v = 2; for (; v; --v) { } return 0; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "int f(void) { static volatile int v = 2; switch (v) { case 2: return v; } return 0; }" = some [false, true, false, false, false, true, false, false]
#guard typedFlags "int f(void) { static volatile int v = 2; if (v) { v = 1; } else { v = v - 1; } while (v) v = v - 1; return 0; }" = some [false, true, false, false, false, true, false, false]
-- The strict sites at `vol := true`: an overflow builtin's target; a
-- structure assignment from or to a volatile structure, or of a structure
-- with a volatile member; a volatile array initialized in part (`.zero`)
-- or by a string literal (`.string`) (C17 6.7.9p14, p19, p21); against
-- the ordinary controls and a fully enumerated volatile initializer.
#guard typedFlags "void f(void) { volatile int x; __builtin_add_overflow(1, 2, &x); }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "void f(void) { int x; __builtin_add_overflow(1, 2, &x); }" = some [true, true, true, true, true, true, true, true]
#guard typedFlags "struct S { int a; }; void f(volatile struct S *p, struct S *q) { *p = *q; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "struct S { int a; }; void f(volatile struct S *p, struct S *q) { *q = *p; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "struct S { int a; }; void f(struct S *p, struct S *q) { *q = *p; }" = some [true, true, true, true, true, true, true, true]
#guard typedFlags "struct T { volatile int a; }; void f(struct T *p, struct T *q) { *q = *p; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "void f(void) { volatile int a[2] = {1}; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "void f(void) { volatile int a[2] = {1, 2}; }" = some [false, true, false, false, false, true, false, false]
#guard typedFlags "void f(void) { volatile char a[2] = \"x\"; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "void f(void) { char a[2] = \"x\"; }" = some [true, true, true, true, true, true, true, true]
-- A volatile read as an initializer's value (C17 6.7.9p11); a GNU
-- empty initializer of a volatile array, one zero step over the whole
-- array, against the ordinary control; a string literal into a member
-- array of a volatile structure (`volAbove`; C17 6.5.2.3p3, 6.7.9p14),
-- against the ordinary structure.
#guard typedFlags "int f(void) { static volatile int v = 1; int x = v; return x; }" = some [false, true, false, false, false, true, false, false]
#guard typedFlags "void f(void) { volatile int a[2] = {}; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "void f(void) { int a[2] = {}; }" = some [true, true, true, true, true, true, true, true]
#guard typedFlags "struct I { char a[2]; }; struct O { volatile struct I i; }; void f(void) { struct O o = { .i.a = \"x\" }; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "struct I { char a[2]; }; struct O { struct I i; }; void f(void) { struct O o = { .i.a = \"x\" }; }" = some [true, true, true, true, true, true, true, true]

/-- A `volatile` integer type of the kind `k`, a pointer `p` to it, and
the function whose only object is `p`. -/
def volTy (k : IntKind) : Ast.QualType := .mk (.int k) { volatile := true } none
def volPtrTy (k : IntKind) : Ast.QualType := .mk (.pointer (volTy k)) {} none
def ctxVol (k : IntKind) : Frontend.Typed.Ctx :=
  { P := default, vars := [{ name := "p", type := volPtrTy k, align := 8, loc := pos0 }] }
/-- `*p`, a volatile lvalue, and `(*p)++` and `*p += 256` on it, as the
frontend gives them. -/
def volDeref (k : IntKind) : Ast.Expr :=
  .mk (.deref (.mk (.conv .lvalue (.mk (.var (.local "p")) (volPtrTy k) .lvalue pos0) false false []) (volPtrTy k)
    .rvalue pos0) false) (volTy k) .lvalue pos0
def volInc (k : IntKind) : Ast.Expr :=
  .mk (.incDec false true (volDeref k) (.signed 32) intTy false) (.mk (.int k) {} none) .rvalue pos0
def volAdd (k : IntKind) : Ast.Expr :=
  .mk (.compoundAssign .add (.signed 32) (volDeref k) (.mk (.intConst 256) intTy .rvalue pos0) intTy .usualArith .assign false)
    (.mk (.int k) {} none) .rvalue pos0

/-- **A volatile compound assignment is refused at every `vol`** (the
first flip's completeness limit, `Typed.node'`'s `!l.ty.quals.volatile`):
`*p += 256` on a `volatile int` or a `volatile _Bool`, at `vol := true`
and at `vol := false`; the `volatile int` designator `*p` is typed as an
lvalue at `vol := true`, the control (its read is `return *p`'s
`typedFlags` guard). -/
theorem typed_vol_compound_refused :
    Frontend.Typed.expr (ctxVol .int) (volAdd .int) false false true = false ∧
      Frontend.Typed.expr (ctxVol .bool) (volAdd .bool) false false true = false ∧
      Frontend.Typed.expr (ctxVol .int) (volAdd .int) = false ∧
      Frontend.Typed.expr (ctxVol .bool) (volAdd .bool) = false ∧
      Frontend.Typed.lvalue (ctxVol .int) (volDeref .int) false false true = true := by
  decide

/-- **A volatile `++` is refused at every `vol`**, as
`typed_vol_compound_refused`: `(*p)++` on a `volatile int` or a
`volatile _Bool`. -/
theorem typed_vol_incdec_refused :
    Frontend.Typed.expr (ctxVol .int) (volInc .int) false false true = false ∧
      Frontend.Typed.expr (ctxVol .bool) (volInc .bool) false false true = false ∧
      Frontend.Typed.expr (ctxVol .int) (volInc .int) = false ∧
      Frontend.Typed.expr (ctxVol .bool) (volInc .bool) = false ∧
      Frontend.Typed.lvalue (ctxVol .int) (volDeref .int) false false true = true := by
  decide

/-- A pointer object `p` of type `int *` qualified by `q`, the function
whose only object it is, and `p += 1` and `p++` on it, as the frontend
gives them. -/
def qIntPtrTy (q : Ast.Quals) : Ast.QualType := .mk (.pointer intTy) q none
def ctxPtrObj (q : Ast.Quals) : Frontend.Typed.Ctx :=
  { P := default, vars := [{ name := "p", type := qIntPtrTy q, align := 8, loc := pos0 }] }
def ptrObj (q : Ast.Quals) : Ast.Expr := .mk (.var (.local "p")) (qIntPtrTy q) .lvalue pos0
def ptrAddTo (q : Ast.Quals) : Ast.Expr :=
  .mk (.ptrCompoundAssign (ptrObj q) (.mk (.intConst 1) intTy .rvalue pos0) 4 false) (qIntPtrTy {}) .rvalue pos0
def ptrInc (q : Ast.Quals) : Ast.Expr := .mk (.ptrIncDec false true (ptrObj q) 4) (qIntPtrTy {}) .rvalue pos0

/-- **A volatile pointer object's `p += 1` is refused at every `vol`**
(`ptrCompoundAssign`), and the ordinary pointer's is typed at both. -/
theorem typed_vol_ptrcompound_refused :
    Frontend.Typed.expr (ctxPtrObj { volatile := true }) (ptrAddTo { volatile := true }) false false true = false ∧
      Frontend.Typed.expr (ctxPtrObj { volatile := true }) (ptrAddTo { volatile := true }) = false ∧
      Frontend.Typed.expr (ctxPtrObj {}) (ptrAddTo {}) false false true = true ∧
      Frontend.Typed.expr (ctxPtrObj {}) (ptrAddTo {}) = true := by
  decide

/-- **A volatile pointer object's `p++` is refused at every `vol`**
(`ptrIncDec`), and the ordinary pointer's is typed at both. -/
theorem typed_vol_ptrincdec_refused :
    Frontend.Typed.expr (ctxPtrObj { volatile := true }) (ptrInc { volatile := true }) false false true = false ∧
      Frontend.Typed.expr (ctxPtrObj { volatile := true }) (ptrInc { volatile := true }) = false ∧
      Frontend.Typed.expr (ctxPtrObj {}) (ptrInc {}) false false true = true ∧
      Frontend.Typed.expr (ctxPtrObj {}) (ptrInc {}) = true := by
  decide

/-- `*p += 1.0` for `p` a pointer to `q`, computed in `double`, as the
frontend gives it, and the function whose only object is `p`. -/
def ctxPtr (q : Ast.QualType) : Frontend.Typed.Ctx :=
  { P := default, vars := [{ name := "p", type := .mk (.pointer q) {} none, align := 8, loc := pos0 }] }
def fAddTo (q : Ast.QualType) : Ast.Expr :=
  .mk (.compoundAssign .add .double
    (.mk (.deref (.mk (.conv .lvalue (.mk (.var (.local "p")) (.mk (.pointer q) {} none) .lvalue pos0) false false [])
      (.mk (.pointer q) {} none) .rvalue pos0) false) q .lvalue pos0)
    (.mk (.floatConst (.binary64 0x3FF0000000000000)) (.mk (.float .double) {} none) .rvalue pos0)
    (.mk (.float .double) {} none) .usualArith .assign false) (.mk (.int .int) {} none) .rvalue pos0

/-- **A floating compound assignment keeps its left operand strict**
(c-2a-iii-0): at `vol := true`, `*p += 1.0` on a `volatile int` is
refused, the C semantics having no volatile step computed in `double`
(`Red.fcompound`, `C.VolRMWRedex`); on an `int` it is typed with the
floats slice, at either `vol`. -/
theorem typed_vol_fcompound_strict :
    Frontend.Typed.expr (ctxPtr (volTy .int)) (fAddTo (volTy .int)) true false true = false ∧
      Frontend.Typed.expr (ctxPtr intTy) (fAddTo intTy) true false true = true ∧
      Frontend.Typed.expr (ctxPtr intTy) (fAddTo intTy) true = true := by
  decide

/-- The intake's refusal of `_Bool` reads a `volatile _Bool` as `_Bool`
(`Slice.notBoolTy`), and not a `volatile int`. -/
theorem slice_notBool_vol : Frontend.Slice.notBoolTy #[] (volTy .bool) = false ∧ Frontend.Slice.notBoolTy #[] (volTy .int) = true := by decide

-- The selectors at `vol := true` (`sliceV?`, `elemV?`): a fixed array of
-- volatile elements, nested; no zero-length row; a volatile `double`
-- element refused (`QualType.flt?`'s qualifiers); a GNU type alignment
-- (`Quals.align`) refused; at `vol := false`, the strict views.
#guard Frontend.Slice.QualType.sliceAt? #[] true (.mk (.pointer (.mk (.array (.mk (.array (volTy .int) (.fixed 3)) {} none) (.fixed 2)) {} none)) {} none) =
  some (.ptr (.arr (.arr (.int .int) 3) 2))
#guard Frontend.Slice.QualType.sliceAt? #[] false (.mk (.pointer (.mk (.array (.mk (.array (volTy .int) (.fixed 3)) {} none) (.fixed 2)) {} none)) {} none) = none
#guard Frontend.Slice.QualType.elemAt? #[] true (.mk (.array (volTy .int) (.fixed 2)) {} none) = some (.arr (.int .int) 2)
#guard Frontend.Slice.QualType.elemAt? #[] false (.mk (.array (volTy .int) (.fixed 2)) {} none) = none
#guard Frontend.Slice.QualType.elemAt? #[] true (.mk (.array (volTy .int) (.fixed 0)) {} none) = none
#guard Frontend.Slice.QualType.elemAt? #[] true (.mk (.array (volTy .int) .incomplete) {} none) = none
#guard Frontend.Slice.QualType.elemAt? #[] true (.mk (.float .double) { volatile := true } none) = none
#guard Frontend.Slice.QualType.elemAt? #[] true (.mk (.float .double) {} none) = some (.flt .double)
#guard Frontend.Slice.QualType.sliceAt? #[] true (.mk (.int .int) { volatile := true, align := 8 } none) = none
#guard Frontend.Slice.QualType.sliceAt? #[] true (volTy .int) = some (.int .int)
#guard Frontend.Slice.QualType.sliceAt? #[] false (volTy .int) = none
-- A pointer to `volatile void` and to a volatile composite (`sliceV?`'s
-- two pointer-target arms); `float` as `double` (`QualType.flt?`); the
-- integer kinds outside `intKindOk` (`__int128`, `unsigned __int128`,
-- a bit-field's), refused volatile too, against `long`.
#guard Frontend.Slice.QualType.sliceAt? #[] true (.mk (.pointer (.mk .void { volatile := true } none)) {} none) = some (.ptr .void)
#guard Frontend.Slice.QualType.sliceAt? #[] false (.mk (.pointer (.mk .void { volatile := true } none)) {} none) = none
#guard Frontend.Slice.QualType.sliceAt? #[] true (.mk (.pointer (.mk (.composite 0) { volatile := true } none)) {} none) = some (.ptr (.comp 0))
#guard Frontend.Slice.QualType.sliceAt? #[] false (.mk (.pointer (.mk (.composite 0) { volatile := true } none)) {} none) = none
#guard Frontend.Slice.QualType.elemAt? #[] true (.mk (.float .float) { volatile := true } none) = none
#guard Frontend.Slice.QualType.elemAt? #[] true (.mk (.float .float) {} none) = some (.flt .float)
#guard Frontend.Slice.QualType.sliceAt? #[] true (.mk (.int .int128) { volatile := true } none) = none
#guard Frontend.Slice.QualType.sliceAt? #[] true (.mk (.int .uint128) { volatile := true } none) = none
#guard Frontend.Slice.QualType.sliceAt? #[] true (.mk (.int (.bits true 3)) { volatile := true } none) = none
#guard Frontend.Slice.QualType.sliceAt? #[] true (.mk (.int .long) { volatile := true } none) = some (.int .long)

/-- `int (*)(int)`, a pointer to a function of the slice (fn-ptr F3a). -/
def fnIntPtrTy : Ast.QualType :=
  .mk (.pointer (.mk (.function (.mk (.mk (.int .int) {} none) [.mk (.int .int) {} none] false true)) {} none)) {} none

/-- **A pointer to a function at `vol := true`** (c-2a-iii-0, with fn-ptr
F3a): `sliceV?` gives one with no pointer to volatile in its signature
`slice?`'s type, so `vol := true` keeps every function pointer
`vol := false` has. -/
theorem slice_sliceV_fnptr :
    Frontend.Slice.QualType.sliceAt? #[] true fnIntPtrTy = Frontend.Slice.QualType.sliceAt? #[] false fnIntPtrTy ∧
      (Frontend.Slice.QualType.sliceAt? #[] false fnIntPtrTy).isSome = true := by
  decide

-- Calls through, comparisons of and null constants for function
-- pointers are typed at `vol := true` wherever at `vol := false`; a
-- volatile function pointer object is refused at every flag (`sliceV?`
-- keeps a pointer to a function strict: the lowering makes no volatile
-- access of one, `Lower.volOk`; a completeness limit, #1370); a signature
-- with a pointer to volatile is typed at `vol := true` (#1190 (a)), but
-- not with `vla`, whose call types stay strict (`Typed.funTypeOkV`).
#guard typedFlags "int g(int x) { return x; } int f(void) { int (*p)(int) = g; return p(1); }" = some [true, true, false, false, true, true, false, false]
#guard typedFlags "int g(int x) { return x; } int f(void) { int (*p)(int) = g; return p == g; }" = some [true, true, false, false, true, true, false, false]
#guard typedFlags "int g(int x) { return x; } int f(void) { int (*p)(int) = 0; return p != 0; }" = some [true, true, true, true, true, true, true, true]
#guard typedFlags "int g(int x) { return x; } int f(void) { int (*volatile p)(int) = g; return p(1); }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "int g(volatile int *x) { return *x; } int f(volatile int *q) { int (*p)(volatile int *) = g; return p(q); }" = some [false, true, false, false, false, true, false, false]
-- A pointer to volatile as the result of a call through a function
-- pointer, and as a trailing argument of a variadic call (its type
-- unchanged by the default argument promotions, C17 6.5.2.2p7): typed at
-- `vol := true` without `vla`, as the parameter is (their lowering:
-- `LowerTestsVolatile`, after `accPub`'s identity-cast guard).
#guard typedFlags "volatile int *g(volatile int *x) { return x + 1; } int f(volatile int *q) { volatile int *(*p)(volatile int *) = g; return *p(q); }" = some [false, true, false, false, false, true, false, false]
#guard typedFlags "int g(int n, ...); int f(volatile int *p) { return g(1, p); }" = some [false, true, false, false, false, true, false, false]

/-- `void (*volatile)(void)`: a volatile object holding a pointer to a
function. -/
def volFnPtrTy : Ast.QualType :=
  .mk (.pointer (.mk (.function (.mk (.mk .void {} none) [] false true)) {} none)) { volatile := true } none

/-- The source of `vol_fnptr_accesses`: a call through a volatile
function pointer object `fp` (a read of it) and a store to it. -/
def volFnPtrSrc : String :=
  "void g(void){} void (* volatile fp)(void) = g; int main(void){ fp(); fp = g; return 0; }"

-- The frontend gives `fp` the volatile type `volFnPtrTy`, and the
-- program is refused at every flag: `sliceV?` has no volatile pointer to
-- a function (a completeness limit, #1370).
#guard typedFlags volFnPtrSrc = some [false, false, false, false, false, false, false, false]
#guard (match parse volFnPtrSrc with
  | .ok p => (p.globals.toList.find? (fun (g : Ast.GlobalVar) => g.symbol == "fp")).map (·.type)
  | .error _ => none) = some volFnPtrTy

/-- `void (*)(void)`, the non-volatile control of `volFnPtrTy`. -/
def fnVoidPtrTy : Ast.QualType :=
  .mk (.pointer (.mk (.function (.mk (.mk .void {} none) [] false true)) {} none)) {} none

/-- `void (*volatile[2][3])(void)`, a fixed array of volatile function
pointer objects (`volatile A` with `typedef void (*F)(void); typedef F
A[2][3];`, the qualifier on every level). -/
def volFnPtrArrTy : Ast.QualType :=
  .mk (.array (.mk (.array volFnPtrTy (.fixed 3)) { volatile := true } none) (.fixed 2)) { volatile := true } none

/-- `void (*[2][3])(void)`, the non-volatile control of `volFnPtrArrTy`. -/
def fnVoidPtrArrTy : Ast.QualType :=
  .mk (.array (.mk (.array fnVoidPtrTy (.fixed 3)) {} none) (.fixed 2)) {} none

/-- **A volatile pointer to a function is refused at `vol := true`**
(#1370): `sliceV?` and `elemV?` take the strict view of a pointer to a
function, so `void (*volatile)(void)`, and a pointer to one, have no slice
type at either flag, while the non-volatile `void (*)(void)` keeps its
type at both (the lowering makes no volatile access of a pointer to a
function: `Lower.volOk`). A volatile object pointer to a function
pointer, `void (**volatile)(void)`, keeps its type at `vol := true`: the
refusal is of the volatile function pointer object only. -/
theorem sliceV_volFnPtr_refused :
    Frontend.Slice.QualType.sliceAt? #[] true volFnPtrTy = none ∧
      Frontend.Slice.QualType.elemAt? #[] true volFnPtrTy = none ∧
      Frontend.Slice.QualType.sliceAt? #[] true (.mk (.pointer volFnPtrTy) {} none) = none ∧
      Frontend.Slice.QualType.sliceAt? #[] false volFnPtrTy = none ∧
      Frontend.Slice.QualType.sliceAt? #[] false (.mk (.pointer volFnPtrTy) {} none) = none ∧
      (Frontend.Slice.QualType.sliceAt? #[] true fnVoidPtrTy).isSome = true ∧
      Frontend.Slice.QualType.sliceAt? #[] true fnVoidPtrTy =
        Frontend.Slice.QualType.sliceAt? #[] false fnVoidPtrTy ∧
      (Frontend.Slice.QualType.elemAt? #[] true fnVoidPtrTy).isSome = true ∧
      (Frontend.Slice.QualType.sliceAt? #[] true (.mk (.pointer fnVoidPtrTy) {} none)).isSome = true ∧
      (Frontend.Slice.QualType.sliceAt? #[] true (.mk (.pointer fnVoidPtrTy) { volatile := true } none)).isSome = true ∧
      Frontend.Slice.QualType.sliceAt? #[] true (.mk (.pointer volFnPtrArrTy) {} none) = none ∧
      (Frontend.Slice.QualType.sliceAt? #[] true (.mk (.pointer fnVoidPtrArrTy) {} none)).isSome = true := by
  decide

-- The read of `fp` alone, refused at every flag, against the same read,
-- and `volFnPtrSrc`'s call and store, of a non-volatile function pointer
-- object (typed at both values of `vol`).
#guard typedFlags "void g(void){} void (* volatile fp)(void) = g; int main(void){ void (*q)(void) = fp; return q == 0; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "void g(void){} void (* fp)(void) = g; int main(void){ void (*q)(void) = fp; return q == 0; }" = some [true, true, true, true, true, true, true, true]
#guard typedFlags "void g(void){} void (* fp)(void) = g; int main(void){ fp(); fp = g; return 0; }" = some [true, true, false, false, true, true, false, false]
-- A store alone to the volatile function pointer object, refused at every
-- flag, against the same store to a non-volatile one; a volatile object
-- pointer to a function pointer, typed at `vol := true`; an array of
-- function pointers behind a pointer to volatile, refused at every flag,
-- against the non-volatile array; and a volatile function pointer
-- parameter the body never reads, refused at every flag (its entry is a
-- read), against the non-volatile parameter.
#guard typedFlags "void g(void){} void (* volatile fp)(void) = g; int main(void){ fp = 0; return 0; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "void g(void){} void (* fp)(void) = g; int main(void){ fp = 0; return 0; }" = some [true, true, true, true, true, true, true, true]
#guard typedFlags "typedef void (*F)(void); int f(F *volatile slot) { return slot == 0; }" = some [false, true, false, false, false, true, false, false]
#guard typedFlags "typedef void (*F)(void); typedef F A[2][3]; int f(volatile A *p) { return (*p)[1][2] == 0; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "typedef void (*F)(void); typedef F A[2][3]; int f(A *p) { return (*p)[1][2] == 0; }" = some [true, true, true, true, true, true, true, true]
#guard typedFlags "typedef void (*F)(void); void f(volatile F cb) { (void)0; }" = some [false, false, false, false, false, false, false, false]
-- An automatic volatile function pointer object initialised and never
-- read, refused at every flag, against the non-volatile control.
#guard typedFlags "typedef void (*F)(void); void f(void) { F volatile fp = 0; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "typedef void (*F)(void); void f(void) { F fp = 0; }" = some [true, true, true, true, true, true, true, true]
#guard typedFlags "typedef void (*F)(void); void f(F cb) { (void)0; }" = some [true, true, true, true, true, true, true, true]
-- After fn-ptr F3b-i's merge with the flag: its arms refuse the volatile
-- object at every flag too, as above. `&g` stored to it (the
-- `&f` arm), a function-pointer argument read from it (a parameter of a
-- function pointer type), a conversion between two function pointer
-- types of its value (the fn-to-fn `pointerToPointer` arm) and `&*fp`
-- (the `deref` arm under `&`).
#guard typedFlags "void g(void){} void (* volatile fp)(void) = &g; int main(void){ fp(); fp = &g; return 0; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "void g(void){} void (* volatile fp)(void) = g; void run(void (*cb)(void)) { cb(); } int main(void){ run(fp); return 0; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "int h(int x) { return x; } int (* volatile fp)(int) = h; int main(void){ long (*q)(long) = (long (*)(long))fp; return q == 0; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "void g(void){} void (* volatile fp)(void) = g; int main(void){ (&*fp)(); return 0; }" = some [false, false, false, false, false, false, false, false]
-- The `&g` store alone, refused, and the four forms of a non-volatile
-- function pointer object, typed at `vol := true` as at `vol := false`.
#guard typedFlags "void g(void){} void (* volatile fp)(void) = &g; int main(void){ fp = &g; return 0; }" = some [false, false, false, false, false, false, false, false]
#guard typedFlags "void g(void){} void (* fp)(void) = &g; int main(void){ fp = &g; return 0; }" = some [true, true, false, false, true, true, false, false]
#guard typedFlags "void g(void){} void (* fp)(void) = g; void run(void (*cb)(void)) { cb(); } int main(void){ run(fp); return 0; }" = some [true, true, false, false, true, true, false, false]
#guard typedFlags "int h(int x) { return x; } int (* fp)(int) = h; int main(void){ long (*q)(long) = (long (*)(long))fp; return q == 0; }" = some [true, true, true, true, true, true, true, true]
#guard typedFlags "void g(void){} void (* fp)(void) = g; int main(void){ (&*fp)(); return 0; }" = some [true, true, false, false, true, true, false, false]

/-- **Each access to a volatile function pointer object is a volatile
access** (c-2a-iii-0, with fn-ptr F3a): the C semantics judges the read
of `fp` (its lvalue conversion, the callee of `fp()`) and the store
`fp = g` as `C.VolRedex`es, so they step only by `C.VolStep` (an event)
or are undefined (`Step.volUB`), never a plain `Red.load`/`Red.assign`
(which ask a non-volatile lvalue). -/
theorem vol_fnptr_accesses (e l : Ast.Expr) (he : e.ty = volFnPtrTy) (hl : l.ty = volFnPtrTy) :
    (∀ (a b c) (ty : Ast.QualType) p fp,
      C.VolRedex Target.x86_64_linux #[] (.op (.conv .lvalue e a b c) ty [.loc p fp])) ∧
    (∀ (r : Ast.Expr) (ty : Ast.QualType) p fp v fv,
      C.VolRedex Target.x86_64_linux #[] (.op (.assign l r) ty [.loc p fp, .val v fv])) := by
  refine ⟨fun a b c ty p fp => ?_, fun r ty p fp v fv => ?_⟩ <;>
    simp only [C.VolRedex, he, hl] <;> exact ⟨rfl, by decide, by simp [volFnPtrTy, C.IsCplx, Ast.QualType.ty]⟩

/-- **`Progress.convOk`'s body is the one it had before the flag `vol`**
(c-2a-iii-0): its `Typed.isPtr e` now takes `vol := false` by default,
which moves its statement-deps fingerprint; written out, at the strict
view `QualType.slice?`, the body is main's (with fn-ptr F3a's exclusion
of a pointer to a function), by `rfl`. -/
theorem convOk_body_pin (k : Ast.ConvKind) (e : Ast.Expr) :
    Proof.Progress.convOk #[] k e =
      !(Frontend.Typed.intConv k && k != .cast &&
        (match Frontend.Slice.QualType.slice? #[] e.ty with
          | some (.ptr (.fn _ _)) => false
          | some (.ptr _) => true
          | _ => false)) := rfl

/-- `double`, and the constant `1.0`. -/
def dblTy : Ast.QualType := .mk (.float .double) {} none
def oneD : Ast.Expr := .mk (.floatConst (.binary64 0x3FF0000000000000)) dblTy .rvalue pos0

/-- With floats, `(p, 1.0)` of type `double` is a node of the floats slice
(`Typed.fltNode`), and `(void)1.0` one of `node'`; without them the
comma is refused. -/
theorem typed_flt_nodes :
    (Frontend.Typed.expr ctxPv (.mk (.comma readP oneD) dblTy .rvalue pos0) true = true ∧
      Frontend.Typed.expr ctxPv (.mk (.comma readP oneD) dblTy .rvalue pos0) = false) ∧
    Frontend.Typed.expr ctxPv (.mk (.conv .toVoid oneD false false []) voidTy .rvalue pos0) true = true := by
  decide

/-- `double f(void) { return 1.0; }`, alone in a unit. -/
def dblFn : Ast.FunctionDecl :=
  { constFn with type := Ast.FunType.mk dblTy [] false true, body := some (jumpBody (.block #[] #[.ret (some oneD)])) }

def dblUnit : Ast.Program := { (default : Ast.Program) with functions := #[dblFn] }

/-- **The typing facts' pin** (`Typed.check` is `checkAt true`, #692): a
floating result is refused off the floats slice, and accepted by the
typing facts of the language the compiler accepts. -/
theorem typed_check_pin : (Frontend.Typed.checkAt false dblUnit false true, Frontend.Typed.check dblUnit) = (false, true) := by
  decide +kernel

/- Each operand is checked once (`Typed.fltNode`): 40 nested floating
conditionals check in linear time. -/
#guard typedAt ("double f(int c) { return " ++ String.join (List.replicate 40 "c ? 0.0 : (") ++ "1.0" ++
  String.join (List.replicate 40 ")") ++ "; }") = some (false, true)

/-! The stores a string initialisation lowers to (`Lower.strStores`, then
`Lower.zeroLoop`): for `char s[26]` from 22 letters, the 23 bytes copied
in pieces of 8, 8, 4, 2 and 1 bytes, then a loop zeroing the 3 elements
left (its body one store of a zero byte); for the exact fit `char t[2] = "ab"`, one store of the 2 bytes and
no terminator; for `char u[3] = "x"`, the 2 bytes `x` and its null, then
one store, no loop, for the one element left; for the exact fit
`unsigned short w[2] = u"ab"`, one store of its 4 bytes. -/

def strSrc : String :=
  "int f(void) { char s[26] = \"abcdefghijklmnopqrstuv\"; char t[2] = \"ab\"; char u[3] = \"x\"; " ++
  "unsigned short w[2] = u\"ab\"; return s[0] + t[0] + u[0] + w[0]; }"

/-- The body of the function named `f` in the lowered source `src`
(`lowerSrc`, the raw lowering of the unpruned AST: a source the driver
accepts only after `prune`, `return sizeof "abc";` say, gives `none`). -/
def bodyOf (src : String) (f : String) : Option Lc.Stmt :=
  match lowerSrc src with
  | .ok u => (u.funcs.find? (·.name.name == f)).map (·.body)
  | .error _ => none

#guard (bodyTags strSrc "f").filter (fun (t : String) => t.startsWith "init" || t == "loop") =
  ["b64", "b64", "b32", "b16", "b8", "loop", "b8", "b16", "b16", "b8", "b32"].map fun w =>
    if w == "loop" then w else s!"init VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.{w}) false"
#guard (bodyOf strSrc "f").map UnionZero.zeroLoops = some [(some 3, 1, some 0, some 1)]
#guard (bodyOf strSrc "f").map (UnionZero.consts · |>.2) =
  some [0x6867666564636261, 0x706f6e6d6c6b6a69, 0x74737271, 0x7675, 0, 0, 0x6261, 0x78, 0, 0x620061]

/-- The alignment each `init` of a statement claims. -/
def initAligns : Lc.Stmt → List Nat
  | .instr (.init _ _ al) => [al]
  | .seq a b | .ite _ a b => initAligns a ++ initAligns b
  | .block b | .loop b | .scope _ b | .label _ b | .switch _ b | .case _ _ _ b | .dflt _ b => initAligns b
  | _ => []

/-- The slot of a pointer, its offset there, and whether a variable
index was added to it, from the `ptrAdd`s seen so far (`env`, by
temporary). -/
def slotOff (env : List (Nat × (Nat × Int × Bool))) : IR.Expr .ptr → Option (Nat × Int × Bool)
  | .slot s => some (s, 0, false)
  | .temp x => env.lookup x.idx
  | _ => none

/-- The destinations of a statement's `.init` instructions (and the
`base` entries below), in order: `init s:o` for
an `init` at offset `o` of slot `s`, `init s:o+i` for one through the
pointer a `ptrAdd` of a variable index made from offset `o` of slot `s`
(a zero loop's store), `init ?` for any other address; and `base s:o`
for each such `ptrAdd`. -/
def initDests : Lc.Stmt → List (Nat × (Nat × Int × Bool)) → List String × List (Nat × (Nat × Int × Bool))
  | .instr (.ptrAdd x p k sc _), env => match slotOff env p, UnionZero.cInt? k with
    | some (s, o, false), some c => ([], (x.idx, (s, o + c * sc, false)) :: env)
    | some (s, o, false), none => ([s!"base {s}:{o}"], (x.idx, (s, o, true)) :: env)
    | _, _ => ([], env)
  | .instr (.init a _ _), env =>
    ([match slotOff env a with
      | some (s, o, false) => s!"init {s}:{o}"
      | some (s, o, true) => s!"init {s}:{o}+i"
      | none => "init ?"], env)
  | .seq a b, env => let (l, e) := initDests a env; let (l', e') := initDests b e; (l ++ l', e')
  | .ite _ a b, env => let (l, e) := initDests a env; let (l', e') := initDests b e; (l ++ l', e')
  | .block b, env | .loop b, env | .scope _ b, env | .label _ b, env | .switch _ b, env
  | .case _ _ _ b, env | .dflt _ b, env => initDests b env
  | _, env => ([], env)

/-! A member at an odd offset and a 32-bit exact fit: `struct P p =
{'a', "abcdefgh"}` zeroes the structure (a loop of byte stores), stores
`c` (converted, so no constant), then the 9 bytes of `m` at offset 1 in
pieces of 8 and 1 bytes, each store claiming alignment 1 (a character array
has natural alignment 1, and `m` is at offset 1, in the x86-64 layout,
C17 6.2.8), and `unsigned int w[1] =
U"\x10ffff"` is one 32-bit store, no terminator (C17 6.7.9p15), and
`unsigned short v[3] = u"\x1234"` one 32-bit store of the unit and its
null, then one 16-bit zero store at byte 4 for its one-element tail. -/

def strSrc2 : String :=
  "struct P { char c; char m[9]; }; int g(void) { struct P p = {'a', \"abcdefgh\"}; " ++
  "unsigned int w[1] = U\"\\x10ffff\"; unsigned short v[3] = u\"\\x1234\"; return p.m[0] + (int)w[0] + v[2]; }"

#guard (bodyTags strSrc2 "g").filter (fun (t : String) => t.startsWith "init" || t == "loop") =
  ["loop", "b8", "b8 true", "b64", "b8", "b32", "b32", "b16"].map fun w =>
    if w == "loop" then w else if w == "b8 true" then "init VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b8) true"
    else s!"init VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.{w}) false"
#guard (bodyOf strSrc2 "g").map initAligns = some [1, 1, 1, 1, 1, 1, 1]
-- The destinations, `slot:offset` (`p` slot 0, `w` 1, `v` 2): the
-- structure's zero loop from 0:0, `c` at 0:0, `m`'s pieces at 0:1 and
-- 0:9, `w` at 1:0, `v` at 2:0 and its tail at 2:4 (the last three bases
-- are the `return`'s element reads).
#guard (bodyOf strSrc2 "g").map (initDests · [] |>.1) =
  some ["base 0:0", "init 0:0+i", "init 0:0", "init 0:1", "init 0:9", "init 1:0", "init 2:0", "init 2:4",
    "base 0:1", "base 1:0", "base 2:0"]
-- For `strSrc` (`s` slot 0, `t` 1, `u` 2, `w` 3): `s`'s pieces at 0, 8,
-- 16, 20 and 22, its zero loop from 0:23 storing through the loop's pointer
-- (`0:23+i`); `t` at 1:0; `u` at 2:0, its
-- one-element tail at 2:2; `w` at 3:0 (then the `return`'s reads).
#guard (bodyOf strSrc "f").map (initDests · [] |>.1) =
  some ["init 0:0", "init 0:8", "init 0:16", "init 0:20", "init 0:22", "base 0:23", "init 0:23+i", "init 1:0", "init 2:0",
    "init 2:2", "init 3:0", "base 0:0", "base 1:0", "base 2:0", "base 3:0"]
#guard (bodyOf strSrc2 "g").map (UnionZero.consts · |>.2) = some [0, 0x6867666564636261, 0, 0x10ffff, 0x1234, 0]
/-! ### Reads of pointers to functions are marked

Outside the slice for now (`Slice.checkFunType` refuses a parameter or
result that is one, the object type checks a local one, and only direct
calls are taken), so lowered without the source predicates
(`Lower.unit`). A load of a pointer to a function is
marked (`LoadKind.fnPtr`), so that it reads C's chunk (`Chunk.fnPtr`); a
load of an object pointer is not. A parameter or result that is a
pointer to a function is marked in the signature (`Sig.fnParams`,
`Sig.fnRet`), so that `Lc` and `Cfg` read it from the ABI as C does
(`Cfg.OfAbi.fnPtr`). -/

#guard bodyTagsAny "int f(void); int g(void) { int (*p)(void) = f; return p(); }" "g" =
  ["scope [0]", "init VerifiedCC.IR.Sty.ptr", "load VerifiedCC.IR.Sty.ptr fnptr", "call indirect", "ret value", "end"]
#guard bodyTagsAny "int g(int (*q)(void)) { return q(); }" "g" =
  ["scope []", "load VerifiedCC.IR.Sty.ptr fnptr", "call indirect", "ret value", "end"]
#guard bodyTagsAny "int *g(int **q) { return *q; }" "g" =
  ["scope []", "load VerifiedCC.IR.Sty.ptr char", "load VerifiedCC.IR.Sty.ptr char", "ret value", "end"]
-- Only the immediate pointee counts (C17 6.7.6.1): a pointer to a pointer
-- to a function is read as an object pointer (`char`, since #839), the
-- pointer it points to marked `fnptr`.
#guard bodyTagsAny "typedef int (*FP)(void); FP g(FP *p) { return *p; }" "g" =
  ["scope []", "load VerifiedCC.IR.Sty.ptr char", "load VerifiedCC.IR.Sty.ptr fnptr", "ret value", "end"]

/-- The ABI types of the parameters and the result of the function
named `f`, lowered without the source predicates. -/
def abiTysAny (src : String) (f : String) : Option (List AbiTy × Option AbiTy) :=
  match parse src with
  | .error _ => none
  | .ok p => match Lower.unit Target.x86_64_linux p with
    | .ok u => (u.funcs.find? (·.name.name == f)).map fun fn => (fn.abiParams, fn.sig.abiRet)
    | .error _ => none

#guard abiTysAny "int (*h(int (*q)(void), int *r))(void) { (void)r; return q; }" "h" =
  some ([⟨.ptr, true⟩, ⟨.ptr, false⟩], some ⟨.ptr, true⟩)
#guard abiTysAny "int *h(int *r) { return r; }" "h" = some ([⟨.ptr, false⟩], some ⟨.ptr, false⟩)
#guard abiTysAny "typedef int (*FP)(void); FP g(FP *p) { return *p; }" "g" = some ([⟨.ptr, false⟩], some ⟨.ptr, true⟩)
#guard abiTysAny "typedef int (*FP)(void); FP *g(FP *p) { return p; }" "g" = some ([⟨.ptr, false⟩], some ⟨.ptr, false⟩)

-- A member read through a typedef and a qualifier, and a parameter of
-- function type (adjusted to a pointer, C17 6.7.6.3p8), are marked too.
#guard bodyTagsAny "typedef int F(void); struct S { F *const cb; }; int g(struct S *s) { return s->cb(); }" "g" =
  ["scope []", "load VerifiedCC.IR.Sty.ptr char", "ptrAdd 1", "load VerifiedCC.IR.Sty.ptr fnptr", "call indirect", "ret value",
    "end"]
#guard bodyTagsAny "typedef int F(void); int g(F cb) { return cb(); }" "g" =
  ["scope []", "load VerifiedCC.IR.Sty.ptr fnptr", "call indirect", "ret value", "end"]
#guard abiTysAny "typedef int F(void); int g(F cb) { return cb(); }" "g" = some ([⟨.ptr, true⟩], some ⟨.cint, false⟩)

/-- The signatures of the calls of a statement. -/
def callSigs : Lc.Stmt → List Sig
  | .instr (.call _ _ sig _) => [sig]
  | .seq a b | .ite _ a b => callSigs a ++ callSigs b
  | .block b | .loop b | .scope _ b | .label _ b | .case _ _ _ b | .dflt _ b | .switch _ b => callSigs b
  | _ => []

/-- The declared signatures of `d` and the signatures of the calls in
function `f`, lowered without the source predicates. -/
def extSigsAny (src : String) (d f : String) : Option (List Sig × List Sig) :=
  match parse src with
  | .error _ => none
  | .ok p => match Lower.unit Target.x86_64_linux p with
    | .ok u => (u.funcs.find? (·.name.name == f)).map fun fn =>
        ((u.decls.filter (·.name.name == d)).map (·.sig), callSigs fn.body)
    | .error _ => none

/-- `extSigsAny` with the calls' trailing argument types (`Sig.vaTys`)
and variadic marks (`Sig.va`) dropped, and those apart: whether the call
is through a variadic prototype, and whether each trailing type is a
pointer. -/
def extSigsVa (src : String) (d f : String) : Option (List Sig × List Sig × List (Bool × List Bool)) :=
  (extSigsAny src d f).map fun (ds, cs) =>
    (ds, cs.map ({ · with vaTys := [], va := false }),
      cs.map fun s => (s.va, s.vaTys.map fun | .pointer _ => true | _ => false))

-- A variadic one's: the declaration marks its named parameters, the call
-- its arguments too, a pointer to a function passed through `...` among
-- them (C17 6.5.2.2p7); the call records the trailing argument's C type,
-- a pointer (`Sig.vaTys`, for `IR.VaEntry`).
#guard extSigsVa "typedef int (*FP)(void); FP pick(void *, ...); FP g(void *p, FP f) { return pick(p, f); }" "pick" "g" =
  some ([{ params := [.ptr], ret := some .ptr, fnParams := [false], fnRet := true }],
    [{ params := [.ptr, .ptr], ret := some .ptr, fnParams := [false, true], fnRet := true }], [(true, [true])])
-- An external function's declaration and its call carry the same marks.
#guard extSigsAny "typedef int (*FP)(void); FP pick(FP, int *); FP g(FP f, int *p) { return pick(f, p); }" "pick" "g" =
  let s : Sig := { params := [.ptr, .ptr], ret := some .ptr, fnParams := [true, false], fnRet := true }
  some ([s], [s])
-- A call through a type that is not variadic records no trailing type,
-- and is not marked variadic.
#guard extSigsVa "int pick(int, int); int g(int a) { return pick(a, a); }" "pick" "g" =
  let s : Sig := { params := [.cint, .cint], ret := some .cint, fnParams := [false, false] }
  some ([s], [s], [(false, [])])
-- A call through a variadic prototype passing no trailing argument is
-- marked (`Sig.va`), with no trailing type: its caller keeps the
-- outgoing area (`Cfg.Func.callsOut`, varargs-defs 1a-ii's option (a)).
#guard extSigsVa "int pick(int, ...); int g(int a) { return pick(a); }" "pick" "g" =
  let s : Sig := { params := [.cint], ret := some .cint, fnParams := [false] }
  some ([s], [s], [(true, [])])

/-- The variadic marks (`Sig.va`) and trailing argument types
(`Sig.vaTys`) of the calls in function `f`, lowered at `floats`
without the source predicates. -/
def callVaF (src : String) (f : String) : Option (List (Bool × List Ast.CType)) :=
  match parse src with
  | .error _ => none
  | .ok p => match Lower.unit Target.x86_64_linux p true with
    | .ok u => (u.funcs.find? (·.name.name == f)).map fun fn =>
        (callSigs fn.body).map fun s => (s.va, s.vaTys)
    | .error _ => none

-- A call through a pointer to a variadic function (fn-ptr F3d) is
-- lowered as a direct one is: marked variadic, with its trailing
-- arguments' C types after the default argument promotions (C17
-- 6.5.2.2p6, 7), here a `float` and a `char` promoted and a `long`; and
-- with no trailing argument, marked, with none.
#guard bodyTagsF "int g(int (*p)(int, ...), char c) { float f = 0.5f; return p(1, f, c, 2L); }" "g" |>.contains "call indirect"
#guard callVaF "int g(int (*p)(int, ...), char c) { float f = 0.5f; return p(1, f, c, 2L); }" "g" =
  some [(true, [.float .double, .int .int, .int .long])]
#guard bodyTagsF "void g(void (*p)(int, ...)) { p(1); }" "g" |>.contains "call indirect"
#guard callVaF "void g(void (*p)(int, ...)) { p(1); }" "g" = some [(true, [])]

/-! ### `va_start` and `va_end` (varargs-defs PR 1b)

The lowering emits a `vaStart` and a `vaEnd` through the pointer `ap`
decays to (`Red.vaStart`, `Red.vaEnd`), in order (`bodyTagsAny`,
`Lower.unit`). The source predicates admit them when, in the
elaborated tree, the builtin is the whole expression of an expression
statement, not inside a statement expression or compound literal, and
its operand is the decay of an automatic `va_list` object named
directly, neither `const` nor `volatile` (`Slice.checkVaUses`); the object is otherwise used as
any object is. -/

/-- The source lowers through the checked entry point (`lower`), with
neither a rejection nor an internal error. -/
def vaLowers (src : String) : Bool :=
  match lowerSrc src with
  | .ok _ => true
  | .error _ => false

def vaSrc : String :=
  "int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); __builtin_va_end(ap); return n; }"

#guard (bodyTagsAny vaSrc "f").filter (fun (t : String) => t == "vaStart" || t == "vaEnd") = ["vaStart", "vaEnd"]
#guard vaLowers vaSrc

/-- The diagnostics' messages, for pinning which `Slice.checkVaUses` check refuses. -/
def rejectionMsgs (src : String) : List String :=
  match parse src with
  | .error e => [e]
  | .ok p => match lower p with
    | .error (.rejected rs) => (rs.map (·.message)).toList
    | _ => []

def vaPre : String :=
  "int vprintf(const char*, __builtin_va_list); void *echo(__builtin_va_list); "

open VerifiedCC.Frontend.Slice (vaPlaceMsg vaOperandMsg) in
/-- The diagnostics' lines and messages. -/
def rejectionLines (src : String) : List (Nat × String) :=
  match parse src with
  | .error e => [(0, e)]
  | .ok p => match lower p with
    | .error (.rejected rs) => (rs.map fun r => ((r.loc.map (·.line)).getD 0, r.message)).toList
    | _ => []

open VerifiedCC.Frontend.Slice (vaPlaceMsg vaOperandMsg)

-- Forwarding the list to a `va_list` parameter is admitted (Quake's shape),
-- and so is a read through a foreign function's alias of it after
-- `va_end`: `va_end` keeps the bytes (docs/C-SEMANTICS.md, c17-1378-1).
#guard vaLowers (vaPre ++ "int f(char *fmt, ...) { __builtin_va_list ap; __builtin_va_start(ap, fmt); vprintf(fmt, ap); __builtin_va_end(ap); return 0; }")
#guard vaLowers (vaPre ++ "int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); void *alias = echo(ap); __builtin_va_end(ap); void *saved; __builtin_memcpy(&saved, (unsigned char *)alias + 16, sizeof saved); return saved != 0; }")
-- The object is used as any object is: returned, copied, read, saved for
-- use after its block, passed for a variadic argument.
#guard vaLowers (vaPre ++ "void *f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); __builtin_va_end(ap); return ap; }")
#guard vaLowers (vaPre ++ "int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); __builtin_va_list c; __builtin_memcpy(c, ap, sizeof ap); __builtin_va_end(ap); return c[0].gp_offset; }")
#guard vaLowers (vaPre ++ "int f(char *fmt, ...) { void *p; { __builtin_va_list ap; __builtin_va_start(ap, fmt); p = ap; } return p != 0; }")
#guard vaLowers (vaPre ++ "int g(int, ...); int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); g(1, ap); __builtin_va_end(ap); return n; }")
-- `sizeof ap` is the constant 24 (C17 6.5.3.4p2: not evaluated), so its
-- function has no load (`Instr.tag` writes one as `load <type>`); the
-- control, reading `n`, has one, so the filter can see a load.
def vaLoads (src : String) : List String :=
  (bodyTagsAny src "f").filter (fun (t : String) => t.startsWith "load")
#guard vaLowers (vaPre ++ "unsigned long f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); __builtin_va_end(ap); return sizeof ap; }")
#guard vaLoads (vaPre ++ "unsigned long f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); __builtin_va_end(ap); return sizeof ap; }") = []
#guard vaLoads (vaPre ++ "unsigned long f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); __builtin_va_end(ap); return n; }") ≠ []
-- A `va_list` local of a nested block or a loop body, and a `va_start` in a
-- `for` initialiser (an expression statement once desugared).
#guard vaLowers (vaPre ++ "int f(char *fmt, ...) { { __builtin_va_list ap; __builtin_va_start(ap, fmt); vprintf(fmt, ap); __builtin_va_end(ap); } return 0; }")
#guard vaLowers (vaPre ++ "int f(char *fmt, ...) { for (int i = 0; i < 2; i++) { __builtin_va_list ap; __builtin_va_start(ap, fmt); vprintf(fmt, ap); __builtin_va_end(ap); } return 0; }")
#guard vaLowers (vaPre ++ "int f(int n, ...) { __builtin_va_list ap; for (__builtin_va_start(ap, n); n; n--) ; __builtin_va_end(ap); return n; }")
-- Placement: an operand (comma, cast to `void`), a `for` step, or inside a
-- statement expression, is refused, with the placement message.
#guard rejectionMsgs (vaPre ++ "int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n), n++; __builtin_va_end(ap); return n; }") = [vaPlaceMsg]
#guard rejectionMsgs (vaPre ++ "int f(int n, ...) { __builtin_va_list ap; (void)__builtin_va_start(ap, n); __builtin_va_end(ap); return n; }") = [vaPlaceMsg]
#guard rejectionMsgs (vaPre ++ "int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); for (; n; __builtin_va_end(ap)) n = 0; return n; }") = [vaPlaceMsg]
#guard (rejectionMsgs (vaPre ++ "int f(int n, ...) { __builtin_va_list ap; ({ for (; n; __builtin_va_start(ap, n)) n = 0; ; }); __builtin_va_end(ap); return n; }")).contains vaPlaceMsg
#guard (rejectionMsgs (vaPre ++ "int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); ({ __builtin_va_end(ap); ; }); return n; }")).contains vaPlaceMsg
-- Each offending builtin has its own diagnostic, at its own line: two
-- misplaced ones in one conditional, and a bad operand beside a good one.
#guard rejectionLines (vaPre ++ "int f(int n, ...) { __builtin_va_list ap, aq;\n__builtin_va_start(ap, n);\nn ? __builtin_va_end(ap)\n  : __builtin_va_end(aq);\nreturn n; }") =
  [(3, vaPlaceMsg), (4, vaPlaceMsg)]
#guard rejectionLines (vaPre ++ "int f(int n, ...) { static __builtin_va_list aq; __builtin_va_list ap;\n__builtin_va_start(ap, n);\n__builtin_va_end(aq);\n__builtin_va_end(ap);\nreturn n; }") =
  [(3, vaOperandMsg)]
/-- The diagnostics' lines, columns and messages. -/
def rejectionCols (src : String) : List (Nat × Nat × String) :=
  match parse src with
  | .error e => [(0, 0, e)]
  | .ok p => match lower p with
    | .error (.rejected rs) => (rs.map fun r => ((r.loc.map (·.line)).getD 0, (r.loc.map (·.col)).getD 0, r.message)).toList
    | _ => []
-- Two misplaced builtins on one line have their own columns, each its
-- call's opening parenthesis (columns 21 and 44).
#guard rejectionCols (vaPre ++ "int f(int n, ...) { __builtin_va_list ap, aq;\n__builtin_va_start(ap, n);\nn ? __builtin_va_end(ap) : __builtin_va_end(aq);\nreturn n; }") =
  [(3, 21, vaPlaceMsg), (3, 44, vaPlaceMsg)]
-- A builtin both misplaced and with a bad operand has one diagnostic, the
-- placement one.
#guard rejectionLines (vaPre ++ "void f(int n, ...) { static __builtin_va_list ap;\n(void)__builtin_va_end(ap);\n}") =
  [(2, vaPlaceMsg)]
/-- `rejectionLines`, only the `Slice.checkVaUses` diagnostics. -/
def vaRejectionLines (src : String) : List (Nat × String) :=
  (rejectionLines src).filter fun (_, m) => m == vaPlaceMsg || m == vaOperandMsg
-- Inside a statement expression or a compound literal's initialiser, each
-- builtin is misplaced, at its own line, with a bad operand still placement
-- only.
#guard vaRejectionLines (vaPre ++ "int f(int n, ...) { __builtin_va_list ap;\n__builtin_va_start(ap, n);\n({\n__builtin_va_end(ap);\n__builtin_va_end(ap);\n});\nreturn n; }") =
  [(4, vaPlaceMsg), (5, vaPlaceMsg)]
#guard vaRejectionLines (vaPre ++ "int f(int n, ...) { __builtin_va_list ap; static __builtin_va_list aq;\nint k = (int){\n(__builtin_va_start(ap, n),\n__builtin_va_end(aq), 1)};\nreturn k; }") =
  [(3, vaPlaceMsg), (4, vaPlaceMsg)]
-- The restriction applies to the elaborated tree: a GNU `return` of a
-- `void` builtin in a `void` function is an expression statement and a
-- return there, and a `_Generic` selection is its selected association
-- (C17 6.5.1.1p3), so both are admitted as that statement and operand.
#guard vaLowers (vaPre ++ "void f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); return __builtin_va_end(ap); }")
#guard vaLowers (vaPre ++ "int f(int n, ...) { __builtin_va_list ap; _Generic(n, int: __builtin_va_start(ap, n), default: (void)0); __builtin_va_end(_Generic(n, int: ap, default: ap)); return n; }")
-- Operand: a static, `const` or member `va_list`, with the operand message
-- at both builtins.
#guard rejectionMsgs (vaPre ++ "int f(int n, ...) { static __builtin_va_list ap; __builtin_va_start(ap, n); __builtin_va_end(ap); return 0; }") = [vaOperandMsg, vaOperandMsg]
#guard rejectionMsgs (vaPre ++ "int f(int n, ...) { const __builtin_va_list ap; __builtin_va_start(ap, n); __builtin_va_end(ap); return 0; }") = [vaOperandMsg, vaOperandMsg]
#guard rejectionMsgs (vaPre ++ "struct s { __builtin_va_list ap; }; int f(int n, ...) { struct s x; __builtin_va_start(x.ap, n); __builtin_va_end(x.ap); return n; }") = [vaOperandMsg, vaOperandMsg]
-- A `volatile` list (its element's qualifier, C17 6.7.3p10) has the operand
-- message at each builtin, beside the typing refusals.
#guard vaRejectionLines (vaPre ++ "int f(int n, ...) { volatile __builtin_va_list ap;\n__builtin_va_start(ap, n);\n__builtin_va_end(ap);\nreturn 0; }") =
  [(2, vaOperandMsg), (3, vaOperandMsg)]

/-! ### `va_arg` (varargs-defs PR 2)

The lowering emits one `vaArg` through the pointer `ap` decays to, at
`T`'s IR type, for a promoted `T` of one eightbyte or `double`
(`Lower.vaArgTyOk`); the intake admits such a `va_arg` through a pointer
to a `va_list` structure neither `const` nor `volatile`, naming no
structure or union (`Slice.vaArgAt`, run by `Slice.checkVaUses` on every
full expression of every definition, variadic or not, statement
expressions included), and refuses every other one with its case's
message. The list read must be an automatic `va_list` object of the
function, named directly, that does not escape (`slice.va-arg-list`). -/

open VerifiedCC.Frontend.Slice (vaArgOperandMsg vaArgFloatMsg vaArgPromotedMsg vaArgWideMsg vaArgAggMsg
  vaArgOtherMsg vaArgCompMsg vaArgListMsg vaArgEnumPromotedMsg)

def vaArgSrc : String :=
  "int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); int x = __builtin_va_arg(ap, int); " ++
  "long y = __builtin_va_arg(ap, long); char *s = __builtin_va_arg(ap, char *); __builtin_va_end(ap); return x + (int)y + (s != 0); }"

#guard (bodyTagsAny vaArgSrc "f").filter (fun (t : String) => t == "vaStart" || t == "vaArg" || t == "vaEnd") =
  ["vaStart", "vaArg", "vaArg", "vaArg", "vaEnd"]
#guard vaLowers vaArgSrc
-- `double`, `unsigned long long` and a pointer to a function: in.
#guard vaLowers "int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); double d = __builtin_va_arg(ap, double); unsigned long long u = __builtin_va_arg(ap, unsigned long long); int (*g)(int) = __builtin_va_arg(ap, int (*)(int)); __builtin_va_end(ap); return (int)d + (int)u + (g != 0); }"
-- `short` is no type the lowering reads (`Lower.vaArgTyOk`; an argument
-- arrives promoted): the lowering fails, on the `va_arg` itself.
#guard match bodyTagsAny "int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); short x = __builtin_va_arg(ap, short); __builtin_va_end(ap); return x; }" "f" with
  | [m] => (m.splitOn "a va_arg of a type other than int, long, long long").length > 1
  | _ => false

/-- The `va_arg` refusals' messages among a source's. -/
def vaArgMsgs (src : String) : List String :=
  (rejectionMsgs src).filter fun m =>
    [vaArgOperandMsg, vaArgFloatMsg, vaArgPromotedMsg, vaArgWideMsg, vaArgAggMsg, vaArgOtherMsg, vaArgCompMsg,
      vaArgListMsg, vaArgEnumPromotedMsg].contains m

def vaArgOf (ty : String) : String :=
  "int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); __builtin_va_arg(ap, " ++ ty ++ "); __builtin_va_end(ap); return n; }"

-- Each refused type, with its case's message.
#guard vaArgMsgs (vaArgOf "float") = [vaArgFloatMsg]
#guard vaArgMsgs (vaArgOf "short") = [vaArgPromotedMsg]
#guard vaArgMsgs (vaArgOf "_Bool") = [vaArgPromotedMsg]
#guard vaArgMsgs (vaArgOf "unsigned char") = [vaArgPromotedMsg]
#guard vaArgMsgs (vaArgOf "__int128") = [vaArgWideMsg]
#guard vaArgMsgs (vaArgOf "long double") = [vaArgWideMsg]
#guard vaArgMsgs (vaArgOf "float _Complex") = [vaArgWideMsg]
#guard vaArgMsgs (vaArgOf "double _Complex") = [vaArgWideMsg]
#guard vaArgMsgs (vaArgOf "struct P { int a; }") = [vaArgAggMsg]
-- An enumerated type is read as its compatible integer type (docs/design/ENUMS.md
-- E5): `unsigned int` for `E`, `int` for `S`, `unsigned long` for GNU-wide `W`, so
-- they are in and lower; a GCC `packed` one compatible with `unsigned short`
-- arrives promoted to `int`.
#guard vaArgMsgs ("enum E { A }; " ++ vaArgOf "enum E") = []
#guard vaLowers ("enum E { A }; " ++ vaArgOf "enum E")
#guard vaLowers ("enum S { SA = -1 }; " ++ vaArgOf "enum S")
#guard vaLowers ("enum W { WA = 0x100000000 }; " ++ vaArgOf "enum W")
#guard vaArgMsgs ("enum __attribute__((packed)) P { PA = 300 }; " ++ vaArgOf "enum P") = [vaArgEnumPromotedMsg]
-- Naming a structure or union, through a pointer, an array's pointer or a
-- function type (decision 72).
#guard vaArgMsgs ("struct S { int a; }; " ++ vaArgOf "struct S *") = [vaArgCompMsg]
#guard vaArgMsgs ("struct S { int a; }; " ++ vaArgOf "struct S (*)[2]") = [vaArgCompMsg]
#guard vaArgMsgs ("struct S { int a; }; " ++ vaArgOf "int (*)(struct S *)") = [vaArgCompMsg]
#guard vaArgMsgs ("union U { int a; }; " ++ vaArgOf "union U **") = [vaArgCompMsg]
#guard vaArgMsgs (vaArgOf "void *") = []
#guard vaLowers (vaArgOf "void *")
-- The operand: a pointer to a volatile `va_list` structure.
#guard vaArgMsgs "int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); volatile __builtin_va_list *q = (volatile __builtin_va_list *)&ap; int x = __builtin_va_arg(*q, int); __builtin_va_end(ap); return x; }" =
  [vaArgOperandMsg]
-- A definition that is not variadic, on a file-scope and a static list:
-- the checks run there too; neither list is an automatic object of the
-- function (`slice.va-arg-list`), and the type has its own refusal.
#guard vaArgMsgs "__builtin_va_list g; int f(void) { return (int)__builtin_va_arg(g, float); }" = [vaArgListMsg, vaArgFloatMsg]
#guard vaArgMsgs "int f(void) { static __builtin_va_list s; return __builtin_va_arg(s, short); }" = [vaArgListMsg, vaArgPromotedMsg]
#guard vaArgMsgs "__builtin_va_list g; int f(void) { return __builtin_va_arg(g, int); }" = [vaArgListMsg]
-- The routes by which another function could write the list `va_arg`
-- reads (`slice.va-arg-list`): a shared list a foreign function
-- `va_copy`s into before calling back (C17 7.16.1.2p2 lets it end the
-- copy only after the call returns); `&ap` passed, or `ap` itself (it
-- decays); `ap` stored; and a list that is a member.
#guard vaArgMsgs ("typedef __builtin_va_list va_list; va_list saved; int forward(va_list); " ++
  "int consume(void) { return __builtin_va_arg(saved, int); } " ++
  "int f(int n, ...) { va_list ap; __builtin_va_start(ap, n); int r = forward(ap); __builtin_va_end(ap); return r; }") =
  [vaArgListMsg]
#guard vaArgMsgs "void vfoo(__builtin_va_list *); int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); vfoo(&ap); int x = __builtin_va_arg(ap, int); __builtin_va_end(ap); return x; }" =
  [vaArgListMsg]
#guard vaArgMsgs "void vbar(__builtin_va_list); int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); vbar(ap); int x = __builtin_va_arg(ap, int); __builtin_va_end(ap); return x; }" =
  [vaArgListMsg]
#guard vaArgMsgs "void *keep; int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); keep = ap; int x = __builtin_va_arg(ap, int); __builtin_va_end(ap); return x; }" =
  [vaArgListMsg]
#guard vaArgMsgs "struct W { __builtin_va_list l; }; int f(int n, ...) { struct W w; return __builtin_va_arg(w.l, int); }" =
  [vaArgListMsg]
-- Escapes in an initialiser, in an asm operand and from an inner block;
-- a distinct inner `ap` (shadowing) that escapes does not refuse the
-- outer one; and `va_arg` through a `va_list *` that is not volatile.
#guard vaArgMsgs "int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); void *p = ap; int x = __builtin_va_arg(ap, int); __builtin_va_end(ap); return x + (p != 0); }" =
  [vaArgListMsg]
#guard vaArgMsgs "int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); __asm__ volatile (\"\" : : \"r\"(ap)); int x = __builtin_va_arg(ap, int); __builtin_va_end(ap); return x; }" =
  [vaArgListMsg]
#guard vaArgMsgs "void *keep; int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); { int y = 0; keep = ap; (void)y; } int x = __builtin_va_arg(ap, int); __builtin_va_end(ap); return x; }" =
  [vaArgListMsg]
#guard vaArgMsgs "void *keep; int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); int x = __builtin_va_arg(ap, int); { __builtin_va_list ap; keep = ap; } __builtin_va_end(ap); return x; }" = []
#guard vaArgMsgs "int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); __builtin_va_list *q = &ap; int x = __builtin_va_arg(*q, int); __builtin_va_end(ap); return x; }" =
  [vaArgListMsg]
-- A list that escapes but that no `va_arg` reads is not refused for it
-- (`vprintf(fmt, ap)`, PR 1b's consumer).
#guard vaArgMsgs "void vbar(__builtin_va_list); int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); vbar(ap); __builtin_va_end(ap); return n; }" = []
#guard vaLowers "void vbar(__builtin_va_list); int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); vbar(ap); __builtin_va_end(ap); return n; }"
-- Inside a statement expression (in statement position).
#guard vaArgMsgs "int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); ({ int y = __builtin_va_arg(ap, short); y; }); __builtin_va_end(ap); return n; }" =
  [vaArgPromotedMsg]

/-! ### `va_copy` (varargs-defs PR 3)

The lowering emits a `vaCopy` through the two pointers the lists decay
to, destination first (`Red.vaCopy`); the source predicates admit it
where they admit `va_start` and `va_end`: as an expression statement of
its own, each operand an automatic `va_list` object named directly,
neither `const` nor `volatile` (`Slice.checkVaUses`). Its operands are
no escapes, and a `va_arg` of a copy of a list that escapes, or of a
copy of such a copy, is refused (`Slice.vaTainted`). -/

def vaCopySrc : String :=
  "int f(int n, ...) { __builtin_va_list ap, aq; __builtin_va_start(ap, n); __builtin_va_copy(aq, ap); " ++
  "int x = __builtin_va_arg(aq, int); __builtin_va_end(aq); __builtin_va_end(ap); return x; }"

#guard (bodyTagsAny vaCopySrc "f").filter (fun (t : String) => t.startsWith "va") =
  ["vaStart", "vaCopy", "vaArg", "vaEnd", "vaEnd"]
#guard vaLowers vaCopySrc
#guard vaArgMsgs vaCopySrc = []
-- A copy onto itself, a copy over a list already copied into, and a copy
-- of a copy that is read.
#guard vaLowers "int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); __builtin_va_copy(ap, ap); int x = __builtin_va_arg(ap, int); __builtin_va_end(ap); return x; }"
#guard vaLowers ("int f(int n, ...) { __builtin_va_list ap, aq, ar; __builtin_va_start(ap, n); __builtin_va_copy(aq, ap); " ++
  "__builtin_va_copy(ar, aq); __builtin_va_copy(aq, ap); int x = __builtin_va_arg(ar, int) + __builtin_va_arg(aq, int); " ++
  "__builtin_va_end(ar); __builtin_va_end(aq); __builtin_va_end(ap); return x; }")
-- A copy whose source escapes, forwarded but not read: admitted (the
-- taint matters only to a `va_arg`).
#guard vaLowers (vaPre ++ "int f(char *fmt, ...) { __builtin_va_list ap, aq; __builtin_va_start(ap, fmt); vprintf(fmt, ap); __builtin_va_copy(aq, ap); vprintf(fmt, aq); __builtin_va_end(aq); __builtin_va_end(ap); return 0; }")
-- Placement and operands, with `va_start`'s and `va_end`'s messages.
#guard rejectionMsgs "int f(int n, ...) { __builtin_va_list ap, aq; __builtin_va_start(ap, n); (void)__builtin_va_copy(aq, ap); __builtin_va_end(ap); return n; }" = [vaPlaceMsg]
#guard rejectionMsgs "int f(int n, ...) { static __builtin_va_list aq; __builtin_va_list ap; __builtin_va_start(ap, n); __builtin_va_copy(aq, ap); __builtin_va_end(ap); return n; }" = [vaOperandMsg]
#guard rejectionMsgs "__builtin_va_list g; int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); __builtin_va_copy(ap, g); __builtin_va_end(ap); return n; }" = [vaOperandMsg]
-- The taint: a `va_arg` of a copy of an escaping list, of a copy of such
-- a copy (in either order of the copies), and the clean copy beside them.
#guard vaArgMsgs (vaPre ++ "int f(char *fmt, ...) { __builtin_va_list ap, aq; __builtin_va_start(ap, fmt); vprintf(fmt, ap); __builtin_va_copy(aq, ap); int x = __builtin_va_arg(aq, int); __builtin_va_end(aq); __builtin_va_end(ap); return x; }") =
  [vaArgListMsg]
#guard vaArgMsgs (vaPre ++ "int f(char *fmt, ...) { __builtin_va_list ap, aq, ar; __builtin_va_start(ap, fmt); __builtin_va_copy(ar, aq); __builtin_va_copy(aq, ap); vprintf(fmt, ap); int x = __builtin_va_arg(ar, int); __builtin_va_end(ar); __builtin_va_end(aq); __builtin_va_end(ap); return x; }") =
  [vaArgListMsg]
#guard vaArgMsgs (vaPre ++ "int f(char *fmt, ...) { __builtin_va_list ap, aq, ar; __builtin_va_start(ap, fmt); __builtin_va_start(ar, fmt); __builtin_va_copy(aq, ap); vprintf(fmt, ap); int x = __builtin_va_arg(ar, int); __builtin_va_end(ar); __builtin_va_end(aq); __builtin_va_end(ap); return x; }") = []

/-! The checks themselves, on built trees, for the mutation checks
(scripts/mutation_check.py, `va-arg-*`). -/

open VerifiedCC.Frontend.Slice (vaArgTyMsg? vaArgAt checkVaFull CType.namesComp) in
/-- `vaArgTyMsg?`: each case's message, and none for the types read. -/
theorem va_arg_ty_msgs :
    vaArgTyMsg? (.float .float) = some vaArgFloatMsg ∧ vaArgTyMsg? (.int .short) = some vaArgPromotedMsg ∧
    vaArgTyMsg? (.int .bool) = some vaArgPromotedMsg ∧ vaArgTyMsg? (.int .char) = some vaArgPromotedMsg ∧
    vaArgTyMsg? (.int .int128) = some vaArgWideMsg ∧ vaArgTyMsg? (.float .longDouble) = some vaArgWideMsg ∧
    vaArgTyMsg? (.composite 0) = some vaArgAggMsg ∧ vaArgTyMsg? .void = some vaArgOtherMsg ∧
    vaArgTyMsg? (.int .int) = none ∧ vaArgTyMsg? (.int .ulong) = none ∧ vaArgTyMsg? (.int .ullong) = none ∧
    vaArgTyMsg? (.float .double) = none ∧ vaArgTyMsg? intPtrTy.ty = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def compQ : Ast.QualType := .mk (.composite 0) {} none
def ptrQ (q : Ast.QualType) : Ast.QualType := .mk (.pointer q) {} none

open VerifiedCC.Frontend.Slice (CType.namesComp) in
/-- `CType.namesComp`: through pointers, arrays and function types. -/
theorem va_arg_names_comp :
    CType.namesComp (ptrQ compQ).ty = true ∧ CType.namesComp (ptrQ (ptrQ compQ)).ty = true ∧
    CType.namesComp (ptrQ (.mk (.array compQ (.fixed 2)) {} none)).ty = true ∧
    CType.namesComp (ptrQ (.mk (.function (.mk intTy [ptrQ compQ] false true)) {} none)).ty = true ∧
    CType.namesComp (ptrQ (.mk (.function (.mk (ptrQ compQ) [] false true)) {} none)).ty = true ∧
    CType.namesComp intPtrTy.ty = false ∧ CType.namesComp (ptrQ voidTy).ty = false := by
  decide

/-- The table of a unit with the built-in `va_list` structure as entry 0. -/
def vaCs : Array Ast.Composite :=
  #[{ tag := some "__va_list_tag", isUnion := false, members := #[], size := 24, align := 8, complete := true,
      hasFlexibleArray := false, packed := false }]

/-- `ap`, decayed: a pointer to the structure, qualified by `q`. -/
def apQ (q : Ast.Quals) : Ast.Expr := .mk (.var (.local "ap")) (ptrQ (.mk (.composite 0) q none)) .rvalue pos0

/-- The decay of the automatic `va_list` object `ap`, its element
qualified by `q` (`Slice.Expr.vaObj?`'s form). -/
def apD (q : Ast.Quals) : Ast.Expr :=
  .mk (.conv .arrayDecay (.mk (.var (.local "ap")) (.mk (.array (.mk (.composite 0) q none) (.fixed 1)) {} none) .lvalue pos0)
    false false []) (ptrQ (.mk (.composite 0) q none)) .rvalue pos0

open VerifiedCC.Frontend.Slice (vaArgAt checkVaFull) in
/-- `vaArgAt`, and `checkVaFull` running it: the operand's and the
type's refusals, each under its code; a pointer to the structure that
is not the decay of an automatic list named directly is refused under
`slice.va-arg-list`. -/
theorem va_arg_at :
    ((vaArgAt vaCs #[] intTy pos0 (.vaArg (apD {}))).rejections.map (·.id)).toList = [] ∧
    ((vaArgAt vaCs #[] (.mk (.float .float) {} none) pos0 (.vaArg (apD {}))).rejections.map (·.id)).toList = ["slice.expr"] ∧
    ((vaArgAt vaCs #[] (ptrQ compQ) pos0 (.vaArg (apD {}))).rejections.map (·.id)).toList = ["slice.va-arg-comp"] ∧
    ((vaArgAt vaCs #[] intTy pos0 (.vaArg (apD { volatile := true }))).rejections.map (·.id)).toList = ["slice.expr"] ∧
    ((vaArgAt vaCs #[] intTy pos0 (.vaArg (apD { const := true }))).rejections.map (·.id)).toList = ["slice.expr"] ∧
    ((vaArgAt vaCs #[] intTy pos0 (.vaArg readP)).rejections.map (·.id)).toList = ["slice.expr"] ∧
    ((vaArgAt vaCs #[] intTy pos0 (.vaArg (apQ {}))).rejections.map (·.id)).toList = ["slice.va-arg-list"] ∧
    ((checkVaFull vaCs #[] false (.mk (.vaArg (apD {})) (.mk (.float .float) {} none) .rvalue pos0)).rejections.map (·.id)).toList =
      ["slice.expr"] := by
  decide +kernel

open VerifiedCC.Frontend.Slice (Stmt.vaEsc) in
/-- `Stmt.vaEsc`: `ap` read by `va_arg` (or named by `va_start`) does not
escape; `&ap`, and `ap` stored, do. -/
theorem va_arg_list_esc :
    Stmt.vaEsc vaCs "ap" (.expr (.mk (.vaArg (apD {})) intTy .rvalue pos0)) = false ∧
    Stmt.vaEsc vaCs "ap" (.expr (.mk (.builtin .vaStart #[apD {}] "" false) voidTy .rvalue pos0)) = false ∧
    Stmt.vaEsc vaCs "ap" (.expr (.mk (.addrOf (match apD {} with | .mk (.conv _ v _ _ _) _ _ _ => v | e => e))
      (ptrQ voidTy) .rvalue pos0)) = true ∧
    Stmt.vaEsc vaCs "ap" (.expr (.mk (.assign (.mk (.var (.global "keep")) (ptrQ voidTy) .lvalue pos0) (apD {}))
      (ptrQ voidTy) .rvalue pos0)) = true ∧
    Stmt.vaEsc vaCs "bp" (.expr (.mk (.assign (.mk (.var (.global "keep")) (ptrQ voidTy) .lvalue pos0) (apD {}))
      (ptrQ voidTy) .rvalue pos0)) = false ∧
    Stmt.vaEsc vaCs "ap" (.init "p" #[.store #[] (apD {})]) = true ∧
    Stmt.vaEsc vaCs "ap" (.block #[] #[.expr (.mk (.vaArg (apD {})) intTy .rvalue pos0), .init "p" #[.store #[] (apD {})]]) = true := by
  decide +kernel

/-- A definition with the automatic `va_list` object `ap` and body `st`. -/
def vaListQ : Ast.QualType := .mk (.array compQ (.fixed 1)) {} none

def vaFn (st : Ast.Stmt) : Ast.FunctionDecl :=
  { (default : Ast.FunctionDecl) with
    body := some { params := #[], locals := #[{ name := "ap", type := vaListQ, align := 8, loc := pos0 }], body := st } }

/-- A unit with the built-in `va_list` structure as composite 0. -/
def vaProg : Ast.Program := { (default : Ast.Program) with composites := vaCs }

open VerifiedCC.Frontend.Slice (checkVaUses) in
/-- `checkVaUses` refuses, at its declaration, a list `va_arg` reads that
escapes (`&ap`), and not one that does not, nor one that escapes but
that no `va_arg` reads. -/
theorem va_arg_list_uses :
    let rd : Ast.Stmt := .expr (.mk (.vaArg (apD {})) intTy .rvalue pos0)
    let esc : Ast.Stmt := .expr (.mk (.addrOf (.mk (.var (.local "ap")) vaListQ .lvalue pos0)) (ptrQ voidTy) .rvalue pos0)
    ((checkVaUses vaProg (vaFn (.block #[] #[rd, esc]))).rejections.map (·.id)).toList = ["slice.va-arg-list"] ∧
    ((checkVaUses vaProg (vaFn (.block #[] #[rd]))).rejections.map (·.id)).toList = [] ∧
    ((checkVaUses vaProg (vaFn (.block #[] #[esc]))).rejections.map (·.id)).toList = [] := by
  decide +kernel

/-- The decay of the automatic `va_list` object `x` (`apD`'s form). -/
def vaD (x : String) : Ast.Expr :=
  .mk (.conv .arrayDecay (.mk (.var (.local x)) (.mk (.array (.mk (.composite 0) {} none) (.fixed 1)) {} none) .lvalue pos0)
    false false []) (ptrQ (.mk (.composite 0) {} none)) .rvalue pos0

/-- The automatic `va_list` object `x`. -/
def vaLocal (x : String) : Ast.LocalVar := { name := x, type := vaListQ, align := 8, loc := pos0 }

/-- A definition with the automatic lists `ap`, `aq` and `ar`. -/
def vaFn3 (st : Ast.Stmt) : Ast.FunctionDecl :=
  { (default : Ast.FunctionDecl) with
    body := some { params := #[], locals := #[vaLocal "ap", vaLocal "aq", vaLocal "ar"], body := st } }

open VerifiedCC.Frontend.Slice (checkVaUses) in
/-- `checkVaUses` (varargs-defs PR 3) refuses a list `va_arg` reads into
which `va_copy` copies a copy of a list that escapes (`ar` from `aq` from
`ap`, the copies listed so that one round of `vaTainted` reaches only
`aq`), and not that list when the source does not escape. -/
theorem va_arg_list_copy :
    let rd : Ast.Stmt := .expr (.mk (.vaArg (vaD "ar")) intTy .rvalue pos0)
    let esc : Ast.Stmt := .expr (.mk (.addrOf (.mk (.var (.local "ap")) vaListQ .lvalue pos0)) (ptrQ voidTy) .rvalue pos0)
    let cp (x y : String) : Ast.Stmt := .expr (.mk (.builtin .vaCopy #[vaD x, vaD y] "" false) voidTy .rvalue pos0)
    ((checkVaUses vaProg (vaFn3 (.block #[] #[esc, cp "ar" "aq", cp "aq" "ap", rd]))).rejections.map (·.id)).toList =
      ["slice.va-arg-list"] ∧
    ((checkVaUses vaProg (vaFn3 (.block #[] #[cp "ar" "aq", cp "aq" "ap", rd]))).rejections.map (·.id)).toList = [] := by
  decide +kernel

open VerifiedCC.Frontend.Slice (checkVaUses) in
/-- `checkVaUses` refuses an automatic `va_list` object with an
initialiser (`slice.va-list-init`; the diagnostics' codes): whether or
not `va_arg` reads it, a store or a zero-only initialiser (`= {0}` with
no stores), at any depth (under a label and a loop), and a `const` one;
and not one declared without an initialiser, nor an initialised `int`,
`int[2]` or array of two `va_list` structures (not a `va_list`,
`vaListTy`). -/
theorem va_list_init :
    let zero : Ast.Expr := .mk (.intConst 0) intTy .rvalue pos0
    let rd : Ast.Stmt := .expr (.mk (.vaArg (apD {})) intTy .rvalue pos0)
    let withX (t : Ast.QualType) (st : Ast.Stmt) : Ast.FunctionDecl :=
      { (default : Ast.FunctionDecl) with
        body := some { params := #[], locals := #[{ name := "x", type := t, align := 8, loc := pos0 }], body := st } }
    let ids (f : Ast.FunctionDecl) := ((checkVaUses vaProg f).rejections.map (·.id)).toList
    let cvaQ : Ast.QualType := .mk (.array (.mk (.composite 0) { const := true } none) (.fixed 1)) {} none
    ids (vaFn (.block #[] #[.init "ap" #[.store #[] zero], rd])) = ["slice.va-list-init"] ∧
    ids (vaFn (.init "ap" #[.store #[] zero])) = ["slice.va-list-init"] ∧
    ids (vaFn (.label "l" (.while zero (.block #[] #[.init "ap" #[.zero #[]]])))) = ["slice.va-list-init"] ∧
    ids (withX cvaQ (.init "x" #[.store #[] zero])) = ["slice.va-list-init"] ∧
    ids (vaFn (.block #[] #[.init "ap" #[], rd])) = [] ∧
    ids (withX intTy (.init "x" #[.store #[] zero])) = [] ∧
    ids (withX (.mk (.array intTy (.fixed 2)) {} none) (.init "x" #[.store #[] zero])) = [] ∧
    ids (withX (.mk (.array compQ (.fixed 2)) {} none) (.init "x" #[.store #[] zero])) = [] := by
  decide +kernel

open VerifiedCC.Frontend.Slice (checkExpr) in
/-- `checkExpr` checks `va_arg`'s operand as an expression: a bit-field
read (outside the slice) on the left of a comma in it is refused, and
the plain operand is not. -/
theorem va_arg_operand_checked :
    ((checkExpr #[] (.mk (.vaArg (.mk (.comma (.mk (.bitField readP 0 0) intTy .rvalue pos0) (apQ {}))
        (ptrQ compQ) .rvalue pos0)) intTy .rvalue pos0)).rejections.map (·.id)).toList = ["slice.expr"] ∧
    ((checkExpr #[] (.mk (.vaArg (apQ {})) intTy .rvalue pos0)).rejections.map (·.id)).toList = [] := by
  decide +kernel

/-- `Typed`'s `vaArg` arms: an integer or pointer type `Slice.vaArgTyOk`
admits, off the floats slice; `double`, not `float`, with it. -/
theorem va_arg_typed :
    typed (.mk (.vaArg readP) intTy .rvalue pos0) = true ∧
    typed (.mk (.vaArg readP) (.mk (.int .short) {} none) .rvalue pos0) = false ∧
    typed (.mk (.vaArg readP) (.mk (.float .double) {} none) .rvalue pos0) = false ∧
    Frontend.Typed.expr ctxPv (.mk (.vaArg readP) (.mk (.float .double) {} none) .rvalue pos0) true = true ∧
    Frontend.Typed.expr ctxPv (.mk (.vaArg readP) (.mk (.float .float) {} none) .rvalue pos0) true = false := by
  decide

open VerifiedCC.Frontend.Slice (checkExpr) in
/-- A `va_arg` of a pointer to volatile (`volatile int *`): the intake
admits the node since #1190 (a)-2 (#1483, non-volatile pointers to
volatile objects), and `Typed`'s arm types it only at `vol := true`
(where `sliceV?` admits the type, the `ScalV` case of `res_vaArg`), and
`int *` at both flags. -/
theorem va_arg_volptr :
    ((checkExpr #[] (.mk (.vaArg (apQ {})) vintPtrTy .rvalue pos0)).rejections.map (·.id)).toList = [] ∧
    Frontend.Typed.expr ctxPv (.mk (.vaArg readP) vintPtrTy .rvalue pos0) false false false = false ∧
    Frontend.Typed.expr ctxPv (.mk (.vaArg readP) vintPtrTy .rvalue pos0) false false true = true ∧
    Frontend.Typed.expr ctxPv (.mk (.vaArg readP) intPtrTy .rvalue pos0) false false false = true ∧
    Frontend.Typed.expr ctxPv (.mk (.vaArg readP) intPtrTy .rvalue pos0) false false true = true := by
  decide +kernel

/-! ### Calls whose result is returned in memory (Quake Q5 PR C2-low)

`f(args);`, with a 24-byte structure result (`C.retInMem`), a direct
callee and arguments of no effect, lowers to `callMem` and `endFull`
(`Lower.memStmt`), without the source predicates: the intake refuses
these calls (`slice.type`), and so does `Lc.Ok`. `x = f(args);`, with a
destination of no effect, lowers too (`Lower.unit` emits the destination's
address, the call, a `copy`, then `endFull`), while the intake still
refuses it; a call through a pointer is refused for now (Quake Q5 PR
C2-low-1b-iii). -/

/-- A pointer temporary's number. -/
def tempIdx? : Expr .ptr → Option Nat
  | .temp x => some x.idx
  | _ => none

/-- The `callMem` statements of a statement, in order: the result
temporary, the direct callee's name, the signature's parameters and
result, the result object's size and alignment, and the number of
arguments. -/
def memCalls : Lc.Stmt → List (Nat × Option String × List Sty × Option Sty × Nat × Nat × Nat)
  | .seq a b => memCalls a ++ memCalls b
  | .scope _ b | .block b | .loop b => memCalls b
  | .callMem p f sig n al vs =>
    [(p.idx, (match f with | .direct r => some r.name | .indirect _ => none), sig.params, sig.ret, n, al, vs.length)]
  | _ => []

/-- The `copy` instructions of a statement: the source temporary and the
size. -/
def copies : Lc.Stmt → List (Option Nat × Nat)
  | .seq a b => copies a ++ copies b
  | .scope _ b | .block b | .loop b => copies b
  | .instr (.copy _ s n _) => [(tempIdx? s, n)]
  | _ => []

/-- The `memCalls` and `copies` of function `f`, lowered without the
source predicates. -/
def bodyMem (src : String) (f : String) :
    Except String (List (Nat × Option String × List Sty × Option Sty × Nat × Nat × Nat) × List (Option Nat × Nat)) :=
  match parse src with
  | .error e => .error e
  | .ok p => match Lower.unit Target.x86_64_linux p with
    | .ok u => match u.funcs.find? (·.name.name == f) with
      | some fn => .ok (memCalls fn.body, copies fn.body)
      | none => .error "no function"
    | .error e => .error (reprStr e)

/-- An address operand: a temporary `tN`, a slot `sN`, or another
expression `e`. -/
def pNum : Expr .ptr → String
  | .temp x => s!"t{x.idx}"
  | .slot s => s!"s{s}"
  | _ => "e"

/-- The order of a statement's loads, address computations, `callMem`s,
`copy`s (destination, source, size, padding offsets) and `endFull`s. -/
def memFlow : Lc.Stmt → List String
  | .seq a b => memFlow a ++ memFlow b
  | .scope _ b | .block b | .loop b => memFlow b
  | .instr (.load x p _ _) => [s!"t{x.idx} := load {pNum p}"]
  | .instr (.ptrAdd x p _ _ _) => [s!"t{x.idx} := ptrAdd {pNum p}"]
  | .instr (.ptrAddDyn x p ..) => [s!"t{x.idx} := ptrAddDyn {pNum p}"]
  | .callMem p _ _ _ _ _ => [s!"t{p.idx} := callMem"]
  | .instr (.copy d s n pad) => [s!"copy {pNum d} {pNum s} {n} {pad}"]
  | .endFull => ["endFull"]
  | _ => []

/-- The `memFlow` of function `f`, lowered without the source predicates,
and its slots' numbers and sizes (an error's message and no slots, if
any step fails). -/
def bodyMemFlow (src : String) (f : String) : List String × List (Nat × Nat) :=
  match parse src with
  | .error e => ([e], [])
  | .ok p => match Lower.unit Target.x86_64_linux p with
    | .ok u => match u.funcs.find? (·.name.name == f) with
      | some fn => (memFlow fn.body, fn.slots.map fun s => (s.id, s.size))
      | none => (["no function"], [])
    | .error e => ([reprStr e], [])

/-- A 24-byte structure, returned in memory, and a function returning it. -/
def bigSrc : String := "struct big { long a, b, c; }; struct big g(int); "

-- `g(x);`: the argument, the call, then `endFull`.
#guard bodyTagsAny (bigSrc ++ "void f(int x) { g(x); }") "f" =
  ["scope []", "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char", "callMem", "endFull", "end"]

-- `g(x + 1); x = 2;`: the operand's code before the call, the next
-- statement after `endFull`.
#guard bodyTagsAny (bigSrc ++ "void f(int x) { g(x + 1); x = 2; }") "f" =
  ["scope []", "load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char", "set VerifiedCC.IR.IntBin.add",
    "callMem", "endFull", "store VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true", "end"]

-- `Lower.unit` emits no Lc declaration for `g`, a function of the
-- environment (used and not defined in C) whose result is returned in
-- memory (its `decls`: `sigOf?` gives none for a structure result), so
-- its call agrees with the units' declarations vacuously (`Lc.ExtSigOK`,
-- `Proof.Lower.extSigOK_mem`, Quake Q5 PR C2-low-1b-iii-B); it emits an
-- external scalar declaration for `h`.
#guard (match parse (bigSrc ++ "int h(int); void f(int x) { g(x); h(x); }") with
  | .ok p => match Lower.unit Target.x86_64_linux p with
    | .ok u => u.decls.map (·.name.name) == ["h"]
    | .error _ => false
  | .error _ => false)

-- The call passes the result object's address first (`memCallType`): a
-- pointer result and first parameter, then `int`; 24 bytes at 8.
#guard (match bodyMem (bigSrc ++ "void f(int x) { g(x); }") "f" with
  | .ok ([(_, some "g", [.ptr, .int .b32 true], some .ptr, 24, 8, 1)], []) => true
  | _ => false)

-- `y = g(x);`: the destination's address, the call, the `copy` of 24
-- bytes from the call's result temporary, then `endFull`.
#guard (bodyTagsAny (bigSrc ++ "void f(int x) { struct big y; y = g(x); }") "f").drop 11 =
  ["load VerifiedCC.IR.Sty.int (VerifiedCC.IR.Bits.b32) true char", "callMem", "copy 24", "endFull", "end"]

#guard (match bodyMem (bigSrc ++ "void f(int x) { struct big y; y = g(x); }") "f" with
  | .ok ([(p, some "g", _, _, 24, 8, 1)], [(some q, 24)]) => p == q
  | _ => false)

-- A destination of no effect through a pointer and an index: its address
-- is computed before the call.
#guard (bodyTagsAny (bigSrc ++ "void f(int x, int i, struct big *q) { q[i] = g(x); }") "f").contains "copy 24"

-- The copy's destination is `y`'s slot (`s2`, the 24-byte one; `x` is
-- `s0`, `z` is `s1`), and its source the call's result temporary.
#guard bodyMemFlow (bigSrc ++ "void f(int x) { int z; struct big y; y = g(x); }") "f" =
  (["t1 := ptrAdd s2", "t2 := load s0", "t3 := callMem", "copy s2 t3 24 []", "endFull"],
    [(0, 4), (1, 4), (2, 24)])

-- `q[i] = g(x);`: `q` and `i` are read and the element's address `t3`
-- computed before the call; the copy writes to `t3`.
#guard bodyMemFlow (bigSrc ++ "void f(int x, int i, struct big *q) { q[i] = g(x); }") "f" =
  (["t0 := load s2", "t1 := load s1", "t3 := ptrAdd t0", "t4 := load s0", "t5 := callMem", "copy t3 t5 24 []",
    "endFull"], [(0, 4), (1, 4), (2, 8)])

-- A structure with padding (`char tag` then three `long`s, 32 bytes):
-- the copy zeroes padding bytes 1 to 7 (`aggPad`).
#guard bodyMemFlow ("struct pd { char tag; long a, b, c; }; struct pd g(int); void f(int x) { struct pd y; y = g(x); }") "f" =
  (["t1 := ptrAdd s1", "t2 := load s0", "t3 := callMem", "copy s1 t3 32 [1, 2, 3, 4, 5, 6, 7]", "endFull"],
    [(0, 4), (1, 32)])

-- The structure copy's size limit (`Slice.copyOk`): 4096 bytes are
-- copied, 4097 are refused.
#guard (bodyTagsAny ("struct s4 { char b[4096]; }; struct s4 g(int); void f(int x) { struct s4 y; y = g(x); }") "f").contains
  "copy 4096"
#guard bodyTagsAny ("struct s5 { char b[4097]; }; struct s5 g(int); void f(int x) { struct s5 y; y = g(x); }") "f" =
  ["VerifiedCC.Compile.CompileError.internal \"lower\" \"a structure or union assignment of a type the slice does not copy\""]

-- A union result is not returned in memory by the model (no `MemStmt`):
-- its call and its assignment are refused as before.
#guard bodyTagsAny ("union u { long a[3]; char c; }; union u g(int); void f(int x) { union u y; y = g(x); }") "f" =
  ["VerifiedCC.Compile.CompileError.internal \"lower\" \"a structure or union assignment from a value that is not an lvalue\""]
#guard bodyTagsAny ("union u { long a[3]; char c; }; union u g(int); void f(int x) { g(x); }") "f" =
  ["VerifiedCC.Compile.CompileError.internal \"lower\" \"a function type outside the lowering's scalar types\""]

-- A destination with a call or a store in it is refused: nothing before
-- the call may suspend or store.
#guard (bodyTagsAny (bigSrc ++ "struct big *h(void); void f(int x) { *h() = g(x); }") "f") =
  ["VerifiedCC.Compile.CompileError.internal \"lower\" \"a structure or union assignment to a destination that has an effect\""]
#guard (bodyTagsAny (bigSrc ++ "int h(void); void f(int x) { struct big a[2]; a[h()] = g(x); }") "f") =
  ["VerifiedCC.Compile.CompileError.internal \"lower\" \"a structure or union assignment to a destination that has an effect\""]
#guard (bodyTagsAny (bigSrc ++ "void f(int x, int i) { struct big a[2]; a[i++] = g(x); }") "f") =
  ["VerifiedCC.Compile.CompileError.internal \"lower\" \"a structure or union assignment to a destination that has an effect\""]
-- A volatile destination is refused.
#guard (bodyTagsAny (bigSrc ++ "void f(int x) { volatile struct big y; y = g(x); }") "f") =
  ["VerifiedCC.Compile.CompileError.internal \"lower\" \"a volatile structure or union assignment\""]

-- Refused for now: a call through a pointer to the function (the
-- widenings PR admits it).
#guard (bodyTagsAny (bigSrc ++ "struct big (*gp)(int); void f(int x) { gp(x); }") "f") =
  [reprStr (VerifiedCC.Compile.CompileError.internal "lower"
    "a call through a pointer to a function whose structure or union result is returned in memory")]
-- The diagnostics' order: an argument's effect before the pointer callee,
-- in an assignment too.
#guard (bodyTagsAny (bigSrc ++ "struct big (*gp)(int); void f(int x) { gp(x++); }") "f") =
  ["VerifiedCC.Compile.CompileError.internal \"lower\" \"a call returned in memory with an argument that has an effect\""]
#guard (bodyTagsAny (bigSrc ++ "struct big (*gp)(int); void f(int x) { struct big y; y = gp(x++); }") "f") =
  ["VerifiedCC.Compile.CompileError.internal \"lower\" \"a call returned in memory with an argument that has an effect\""]
#guard (bodyTagsAny (bigSrc ++ "struct big (*gp)(int); void f(int x) { struct big y; y = gp(x); }") "f") =
  [reprStr (VerifiedCC.Compile.CompileError.internal "lower"
    "a call through a pointer to a function whose structure or union result is returned in memory")]

-- Refused: an argument with an effect, a cast to `void`, a `for` step, a
-- variadic prototype, and a call inside a larger expression.
#guard (bodyTagsAny (bigSrc ++ "void f(int x) { g(x++); }") "f") =
  ["VerifiedCC.Compile.CompileError.internal \"lower\" \"a call returned in memory with an argument that has an effect\""]
-- A callee with an effect is refused too: nothing before the call may
-- suspend or store.
#guard (bodyTagsAny (bigSrc ++ "struct big (*h(void))(int); void f(int x) { h()(x); }") "f") =
  ["VerifiedCC.Compile.CompileError.internal \"lower\" \"a call returned in memory through a callee that has an effect\""]
#guard (bodyTagsAny (bigSrc ++ "struct big (*tb[2])(int); void f(int x, int i) { g(x); tb[i++](x); }") "f") =
  ["VerifiedCC.Compile.CompileError.internal \"lower\" \"a call returned in memory through a callee that has an effect\""]
-- These four parse and reach `Lower.unit`, which refuses them: the cast
-- and the `for` step find no signature for the structure result, the
-- variadic prototype is refused by `memCall`, and the assignment inside
-- a comma has an operand that is not an lvalue.
#guard bodyTagsAny (bigSrc ++ "void f(int x) { (void)g(x); }") "f" =
  [reprStr (VerifiedCC.Compile.CompileError.internal "lower" "a function type outside the lowering's scalar types")]
#guard bodyTagsAny (bigSrc ++ "void f(int x) { for (;; g(x)) ; }") "f" =
  [reprStr (VerifiedCC.Compile.CompileError.internal "lower" "a function type outside the lowering's scalar types")]
#guard bodyTagsAny "struct big { long a, b, c; }; struct big g(int, ...); void f(int x) { g(x); }" "f" =
  [reprStr (VerifiedCC.Compile.CompileError.internal "lower"
    "a call through a variadic prototype whose result is returned in memory")]
#guard bodyTagsAny (bigSrc ++ "void f(int x) { struct big y; int z; z = (y = g(x), 1); }") "f" =
  [reprStr (VerifiedCC.Compile.CompileError.internal "lower"
    "a structure or union assignment from a value that is not an lvalue")]

-- The fixture's 16-byte structure, two naturally aligned `long`s, is returned
-- in registers (the model's `C.retInMem` is false for it):
-- no `callMem`.
#guard !(bodyTagsAny "struct sm { long a, b; }; struct sm g(int); void f(int x) { g(x); }" "f").contains "callMem"

-- The intake refuses these calls.
#guard rejections (bigSrc ++ "void f(int x) { g(x); }") = ["slice.type"]

end VerifiedCC.IR.Lc.LowerTests
