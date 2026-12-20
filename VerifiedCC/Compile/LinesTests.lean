/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.PosTests

/-!
# Tests of the line rows (M11 D1b2, `Backend/X64/Lines.lean`)

The rows emission writes when a unit asks for them (`Mx.Unit.lines`),
read off the printed assembly:

* `locate` itself: a row before the first instruction of each run of a
  new position (coalesced), the start row before a function's first
  instruction when it has no position, none for a sequence of
  directives without an instruction (a label alone), CFI passed over;
* a two-function fixture with multi-line statements, at `-O0` and
  `-O1`: the file table, each function's first row its definition's
  line (so the second function's prologue does not continue the first
  one's last row), the call's row its line, the returns' rows their
  lines, and no row repeating the current one;
* the placeholder: a presumed name the table cannot hold (`# 1 ""`)
  kept out of the table, its rows the placeholder's; after the largest
  line a `.loc` takes (`# 2147483647 "big.c"`), that line's row kept and
  the next line's the placeholder's, with `big.c`'s entry kept;
* a function whose table is not the shape of its blocks, and one with no
  definition position: one row, the definition's, or the placeholder's;
* the pipeline's default writes no row and no file table;
* over the intake's accepted programs (as `PosTests`' corpus), at `-O0`
  and `-O1`: emission with rows succeeds (the asm library's checker
  accepts the rows and the table), its model is the same as without rows,
  its assembly without its `.loc` and `.file` lines is the same, and
  `codePos` gives one position per directive of each function's code.

The checks run when the file is elaborated (`run_tac`); an exception
fails the build.
-/

namespace VerifiedCC.Compile.LinesTests

open VerifiedCC.IR VerifiedCC.Backend VerifiedCC.Compile.PosTests
open VerifiedAsm (Item)

/-! ### `locate` -/

def instrI : Item X86Asm.x86_64 := .kraken (X64.i64 (w := .W64) .ret)
def labelI (l : String) : Item X86Asm.x86_64 := .kraken (.label l)

/-- The shape of items: `L` a label, `I` an instruction, `C` a CFI
directive, `f:l` a row. -/
def shape (its : List (Item X86Asm.x86_64)) : List String :=
  its.map fun
    | .kraken (.label _) => "L"
    | .kraken (.instr _) => "I"
    | .cfi _ => "C"
    | .loc f l _ => s!"{f}:{l}"
    | _ => "?"

/-- The rows `locate` writes, in order, as `(file, line)`. -/
def locsOf (its : List (Item X86Asm.x86_64)) : List (Nat × Nat) :=
  its.filterMap fun | .loc f l _ => some (f, l) | _ => none

def checkLocate : IO Unit := do
  -- The start row before the first instruction, with no position.
  check (locsOf (X64.locate (1, 7) none [none, none] [instrI, instrI]) == [(1, 7)]) "locate: the start row"
  -- A new position gets a row; the same one is coalesced; none continues.
  check (locsOf (X64.locate (1, 7) none [some (1, 3), some (1, 3), none, some (1, 4)] [instrI, instrI, instrI, instrI])
    == [(1, 3), (1, 4)]) "locate: coalescing"
  -- A position equal to the start row's, after it: no second row.
  check (locsOf (X64.locate (1, 7) none [none, some (1, 7)] [instrI, instrI]) == [(1, 7)]) "locate: start then equal"
  -- A label alone (a sequence with no instruction) gets no row, nor is
  -- one left pending: the next instruction's row is its own.
  check (shape (X64.locate (1, 7) none [some (2, 5), some (1, 9)] [labelI "x", instrI]) == ["L", "1:9", "I"])
    "locate: a label alone"
  -- CFI takes no position.
  check (shape (X64.locate (1, 7) none [some (1, 9)] [.cfi .startproc, instrI]) == ["C", "1:9", "I"]) "locate: CFI"
  check (X64.locsFollowed (X64.locate (1, 7) none [some (1, 9)] [labelI "x", instrI, labelI "y"]))
    "locate: followed"

/-! ### The rows of the printed assembly -/

/-- A function's rows, read off printed assembly: for each function label
(`names` lists the ones to check), the rows `(file, line)` of its instructions, in order, each
with the instruction's text (`.loc` sets the current row; an instruction
is a line starting with a tab and no `.`). -/
def rowsOf (asm : String) (names : List String) : List (String × List ((Nat × Nat) × String)) := Id.run do
  let mut out : Array (String × Array ((Nat × Nat) × String)) := #[]
  let mut cur : Nat × Nat := (0, 0)
  for l in asm.splitOn "\n" do
    if l.endsWith ":" && !l.startsWith "." && !l.startsWith "\t" && !l.startsWith "__vcc_" then
      -- A function's label (no other symbol label is in `.text`).
      out := out.push ((l.dropEnd 1).toString, #[])
    else if l.startsWith "\t.loc " then
      match ((l.drop 6).toString.splitOn " ").map String.toNat? with
      | [some f, some n, some _] => cur := (f, n)
      | _ => cur := (0, 0)
    else if l.startsWith "\t" && !l.startsWith "\t." && !out.isEmpty then
      out := out.modify (out.size - 1) fun (n, rs) => (n, rs.push (cur, (l.drop 1).toString))
  return ((out.filter (names.contains ·.1)).map fun (n, rs) => (n, rs.toList)).toList

/-- The `.loc` lines of printed assembly, with the row before each. -/
def locLines (asm : String) : List String := (asm.splitOn "\n").filter (·.startsWith "\t.loc ")

/-- Each `.loc` changes the current row (coalescing), within a function. -/
def coalesced (asm : String) : Bool := Id.run do
  let mut cur := ""
  for l in asm.splitOn "\n" do
    if l.endsWith ":" && !l.startsWith "." && !l.startsWith "\t" then cur := ""
    if l.startsWith "\t.loc " then
      if l == cur then return false
      cur := l
  return true

/-- The pipeline of `compileWith x64`, with the selected unit's rows asked
for (`Mx.Unit.lines`). -/
def compileLines (o : Opts) (p : LeanCFrontend.Ast.Program) : Except CompileError X64.Obj := do
  let lc ← lower p
  checkLowered p lc
  let r := Opt.runPasses (Opt.passesAt Opt.schedule o.optLevel) (ssa (linearise lc))
  checkLinearised x64 r.1
  X64.emit o (X64.prepare { X64.selectFor o r.1 with lines := true }) X64.place

def getObj (what : String) : Except CompileError X64.Obj → IO X64.Obj
  | .ok o => pure o
  | .error e => throw (IO.userError s!"{what}: {reprStr e}")

/-- The printed assembly without its `.file` and `.loc` lines. -/
def dropRows (s : String) : String :=
  "\n".intercalate ((s.splitOn "\n").filter fun l => !(l.startsWith "\t.file " || l.startsWith "\t.loc "))

def lineSet (rs : List ((Nat × Nat) × String)) : List Nat := (rs.map (·.1.2)).eraseDups.mergeSort

/-! ### Fixture 1: two functions, multi-line statements -/

def src1 : String := "int g(int);
int
f(int x)
{
  int y = g(x);
  if (y)
    return
      y + 1;
  return 0;
}

int h(void) { return 3; }
"

def checkFixture1 (l : OptLevel) : IO Unit := do
  let o := optsAt l
  let p ← get "fixture 1" (parse src1)
  let obj ← getObj "fixture 1" (compileLines o p)
  let asm := obj.asm.print
  check (obj.asm.files == ["test.c"]) s!"fixture 1 {reprStr l}: files {obj.asm.files}"
  check (coalesced asm) s!"fixture 1 {reprStr l}: a row repeats the current one:\n{locLines asm}"
  let rows := rowsOf asm ["f", "h"]
  let some fr := rows.lookup "f" | throw (IO.userError "fixture 1: no f")
  let some hr := rows.lookup "h" | throw (IO.userError "fixture 1: no h")
  -- The prologues: each function's first row is its definition's line
  -- (`f` at its declarator's line 3, `h` at 12, not `f`'s last row).
  check (fr.head?.map (·.1) == some (1, 3)) s!"fixture 1 {reprStr l}: f's first row {fr.head?}"
  check (hr.head?.map (·.1) == some (1, 12)) s!"fixture 1 {reprStr l}: h's first row {hr.head?}"
  check (hr.all (·.1 == (1, 12))) s!"fixture 1 {reprStr l}: h's rows {hr}"
  -- The call's row is its line, the returns' rows their expressions'.
  check ((fr.filter (·.2.startsWith "call")).map (·.1.2) == [5]) s!"fixture 1 {reprStr l}: the call's rows {fr}"
  check (((fr.filter (·.2 == "ret")).map (·.1.2)).mergeSort == [8, 9]) s!"fixture 1 {reprStr l}: the returns' rows {fr}"
  check (lineSet fr == [3, 5, 6, 8, 9]) s!"fixture 1 {reprStr l}: f's lines {lineSet fr}"
  -- Every row is written just before an instruction.
  check (obj.asm.sections.all fun s => X64.locsFollowed s.items) s!"fixture 1 {reprStr l}: a row not followed"
  -- The rows change nothing else.
  let plain ← getObj "fixture 1" (compileUnit o p)
  check (dropRows asm == plain.asm.print) s!"fixture 1 {reprStr l}: the assembly differs without its rows"
  check (locLines plain.asm.print).isEmpty s!"fixture 1 {reprStr l}: the default compile has rows"
  check plain.asm.files.isEmpty s!"fixture 1 {reprStr l}: the default compile has a file table"

/-! ### Fixture 2: the placeholder -/

def src2 : String := "# 1 \"\"
int a(void) { return 1; }
# 2147483647 \"big.c\"
int b(int x) { x = x + 1;
  return x; }
"

def checkFixture2 : IO Unit := do
  let o := optsAt .O0
  let p ← get "fixture 2" (parse src2)
  let obj ← getObj "fixture 2" (compileLines o p)
  let asm := obj.asm.print
  -- The empty name is kept out of the table; the placeholder has its own
  -- entry, after the positions' files.
  check (obj.asm.files == ["big.c", X64.placeholderFile]) s!"fixture 2: files {obj.asm.files}"
  let rows := rowsOf asm ["a", "b"]
  let some ar := rows.lookup "a" | throw (IO.userError "fixture 2: no a")
  let some br := rows.lookup "b" | throw (IO.userError "fixture 2: no b")
  check (!ar.isEmpty && ar.all (·.1 == (2, X64.placeholderLine))) s!"fixture 2: a's rows {ar}"
  -- `b`: line 2147483647 kept (the definition and the first statement,
  -- one row), line 2147483648 the placeholder's (the return).
  check (br.head?.map (·.1) == some (1, 2147483647)) s!"fixture 2: b's first row {br.head?}"
  check ((br.filter (·.2 == "ret")).map (·.1) == [(2, X64.placeholderLine)]) s!"fixture 2: b's return row {br}"
  check ((br.map (·.1)).eraseDups == [(1, 2147483647), (2, X64.placeholderLine)]) s!"fixture 2: b's rows {br}"
  check (locLines asm == ["\t.loc 2 1 0", "\t.loc 1 2147483647 0", "\t.loc 2 1 0"]) s!"fixture 2: rows {locLines asm}"

/-! ### Fixture 3: a misaligned table, no definition position -/

/-- Fixture 1's prepared unit, `f`'s table changed by `ft` and its
definition's position by `fd`, emitted with rows. -/
def emitChanged (ft : PosTable → PosTable) (fd : Option LinePos → Option LinePos) : IO X64.Obj := do
  let o := optsAt .O0
  let p ← get "fixture 3" (parse src1)
  let s ← get "fixture 3" (stages o p)
  let u := { s.prep with
    lines := true,
    funcs := s.prep.funcs.map fun f => if f.name.name == "f" then { f with pos := ft f.pos, declPos := fd f.declPos } else f }
  getObj "fixture 3" (X64.emit o u X64.place)

def checkFixture3 : IO Unit := do
  -- An entry for no block: the table is not used, the whole function has
  -- its definition's row.
  let obj ← emitChanged (· ++ [(1000000, default)]) id
  let some fr := (rowsOf obj.asm.print ["f"]).lookup "f" | throw (IO.userError "fixture 3: no f")
  check (!fr.isEmpty && fr.all (·.1 == (1, 3))) s!"fixture 3: misaligned f's rows {fr}"
  -- A short body: likewise.
  let obj ← emitChanged (fun t => t.map fun lb => (lb.1, { lb.2 with body := lb.2.body.drop 1 })) id
  let some fr := (rowsOf obj.asm.print ["f"]).lookup "f" | throw (IO.userError "fixture 3: no f")
  check (!fr.isEmpty && fr.all (·.1 == (1, 3))) s!"fixture 3: short-bodied f's rows {fr}"
  -- No definition position: the rows before the first positioned code are
  -- the placeholder's.
  let obj ← emitChanged id (fun _ => none)
  let some fr := (rowsOf obj.asm.print ["f"]).lookup "f" | throw (IO.userError "fixture 3: no f")
  check (fr.head?.map (·.1) == some (2, X64.placeholderLine)) s!"fixture 3: f's first row {fr.head?}"
  check (obj.asm.files == ["test.c", X64.placeholderFile]) s!"fixture 3: files {obj.asm.files}"
  -- No definition position and a misaligned table: one row, the placeholder's.
  let obj ← emitChanged (· ++ [(1000000, default)]) (fun _ => none)
  let some fr := (rowsOf obj.asm.print ["f"]).lookup "f" | throw (IO.userError "fixture 3: no f")
  check (!fr.isEmpty && fr.all (·.1 == (2, X64.placeholderLine))) s!"fixture 3: f's rows {fr}"

/-! ### The corpus -/

/-- What the model of a section is made of: its kind, start label,
alignment, and its directives' sizes. (The directives themselves are
the assembly's, compared above.) -/
def secKey (s : X64.ObjSection) : Target.Link.SecKind × String × Nat × List Nat :=
  (s.kind, s.start, s.align, s.dirs.map (·.size))

def checkCorpus : IO Unit := do
  let dir : System.FilePath := "tests/intake/accept"
  let cs := (← dir.readDir).filter (·.path.extension == some "c")
  if cs.isEmpty then throw (IO.userError s!"no C files in {dir}")
  let mut n := 0
  for f in cs do
    let src ← IO.FS.readFile f.path
    if (src.splitOn "\n").any (fun l => (l.dropWhile Char.isWhitespace).startsWith "#") then continue
    let p ← get s!"{f.path}" (parse src)
    for l in [OptLevel.O0, .O1] do
      let o := optsAt l
      let a ← getObj s!"{f.path} {reprStr l}" (compileUnit o p)
      let b ← getObj s!"{f.path} {reprStr l}: with rows" (compileLines o p)
      check (dropRows b.asm.print == a.asm.print) s!"{f.path} {reprStr l}: the assembly differs without its rows"
      check (a.sections.map secKey == b.sections.map secKey) s!"{f.path} {reprStr l}: the model differs with rows"
      check (!(locLines b.asm.print).isEmpty || (b.asm.print.splitOn "\n\tret").length == 1)
        s!"{f.path} {reprStr l}: code without rows"
      check (coalesced b.asm.print) s!"{f.path} {reprStr l}: a row repeats the current one"
      let s ← get s!"{f.path}" (stages o p)
      let fns := X64.funcNames s.prep
      for (fn, fi) in s.prep.funcs.zipIdx do
        check fn.posAligned s!"{f.path} {reprStr l}: {fn.name.name} misaligned"
        check ((X64.codePos o fns fi fn (X64.place fn)).length == (X64.emitFunc o fns fi fn (X64.place fn)).length)
          s!"{f.path} {reprStr l}: {fn.name.name}: not one position per directive"
      n := n + 1
  if n == 0 then throw (IO.userError "no program compared")

def main : IO Unit := do
  checkLocate
  for l in [OptLevel.O0, .O1] do
    checkFixture1 l
  checkFixture2
  checkFixture3
  checkCorpus

/-- Every check above, run when the file is elaborated. -/
theorem line_rows : True := by
  run_tac (main : IO Unit)
  trivial

end VerifiedCC.Compile.LinesTests
