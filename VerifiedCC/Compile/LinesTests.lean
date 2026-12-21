/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.PosTests

/-!
# Tests of the line rows (M11 D1b2, `Backend/X64/Lines.lean`)

The rows emission writes when a unit is compiled with them
(`Compile.Opts.debugLines`),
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
* a function whose table is not the shape of its blocks: one row, its
  definition's (or the placeholder's, with no definition position); one
  with no definition position but a table of its blocks' shape: the
  placeholder's row up to its first positioned code, then that code's;
* a terminator's code has the terminator's position, not the previous
  instruction's row;
* positions in several files: the table in order of first appearance,
  a definition's file kept for a function whose table is not used, a
  name the table cannot hold (ending in `/`) the placeholder's;
* two functions on one line: each its own first row;
* the pipeline's default writes no row and no file table;
* `fileNameOk`, `lineOk` and `rowOf` at their boundaries.

The intake's accepted programs are compiled with rows, and their
assembly and model compared with the default's, by the test tool
`vcc-line-rows` (tests/lean/LineRows.lean), which tests/lines/run.sh
runs over them.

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
is a line starting with a tab and no `.`). An instruction before the
function's first `.loc` has row `(0, 0)`. -/
def rowsOf (asm : String) (names : List String) : List (String × List ((Nat × Nat) × String)) := Id.run do
  let mut out : Array (String × Array ((Nat × Nat) × String)) := #[]
  let mut cur : Nat × Nat := (0, 0)
  for l in asm.splitOn "\n" do
    if l.endsWith ":" && !l.startsWith "." && !l.startsWith "\t" && !l.startsWith "__vcc_" then
      -- A function's label (no other symbol label is in `.text`): no row
      -- yet in it, `(0, 0)`.
      out := out.push ((l.dropEnd 1).toString, #[])
      cur := (0, 0)
    else if l.startsWith "\t.loc " then
      match ((l.drop 6).toString.splitOn " ").map String.toNat? with
      | [some f, some n, some _] => cur := (f, n)
      | _ => cur := (0, 0)
    else if l.startsWith "\t" && !l.startsWith "\t." && !out.isEmpty then
      out := out.modify (out.size - 1) fun (n, rs) => (n, rs.push (cur, (l.drop 1).toString))
  return ((out.filter (names.contains ·.1)).map fun (n, rs) => (n, rs.toList)).toList

/-- The `.loc` lines of printed assembly. -/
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

/-- The stages of `compileWith x64` that produce the assembly (not its
pass report), with line rows (`Compile.Opts.debugLines`). -/
def compileLines (o : Opts) (p : LeanCFrontend.Ast.Program) : Except CompileError X64.Obj := do
  let lc ← lower p
  checkLowered p lc
  let r := Opt.runPasses (Opt.passesAt Opt.schedule o.optLevel) (ssa (IR.Cfg.prune (linearise lc)))
  let g := IR.Cfg.prune r.1
  checkLinearised x64 g
  X64.emit { o with debugLines := true } (X64.prepare (X64.selectFor o g)) X64.place

def getObj (what : String) : Except CompileError X64.Obj → IO X64.Obj
  | .ok o => pure o
  | .error e => throw (IO.userError s!"{what}: {reprStr e}")

/-- The printed assembly without its `.file` and `.loc` lines. -/
def dropRows (s : String) : String :=
  "\n".intercalate ((s.splitOn "\n").filter fun l => !(l.startsWith "\t.file " || l.startsWith "\t.loc "))

/-- The `.loc` lines of function `fn`'s code in printed assembly (from
its label to the next function's). -/
def funcLocs (asm : String) (fn : String) : List String := Id.run do
  let mut inF := false
  let mut out : Array String := #[]
  for l in asm.splitOn "\n" do
    if l.endsWith ":" && !l.startsWith "." && !l.startsWith "\t" && !l.startsWith "__vcc_" then
      inF := l == fn ++ ":"
    else if inF && l.startsWith "\t.loc " then out := out.push l
  return out.toList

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
  -- Each return by its code: at `-O0`, `return y + 1`'s addition is line
  -- 8's, `return 0`'s constant line 9's.
  if l == .O0 then
    check ((fr.filter (·.2 == "addl %ecx, %eax")).map (·.1.2) == [8]) s!"fixture 1: the addition's rows {fr}"
    check ((fr.filter (·.2 == "movq $0, %rax")).map (·.1.2) == [9]) s!"fixture 1: return 0's rows {fr}"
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
    funcs := s.prep.funcs.map fun f => if f.name.name == "f" then { f with pos := ft f.pos, declPos := fd f.declPos } else f }
  getObj "fixture 3" (X64.emit { o with debugLines := true } u X64.place)

def checkFixture3 : IO Unit := do
  -- An entry for no block: the table is not used, the whole function has
  -- its definition's row.
  let obj ← emitChanged (· ++ [(1000000, default)]) id
  let some fr := (rowsOf obj.asm.print ["f"]).lookup "f" | throw (IO.userError "fixture 3: no f")
  check (!fr.isEmpty && fr.all (·.1 == (1, 3))) s!"fixture 3: misaligned f's rows {fr}"
  check (funcLocs obj.asm.print "f" == ["\t.loc 1 3 0"]) s!"fixture 3: misaligned f's rows {funcLocs obj.asm.print "f"}"
  -- A short body: likewise.
  let obj ← emitChanged (fun t => t.map fun lb => (lb.1, { lb.2 with body := lb.2.body.drop 1 })) id
  let some fr := (rowsOf obj.asm.print ["f"]).lookup "f" | throw (IO.userError "fixture 3: no f")
  check (!fr.isEmpty && fr.all (·.1 == (1, 3))) s!"fixture 3: short-bodied f's rows {fr}"
  check (funcLocs obj.asm.print "f" == ["\t.loc 1 3 0"]) s!"fixture 3: short-bodied f's rows {funcLocs obj.asm.print "f"}"
  -- No definition position: the rows before the first positioned code are
  -- the placeholder's.
  let obj ← emitChanged id (fun _ => none)
  let some fr := (rowsOf obj.asm.print ["f"]).lookup "f" | throw (IO.userError "fixture 3: no f")
  check (fr.head?.map (·.1) == some (2, X64.placeholderLine)) s!"fixture 3: f's first row {fr.head?}"
  check ((fr.filter (·.2.startsWith "call")).map (·.1) == [(1, 5)]) s!"fixture 3: f's call's row {fr}"
  check (obj.asm.files == ["test.c", X64.placeholderFile]) s!"fixture 3: files {obj.asm.files}"
  -- No definition position and a misaligned table: one row, the placeholder's.
  let obj ← emitChanged (· ++ [(1000000, default)]) (fun _ => none)
  let some fr := (rowsOf obj.asm.print ["f"]).lookup "f" | throw (IO.userError "fixture 3: no f")
  check (!fr.isEmpty && fr.all (·.1 == (2, X64.placeholderLine))) s!"fixture 3: f's rows {fr}"
  check (funcLocs obj.asm.print "f" == ["\t.loc 2 1 0"]) s!"fixture 3: f's rows {funcLocs obj.asm.print "f"}"

/-! ### Fixture 4: terminators, several files, one line -/

/-- Each position of a table with its file renamed by `fb` (a body's) and
`ft` (a terminator's), and the terminators' lines `tl`. -/
def renamed (fb ft : String) (tl : Nat) (t : PosTable) : PosTable :=
  t.map fun (l, bp) => (l, { body := bp.body.map (·.map fun p => { p with file := fb }),
                             term := bp.term.map fun _ => { file := ft, line := tl } })

def checkFixture4 : IO Unit := do
  -- Every terminator at line 77: each return's code (its epilogue and
  -- `ret`) has line 77's row, not the last statement's.
  let obj ← emitChanged (renamed "test.c" "test.c" 77) id
  let some fr := (rowsOf obj.asm.print ["f"]).lookup "f" | throw (IO.userError "fixture 4: no f")
  let rets := fr.filter (·.2 == "ret")
  check (rets.length == 2 && rets.all (·.1 == (1, 77))) s!"fixture 4: the returns' rows {fr}"
  check ((fr.filter (·.2.startsWith "call")).map (·.1) == [(1, 5)]) s!"fixture 4: the call's row {fr}"
  -- The definition in `d.c`, the bodies in `b.h`, the terminators in a
  -- name the table cannot hold: the table is `d.c`, `b.h`, then `h`'s
  -- `test.c`, then the placeholder.
  let obj ← emitChanged (renamed "b.h" "x/" 77) (·.map fun p => { p with file := "d.c" })
  check (obj.asm.files == ["d.c", "b.h", "test.c", X64.placeholderFile]) s!"fixture 4: files {obj.asm.files}"
  let rows := rowsOf obj.asm.print ["f", "h"]
  let some fr := rows.lookup "f" | throw (IO.userError "fixture 4: no f")
  let some hr := rows.lookup "h" | throw (IO.userError "fixture 4: no h")
  check (fr.head?.map (·.1) == some (1, 3)) s!"fixture 4: f's first row {fr.head?}"
  check ((fr.filter (·.2.startsWith "call")).map (·.1) == [(2, 5)]) s!"fixture 4: the call's row {fr}"
  check ((fr.filter (·.2 == "ret")).map (·.1) == [(4, X64.placeholderLine), (4, X64.placeholderLine)])
    s!"fixture 4: the returns' rows {fr}"
  check (hr.all (·.1 == (3, 12))) s!"fixture 4: h's rows {hr}"
  -- The same table not used (misaligned): the bodies' file is not in the
  -- table, the definition's is.
  let obj ← emitChanged (fun t => renamed "b.h" "x/" 77 t ++ [(1000000, default)]) (·.map fun p => { p with file := "d.c" })
  check (obj.asm.files == ["d.c", "test.c"]) s!"fixture 4: misaligned files {obj.asm.files}"
  let some fr := (rowsOf obj.asm.print ["f"]).lookup "f" | throw (IO.userError "fixture 4: no f")
  check (!fr.isEmpty && fr.all (·.1 == (1, 3))) s!"fixture 4: misaligned f's rows {fr}"
  check (funcLocs obj.asm.print "f" == ["\t.loc 1 3 0"]) s!"fixture 4: misaligned f's rows {funcLocs obj.asm.print "f"}"
  -- Two functions on one line: the second's first instruction has its
  -- own row, though it is the first's last.
  let p ← get "fixture 4" (parse "int p(void) { return 1; } int q(void) { return 2; }\n")
  let obj ← getObj "fixture 4" (compileLines (optsAt .O1) p)
  check (locLines obj.asm.print == ["\t.loc 1 1 0", "\t.loc 1 1 0"]) s!"fixture 4: one line's rows {locLines obj.asm.print}"
  let rows := rowsOf obj.asm.print ["p", "q"]
  check ((rows.map (·.2.head?.map (·.1))) == [some (1, 1), some (1, 1)]) s!"fixture 4: one line's functions {rows}"

/-! ### Names, lines and rows at their boundaries -/

def checkNames : IO Unit := do
  check (X64.fileNameOk "a.c" && !X64.fileNameOk "" && !X64.fileNameOk "dir/" && !X64.fileNameOk "a\x00b")
    "fileNameOk"
  check (X64.lineOk 1 && X64.lineOk (2 ^ 31 - 1) && !X64.lineOk 0 && !X64.lineOk (2 ^ 31)) "lineOk"
  let idx := X64.fileIndex ["a.c", "b.h"]
  check (X64.rowOf idx 2 { file := "b.h", line := 4 } == (2, 4)) "rowOf: a listed file"
  check (X64.rowOf idx 2 { file := "c.c", line := 4 } == (3, X64.placeholderLine)) "rowOf: an unlisted file"
  check (X64.rowOf idx 2 { file := "a.c", line := 0 } == (3, X64.placeholderLine)) "rowOf: line 0"
  check (X64.rowOf idx 2 { file := "a.c", line := 2 ^ 31 } == (3, X64.placeholderLine)) "rowOf: line 2 ^ 31"
  check (X64.rowOf idx 1 { file := "b.h", line := 4 } == (2, X64.placeholderLine)) "rowOf: past the table's length"
  -- The debug prefix maps (D1b3b), as GCC 11.5 applies them (checked on
  -- the build host): the last matching map wins, it is applied once (so
  -- a chain does not chain), the match is a string prefix, not a path
  -- component's, an empty old prefix matches every name, and a name no
  -- map matches is kept.
  check (Target.mapName [("/r", "/A"), ("/r/sub", "/B")] "/r/sub/a.c" == "/B/a.c") "mapName: the last match wins"
  check (Target.mapName [("/r/sub", "/B"), ("/r", "/A")] "/r/sub/a.c" == "/A/sub/a.c") "mapName: the last match wins, reversed"
  check (Target.mapName [("/old", "/middle"), ("/middle", "/final")] "/old/a.c" == "/middle/a.c") "mapName: applied once"
  check (Target.mapName [("/ol", "/C")] "/old/a.c" == "/Cd/a.c") "mapName: a string prefix"
  check (Target.mapName [("", "/E")] "a.c" == "/Ea.c") "mapName: an empty old prefix"
  check (Target.mapName [("/x", "/y")] "/r/a.c" == "/r/a.c" && Target.mapName [] "/r/a.c" == "/r/a.c") "mapName: no match"

/-! ### The debug prefix maps on emission -/

/-- Each position's name is mapped before the file table is made: the
table holds the mapped names, each once (two names mapped to one share
an entry), and a mapped name the table cannot hold (ending in `/`) takes
the placeholder row, as an unmappable presumed name does; without maps
the names are as presumed. -/
def checkMaps : IO Unit := do
  let p ← get "maps" (parse "#line 1 \"/r/a.c\"\nint f(void) { return 1; }\n#line 1 \"/q/b.h\"\nint g(void) { return 2; }\n#line 1 \"/s/a.c\"\nint h(void) { return 3; }\n")
  let plain ← getObj "maps" (compileLines (optsAt .O0) p)
  check (plain.asm.files == ["/r/a.c", "/q/b.h", "/s/a.c"]) s!"maps: unmapped files {plain.asm.files}"
  let obj ← getObj "maps" (compileLines { optsAt .O0 with debugPrefixMap := [("/r", "/m"), ("/s", "/m"), ("/q/b.h", "/z/")] } p)
  check (obj.asm.files == ["/m/a.c", X64.placeholderFile]) s!"maps: mapped files {obj.asm.files}"
  let rows := rowsOf obj.asm.print ["f", "g", "h"]
  check ((rows.map (·.2.head?.map (·.1.1))) == [some 1, some 2, some 1]) s!"maps: the rows' files {rows}"

/-! ### A hand-built function: an unlisted block, a trampoline -/

/-- `tr(a, b)`: block 0 (lines 10 and 11) branches on `a < b` to block 1
(not in the table) or, through a trampoline that moves its edge
argument, to block 2 (line 13). Its definition is line 9. -/
def trF : X64.Mx.Func where
  name := { name := "tr" }
  sig := { params := [.cint, .cint], ret := some .cint }
  slots := []
  params := [(.b32, ⟨0⟩), (.b32, ⟨1⟩)]
  entry := 0
  blocks := [
    (0, { params := [], body := [.mov .b32 ⟨2⟩ (.imm 5)],
          term := .br .b32 .l ⟨0⟩ (.reg ⟨1⟩) { target := 1, args := [] } { target := 2, args := [⟨2⟩] } }),
    (1, { params := [], body := [], term := .ret (some (.b32, ⟨0⟩)) }),
    (2, { params := [⟨3⟩], body := [], term := .ret (some (.b32, ⟨3⟩)) })]
  pos := [(0, { body := [some ⟨"t.c", 10⟩], term := some ⟨"t.c", 11⟩ }), (2, { term := some ⟨"t.c", 13⟩ })]
  declPos := some ⟨"t.c", 9⟩

def checkHand : IO Unit := do
  check trF.posAligned "hand-built: the table is the shape of the blocks"
  let o := { optsAt .O0 with debugLines := true }
  let u : X64.Mx.Unit := { target := "x86_64-linux", globals := [], decls := [], funcs := [trF] }
  let obj ← getObj "hand-built" (X64.emit o u X64.place)
  let asm := obj.asm.print
  let some fr := (rowsOf asm ["tr"]).lookup "tr" | throw (IO.userError s!"hand-built: no tr:\n{asm}")
  -- The rows in code order: the prologue the definition's, block 0's body
  -- and branch theirs, block 1 (unlisted) continuing the branch's, block
  -- 2 its own, and the trampoline (after the blocks) continuing it.
  check ((fr.map (·.1.2)).eraseDups == [9, 10, 11, 13]) s!"hand-built: rows {fr}"
  check ((fr.filter (·.2 == "ret")).map (·.1.2) == [11, 13]) s!"hand-built: the returns' rows {fr}"
  check (fr.getLast?.map (·.1.2) == some 13 && (fr.getLast?.map (·.2.startsWith "jmp")) == some true)
    s!"hand-built: the trampoline's row {fr}"
  let fns := X64.funcNames u
  check ((X64.codePos o fns 0 trF (X64.place trF)).length == (X64.emitFunc o fns 0 trF (X64.place trF)).length)
    "hand-built: one position per directive"

/-- A volatile store (line 20) and an ordinary instruction after it (line
21), then a volatile load (line 23) and an ordinary instruction (line
24): each access's label (`volLabel`, before its access instruction)
takes no row, so each access's code, the load's result-home write
included, keeps its line, and the next instruction its own. -/
def volF : X64.Mx.Func where
  name := { name := "vf" }
  sig := { params := [.int .b64 true], ret := some (.int .b64 true) }
  slots := []
  params := [(.b64, ⟨0⟩)]
  entry := 0
  blocks := [
    (0, { params := [], body := [.vstore .b32 { base := .reg ⟨0⟩ } (.imm 7), .alu .add .b64 ⟨1⟩ ⟨0⟩ (.imm 1),
            .vload .b32 ⟨2⟩ { base := .reg ⟨0⟩ }, .alu .add .b64 ⟨3⟩ ⟨2⟩ (.reg ⟨1⟩)],
          term := .ret (some (.b64, ⟨3⟩)) })]
  pos := [(0, { body := [some ⟨"t.c", 20⟩, some ⟨"t.c", 21⟩, some ⟨"t.c", 23⟩, some ⟨"t.c", 24⟩], term := some ⟨"t.c", 25⟩ })]
  declPos := some ⟨"t.c", 19⟩

def checkHandVol : IO Unit := do
  check volF.posAligned "volatile: the table is the shape of the blocks"
  let o := { optsAt .O0 with debugLines := true }
  let u : X64.Mx.Unit := { target := "x86_64-linux", globals := [], decls := [], funcs := [volF] }
  let obj ← getObj "volatile" (X64.emit o u X64.place)
  let asm := obj.asm.print
  let some fr := (rowsOf asm ["vf"]).lookup "vf" | throw (IO.userError s!"volatile: no vf:\n{asm}")
  check ((fr.filter (·.2.startsWith "movl %eax, (%rcx)")).map (·.1.2) == [20]) s!"volatile: the store's row {fr}"
  check ((fr.map (·.1.2)).eraseDups == [19, 20, 21, 23, 24, 25]) s!"volatile: the rows in order {fr}"
  check ((fr.filter (·.2.startsWith "addq %rcx, %rax")).map (·.1.2) == [21, 24]) s!"volatile: the additions' rows {fr}"
  check ((fr.filter (·.2.startsWith "movl (%rcx), %eax")).map (·.1.2) == [23]) s!"volatile: the load's row {fr}"
  -- the load's continuation, just after its read: the zero extension,
  -- then the result-home write, both on the load's row
  let ir := fr.findIdx (·.2.startsWith "movl (%rcx), %eax")
  check ((fr[ir + 1]?.map (·.1.2)) == some 23 && (fr[ir + 1]?.map (·.2.startsWith "movl %eax, %eax")) == some true)
    s!"volatile: the load's zero extension's row {fr}"
  check ((fr[ir + 2]?.map (·.1.2)) == some 23 && (fr[ir + 2]?.map (·.2.startsWith "movq %rax, ")) == some true)
    s!"volatile: the load's home write's row {fr}"
  -- the table: the four-byte store, then the four-byte load, at their positions
  check (obj.vols.map (·.2) == [⟨true, 4⟩, ⟨false, 4⟩]) s!"volatile: the table {repr obj.vols}"
  check ((obj.vols.map (·.1)).zip ["_0_v0v0", "_0_v0v2"] |>.all fun (l, t) => l.endsWith t)
    s!"volatile: the table's labels {repr obj.vols}"
  let fns := X64.funcNames u
  check ((X64.codePos o fns 0 volF (X64.place volF)).length == (X64.emitFunc o fns 0 volF (X64.place volF)).length)
    "volatile: one position per directive"

def main : IO Unit := do
  checkLocate
  for l in [OptLevel.O0, .O1] do
    checkFixture1 l
  checkFixture2
  checkFixture3
  checkFixture4
  checkNames
  checkMaps
  checkHand
  checkHandVol

/-- Every check above, run when the file is elaborated. -/
theorem line_rows : True := by
  run_tac (main : IO Unit)
  trivial

end VerifiedCC.Compile.LinesTests
