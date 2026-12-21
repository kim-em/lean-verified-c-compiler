/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.PosTests

/-!
# The intake's accepted programs through the passes, with positions

`PosTests`' corpus check: over the C files under `tests/intake/accept`
(at any depth, `LowerTests.cFilesUnder`) with no preprocessing directive
(no line starting with `#`), every position table is aligned after each
stage at `-O0` and `-O1`, and the printed assembly is the same with the
positions, with them erased and with them scrambled (see `PosTests`).
Read while this module elaborates: it is a root of lakefile.toml's
`AcceptFixtureTests`, whose inputs are those files (issue #1109). No
module of the `VerifiedCC` library imports it.
-/

namespace VerifiedCC.Compile.PosCorpusTests

open VerifiedCC.IR VerifiedCC.Backend VerifiedCC.Compile VerifiedCC.Compile.PosTests

def checkCorpus : IO Unit := do
  let dir : System.FilePath := "tests/intake/accept"
  let cs ← IR.Lc.LowerTests.cFilesUnder dir
  if cs.isEmpty then throw (IO.userError s!"no C files in {dir}")
  let mut n := 0
  for f in cs do
    let src ← IO.FS.readFile f
    if (src.splitOn "\n").any (fun l => (l.dropWhile Char.isWhitespace).startsWith "#") then continue
    let p ← get s!"{f}" (parse src)
    for l in [OptLevel.O0, .O1] do
      let o := optsAt l
      let s ← get s!"{f}" (stages o p)
      for fn in s.lc.funcs do
        check (fn.pos.length == fn.body.size) s!"{f}: Lc {fn.name.name}: not one position per node"
      for (what, u) in [("linearise", s.lin), ("ssa", s.ssa), ("passes", s.opt)] do
        for fn in u.funcs do
          check fn.posAligned s!"{f} {reprStr l}: {what} {fn.name.name}: misaligned at {fn.posMisaligned}"
      for (what, u) in [("select", s.sel), ("regalloc", s.ra), ("prepare", s.prep)] do
        for fn in u.funcs do
          check fn.posAligned s!"{f} {reprStr l}: {what} {fn.name.name}: misaligned at {fn.posMisaligned}"
      match compileUnit o p, erasedObj o p, scrambledObj o p with
      | .ok a, .ok b, .ok c =>
        check (a.asm.print == b.asm.print) s!"{f} {reprStr l}: the output differs with the positions erased"
        check (a.asm.print == c.asm.print) s!"{f} {reprStr l}: the output differs with the positions scrambled"
        n := n + 1
      | _, _, _ => throw (IO.userError s!"{f}: not compiled")
  if n == 0 then throw (IO.userError "no program compared")

/-- The corpus check, run when the file is elaborated. -/
theorem positions_through_passes_corpus : True := by
  run_tac (checkCorpus : IO Unit)
  trivial

end VerifiedCC.Compile.PosCorpusTests
