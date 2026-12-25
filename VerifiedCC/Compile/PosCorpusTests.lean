/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.PosTests

/-!
# The intake's accepted programs through the passes, with positions

`PosTests`' corpus check: over the C files under `tests/intake/accept`
(at any depth, `LowerTests.cFilesUnder`) with no line `hasDirective`
takes for a preprocessing directive, every position table is aligned
after each stage at `-O0` and `-O1`, and the printed assembly, without
debug lines (`optsAt`: `debugLines := false`), is the same with the
positions, with them erased and with them scrambled (see `PosTests`).
Read while this module elaborates: it is a root of lakefile.toml's
`AcceptFixtureTests`, whose inputs are those files (issue #1109). No
module of the `VerifiedCC` library imports it.
-/

namespace VerifiedCC.Compile.PosCorpusTests

open VerifiedCC.IR VerifiedCC.Backend VerifiedCC.Compile VerifiedCC.Compile.PosTests

/-- The `scope` nodes of a lowered body, each as the scope it is, in
pre-order: its node range and the innermost `scope` node around it,
counted independently of `LowerDbg.walk` (from the Lc tree alone). -/
partial def scopeRanges (cur : Option Nat) (off : Nat) (b : Lc.Stmt) (acc : Array ScopeInfo) : Array ScopeInfo :=
  match b with
  | .seq x y | .ite _ x y => scopeRanges cur (off + 1 + x.size) y (scopeRanges cur (off + 1) x acc)
  | .scope _ x =>
    let i := acc.size
    scopeRanges (some i) (off + 1) x (acc.push { parent := cur, lo := off, hi := off + b.size })
  | .block x | .loop x | .label _ x | .case _ _ _ x | .dflt _ x | .switch _ x | .dynExit _ x =>
    scopeRanges cur (off + 1) x acc
  | _ => acc

/-- The objects initialised by a `Stmt.init` at statement level (where
the lowering puts their declaration point: not inside an expression,
whose objects, as a discarded `sizeof`'s statement expression's, have
none). -/
partial def inits : LeanCFrontend.Ast.Stmt → List String
  | .expr e => match VerifiedCC.Frontend.Stmt.voidStmtExpr? (.expr e) with
    | some body => body.toList.flatMap inits
    | none => []
  | .init x _ => [x]
  | .block _ body => body.toList.flatMap inits
  | .ite _ t e => inits t ++ inits e
  | .while _ t | .doWhile t _ | .for _ _ t _ | .switch _ t | .case _ _ t | .default t | .label _ t => inits t
  | _ => []

/-- The debug tables of a lowered function (D2b1a, `LowerDbg.tables`),
against its source body `sb` (`Lower.entrySrc`):
* the scopes are exactly the body's `scope` nodes (`scopeRanges`), and
  the walk's raw scopes are the same (nothing normalised);
* the rows are exactly the named objects' slots, each with its
  object's identifier, position, type and `param`;
* each block-scope row has a declaration point exactly when the walk
  found one (none dropped by normalisation), and has one when the
  source initialises it at statement level (`inits`). -/
def dbgCheck (sb : LeanCFrontend.Ast.FunctionBody) (fn : Lc.Func) : Except String Unit := do
  let ss := fn.dbg.scopes
  let r := LowerDbg.raw sb fn.body
  unless ss == (scopeRanges none 0 fn.body #[]).toList do
    throw s!"scopes {reprStr ss} are not the body's scope nodes {reprStr (scopeRanges none 0 fn.body #[])}"
  unless r.scopes.toList == ss do throw "the walk's scopes were normalised"
  let os := LowerDbg.objs sb
  let named := (os.zipIdx.filter fun (v, _) => v.source != "").map (·.2)
  unless fn.dbg.vars.map (·.1) == named do throw s!"rows {reprStr (fn.dbg.vars.map (·.1))}, named slots {reprStr named}"
  let ins := inits sb.body
  for (i, v) in fn.dbg.vars do
    let some o := os[i]? | throw s!"row {i}: no object"
    unless v.source == o.source && v.loc == o.loc && v.type == o.type && v.param == decide (i < sb.params.size) do
      throw s!"row {i}: fields differ from its object's"
    unless v.param do
      let found := r.decls.any (·.1 == o.name)
      unless v.decl.isSome == found do throw s!"row {i} ({o.source}): declaration point dropped"
      if ins.contains o.name && v.decl.isNone then throw s!"row {i} ({o.source}): initialised but no declaration point"

def checkCorpus : IO Unit := do
  let dir : System.FilePath := "tests/intake/accept"
  let cs ← IR.Lc.LowerTests.cFilesUnder dir
  if cs.isEmpty then throw (IO.userError s!"no C files in {dir}")
  let mut n := 0
  for f in cs do
    let src ← IO.FS.readFile f
    -- Read without a preprocessor, as `LowerTests.parse` reads: a file
    -- with a directive is left to the driver's harness (`hasDirective`,
    -- which keeps line markers and `#808)` comment lines).
    if IR.Lc.LowerTests.hasDirective src then continue
    let p ← get s!"{f}" (parse src)
    for l in [OptLevel.O0, .O1] do
      let o := optsAt l
      let s ← get s!"{f}" (stages o p)
      for fn in s.lc.funcs do
        check (fn.pos.length == fn.body.size) s!"{f}: Lc {fn.name.name}: not one position per node"
        let some sb := p.functions.toList.findSome? fun d =>
            if Lower.refOf d.symbol d.linkage == fn.name then d.body else none
          | throw (IO.userError s!"{f}: no source body for {fn.name.name}")
        match dbgCheck { sb with body := Lower.entrySrc sb } fn with
        | .ok () => pure ()
        | .error e => throw (IO.userError s!"{f}: Lc {fn.name.name}: debug tables: {e}")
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

set_option maxHeartbeats 1000000 in
/-- The corpus check, run when the file is elaborated. Its work grows
with the corpus, which the default heartbeat limit no longer covers once
fn-ptr F3c's two fixtures joined it (it counts the whole run as one
tactic), so the limit is raised for this one check, a stopgap until #1339
splits it into one generated theorem per fixture. -/
theorem positions_through_passes_corpus : True := by
  run_tac (checkCorpus : IO Unit)
  trivial

end VerifiedCC.Compile.PosCorpusTests
