/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.X64
import VerifiedCC.IR.Lc.LowerTests

/-!
# Tests of the pipeline (`Compile/Pipeline.lean`, and its x86-64 instance `Compile/X64.lean`)

Every accepted first-slice program (`tests/intake/accept`) that
`hasDirective` does not flag (a lexical test for a directive line)
passes the
checks after the middle end (`ShapeExtra`, `progExtra`) and compiles
through `compileUnit`, with the lanes' passes; a unit with a
slot of size 0, or with a slot aligned to more than 16, fails
`checkLinearised`. The check reads the back end's premise
(`Backend.ready`) of the middle end's output, before `progExtra`: for
every accepted program this test parses (those without a preprocessing directive), a
back end like x86-64's whose premise refuses every unit (`refuseAll`)
fails `checkLinearised` and `compileWith` with the premise's error
(`readyError`), even where `progExtra` fails too; and one whose premise
accepts only units printed as that program's middle-end output is
(`onlyFor`) passes both, and refuses a copy of that output with another
target name. The pipeline lowers at the back end's C-level target
(`Backend.cTarget`, `lowerFor`): for every such program, a back end like
x86-64's but for AArch64 Linux (`otherTarget`) fails `compileWith` with
the lowering's target error (`targetError`), since the program's
recorded target name is x86-64 Linux's; a copy with AArch64 Linux's
name recorded is rejected by the intake (which still requires x86-64
Linux's name), at either back end, before the target check; and a unit
the intake rejects for another reason (23 parameters, as
`many-params.c`) is rejected at `otherTarget` with the intake's reasons.
`lowerFor` lowers at the whole target it is given (`flippedChar`, also
through `compileWith`), and checks the name before lowering (`int24`). An exception fails the build.
-/

namespace VerifiedCC.Compile.PipelineTests

open VerifiedCC.IR

/-- The unit with every slot of size 0. -/
def zeroSlots (g : Cfg.Unit) : Cfg.Unit :=
  { g with funcs := g.funcs.map fun f => { f with slots := f.slots.map fun d => { d with size := 0 } } }

/-- The unit with every slot aligned to 32 (more than the frame base's 16). -/
def overAligned (g : Cfg.Unit) : Cfg.Unit :=
  { g with funcs := g.funcs.map fun f => { f with slots := f.slots.map fun d => { d with align := 32 } } }

/-- x86-64's back end with a premise that refuses every unit. -/
def refuseAll : Backend.Backend := { Backend.x64 with ready := fun _ => false }

/-- x86-64's back end with a premise that accepts the units printed as
`g` is (`reprStr`: `Cfg.Unit` has no decidable equality). The printed
form omits some implicit fields (a comparison's signedness, for one),
so this is not equality; it tells the middle end's output from a unit
that differs in a printed field, such as its target name. -/
def onlyFor (g : Cfg.Unit) : Backend.Backend := { Backend.x64 with ready := fun h => reprStr h == reprStr g }

/-- x86-64's back end, with a premise accepting every unit, but for the
C-level target AArch64 Linux. -/
def otherTarget : Backend.Backend :=
  { Backend.x64 with cTarget := LeanCFrontend.Target.aarch64_linux, ready := fun _ => true }

/-- Whether a compilation failed with the lowering's error for a unit
whose recorded target name is `rec` at a back end whose C-level target's
name is `req` (`lowerFor`), with the two names in their places. -/
def targetError {α : Type} (rec req : String) : Except CompileError α → Bool
  | .error (.internal "lower" m) => m == s!"the unit was elaborated for '{rec}', not the back end's target '{req}'"
  | _ => false

/-- x86-64 Linux's C-level target with plain `char`'s signedness flipped
(C17 6.2.5p15 allows either), under the same name: `lowerFor` lowers at
the target it is given, not at `Target.x86_64_linux`. -/
def flippedChar : LeanCFrontend.Target :=
  { LeanCFrontend.Target.x86_64_linux with charSigned := !LeanCFrontend.Target.x86_64_linux.charSigned }

#guard match Lc.LowerTests.parse "int f(void) { return 0; }\n" with
  | .error _ => false
  | .ok p =>
    match lowerFor flippedChar p with
    | .ok u => !u.funcs.isEmpty && u.funcs.all (·.tables.target.charSigned == flippedChar.charSigned)
    | .error _ => false

/-- Whether a compilation failed with the intake's rejection of the
unit's target (`Slice.checkAt`'s `slice.target`). -/
def targetRejected {α : Type} : Except CompileError α → Bool
  | .error (.rejected rs) => rs.any (·.id == "slice.target")
  | _ => false

/-- Whether a check or a compilation failed with the back end's
premise's error. -/
def readyError {α : Type} : Except CompileError α → Bool
  | .error (.internal "pipeline" m) => (m.splitOn "Backend.ready").length > 1
  | _ => false

def checkPipeline : IO PUnit := do
  let dir : System.FilePath := "tests/intake/accept"
  let cs ← Lc.LowerTests.cFilesUnder dir
  if cs.isEmpty then throw (IO.userError s!"no C files in {dir}")
  let mut negatives := 0
  for f in cs do
    let src ← IO.FS.readFile f
    -- Read without a preprocessor: a program with a line `hasDirective`
    -- takes for a preprocessing directive is left to the driver's
    -- harness (`tests/run.sh`, which reads the top-level `*.c` of
    -- tests/intake/accept only; one nested deeper is tested by neither,
    -- issue #1130).
    if Lc.LowerTests.hasDirective src then continue
    match Lc.LowerTests.parse src with
    | .error e => throw (IO.userError s!"{f}: {e}")
    | .ok p₀ =>
      -- Pruned as the driver prunes (`Driver.Frontend`), with an empty
      -- system-header set: a literal the frontend records but folds away
      -- (`sizeof "abc"`) is removed.
      let p := Frontend.Slice.prune (fun _ => false) p₀
      match lower p with
      | .error e => throw (IO.userError s!"{f}: not lowered: {reprStr e}")
      | .ok lc =>
        let g := middle lc
        unless Backend.X64.Select.ShapeExtra.check g do throw (IO.userError s!"{f}: not ShapeExtra")
        unless progExtra g do throw (IO.userError s!"{f}: fails progExtra")
        let o : Opts := { debugLines := false, debugPrefixMap := [], unitTag := "u1", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }
        unless (compileUnit o p).isOk do throw (IO.userError s!"{f}: compileUnit fails")
        unless targetError p.target LeanCFrontend.Target.aarch64_linux.name (compileWith otherTarget o p) do
          throw (IO.userError s!"{f}: compileWith at otherTarget (C-level target aarch64-linux) does not fail with the target error for the unit recorded as '{p.target}'")
        -- The same AST with its recorded target name changed to AArch64's.
        let pa := { p with target := LeanCFrontend.Target.aarch64_linux.name }
        unless targetRejected (compileWith otherTarget o pa) do
          throw (IO.userError s!"{f}: compileWith at otherTarget does not reject with slice.target a unit recorded as '{pa.target}'")
        unless targetRejected (compileUnit o pa) do
          throw (IO.userError s!"{f}: compileUnit (x86-64) does not reject with slice.target a unit recorded as '{pa.target}'")
        unless readyError (checkLinearised refuseAll g) do
          throw (IO.userError s!"{f}: checkLinearised does not refuse with the premise's error for a back end whose premise refuses the unit")
        unless readyError (compileWith refuseAll o p) do
          throw (IO.userError s!"{f}: compileWith does not refuse with the premise's error for a back end whose premise refuses the unit")
        unless (checkLinearised (onlyFor g) g).isOk do
          throw (IO.userError s!"{f}: checkLinearised refuses a unit its back end's premise accepts")
        unless (compileWith (onlyFor g) o p).isOk do
          throw (IO.userError s!"{f}: compileWith does not pass the middle end's output to the back end's premise")
        if (checkLinearised (onlyFor g) { g with target := g.target ++ "-other" }).isOk then
          throw (IO.userError s!"{f}: checkLinearised passes a unit its back end's premise refuses")
        if g.funcs.any (!·.slots.isEmpty) then
          negatives := negatives + 1
          if (checkLinearised Backend.x64 (zeroSlots g)).isOk then
            throw (IO.userError s!"{f}: a slot of size 0 passes checkLinearised")
          if (checkLinearised Backend.x64 (overAligned g)).isOk then
            throw (IO.userError s!"{f}: a slot aligned to 32 passes checkLinearised")
          unless readyError (checkLinearised refuseAll (overAligned g)) do
            throw (IO.userError s!"{f}: checkLinearised does not check the back end's premise before progExtra")
  if negatives == 0 then throw (IO.userError "no accepted program has a slot (the negative test did not run)")
  -- The intake's other rejections also precede the target check: a unit
  -- with 23 parameters (`bounds.params`, as tests/intake/reject/many-params.c,
  -- inlined so that the build trace covers it) is rejected at
  -- `otherTarget` exactly as the intake rejects it.
  let ps := String.intercalate ", " ((List.range 23).map (s!"int a{·}"))
  let mp := s!"int f({ps}) \{ return a0 + a22; }\n"
  match Lc.LowerTests.parse mp with
  | .error e => throw (IO.userError s!"the 23-parameter unit: {e}")
  | .ok p =>
    let o : Opts := { debugLines := false, debugPrefixMap := [], unitTag := "u1", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }
    match compileWith otherTarget o p, sourceCheck p with
    | .error (.rejected a), .error (.rejected b) =>
      unless a == b && a.any (·.id == "bounds.params") do
        throw (IO.userError "the 23-parameter unit: compileWith at otherTarget does not reject with the intake's reasons")
    | _, _ => throw (IO.userError "the 23-parameter unit: not rejected by the intake at otherTarget")

#eval checkPipeline

/-! ### Milestone 9: the prunes leave a static unit unchanged

docs/design/VLA.md section 4.3: a static unit whose function keeps an
unreachable labelled block, which alone calls `side`, passes the
prunes unchanged (no import witness recorded), passes the checks after
the middle end (`Cfg.DynOk`'s fast path), and compiles to an object whose
printed assembly and definitions (`asm.print`, `defs`; not its frame
metadata or pass counts) equal those of the object emitted from the
middle end's output without the prunes; that object
still makes the dead block's call of `side` and reserves the outgoing
area it needs (`callsOut`'s 128 bytes, with the frame's alignment
`subq $136, %rsp`; docs/design/VLA.md section 5.1). -/

/-- Whether `s` contains `t`. -/
def hasSub (s t : String) : Bool := (s.splitOn t).length > 1

def deadSrc : String := "void side(void);\nvoid f(void) { return; dead: side(); }\n"

def deadOpts : Opts := { debugLines := false, debugPrefixMap := [], unitTag := "u1", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }

def deadCheck : Bool :=
  match Lc.LowerTests.parse deadSrc with
  | .error _ => false
  | .ok p =>
    match lower p with
    | .error _ => false
    | .ok lc =>
      let g := middleAt deadOpts lc
      ((linearise lc).funcs.head?.map fun f => f.blocks.any fun lb => !f.reachSet.contains lb.1) == some true &&
        reprStr (IR.Cfg.prune (linearise lc)) == reprStr (linearise lc) &&
        reprStr (IR.Cfg.prune g) == reprStr g && (IR.Cfg.prune g).imports.isEmpty &&
        (checkLinearised Backend.x64 (IR.Cfg.prune g)).isOk &&
        match compileUnit deadOpts p, Backend.X64.emit deadOpts (Backend.X64.prepare (Backend.X64.selectFor deadOpts g))
            Backend.X64.place with
        | .ok obj, .ok obj₀ =>
          obj.asm.print == obj₀.asm.print && obj.defs == obj₀.defs &&
            hasSub obj.asm.print "\tcall side\n" && hasSub obj.asm.print "\tsubq $136, %rsp\n"
        | _, _ => false

#guard deadCheck

/-! ### Milestone 9: the dynamic check and the prune after the middle end

A hand-built dynamic unit with a non-LIFO `free` (the first-allocated
slot freed alone), which a back end whose premise accepts every unit
(`acceptAll`) and `progExtra` pass, fails `checkLinearised` with
`Cfg.DynOk`'s error; freeing the top slot alone passes. The check comes
last: the same body under a back end that refuses every unit fails with
`Backend.ready`'s error, and with a slot aligned to 32 with
`progExtra`'s.

A controlled pass (`hideCalls`, VLA.md section 4.3) makes each function
dynamic and its call unreachable: a new entry block, an `alloca` then a
return, ahead of the old blocks. `DynOk.checkUnit` rejects its output
unpruned (the old blocks are unreached, `DynOk.check_unreached`), which
still makes the call, so only the prune after the middle end lets
`compileWithPasses` accept it. A back end whose artifact is the unit it
is given (`inspect`), and whose premise accepts only the pruned shape
(one function `f` of one block, the new entry, with the call's import
witness), shows that `Backend.ready`, `Cfg.DynOk` and selection all see
the pruned unit. A controlled pass that leaves a reachable non-LIFO
`free` (`badFrees`) makes `compileWithPasses` fail with `Cfg.DynOk`'s
error, under a back end whose premise accepts every unit. -/

/-- x86-64's back end with a premise that accepts every unit. -/
def acceptAll : Backend.Backend := { Backend.x64 with ready := fun _ => true }

/-- Whether a check failed with `Cfg.DynOk`'s error. -/
def dynOkError {α : Type} : Except CompileError α → Bool
  | .error (.internal "pipeline" m) => (m.splitOn "Cfg.DynOk").length > 1
  | _ => false

/-- A unit of one function `t` allocating dynamic slots 1 then 2 and
freeing them in `order`. -/
def freesIn (order : List SlotId) (slots : List SlotDecl := []) : Cfg.Unit :=
  let n : Expr .size := .const 8
  let f : Cfg.Func :=
    { name := { name := "t" }, sig := { params := [], ret := none }, slots,
      dyns := [{ id := 1 }, { id := 2 }], params := [], entry := 0,
      blocks := [(0, ⟨[], [.dynAlloc 1 n [n], .dynAlloc 2 n [n]] ++ order.map (fun s => .free [s]), .ret none []⟩)] }
  { target := "", globals := [], decls := [], funcs := [f] }

#guard progExtra (freesIn [1]) && dynOkError (checkLinearised acceptAll (freesIn [1]))
#guard (checkLinearised acceptAll (freesIn [2])).isOk
-- The earlier checks win over the dynamic one.
#guard readyError (checkLinearised refuseAll (freesIn [1]))
#guard let g := freesIn [1] [{ id := 0, size := 8, align := 32 }]
  !progExtra g && !IR.Cfg.DynOk.checkUnit g &&
    match checkLinearised acceptAll g with
    | .error (.internal "pipeline" m) => (m.splitOn "progExtra").length > 1
    | _ => false

/-- The function with a new entry block (an `alloca`, then a return)
ahead of its blocks, which no path then reaches. -/
def hideFunc (f : Cfg.Func) : Cfg.Func :=
  let l := f.blocks.foldl (fun m lb => max m (lb.1 + 1)) 0
  { f with entry := l, blocks := (l, ⟨[], [.alloca ⟨1000⟩ (.const 8)], .ret none []⟩) :: f.blocks }

/-- The pass of `hideFunc`, at `O1`. -/
def hideCalls : Opt.Pass where
  name := "hideCalls"
  prep g := { unit := g }
  run _ f := .changed (hideFunc f) fun e => by
    have h := congrArg (fun g : Cfg.Func => g.blocks.length) e
    simp [hideFunc] at h
  needsSsa := false
  levels := [.O1]

def isCall : Cfg.Inst → Bool
  | .op (.call ..) => true
  | _ => false

/-- The unit `compileWithPasses [hideCalls]` should hand on: one function
`f`, of one block, `hideFunc`'s new entry (an `alloca` then a return,
no call), and the import witness of the removed call of `side`. -/
def prunedShape (g : Cfg.Unit) : Bool :=
  g.imports == [({ name := "side" }, .call)] &&
    match g.funcs with
    | [f] => f.name.name == "f" &&
      match f.blocks with
      | [(l, b)] => l == f.entry && !b.body.any isCall &&
        (match b.body with | [.alloca ..] => true | _ => false) &&
        (match b.term with | .ret none [] => true | _ => false)
      | _ => false
    | _ => false

/-- A back end whose artifact is the unit after the middle end, as
`compileWithPasses` hands it on, and whose premise accepts only the
pruned shape. -/
def inspect : Backend.Backend where
  target := Backend.x64.target
  cTarget := Backend.x64.cTarget
  Mach := Cfg.Unit
  Obj := Cfg.Unit
  ready := prunedShape
  select _ g := g
  emit _ g := .ok g
  report g _ := g

def hideSrc : String := "void side(void);\nvoid f(void) { side(); }\n"

def hideOpts : Opts := { deadOpts with optLevel := .O1 }

def hideCheck : Bool :=
  match Lc.LowerTests.parse hideSrc with
  | .error _ => false
  | .ok p =>
    match lower p with
    | .error _ => false
    | .ok lc =>
      let r := (Opt.runPasses (Opt.passesAt [hideCalls] hideOpts.optLevel) (ssa (IR.Cfg.prune (linearise lc)))).1
      -- Unpruned, the checker rejects the pass's output (its old blocks
      -- are unreached), which still makes the call, and `inspect`'s
      -- premise refuses it.
      !IR.Cfg.DynOk.checkUnit r && r.funcs.any (·.blocks.any (·.2.body.any isCall)) && !prunedShape r &&
      match compileWithPasses [hideCalls] inspect hideOpts p with
      | .error _ => false
      | .ok (g : Cfg.Unit) => prunedShape g && IR.Cfg.DynOk.checkUnit g

#guard hideCheck

/-- `inspect` at the C-level target `T`, with a premise accepting every
unit. -/
def inspectAt (T : LeanCFrontend.Target) : Backend.Backend := { inspect with cTarget := T, ready := fun _ => true }

/-- The unit `compileWith` hands `inspectAt T` at `hideOpts`. -/
def inspectOut (T : LeanCFrontend.Target) (p : LeanCFrontend.Ast.Program) : Except CompileError Cfg.Unit :=
  compileWith (inspectAt T) hideOpts p

-- The pipeline lowers at the whole of the back end's C-level target, not
-- only its name: with plain `char`'s signedness flipped (`flippedChar`,
-- same name), a `char` parameter's lowering differs.
#guard match Lc.LowerTests.parse "int f(char c) { return c; }\n" with
  | .error _ => false
  | .ok p =>
    match inspectOut LeanCFrontend.Target.x86_64_linux p, inspectOut flippedChar p with
    | .ok a, .ok b => reprStr a != reprStr b
    | _, _ => false

-- The lowering compares the unit's name with `cTarget.name`, not with the
-- back end's own name (`Backend.target`): a back end named otherwise at
-- x86-64's C-level target compiles the unit.
#guard match Lc.LowerTests.parse "int f(void) { return 0; }\n" with
  | .error _ => false
  | .ok p => (compileWith { inspectAt Backend.x64.cTarget with target := "renamed" } hideOpts p).isOk

/-- x86-64 Linux's C-level target with a three-byte `int`, which the
lowering cannot lower (`bitsOf`), under another name. -/
def int24 : LeanCFrontend.Target :=
  { LeanCFrontend.Target.x86_64_linux with
    name := "test-int24"
    intLayout := fun | .int => ⟨3, 4⟩ | k => LeanCFrontend.Target.x86_64_linux.intLayout k }

-- `lowerFor` checks the name before lowering: at `int24`'s profile under
-- x86-64's name the lowering fails, but at `int24` the result is the
-- name mismatch.
#guard match Lc.LowerTests.parse "int f(void) { return 0; }\n" with
  | .error _ => false
  | .ok p =>
    !(lowerFor { int24 with name := LeanCFrontend.Target.x86_64_linux.name } p).isOk &&
      targetError p.target int24.name (lowerFor int24 p)

/-- A pass that replaces each function's blocks by one reachable entry
block freeing its dynamic slots out of order (`dynAlloc 1; dynAlloc 2;
free [1]; ret`): no prune removes it, and `progExtra` holds of it. -/
def badFrees : Opt.Pass where
  name := "badFrees"
  prep g := { unit := g }
  run _ f :=
    let ds : List DynDecl := [{ id := 1 }, { id := 2 }]
    let b : Cfg.Block := ⟨[], [.dynAlloc 1 (.const 8) [.const 8], .dynAlloc 2 (.const 8) [.const 8], .free [1]], .ret none []⟩
    let f' : Cfg.Func := { f with dyns := ds, blocks := [(f.entry, b)] }
    if h : f.dyns.length = 2 then .noChange else .changed f' (fun e => h (by rw [← e]; rfl))
  needsSsa := false
  levels := [.O1]

-- `compileWithPasses` rejects its output with `Cfg.DynOk`'s error, through
-- a back end whose premise accepts every unit.
#guard dynOkError (compileWithPasses [badFrees] acceptAll hideOpts
  (match Lc.LowerTests.parse hideSrc with | .ok p => p | .error _ => default))

/-! ### A temp entry parameter (`Lc.Func.resParam`)

`void *id(void *p) { return p; }` in `Lc`, `p` received in temporary 0
rather than a slot: the middle end (linearisation, the prune, SSA, the
passes of the level, the prune) keeps the parameter and returns it, the
selected code moves the first argument's register into the register it
returns, and the unit passes the checks and compiles through x86-64's
back end, at `-O0` and `-O2`, also with every virtual register spilled
(`spillAll`), where the entry stores `rdi` to its spill slot and the
return reloads it (allocation coalesces the parameter register with the
temporary, so this is the prologue's homing; without allocation the
entry's move is a copy between two spill homes, `idSpilledNC`). Folding
changes a function with a temp entry parameter and keeps it
(`idFoldLc`). `Lc.Func.check` and `Cfg.checkFunc` refuse a temp
entry parameter in a variadic function, and take each alone. -/

def idLc : Lc.Func := { name := ⟨"id", false⟩, sig := { params := [.ptr], ret := some .ptr }, slots := [], params := [], resParam := some ⟨.ptr, ⟨0⟩⟩, body := .ret (some ⟨.ptr, .temp ⟨0⟩⟩) }

def idUnit : Lc.Unit := { target := "x86_64-linux", syms := [⟨"id", false⟩], globals := [], decls := [], funcs := [idLc] }

def idOpts (l : OptLevel) : Opts := { deadOpts with optLevel := l }

#guard [OptLevel.O0, .O2].all fun l => (middleAt (idOpts l) idUnit).funcs.map (·.resParam) == [some ⟨.ptr, ⟨0⟩⟩]
#guard [OptLevel.O0, .O2].all fun l =>
  let g := middleAt (idOpts l) idUnit
  (do checkLinearised Backend.x64 g; let _ ← Backend.x64.emit (idOpts l) (Backend.x64.select (idOpts l) g); pure ()).isOk

-- The middle end's output returns the temp entry parameter.
#guard [OptLevel.O0, .O2].all fun l => (middleAt (idOpts l) idUnit).funcs.all fun f =>
  match f.block f.entry with
  | some { term := .ret (some ⟨.ptr, .temp t⟩) _, .. } => f.resParam == some ⟨.ptr, t⟩
  | _ => false

-- The selected code returns the register its entry moves `paramReg 0`
-- (the first INTEGER argument's register) into.
#guard [OptLevel.O0, .O2].all fun l => (Backend.X64.selectFor (idOpts l) (middleAt (idOpts l) idUnit)).funcs.all fun f =>
  match f.block f.entry with
  | some { body := [.mov .b64 v (.reg r)], term := .jmp e, .. } =>
    r == Backend.X64.Select.paramReg 0 && match f.block e.target with
      | some { term := .ret (some (.b64, v')), .. } => v == v'
      | _ => false
  | _ => false

/-- `id`'s assembly with every virtual register spilled. -/
def idSpilled (l : OptLevel) : Except String String :=
  match Backend.X64.emit (idOpts l)
      (Backend.X64.prepare (Backend.X64.selectFor (idOpts l) (middleAt (idOpts l) idUnit))) Backend.X64.spillAll with
  | .ok o => .ok o.asm.print
  | .error e => .error (reprStr e)

def hasInfix (s pat : String) : Bool := (s.splitOn pat).length > 1

#guard [OptLevel.O0, .O2].all fun l => match idSpilled l with
  | .ok a => hasInfix a "movq %rdi, %rax\n\tmovq %rax, (%rsp)" && hasInfix a "movq (%rsp), %rax"
  | .error _ => false

/-- The same, destructed without register allocation (`Destruct.unit`, no
coalescing): the parameter register and the temp entry parameter get
distinct spill homes, and the entry's move (`resMov`) is a copy between
them. -/
def idSpilledNC (l : OptLevel) : Except String String :=
  match Backend.X64.emit (idOpts l)
      (Backend.X64.Destruct.unit (Backend.X64.selectFor (idOpts l) (middleAt (idOpts l) idUnit))) Backend.X64.spillAll with
  | .ok o => .ok o.asm.print
  | .error e => .error (reprStr e)

-- `rdi` to the parameter's home, the copy to the temporary's home, and the
-- return's reload of that one.
#guard [OptLevel.O0, .O2].all fun l => match idSpilledNC l with
  | .ok a => hasInfix a "movq %rdi, %rax\n\tmovq %rax, 176(%rsp)" &&
    hasInfix a "movq 176(%rsp), %rax\n\tmovq %rax, (%rsp)" && hasInfix a "movq (%rsp), %rax\n\t.cfi_remember_state"
  | .error _ => false

/-- `idLc`, a variadic definition (`Func.va`, the offsets past its one
INTEGER parameter); its signature is the definition's (`Sig.va` is the
call site's mark, so it stays `false`). -/
def idLcVa : Lc.Func := { idLc with va := some (8, C.vaGpEnd, 0) }

#guard idLc.check && !idLcVa.check &&
  { idLcVa with resParam := none, va := some (0, C.vaGpEnd, 0), sig := { idLcVa.sig with params := [] } }.check

#guard (middleAt (idOpts .O0) idUnit).funcs.length == 1 && (middleAt (idOpts .O0) idUnit).funcs.all fun F =>
  Cfg.checkFunc F && !Cfg.checkFunc { F with va := some (8, C.vaGpEnd, 0) } &&
  Cfg.checkFunc { F with resParam := none, va := some (0, C.vaGpEnd, 0), sig := { F.sig with params := [] } }

/-- `id` with a foldable assignment before its return: `t1 := 1 + 2`. -/
def idFoldLc : Lc.Func :=
  { idLc with
    body := .seq (.instr (.set (⟨1⟩ : Temp .cint) (.bin .add (.const (w := .b32) (s := true) 1) (.const 2))))
      (.ret (some ⟨.ptr, .temp ⟨0⟩⟩)) }

def idFoldUnit : Lc.Unit := { idUnit with funcs := [idFoldLc] }

-- Folding changes the function (`Result.changed`) and keeps the temp entry
-- parameter and the return's use of it.
#guard (middleAt (idOpts .O0) idFoldUnit).funcs.all fun F =>
  match Opt.fold.run (Opt.fold.prep (middleAt (idOpts .O0) idFoldUnit)) F with
  | .changed F' _ => F'.resParam == some ⟨.ptr, ⟨0⟩⟩ && F'.blocks.any fun lb => match lb.2.term with
    | .ret (some ⟨.ptr, .temp t⟩) _ => t.idx == 0
    | _ => false
  | _ => false
#guard (middleAt (idOpts .O2) idFoldUnit).funcs.map (·.resParam) == [some ⟨.ptr, ⟨0⟩⟩]

end VerifiedCC.Compile.PipelineTests
