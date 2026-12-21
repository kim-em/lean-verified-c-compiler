/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Build
import Driver.CheckImage

/-!
# `vcc-common-evidence`: the check of a link with our commons, on structural units

The test tool of tests/link-image/commons.sh (docs/design/COMMON-EVIDENCE.md,
section 9). Until the compiler emits commons (PR 4, #1077), our units
are structural: a `CompiledUnit` described by a spec, with its object
assembled from a hand-written `.s` (not through
`CompiledUnit.toProgram`, which would print a common as a label).

```
vcc-common-evidence --image=FILE (--map=MAP | --no-map) [--link-dir=DIR]
    [--foreign=NAME:SIG]... [--proto=NAME:SIG]... [--start=SYMBOL] [--env-ret=LABEL]
    [--print-witness] [--print-order] [--print-resolution=NAME]... [--start-call] [--drop-large]
    --unit=SPEC@FILE.s...
vcc-common-evidence --cli [--inject=SPEC@FILE.s]... -- LEAN-CC-ARGS...
```

The first form runs the driver's stages in order: the input collection
(`CheckImage.commonInputs`: the map's witness, `CommonEvidence.collectWitness`,
and each unit's object, assembled by the driver's assembler; with
`--no-map`, its `commonNoMap`); then the driver's common-aware discard
classification (`CheckImage.discardFlags`) on every unit, unfiltered,
and the image; then `ImageCommons.checkFileCommons` on the kept units.
Its exit status is the verdict (0 accepted, 1 refused, 2 a usage or
I/O error), and it prints each problem on standard error. With
`--print-witness` it prints, before the verdict, each selected input
(its occurrence, spelling, notes, and rows of `x`-like names: every
non-local symbol row that is not undefined) and the `DT_NEEDED` list;
with `--print-resolution=N`, on acceptance, the model's resolution of
`N` (`Linked.resolution`).

The second form is the real CLI (`CheckImage.runWith`, the parser
`lean-cc --check-image` runs) with a test registry, the public one and
`commonUnit` (`.comm x,4,4`), and the structural units `--inject` names,
checked as replayed units.

A `SPEC` is the unit's name followed by its parts, each `+PART`:

* `common=N/SIZE/ALIGN`: a common definition of `N`;
* `hidden=N`: `N` is hidden;
* `data=N/SIZE`: a `.data` piece `N: .zero SIZE`, `N` a global
  writable object of that size;
* `fn=F`: a `.text` piece `F: ret`, `F` a global function of size 1;
* `main=N` or `main=N/F`: a `.text` piece placed by the local label
  `vcc_main_anchor` (a witness that the image's local symbols are kept,
  for the discard classification), `main: [call F;] movq N(%rip), %rax;
  ret`, `main` a global function of size 8 (13 with the call).

`--print-startup` prints the driver's freestanding startup
(`Driver.startupAsm`); `--start-call`, on acceptance, runs the driver's
start-call check on the accepted image and model
(`CheckImage.startCallProblemOf`, section 5.7) and prints its verdict.
It exits 1 when that check refuses. The pair is the one
`CheckImage.postLink`, the driver's post-link step, returns, so the
driver's retention of it is what is checked. `--drop-large`, on
acceptance, runs phase 4 again on the model built, with the witness's
large requests (`SHN_X86_64_LCOMMON`) removed from the gathered rows
alone, and reports that verdict (section 9, case 8).
`--print-order`, on acceptance, prints the associated occurrences in the
established order (`Gathered.assoc`, component by component: our units,
then the evidence components in the input order), as `order NAME...`.
-/

namespace CommonEvidenceTool

open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Target.Link VerifiedCC.Target.ImageCheck

/-- `mov rax, [rip + l]`. -/
def loadRip (l : Label) : Instr := .regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem
    { base := some .rip, idx := none, disp := .sub (.label l) .after_current_instruction, seg := none }))) false

def retI : Instr := .regular .W64 .W64 .ret false

/-- The unit a `SPEC` describes (see the module documentation). -/
def unitOfSpec (spec : String) : Except String CompiledUnit := do
  let name :: parts := spec.splitOn "+" | throw s!"empty spec"
  let mut u : CompiledUnit := { name, pieces := [], defs := [] }
  for p in parts do
    match p.splitOn "=" with
    | ["common", v] =>
      match v.splitOn "/" with
      | [n, s, a] =>
        let (some s, some a) := (s.toNat?, a.toNat?) | throw s!"{p}: SIZE and ALIGN are numbers"
        u := { u with defs := u.defs ++ [{ name := n, func := false, size := s, form := .common a }] }
      | _ => throw s!"{p}: expected common=N/SIZE/ALIGN"
    | ["hidden", n] => u := { u with hidden := u.hidden ++ [n] }
    | ["data", v] =>
      let [n, sz] := v.splitOn "/" | throw s!"{p}: expected data=N/SIZE"
      let some sz := sz.toNat? | throw s!"{p}: SIZE is a number"
      let piece : UnitPiece := { kind := .data, dirs := [⟨.label n, 0⟩, ⟨.byteArray ⟨Array.replicate sz 0⟩, sz⟩] }
      u := { u with pieces := u.pieces ++ [piece], defs := u.defs ++ [{ name := n, func := false, size := sz }],
                    writable := u.writable ++ [(n, sz)] }
    | ["fn", f] =>
      u := { u with pieces := u.pieces ++ [{ kind := .text, dirs := [⟨.label f, 0⟩, ⟨.instr retI, 1⟩] }],
                    defs := u.defs ++ [{ name := f, size := 1 }] }
    | ["main", v] =>
      let (n, call) := match v.splitOn "/" with
        | [n, f] => (n, [(⟨.instr (ImageUnits.callTo f), 5⟩ : SDir)])
        | _ => (v, [])
      let dirs : List SDir := call ++ [⟨.instr (loadRip n), 7⟩, ⟨.instr retI, 1⟩]
      let piece : UnitPiece := { kind := .text, dirs := [⟨.label "vcc_main_anchor", 0⟩, ⟨.label "main", 0⟩] ++ dirs }
      u := { u with pieces := u.pieces ++ [piece], defs := u.defs ++ [{ name := "main", size := (dirs.map (·.size)).sum }] }
    | _ => throw s!"{p}: not a part of a unit spec"
  return u

/-- `SPEC@FILE.s`: the unit and its assembly's text. -/
def unitArg (a : String) : IO (Except String (CompiledUnit × String)) := do
  match a.splitOn "@" with
  | [spec, file] =>
    match unitOfSpec spec with
    | .error e => return .error s!"{a}: {e}"
    | .ok u =>
      try return .ok (u, ← IO.FS.readFile file)
      catch e => return .error s!"{file}: {e}"
  | _ => return .error s!"{a}: expected SPEC@FILE.s"

/-- `commonUnit`: `.comm x,4,4`, with no piece. A test registry's unit
only: the public `ImageUnits.registry` must not hold it. -/
def commonUnit : CompiledUnit :=
  { name := "commonUnit", pieces := [], defs := [{ name := "x", func := false, size := 4, form := .common 4 }] }

/-- The CLI form (`--cli`): `CheckImage.runWith` with the test registry. -/
def cli (args : List String) : IO UInt32 := do
  let mut injected : Array (CompiledUnit × String) := #[]
  let mut rest := args
  while true do
    match rest with
    | "--" :: more => rest := more; break
    | a :: more =>
      let some v := (a.dropPrefix? "--inject=").map (·.toString)
        | IO.eprintln s!"vcc-common-evidence --cli: '{a}' before --"; return 2
      match ← unitArg v with
      | .ok x => injected := injected.push x
      | .error e => IO.eprintln s!"vcc-common-evidence: {e}"; return 2
      rest := more
    | [] => break
  Driver.CheckImage.runWith (ImageUnits.registry ++ [("commonUnit", commonUnit)]) injected.toList
    Driver.mkTempDir Driver.pieLevelOf "test" rest

/-- A witness, for the script's assertions (`--print-witness`). -/
def printWitness (w : CommonEvidence.InputWitness) : IO Unit := do
  for o in w.inputs do
    let rows := (o.syms.filter fun s => s.bind != 0 && !(s.place matches .undef)).map fun s =>
      let pl := match s.place with
        | .common sz al lg => s!"common {sz} {al}{if lg then " large" else ""}"
        | .section i v => s!"section {i} {v}"
        | .other i v => s!"other {i} {v}"
        | .undef => "undef"
      s!"{s.name}:{s.bind}:{s.type}:{pl}:{s.size}"
    IO.println s!"input {o.occ} {o.name} notes={o.notes.length} rows={rows}"
  IO.println s!"needed {w.needed}"

def main (args : List String) : IO UInt32 := do
  if args.head? == some "--cli" then return ← cli args.tail
  if args == ["--print-startup"] then IO.print Driver.startupAsm; return 0
  let fail (m : String) : IO UInt32 := do IO.eprintln s!"vcc-common-evidence: {m}"; return 2
  let mut image : Option String := none
  let mut map : Option (Option String) := none
  let mut linkDir : Option String := none
  let mut foreign : Array ForeignFn := #[]
  let mut protos : Array ForeignFn := #[]
  let mut start : Option (Option String) := none
  let mut envRet : Option String := none
  let mut printW := false
  let mut startCall := false
  let mut printO := false
  let mut dropLarge := false
  let mut printR : Array String := #[]
  let mut units : Array (CompiledUnit × String) := #[]
  for a in args do
    let v (p : String) := (a.dropPrefix? p).map (·.toString)
    if let some x := v "--image=" then image := some x
    else if let some x := v "--map=" then map := some (some x)
    else if a == "--no-map" then map := some none
    else if let some x := v "--link-dir=" then linkDir := some x
    else if let some x := v "--foreign=" then
      match Driver.CheckImage.parseForeign x with
      | .ok g => foreign := foreign.push g
      | .error e => return ← fail e
    else if let some x := v "--proto=" then
      match Driver.CheckImage.parseForeign x with
      | .ok g => protos := protos.push g
      | .error e => return ← fail e
    else if let some x := v "--start=" then start := some (if x.isEmpty then none else some x)
    else if let some x := v "--env-ret=" then envRet := some x
    else if a == "--print-witness" then printW := true
    else if a == "--start-call" then startCall := true
    else if a == "--print-order" then printO := true
    else if a == "--drop-large" then dropLarge := true
    else if let some x := v "--print-resolution=" then printR := printR.push x
    else if let some x := v "--unit=" then
      match ← unitArg x with
      | .ok u => units := units.push u
      | .error e => return ← fail e
    else return ← fail s!"'{a}' is not an option"
  let some path := image | return ← fail "--image= is required"
  let some mapPath := map | return ← fail "give --map=MAP or --no-map"
  let b ← IO.FS.readBinFile path
  let mut text : Option String := none
  if let some m := mapPath then
    try text := some (← IO.FS.readFile m)
    catch e => return ← fail s!"{m}: {e}"
  let report (ps : List Problem) : IO UInt32 := do
    if ps.isEmpty then IO.println "accepted"; return 0
    IO.eprintln s!"{path}: refused ({ps.length} problems):"
    for p in ps do IO.eprintln s!"  {p}"
    return 1
  -- 1. The input collection, on every unit.
  let all := units.toList
  let (w, objs) ← match ← Driver.CheckImage.commonInputs (all.map fun (u, t) => (u, .asm t)) b text linkDir Driver.mkTempDir with
    | .ok r => pure r
    | .error ps => return ← report ps
  if printW then printWitness w
  -- 2. The common-aware discard classification, on the unfiltered units.
  let (ds, ps) := Driver.CheckImage.discardFlags b (all.map (·.1))
  unless ps.isEmpty do return ← report ps
  let kept := ((all.zip objs).zip ds).filterMap fun ((u, o), d) => if d then none else some (u.1, o)
  for ((u, _), d) in all.zip ds do
    if d then IO.println s!"discarded {u.name}"
  -- 3. The common check, on the kept units.
  let p := Elf.parse b
  let st := Driver.CheckImage.startFor p start
  let er := Driver.CheckImage.envRetOf p envRet st
  let lst ← match ← Driver.CheckImage.listing (← Driver.CheckImage.defaultObjdump) path with
    | .ok s => pure s
    | .error e => return ← fail s!"independent disassembler: {e}"
  let us := kept.map (·.1)
  let os := kept.map (·.2)
  let (ps, acc) := ImageCommons.checkFileCommonsWith b lst us foreign.toList er st none protos.toList w os
  if ps.isEmpty then
    if let some (f, L) := acc then
      for n in printR do IO.println s!"resolution {n} {repr (L.resolution n)}"
      if printO then
        match Elf.parse b >>= fun f => f.toRawImage.map (f, ·) with
        | .ok (f, R) =>
          let fnNames : Std.HashSet Label := Std.HashSet.ofList (foreign.toList.map (·.name) ++ protos.toList.map (·.name))
          let fw := ImageCommons.focusOf us os (ImageCommons.canonWitness w)
          match ImageCommons.gather f us fnNames fw os with
          | .ok g => IO.println s!"order {" ".intercalate (g.assoc.filterMap fun (_, o) => (fw.inputs.find? (·.occ == o)).map (·.name))}"
          | .error _ => IO.println "order unavailable"
        | .error _ => IO.println "order unavailable"
      if dropLarge then
        -- Phase 4 again, on the model already built, with the large
        -- requests gone from the gathered rows alone (section 9, case 8).
        let fw := ImageCommons.focusOf us os (ImageCommons.canonWitness w)
        let fnNames : Std.HashSet Label := Std.HashSet.ofList (foreign.toList.map (·.name) ++ protos.toList.map (·.name))
        match Elf.parse b >>= fun f => f.toRawImage.map (f, ·) with
        | .error e => return ← fail s!"the image: {e}"
        | .ok (f, R) =>
          match ImageCommons.gather f us fnNames fw os >>= fun g =>
              (ImageCommons.modelCommons f R us foreign.toList er fw g).map (g, ·) with
          | .error ps => return ← report ps
          | .ok (g, _, M) =>
            let g' := { g with rows := g.rows.filter fun r => !(r.sym.place matches .common _ _ true) }
            if g'.rows.length == g.rows.length then return ← fail "--drop-large: the witness has no large request"
            let ps4 := ImageCommons.phase4Problems f R us fw g' M.L (labelMap M.L) (ImageCommons.modelIndex M.L)
            IO.println "the large requests dropped from the witness side, after the model"
            return ← report ps4
      if startCall then
        -- The driver's boundary: the pair `postLink` returns (the one the
        -- driver's start check reads), then that check.
        let acc ← Driver.CheckImage.postLink path us foreign.toList none protos.toList envRet
          (start.getD (some Driver.CheckImage.defaultStart)) (commons := some (.ok (w, os)))
        let some (f', L') := acc | IO.println "start-call refused: postLink returned no accepted pair"; return 1
        -- The symbols by equality; the pieces (`Piece` has no `BEq`) by
        -- every field: ownership, kind, address and each directive, as
        -- printed, with its size.
        let pieceKey (p : Piece) := (p.foreign, p.kind, p.base, p.dirs.map fun d => (toString (repr d.directive), d.size))
        unless L'.pieces.map pieceKey == L.pieces.map pieceKey && L'.symbols == L.symbols do
          IO.println "start-call refused: postLink's pair is not the accepted one"; return 1
        match Driver.CheckImage.startCallProblemOf f' L' (Driver.CheckImage.envRetOf (.ok f') none (some Driver.CheckImage.defaultStart)) with
        | some e => IO.println s!"start-call refused: {e}"; return 1
        | none => IO.println "start-call ok"
  report ps

end CommonEvidenceTool

def main (args : List String) : IO UInt32 := CommonEvidenceTool.main args
