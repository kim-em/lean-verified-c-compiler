import Driver.CUnit
import Driver.UnitRecord
import Driver.CheckImage
import VerifiedCC.Target.ImageCheck
import VerifiedCC.Target.LinkWithFast

/-! Measurement for #1068 settled item 17: `LinkWithFast.linkWithFast` against
`Link.link` (and `Link.linkWith` on small inputs) on the same components.
Built and run by hand (bench/linkwith/README.md); not a module of any library. -/

open VerifiedCC VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Target.Link VerifiedCC.Target.ImageCheck

namespace Bench

def envRetL : Label := "__vcc_env_ret"

/-- What a result is, forced: errors count, or pieces/symbols/inputs counts. -/
def summary : Except (List LinkError) Linked → String
  | .error es => s!"error({es.length}; first: {(es.take 2).map repr |>.toString |>.take 160})"
  | .ok L => s!"ok(pieces {L.pieces.length}, symbols {L.symbols.length}, inputs {L.inputs.length}, commonPieces {L.commonPieces.length})"

@[noinline] def runOnce (f : Unit → Except (List LinkError) Linked) : IO (Nat × String) := do
  let t0 ← IO.monoMsNow
  let r := f ()
  let s := summary r
  -- `s` is forced by its length before the clock stops.
  if s.length == 0 then IO.println "?"
  let t1 ← IO.monoMsNow
  return (t1 - t0, s)

def median (xs : List Nat) : Nat :=
  let a := xs.toArray.qsort (· < ·)
  a[a.size / 2]!

/-- Time `f` `reps` times; print each time, the median and the result. -/
def time (label : String) (f : Unit → Except (List LinkError) Linked) (reps : Nat := 3) : IO Nat := do
  let mut ts := #[]
  let mut last := ""
  for _ in [0:reps] do
    let (t, s) ← runOnce f
    ts := ts.push t
    last := s
  let m := median ts.toList
  IO.println s!"  {label}: median {m} ms  runs {ts.toList}  -> {last}"
  (← IO.getStdout).flush
  return m

def stats (cs : List Component) : String :=
  let defs := (cs.map (·.defs.length)).sum
  let ourDefs := ((cs.filter (!·.foreign)).map (·.defs.length)).sum
  let labels := (cs.map (·.labels.length)).sum
  let mentions := (cs.map (·.mentions.length)).sum
  let refs := ((cs.filter (!·.foreign)).map (·.refs.length)).sum
  let pieces := (cs.map (·.pieces.length)).sum
  let dirs := (cs.map fun c => (c.pieces.map (·.dirs.length)).sum).sum
  let weak := ((cs.flatMap (·.defs)).filter (·.weak)).length
  let comm := ((cs.flatMap (·.defs)).filter (·.form != .regular)).length
  s!"components {cs.length} ({(cs.filter (!·.foreign)).length} ours, {(cs.filter (·.foreign)).length} foreign), defs {defs} (ours {ourDefs}, weak {weak}, common {comm}), labels {labels}, mentions {mentions}, our refs {refs}, pieces {pieces}, directives {dirs}"

/-! ## Real images: the checker's components (`ImageCheck.modelWith`'s, up to the link) -/

/-- `modelWith foreignPiecesFast`'s components, `ours ++ [fc]`, as the checker
builds them before it calls the link (copied from `ImageCheck.modelWith`). -/
def componentsOf (f : Elf.File) (R : LinkCheck.RawImage) (units : List CompiledUnit) (foreign : List ForeignFn)
    (envRet : Label) : Except String (List Component) := do
  let syms := f.definedSymbols
  let ours ← (units.mapM (place f.sections syms)).mapError (fun _ => "place failed")
  let ourPieces := ours.flatMap (·.pieces)
  let inOurs (v : Nat) := ourPieces.any fun p => p.base ≤ v && v < p.hi
  let strongOurs := units.flatMap fun u => (u.defs.filter (!·.weak)).map (·.name)
  let inForeign (v : Nat) := !inOurs v && R.sections.any fun s => s.addr ≤ v && v < s.addr + s.size
  let localNames : Std.HashSet String := syms.foldl (fun h s =>
    if s.bind == Elf.STB_LOCAL then h.insert s.name else h) {}
  let nonLocal : Std.HashSet String := f.symbols.foldl (fun h s =>
    if s.index != 0 && s.bind != Elf.STB_LOCAL then h.insert s.name else h) {}
  let dynNames : Std.HashSet String := f.dynsyms.foldl (fun h s => if s.index != 0 then h.insert s.name else h) {}
  let localised : Std.HashSet String := R.symbols.foldl (fun h s =>
    if localNames.contains s.name && !nonLocal.contains s.name && !dynNames.contains s.name then h.insert s.name
    else h) {}
  let fsyms := R.symbols.filter fun s => (f.isShared || !localised.contains s.name) &&
    !strongOurs.contains s.name && inForeign s.value
  let fdefs : List SymDef := fsyms.map fun s =>
    let decl := (foreign.find? (·.name == s.name)).map (·.arity)
    { name := s.name, weak := s.weak, func := s.func || (decl.isSome && s.notype), size := s.size, arity := decl }
  let envLabel ← match syms.filter (·.name == envRet) with
    | [s] => pure (if fsyms.any (·.name == envRet) then [] else [(envRet, s.value)])
    | _ => throw "envRet missing"
  let fc : Component :=
    { foreign := true, pieces := foreignPiecesFast R ourPieces (fsyms.map (fun s => (s.name, s.value)) ++ envLabel),
      defs := fdefs, relro := (relroRanges f).filter fun (lo, hi) => lo < hi }
  return ours ++ [fc]

def scratchDir : IO String := do
  let d ← IO.FS.createTempDir
  return d.toString

/-- The image's units, recompiled from their records (as the driver's
`postLink` does for recorded units), with the foreign contracts. -/
def unitsOfImage (path : String) : IO (List CompiledUnit × List ForeignFn) := do
  let (_, recs) ← Driver.UnitRecord.notesOfFile path
  let mut us : Array CompiledUnit := #[]
  let mut progs : Array LeanCFrontend.Ast.Program := #[]
  for r in recs.eraseDups do
    match Driver.UnitRecord.decode r with
    | .error e => throw (IO.userError s!"record: {e}")
    | .ok d =>
      match ← Driver.CUnit.compileRecorded scratchDir d with
      | .error e => throw (IO.userError s!"recompile {d.path}: {e}")
      | .ok (p, ob, same) =>
        unless same do throw (IO.userError s!"stale {d.path}")
        us := us.push (Driver.CUnit.unitOfObj d.path ob)
        progs := progs.push p
  return (us.toList, Driver.CUnit.foreignOf progs.toList)

def benchImage (path : String) (withRef : Bool) : IO Unit := do
  IO.println s!"== real image {path}"
  let (units, foreign) ← unitsOfImage path
  let b ← IO.FS.readBinFile path
  let envRet := Driver.CheckImage.envRetFor b none (some "_start")
  match Elf.parse b >>= fun f => f.toRawImage.map (f, ·) with
  | .error _ => throw (IO.userError "elf")
  | .ok (f, R) =>
    -- The checker's own model must succeed on it (sanity).
    match modelFast f R units foreign envRet with
    | .error ps => IO.println s!"  modelFast refused: {ps.length} problems"
    | .ok (ps, _) => IO.println s!"  modelFast ok ({ps.length} model-stage problems)"
    match componentsOf f R units foreign envRet with
    | .error e => throw (IO.userError e)
    | .ok cs =>
      IO.println s!"  units {units.length}, envRet {envRet}; {stats cs}"
      let fcDefs := (cs.getLast?.map (·.defs.length)).getD 0
      IO.println s!"  foreign (opaque) component: {fcDefs} defs, {(cs.getLast?.map (·.pieces.length)).getD 0} pieces"
      let a ← time "Link.link" fun _ => Link.link cs envRet
      let c ← time "linkWithFast []" fun _ => LinkWithFast.linkWithFast [] cs envRet
      IO.println s!"  ratio linkWithFast/link = {ratio c a}"
      if withRef then
        let _ ← time "Link.linkWith []" fun _ => Link.linkWith [] cs envRet
  where ratio (c a : Nat) : String :=
    if a == 0 then s!"{c}/0" else
    let r := (c * 100 + a / 2) / a
    s!"{r / 100}.{if r % 100 < 10 then "0" else ""}{r % 100}"

/-! ## Synthetic links -/

def pc (foreign : Bool) (kind : SecKind) (base : Nat) (dirs : List SDir) : Piece :=
  { foreign, kind, base, dirs }

def callOf (l : Label) : Instr :=
  .regular .W64 .W64 (.call (.rel (.sub (.label l) .after_current_instruction)) false) false
def retI : Instr := .regular .W64 .W64 .ret false
def loadOf (l : Label) : Instr := .regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem
    { base := some .rip, idx := none, disp := .sub (.label l) .after_current_instruction, seg := none }))) false

def fname (k j : Nat) : Label := s!"f_{k}_{j}"

/-- Our unit `k` of `n`: `d` functions `f_k_j: call f_(k+1)_j; ret`, at its own base. -/
def ourUnit (n d k : Nat) : Component where
  relro := []
  foreign := false
  pieces := [pc false .text (0x401000 + k * 6 * d) ((List.range d).flatMap fun j =>
      [⟨.label (fname k j), 0⟩, ⟨.instr (callOf (fname ((k + 1) % n) j)), 5⟩, ⟨.instr retI, 1⟩])]
  defs := (List.range d).map fun j => { name := fname k j, size := 6 }

/-- The environment: `helper` and the return label, in foreign code after ours. -/
def libcAt (base : Nat) : Component where
  relro := []
  foreign := true
  pieces := [opaquePiece .text base 16 [("helper", 0), (envRetL, 8)]]
  defs := [{ name := "helper", size := 8, arity := some 1 }, { name := envRetL }]

def textEnd (n d : Nat) : Nat := (0x401000 + n * 6 * d + 0xfff) / 0x1000 * 0x1000

/-- `n × d`, all regular and strong. -/
def plain (n d : Nat) : List Component :=
  (List.range n).map (ourUnit n d) ++ [libcAt (textEnd n d)]

/-- `n × d` plus weak rows: a foreign component with a weak labelled data row of
`f_k_0` for each `k` (losing to ours), and `m` names `g_i` defined weak by a
foreign component and by our first unit (weak/weak: first wins). -/
def weakVariant (n d m : Nat) : List Component :=
  let wbase := 0x10000000
  let wf : Component :=
    { relro := [], foreign := true,
      pieces := [opaquePiece .data wbase (8 * n) ((List.range n).map fun k => (fname k 0, 8 * k))],
      defs := (List.range n).map fun k => { name := fname k 0, weak := true, func := false, size := 8 } }
  let gbase := 0x11000000
  let gw : Component :=
    { relro := [], foreign := true,
      pieces := [opaquePiece .data gbase (8 * m) ((List.range m).map fun i => (s!"g_{i}", 8 * i))],
      defs := (List.range m).map fun i => { name := s!"g_{i}", weak := true, func := false, size := 8 } }
  let u0 := ourUnit n d 0
  let u0' : Component := { u0 with
    pieces := u0.pieces ++ [pc false .data (0x10800000) ((List.range m).flatMap fun i => [⟨.label s!"g_{i}", 0⟩, ⟨.byteArray ⟨#[0,0,0,0,0,0,0,0]⟩, 8⟩])],
    defs := u0.defs ++ (List.range m).map fun i => { name := s!"g_{i}", weak := true, func := false, size := 8 } }
  (u0' :: (List.range n).tail.map (ourUnit n d)) ++ [libcAt (textEnd n d), wf, gw]

/-- `n × d` plus `m` commons: our extra unit with common requests `c_i` (8, 8)
and a `main` loading each; a foreign component with a weak labelled row of each
`c_i`; bases in `.bss`. Returns the components and the bases. -/
def commonVariant (n d m : Nat) : List Component × List (Label × Nat) :=
  let cbase := 0x20000000
  let te := textEnd n d
  let cu : Component :=
    { relro := [], foreign := false,
      pieces := [pc false .text (te + 0x1000) (⟨.label "cmain", 0⟩ :: (List.range m).map (fun i => ⟨.instr (loadOf s!"c_{i}"), 7⟩) ++ [⟨.instr retI, 1⟩])],
      defs := { name := "cmain", size := 7 * m + 1 } ::
        (List.range m).map fun i => { name := s!"c_{i}", func := false, size := 8, form := .common 8 } }
  let wc : Component :=
    { relro := [], foreign := true,
      pieces := [opaquePiece .data 0x12000000 (8 * m) ((List.range m).map fun i => (s!"c_{i}", 8 * i))],
      defs := (List.range m).map fun i => { name := s!"c_{i}", weak := true, func := false, size := 8 } }
  (plain n d ++ [cu, wc], (List.range m).map fun i => (s!"c_{i}", cbase + 8 * i))

/-- The design's common-heavy link (COMMON-EVIDENCE.md section 7): `r` distinct
regular definitions in one (foreign) component, `m` names with a common request
in a second component (ours) and a weak labelled row in a third, a base each. -/
def commonHeavy (r m : Nat) : List Component × List (Label × Nat) :=
  let big : Component :=
    { relro := [], foreign := true,
      pieces := [opaquePiece .text 0x500000 (8 * r) ((List.range r).map fun i => (s!"r_{i}", 8 * i))],
      defs := (List.range r).map fun i => { name := s!"r_{i}", size := 8 } }
  let cu : Component :=
    { relro := [], foreign := false,
      pieces := [pc false .text (0x401000) (⟨.label "main", 0⟩ :: (List.range m).map (fun i => ⟨.instr (loadOf s!"c_{i}"), 7⟩) ++ [⟨.instr retI, 1⟩])],
      defs := { name := "main", size := 7 * m + 1 } ::
        (List.range m).map fun i => { name := s!"c_{i}", func := false, size := 8, form := .common 8 } }
  let wc : Component :=
    { relro := [], foreign := true,
      pieces := [opaquePiece .data 0x12000000 (8 * m) ((List.range m).map fun i => (s!"c_{i}", 8 * i))],
      defs := (List.range m).map fun i => { name := s!"c_{i}", weak := true, func := false, size := 8 } }
  let env := libcAt (0x500000 + 8 * r + 0x1000)
  ([cu, big, wc, env], (List.range m).map fun i => (s!"c_{i}", 0x20000000 + 8 * i))

/-- `commonHeavy` with the commons made regular `.bss` objects of our unit:
the all-regular counterpart, on which `Link.link` links. -/
def commonHeavyRegular (r m : Nat) : List Component :=
  match commonHeavy r m with
  | (cu :: rest, _) =>
    let cu' : Component := { cu with
      pieces := cu.pieces ++ [pc false .bss (0x20000000) ((List.range m).flatMap fun i => [⟨.label s!"c_{i}", 0⟩, ⟨.byteArray ByteArray.empty, 8⟩])],
      defs := cu.defs.map fun d => { d with form := .regular } }
    cu' :: rest
  | (cs, _) => cs

/-- The design's mixed-component link: one component (ours) with `r` regular
labels and `m` differently named commons. -/
def mixed (r m : Nat) : List Component × List (Label × Nat) :=
  let cu : Component :=
    { relro := [], foreign := false,
      pieces := [pc false .text (0x401000) (⟨.label "main", 0⟩ :: (List.range m).map (fun i => ⟨.instr (loadOf s!"c_{i}"), 7⟩) ++
          [⟨.instr retI, 1⟩] ++ (List.range r).flatMap fun i => [⟨.label s!"r_{i}", 0⟩, ⟨.instr retI, 1⟩])],
      defs := { name := "main", size := 7 * m + 1 } :: (List.range r).map (fun i => { name := s!"r_{i}", size := 1 }) ++
        (List.range m).map fun i => { name := s!"c_{i}", func := false, size := 8, form := .common 8 } }
  ([cu, libcAt (0x401000 + 7 * m + 1 + r * 2 + 0x2000 |> fun x => x / 0x1000 * 0x1000)],
    (List.range m).map fun i => (s!"c_{i}", 0x20000000 + 8 * i))

/-- The design's single-name link: `k` common requests of `x`, one per (our)
component, and a weak labelled row in another, with its base. -/
def singleName (k : Nat) : List Component × List (Label × Nat) :=
  let main : Component :=
    { relro := [], foreign := false,
      pieces := [pc false .text (0x401000) ([⟨.label "main", 0⟩, ⟨.instr (loadOf "x"), 7⟩, ⟨.instr retI, 1⟩])],
      defs := [{ name := "main", size := 8 }] }
  let cs := (List.range k).map fun _ =>
    ({ relro := [], foreign := false, pieces := [], defs := [{ name := "x", func := false, size := 8, form := .common 8 }] } : Component)
  let w : Component :=
    { relro := [], foreign := true, pieces := [opaquePiece .data 0x12000000 8 [("x", 0)]],
      defs := [{ name := "x", weak := true, func := false, size := 8 }] }
  (main :: cs ++ [w, libcAt 0x402000], [("x", 0x20000000)])

def ratioS (c a : Nat) : String :=
  if a == 0 then s!"{c}/0" else
  let r := (c * 100 + a / 2) / a
  s!"{r / 100}.{if r % 100 < 10 then "0" else ""}{r % 100}"

def benchPair (name : String) (cs : List Component) (commons : List (Label × Nat)) (withRef : Bool) : IO Unit := do
  IO.println s!"== {name}: {stats cs}; commons bases {commons.length}"
  let a ← time "Link.link" fun _ => Link.link cs envRetL
  let c ← time "linkWithFast []" fun _ => LinkWithFast.linkWithFast [] cs envRetL
  IO.println s!"  ratio linkWithFast []/link = {ratioS c a}"
  if !commons.isEmpty then
    let w ← time "linkWithFast commons" fun _ => LinkWithFast.linkWithFast commons cs envRetL
    IO.println s!"  ratio linkWithFast commons/link = {ratioS w a}"
  if withRef then
    let _ ← time "Link.linkWith []" fun _ => Link.linkWith [] cs envRetL
    if !commons.isEmpty then
      let _ ← time "Link.linkWith commons" fun _ => Link.linkWith commons cs envRetL

end Bench

open Bench in
def main (args : List String) : IO UInt32 := do
  let ref := args.contains "--ref"
  match args.filter (· != "--ref") with
  | ["image", p] => benchImage p ref
  | ["plain", n, d] => benchPair s!"plain {n}x{d}" (plain n.toNat! d.toNat!) [] ref
  | ["weak", n, d, m] => benchPair s!"weak {n}x{d} + {m} weak/weak" (weakVariant n.toNat! d.toNat! m.toNat!) [] ref
  | ["common", n, d, m] =>
    let (cs, cb) := commonVariant n.toNat! d.toNat! m.toNat!
    benchPair s!"common {n}x{d} + {m} commons" cs cb ref
  | ["heavy", r, m] =>
    let (cs, cb) := commonHeavy r.toNat! m.toNat!
    benchPair s!"common-heavy {r} + {m}" cs cb ref
    benchPair s!"common-heavy {r} + {m}, all-regular counterpart" (commonHeavyRegular r.toNat! m.toNat!) [] ref
  | ["mixed", r, m] =>
    let (cs, cb) := mixed r.toNat! m.toNat!
    benchPair s!"mixed {r} + {m}" cs cb ref
  | ["single", k] =>
    let (cs, cb) := singleName k.toNat!
    benchPair s!"single-name {k}" cs cb ref
  | _ => IO.eprintln "usage"; return 2
  return 0
