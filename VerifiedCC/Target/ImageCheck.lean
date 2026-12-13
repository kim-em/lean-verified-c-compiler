/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.Elf
import LeanX86Asm.Program.Print
import LeanX86Asm.Program.Check

/-!
# The linked-image check of a linked file (PLAN.md, *Testing*, item 6)

`checkFile` runs the linked-image check `LinkCheck.check` on an ELF
executable produced by `ld`, against the model built from our compiled
units and the declared foreign components:

1. the file is read (`Elf.parse`) and turned into the loader's view
   (`Elf.File.toRawImage`);
2. **our units** (`CompiledUnit`: pieces of Kraken directives with their
   layout sizes, and their global and weak symbols, as the code generator
   produces them) are placed where the linker put them: every piece starts
   with a label (its *anchor*: a function, object or section label, not a
   `.L` label, so `as` keeps it in the symbol table), and the piece's base
   is the value of the one symbol of that name in the image's symbol table
   (`place`). Everything else about our pieces (the addresses of their
   other labels, their instruction bytes, their data, their sizes and
   permissions) is then checked, not read;
3. **the foreign components** are the rest of the image: every byte of
   an allocated section that is not one of our pieces is an opaque foreign
   piece of the section's kind (`foreignPieces`), with the image's global
   and weak symbols in it as its definitions (symbols the linker defines
   past the end of a section, such as `_end`, label no byte and are left
   out) and, for the foreign functions
   the declarations name (`ForeignFn`: the name and the number of integer
   arguments, from the function's contract), their arities. The
   environment's return label (`envRet`) is a symbol of the image in
   foreign code;
4. the components are linked by the model's linker (`Link.link`), and the
   result is checked against the image (`LinkCheck.check`);
5. every retained relocation (`ld --emit-relocs`) applying to one of our
   pieces is one the static model supports (`R_X86_64_64`, `_PC32`,
   `_PLT32`, `_32`, `_32S`: no GOT, TLS or dynamic relocation).

The declarations are checked too: a declared foreign function must be a
function the image defines outside our pieces (`foreignMissing`), and a
foreign function our units refer to must be declared, so that the model
knows its arity (`undeclaredForeign`).

`CompiledUnit.toProgram` gives the unit as an asm-library `Program`,
printed as GNU `as` source by `Program.print`: the text the driver
assembles. A unit's anchors and labels are its program's symbols.
-/

namespace VerifiedCC.Target.ImageCheck

open VerifiedCC.Target.X64 VerifiedCC.Target.Link VerifiedCC.Target.LinkCheck

/-- One piece (input section) of a compiled unit: its kind and its laid-out
directives, the first a label (the anchor). -/
structure UnitPiece where
  kind : SecKind
  dirs : List SDir

/-- A compiled unit, as the code generator produces it. -/
structure CompiledUnit where
  name : String
  pieces : List UnitPiece
  /-- Its global and weak symbols; every other label is local to it. -/
  defs : List SymDef

/-- A declared foreign function: its name and its number of integer
arguments (its contract). -/
structure ForeignFn where
  name : Label
  arity : Nat
  deriving DecidableEq, Repr

/-- Why a linked file fails the check. -/
inductive Problem where
  | elf (e : Elf.Error)
  /-- Piece `i` of the unit does not start with a label. -/
  | noAnchor (unit : String) (i : Nat)
  /-- The anchor of a piece is not in the image's symbol table. -/
  | anchorMissing (unit : String) (l : Label)
  /-- The anchor names more than one symbol of the image. -/
  | anchorAmbiguous (unit : String) (l : Label)
  /-- The environment's return label is not a symbol of the image. -/
  | envRetMissing (l : Label)
  /-- A declared foreign function is not a function the image defines
  outside our pieces. -/
  | foreignMissing (name : Label)
  /-- Our unit refers to a foreign function without a declaration. -/
  | undeclaredForeign (unit : String) (name : Label)
  /-- A retained relocation of our pieces that the static model does not
  support. -/
  | reloc (addr type : Nat)
  /-- The model's linker rejects the components. -/
  | link (e : LinkError)
  /-- The image disagrees with the model. -/
  | image (e : ImageError)
  deriving Repr

instance : ToString Problem where
  toString
    | .elf e => s!"ELF: {e}"
    | .noAnchor u i => s!"unit {u}: piece {i} does not start with a label"
    | .anchorMissing u l => s!"unit {u}: the label {l} that places a piece is not in the image's symbol table"
    | .anchorAmbiguous u l => s!"unit {u}: the label {l} that places a piece names several symbols of the image"
    | .envRetMissing l => s!"the environment's return label {l} is not a symbol of the image"
    | .foreignMissing n => s!"declared foreign function {n} is not a function defined outside our units"
    | .undeclaredForeign u n => s!"unit {u} refers to the foreign function {n}, which has no declaration (arity)"
    | .reloc a t => s!"relocation of type {t} at {Elf.hex a} in our code or data: not one the static model supports"
    | .link e => s!"link: {reprStr e}"
    | .image e => s!"image: {reprStr e}"

/-- The label that places a piece: its first directive, a label of size 0. -/
def UnitPiece.anchor? (p : UnitPiece) : Option Label :=
  match p.dirs with
  | d :: _ => match d.directive with
    | .label l => if d.size = 0 then some l else none
    | _ => none
  | [] => none

/-- Place the unit's pieces at their anchors' addresses. -/
def place (syms : List Elf.Symbol) (u : CompiledUnit) : Except Problem Component := do
  let pieces ← u.pieces.zipIdx.mapM fun (p, i) => do
    let some l := p.anchor? | throw (.noAnchor u.name i)
    match syms.filter (·.name == l) with
    | [s] => pure ({ foreign := false, kind := p.kind, base := s.value, dirs := p.dirs } : Piece)
    | [] => throw (.anchorMissing u.name l)
    | _ => throw (.anchorAmbiguous u.name l)
  pure { foreign := false, pieces, defs := u.defs }

/-- `[lo, hi)` minus the intervals `ours` (sorted by start). -/
def subtract (lo hi : Nat) (ours : List (Nat × Nat)) : List (Nat × Nat) :=
  let (out, cur) := ours.foldl (fun (acc : List (Nat × Nat) × Nat) (a, b) =>
    let (out, cur) := acc
    if b ≤ cur || hi ≤ a then (out, cur)
    else ((if cur < a then out ++ [(cur, a)] else out), max cur b)) ([], lo)
  if cur < hi then out ++ [(cur, hi)] else out

/-- The foreign pieces: every part of an allocated section outside our
pieces, opaque, with the labels `labels` (name and address) in it. -/
def foreignPieces (R : RawImage) (ours : List Piece) (labels : List (Label × Nat)) : List Piece :=
  let iv := sortBy (·.1) (ours.map fun p => (p.base, p.hi))
  R.sections.flatMap fun s =>
    -- A writable and executable section is code here; the check rejects it.
    let k := s.kind.getD .text
    (subtract s.addr (s.addr + s.size) iv).map fun (a, b) =>
      let ls := sortBy (·.2) (labels.filter fun (_, v) => a ≤ v && v < b)
      opaquePiece k a (b - a) (ls.map fun (l, v) => (l, v - a))

/-- The relocation types the static model supports in our code and data. -/
def staticRelocTypes : List Nat := [1, 2, 4, 10, 11]

/-- **The model of the linked file, from our units and the declared
foreign functions** (see the module documentation), or the problems
found building it. -/
def model (f : Elf.File) (R : RawImage) (units : List CompiledUnit) (foreign : List ForeignFn)
    (envRet : Label) : Except (List Problem) (List Problem × Linked) := do
  let syms := f.definedSymbols
  let ours ← (units.mapM (place syms)).mapError ([·])
  let ourPieces := ours.flatMap (·.pieces)
  let inOurs (v : Nat) := ourPieces.any fun p => p.base ≤ v && v < p.hi
  let strongOurs := units.flatMap fun u => (u.defs.filter (!·.weak)).map (·.name)
  -- The image's global and weak symbols in foreign code or data.
  -- Linker-defined symbols past the end of a section (`_end`, ...) label
  -- no foreign byte and are left out.
  let inForeign (v : Nat) := !inOurs v && R.sections.any fun s => s.addr ≤ v && v < s.addr + s.size
  let fsyms := R.symbols.filter fun s => !strongOurs.contains s.name && inForeign s.value
  let fdefs : List SymDef := fsyms.map fun s =>
    { name := s.name, weak := s.weak, func := s.func, size := s.size,
      arity := if s.func then (foreign.find? (·.name == s.name)).map (·.arity) else none }
  let envLabel ← match syms.filter (·.name == envRet) with
    | [s] => pure (if fsyms.any (·.name == envRet) then [] else [(envRet, s.value)])
    | _ => throw [Problem.envRetMissing envRet]
  let fc : Component :=
    { foreign := true, pieces := foreignPieces R ourPieces (fsyms.map (fun s => (s.name, s.value)) ++ envLabel),
      defs := fdefs }
  let missing := foreign.filter (fun g => !fdefs.any fun d => d.name == g.name && d.func)
    |>.map (Problem.foreignMissing ·.name)
  let undeclared := (units.zip ours).flatMap fun (u, c) =>
    (c.refs.eraseDups.filter fun l => fdefs.any fun d => d.name == l && d.func && d.arity.isNone)
      |>.map (Problem.undeclaredForeign u.name)
  match link (fc :: ours) envRet with
  | .ok L => pure (missing ++ undeclared, L)
  | .error es => throw (missing ++ undeclared ++ es.map .link)

/-- The retained relocations in our pieces of a type the model does not
support. -/
def relocProblems (f : Elf.File) (L : Linked) : List Problem :=
  let ours := L.pieces.filter (!·.foreign)
  f.allocRelocs.filterMap fun (_, r) =>
    if ours.any (fun p => p.base ≤ r.offset && r.offset < p.hi) && !staticRelocTypes.contains r.type then
      some (.reloc r.offset r.type)
    else none

/-- **The linked-image check of a file**: every problem found; `[]` when
the image is the linked program of our units and the declared foreign
components. -/
def checkFile (b : ByteArray) (units : List CompiledUnit) (foreign : List ForeignFn) (envRet : Label) :
    List Problem :=
  match Elf.parse b >>= fun f => f.toRawImage.map (f, ·) with
  | .error e => [.elf e]
  | .ok (f, R) =>
    match model f R units foreign envRet with
    | .error ps => ps
    | .ok (ps, L) => ps ++ (check L R).map .image ++ relocProblems f L

/-! ## The unit as assembly source -/

open LeanX86Asm in
/-- The unit as an asm-library program: one section per piece, the
directives as items (zero fill as `.zero`), its symbols, and every other
non-`.L` label as a local symbol; the names it refers to and does not
define are undefined symbols. -/
def CompiledUnit.toProgram (u : CompiledUnit) : Program x86_64 :=
  let secName : SecKind → SectionName
    | .text => .text | .rodata => .rodata | .data => .data | .bss => .bss
  let item (d : SDir) : Item x86_64 := match d.directive with
    | .byteArray arr => if arr.size = 0 then .zero d.size else .kraken (.byteArray arr)
    | dir => .kraken dir
  let labels := u.pieces.flatMap fun p => p.dirs.filterMap fun d => match d.directive with
    | .label l => some l
    | _ => none
  let comp : Component :=
    { foreign := false, defs := u.defs,
      pieces := u.pieces.map fun p => { foreign := false, kind := p.kind, base := 0, dirs := p.dirs } }
  let undefs := comp.refs.eraseDups
  let locals := labels.filter fun l => !Names.isLocalLabel l && !u.defs.any (·.name == l)
  { sections := u.pieces.map fun p => { name := secName p.kind, items := p.dirs.map item }
    symbols :=
      u.defs.map (fun d =>
        { name := d.name, binding := if d.weak then .weak else .global,
          type := if d.func then .function else .object,
          definition := some (.atLabel (.bytes d.size)) }) ++
      locals.map (fun l => { name := l, binding := .local, definition := some (.atLabel (.bytes 0)) }) ++
      undefs.map fun l => { name := l } }

/-- The unit as GNU `as` source, or the asm library's checker's errors. -/
def CompiledUnit.asm (u : CompiledUnit) : Except String String :=
  let p := u.toProgram
  match p.check with
  | [] => .ok p.print
  | es => .error s!"unit {u.name}: {es.length} assembly-program errors: {reprStr (es.take 5)}"

end VerifiedCC.Target.ImageCheck
