/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.Elf
import VerifiedCC.Target.Disasm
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
4. the components are linked by the model's linker (`Link.link`, which
   also checks the linked program's well-formedness `Linked.wfErrors`:
   layout, opaque foreign pieces, no relocation modifier `sym@MOD`,
   arities at most six, and a declared arity for every foreign function
   our units refer to, `LinkError.noArity`), and the result is checked
   against the image (`LinkCheck.check`);
5. every retained relocation (`ld --emit-relocs`) applying to one of our
   pieces is one the static model supports (`R_X86_64_64`, `_PC32`,
   `_PLT32`, `_32`, `_32S`: no GOT, TLS or dynamic relocation);
6. our instructions are read back by the asm library's decoder and by the
   independent disassembler (`objdump`'s listing of the file), each
   compared with the model's instruction (`Disasm.decodeErrors`,
   `Disasm.disasmErrors`).

A declared foreign function must be a function the image defines outside
our pieces (`foreignMissing`).

`checkFile_nil`: a file passing the check parses, its image is `R`, the
components link into `L` with `L.wfErrors = []` (the `wf` part of
`Link.LinkLoaded`), and `LinkCheck.check L R = []`, so the data the
loader maps from the file is `L`'s initial memory (`InitMem`, the `init`
part) and none of `L`'s code is mapped as data (the image's part of
`X64.Loaded.code`).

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
  /-- A retained relocation of our pieces that the static model does not
  support. -/
  | reloc (addr type : Nat)
  /-- The asm library's decoder reads something else from our code at
  `addr` (`Disasm.decodeErrors`). -/
  | decode (addr : Nat) (why : String)
  /-- The independent disassembler reads something else from our code at
  `addr` (`Disasm.disasmErrors`). -/
  | disasm (addr : Nat) (why : String)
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
    | .reloc a t => s!"relocation of type {t} at {Elf.hex a} in our code or data: not one the static model supports"
    | .decode a w => s!"decoder at {Elf.hex a}: {w}"
    | .disasm a w => s!"independent disassembler at {Elf.hex a}: {w}"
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
  match link (fc :: ours) envRet with
  | .ok L => pure (missing, L)
  | .error es => throw (missing ++ es.map .link)

/-- The retained relocations in our pieces of a type the model does not
support. -/
def relocProblems (f : Elf.File) (L : Linked) : List Problem :=
  let ours := L.pieces.filter (!·.foreign)
  f.allocRelocs.filterMap fun (_, r) =>
    if ours.any (fun p => p.base ≤ r.offset && r.offset < p.hi) && !staticRelocTypes.contains r.type then
      some (.reloc r.offset r.type)
    else none

/-- The read-back problems: the decoder's and the independent
disassembler's (`listing`: `objdump`'s output for the file,
`Disasm.listingArgs`). -/
def readBackProblems (L : Linked) (R : RawImage) (listing : String) : List Problem :=
  (Disasm.decodeErrors L R).map (fun (a, w) => .decode a w) ++
    (Disasm.disasmErrors L listing).map fun (a, w) => .disasm a w

/-- **The linked-image check of a file** `b`, with `objdump`'s listing of
it: every problem found; `[]` when the image is the linked program of our
units and the declared foreign components. -/
def checkFile (b : ByteArray) (listing : String) (units : List CompiledUnit) (foreign : List ForeignFn)
    (envRet : Label) : List Problem :=
  match Elf.parse b >>= fun f => f.toRawImage.map (f, ·) with
  | .error e => [.elf e]
  | .ok (f, R) =>
    match model f R units foreign envRet with
    | .error ps => ps
    | .ok (ps, L) => ps ++ (check L R).map .image ++ relocProblems f L ++ readBackProblems L R listing

/-! ## What a passing check establishes -/

theorem ite_ok {α ε : Type} {errs : List ε} {x y : α}
    (h : (if errs.isEmpty then Except.ok x else .error errs) = .ok y) : errs = [] ∧ x = y := by
  cases he : errs.isEmpty
  · rw [he] at h; cases h
  · rw [he] at h; cases h; exact ⟨List.isEmpty_iff.mp he, rfl⟩

theorem ite_error {α ε : Type} {errs es : List ε} {x : α}
    (h : (if errs.isEmpty then Except.ok x else .error errs) = .error es) : es ≠ [] := by
  cases he : errs.isEmpty
  · rw [he] at h; cases h; simpa using he
  · rw [he] at h; cases h

theorem link_wf {cs : List Component} {envRet : Label} {L : Linked} (h : link cs envRet = .ok L) :
    L.wfErrors = [] := by
  unfold link at h
  obtain ⟨he, rfl⟩ := ite_ok h
  simp only [List.append_eq_nil_iff] at he
  exact he.1.2

theorem link_error_ne_nil {cs : List Component} {envRet : Label} {es : List LinkError}
    (h : link cs envRet = .error es) : es ≠ [] := by
  unfold link at h
  exact ite_error h

theorem model_error_ne_nil {f : Elf.File} {R : RawImage} {units : List CompiledUnit}
    {foreign : List ForeignFn} {envRet : Label} {ps : List Problem}
    (h : model f R units foreign envRet = .error ps) : ps ≠ [] := by
  unfold model at h
  cases hu : units.mapM (place f.definedSymbols) with
  | error e => simp [hu, bind, Except.bind, Except.mapError] at h; simp [← h]
  | ok ours =>
    simp only [hu, bind, Except.bind, Except.mapError, pure, Except.pure] at h
    revert h
    split
    · split
      · intro h; cases h
      · rename_i hl; intro h; cases h; have := link_error_ne_nil hl; simp_all
    · intro h; cases h; simp

theorem model_link {f : Elf.File} {R : RawImage} {units : List CompiledUnit} {foreign : List ForeignFn}
    {envRet : Label} {ps : List Problem} {L : Linked} (h : model f R units foreign envRet = .ok (ps, L)) :
    ∃ cs, link cs envRet = .ok L := by
  unfold model at h
  cases hu : units.mapM (place f.definedSymbols) with
  | error e => simp [hu, bind, Except.bind, Except.mapError] at h
  | ok ours =>
    simp only [hu, bind, Except.bind, Except.mapError, pure, Except.pure] at h
    revert h
    split
    · split
      · rename_i hl; intro h; cases h; exact ⟨_, hl⟩
      · intro h; cases h
    · intro h; cases h

/-- **A file passing the check** parses to `f`, its image is `R`, and our
units and the foreign components link into a well-formed `L` (the `wf`
part of `Link.LinkLoaded`) that the image matches (`LinkCheck.check`):
so the loader's data from the file is `L`'s initial memory (the `init`
part, `LinkCheck.check_initMem`) and `L`'s code is not mapped as data
(`LinkCheck.check_code_unmapped`). -/
theorem checkFile_nil {b : ByteArray} {listing : String} {units : List CompiledUnit}
    {foreign : List ForeignFn} {envRet : Label} (h : checkFile b listing units foreign envRet = []) :
    ∃ f R L, Elf.parse b = .ok f ∧ f.toRawImage = .ok R ∧ (∃ cs, link cs envRet = .ok L) ∧
      L.wfErrors = [] ∧ check L R = [] ∧ InitMem L R.dataByte ∧
      ∀ a, (L.hull .text).1 ≤ a → a < (L.hull .text).2 → R.dataByte a = none := by
  unfold checkFile at h
  cases hp : Elf.parse b with
  | error e => simp [hp, bind, Except.bind] at h
  | ok f =>
    cases hr : f.toRawImage with
    | error e => simp [hp, hr, bind, Except.bind, Except.map] at h
    | ok R =>
      simp only [hp, hr, bind, Except.bind, Except.map] at h
      cases hm : model f R units foreign envRet with
      | error ps => simp only [hm] at h; exact absurd h (model_error_ne_nil hm)
      | ok r =>
        obtain ⟨ps, L⟩ := r
        simp only [hm, List.append_eq_nil_iff, List.map_eq_nil_iff] at h
        obtain ⟨cs, hl⟩ := model_link hm
        have hc := h.1.1.2
        exact ⟨f, R, L, rfl, hr, ⟨cs, hl⟩, link_wf hl, hc, check_initMem L R hc, check_code_unmapped L R hc⟩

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
