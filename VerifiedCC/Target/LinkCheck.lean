/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Link

/-!
# The linked-image check (PLAN.md, *Testing*, item 6)

The theorem is about the linked program `Link.Linked` (its Kraken
executable, its link model and its image). The bytes that are loaded are
the linker's output. `check L R` compares a produced image `R` (its
allocated sections and its symbol table, as read from the ELF file)
with the model `L`, and lists every disagreement:

* **sections** (`sectionErrors`): the allocated sections do not overlap;
  none is both writable and executable; no byte of the model's code range
  is mapped as data; each lies in the range of the
  model's output section of its kind, when nonempty (`Linked.hull`: executable sections
  in `.text`, read-only ones in `.rodata`, writable ones in `.data`, and
  `@nobits` writable ones in `.bss`), so the image's nonempty executable
  sections lie in the model's code range and its nonempty read-only ones
  in the `.rodata` hull, and no writable section occupies bytes in either (the pages
  `PT_GNU_RELRO` makes read-only after relocation, which a writable
  section can hold, are no section's kind: `ImageCheck`'s RELRO checks
  compare them with the model's kept ranges, `Linked.relro`);
* **sizes and mapping** (`pieceErrors`): every byte of every piece lies in
  a section of the piece's kind;
* **code** (`codeDirOk`): at every directive of our units' `.text`, the
  image holds what the model executes: for an instruction, the asm
  library's encoding of it (`Encode.encode`, near or short branches) has
  the instruction's size in the layout (the instruction boundaries), every
  relocation of it is one milestone 3 supports (no GOT, PLT or TLS
  modifier), every relocation resolves against the model's addresses
  without overflow (`Fragment.resolve` with `Linked.symValue`: `S + A`,
  or `S + A - P`, in range of its field), and the resolved bytes are the
  image's (so resolved branch targets are the labels' addresses); a label
  has size zero; a stub's bytes are the image's; padding (`blank`) is code
  of the image whose bytes the model does not fix;
* **data** (`dataDirOk`): our units' `.rodata` and `.data` hold the
  directives' bytes as the model resolves them (`Linked.dirBytes`: data
  words in range), and our `.bss` is zero;
* **symbols** (`symErrors`): every symbol of the model is in the image's
  symbol table at the address of its label, and our units' symbols have
  the model's size, type and binding.

`check_initMem`: if the check passes, the data the loader maps from the
image (`RawImage.dataByte`: the allocated sections that are not
executable) is the linked program's initial memory (`Link.InitMem`), the
part of the loader assumption `Link.LinkLoaded` about bytes;
`check_code_unmapped`: none of the model's code is mapped as data (the
image's part of `X64.Loaded.code`). `check_code` and `check_symbols`
restate the code and symbol checks.

`Target/Elf.lean` reads a `RawImage` from `ld`'s output, and
`Target/ImageCheck.lean` builds the model of a linked file and runs the
check; `Target/Disasm.lean` reads our code back with the asm library's
decoder and with an independent disassembler (`objdump`), the
independent comparison PLAN.md asks for (docs/design/LINKING.md).
-/

namespace VerifiedCC.Target.LinkCheck

open VerifiedCC.Target.X64 VerifiedCC.Target.Link

/-- An allocated section of the produced image (`SHF_ALLOC`; `.tbss`,
which takes no space in the image, is left out). -/
structure RawSection where
  name : String
  addr : Nat
  size : Nat
  write : Bool := false
  exec : Bool := false
  /-- `SHT_NOBITS`: zero-initialised, no bytes in the file. -/
  nobits : Bool := false
  /-- The section's bytes (`size` of them unless `nobits`). -/
  bytes : ByteArray := .empty

/-- A global or weak symbol of the produced image's symbol table, or a
local definition of a shared object or a dynamically linked executable
that the reader keeps, or a dynamic definition or PLT entry the reader
adds (`Elf.File.rawSymbols`; a local one has `weak` false). For a definition the
reader converts from a symbol table, `func` is an ELF type of a function
(`STT_FUNC`), `obj` of an object (`STT_OBJECT`, or `STT_COMMON`: the ELF
gABI's *Symbol Table* has an allocated common symbol keep the type
`STT_COMMON`, and the reader classifies it as an object), and `notype`
the ELF type of no type (`STT_NOTYPE`, an assembly label); a definition
of any other type the reader keeps (such as a processor-specific one)
has none of the three. A PLT entry the reader makes (`pltSymbols`, for
an `STT_FUNC` or `STT_NOTYPE` import) is a function: `func` alone. -/
structure RawSym where
  name : String
  value : Nat
  size : Nat
  func : Bool
  obj : Bool
  notype : Bool := false
  weak : Bool := false
  deriving DecidableEq, Repr

/-- A produced linked image. -/
structure RawImage where
  sections : List RawSection
  symbols : List RawSym

namespace RawSection

def Contains (s : RawSection) (a : Nat) : Prop := s.addr ≤ a ∧ a < s.addr + s.size

instance (s : RawSection) (a : Nat) : Decidable (s.Contains a) := inferInstanceAs (Decidable (_ ∧ _))

/-- The byte at address `a` of the section. -/
def byteAt (s : RawSection) (a : Nat) : Option UInt8 :=
  if s.nobits then some 0 else s.bytes[a - s.addr]?

/-- The output section a section belongs to, by its flags: executable
sections are `.text`, read-only ones `.rodata`, writable `@nobits` ones
`.bss`, other writable ones `.data`; a writable and executable section
belongs to none. -/
def kind (s : RawSection) : Option SecKind :=
  if s.exec then (if s.write then none else some .text)
  else if !s.write then some .rodata
  else if s.nobits then some .bss
  else some .data

end RawSection

namespace RawImage

variable (R : RawImage)

/-- The section holding address `a`. -/
def sectionAt (a : Nat) : Option RawSection := R.sections.find? fun s => decide (s.Contains a)

/-- The byte of the image's code at `a` (an executable section's). -/
def codeByte (a : Nat) : Option UInt8 :=
  (R.sectionAt a).bind fun s => if s.exec then s.byteAt a else none

/-- **The data the loader maps**: the byte at `a` of a non-executable
allocated section (zero in a `@nobits` one). The executable sections are
the code, which the target semantics does not map as data
(`X64.Loaded.code`). -/
def dataByte (a : Nat) : Option (BitVec 8) :=
  (R.sectionAt a).bind fun s => if s.exec then none else (s.byteAt a).map (·.toBitVec)

end RawImage

/-- The `n` values of `f` from `a` on. -/
def bytesOf {α : Type} (f : Nat → Option α) (a n : Nat) : Option (List α) :=
  (List.range n).mapM fun i => f (a + i)

/-- A disagreement between the image and the model. -/
inductive ImageError where
  /-- The allocated sections overlap. -/
  | overlap (name : String)
  /-- A byte of the model's code range is mapped as data. -/
  | codeMapped
  /-- The section is both writable and executable. -/
  | writeExec (name : String)
  /-- The section lies outside the model's output section of its kind. -/
  | outside (name : String)
  /-- A byte of the piece at `base` is not in a section of its kind. -/
  | piece (base : Nat)
  /-- The image's code at `addr` is not what the model executes. -/
  | code (addr : Nat)
  /-- The image's data at `addr` is not our unit's. -/
  | data (addr : Nat)
  /-- A symbol of the model is missing from the image's symbol table, or
  has another address, size, type or binding. -/
  | symbol (name : String)
  /-- One of our units' sections is placed at `base`, not a multiple of
  its alignment. -/
  | misaligned (base : Nat)
  deriving DecidableEq, Repr

variable (L : Linked) (R : RawImage)

/-! ## Sections -/

/-- No byte of the model's code range is mapped as data: every
non-executable section lies outside it (checked section by section, not
byte by byte, so the cost does not grow with the code's size). -/
def codeUnmappedOk : Bool :=
  R.sections.all fun s => s.exec || s.addr + s.size ≤ (L.hull .text).1 || (L.hull .text).2 ≤ s.addr

/-- See the module documentation, *sections*. -/
def sectionErrors : List ImageError :=
  let ss := sortBy (·.addr) R.sections
  let overlap := (ss.zip ss.tail).filterMap fun (s, t) =>
    if s.addr + s.size ≤ t.addr then none else some (ImageError.overlap t.name)
  let wx := R.sections.filterMap fun s => if s.write && s.exec then some (ImageError.writeExec s.name) else none
  let outside := R.sections.filterMap fun s =>
    match s.kind with
    | none => none
    | some k =>
      let (lo, hi) := L.hull k
      if s.size = 0 ∨ (L.ofKind k ≠ [] ∧ lo ≤ s.addr ∧ s.addr + s.size ≤ hi) then none
      else some (ImageError.outside s.name)
  overlap ++ wx ++ outside ++ if codeUnmappedOk L R then [] else [ImageError.codeMapped]

/-! ## Pieces

The checks of a piece's bytes go by interval, not byte by byte: a
`SHT_NOBITS` section takes no space in the file, so a tiny file can
describe a large `.bss`, and enumerating its bytes would make the check's
cost the image's virtual size (PR 18's first review). -/

/-- The end of the run from `c` that the intervals `ivs` cover when swept
in order: an interval starting at or before the current end extends it. -/
def coverEnd (ivs : List (Nat × Nat)) (c : Nat) : Nat :=
  ivs.foldl (fun c (iv : Nat × Nat) => if iv.1 ≤ c then max c iv.2 else c) c

/-- Every address of `[lo, hi)` is in a section of the image. -/
def RawImage.covers (lo hi : Nat) : Bool :=
  hi ≤ coverEnd ((sortBy (·.addr) R.sections).map fun s => (s.addr, s.addr + s.size)) lo

/-- The section has an address in `[lo, hi)`. -/
def RawSection.meets (s : RawSection) (lo hi : Nat) : Bool := s.addr < hi && lo < s.addr + s.size

/-- Every byte of the piece lies in a section of its kind: the sections
cover the piece, and every section meeting it is of its kind. -/
def pieceOk (p : Piece) : Bool :=
  R.covers p.base p.hi && R.sections.all fun s => !s.meets p.base p.hi || s.kind == some p.kind

/-- The section `s`, not executable, maps data at every address of
`[lo, hi)` it contains: it is `@nobits`, or its bytes reach that far
(to `hi`, or to its end). -/
def RawSection.mapsData (s : RawSection) (hi : Nat) : Bool :=
  !s.exec && (s.nobits || min hi (s.addr + s.size) ≤ s.addr + s.bytes.size)

/-- The bytes of a piece outside `.text` are mapped data. -/
def pieceMapped (p : Piece) : Bool :=
  R.covers p.base p.hi && R.sections.all fun s => !s.meets p.base p.hi || s.mapsData p.hi

def pieceErrors : List ImageError :=
  L.pieces.filterMap fun p =>
    if pieceOk R p && (p.kind == .text || pieceMapped R p) then none else some (ImageError.piece p.base)

/-! ## Code -/

/-- A relocation milestone 3 supports: one without modifier (no GOT, PLT or
TLS). Its range is checked when it is resolved. -/
def relocOk (k : X86Asm.Encode.RelocKind) : Bool := k.modifier?.isNone

/-- The instruction `i` of size `n` at `a` is in the image: an encoding of
it (near or short branches) of `n` bytes, with supported relocations, that
resolves against the model's addresses without overflow to the image's
code bytes at `a`; with the symbols' values `sv` and `mv` (`instrOk`: the
model's). -/
def instrOkWith (sv : Label → Option Int) (mv : SymModifier → Label → Option Int) (a n : Nat) (i : Instr) : Bool :=
  [X86Asm.Encode.BranchSize.near, .short].any fun bs =>
    match X86Asm.Encode.encode i bs with
    | .ok frag =>
      frag.size == n && frag.fixups.all (relocOk ·.kind) &&
        match frag.resolve sv a mv with
        | .ok bytes => bytesOf R.codeByte a n == some bytes
        | .error _ => false
    | .error _ => false

/-- The directive `d` of our units' code, at `a`, is in the image (see the
module documentation, *code*), with instructions checked by `iok` and
data words' bytes from `db` (`codeDirOk`: the model's). -/
def codeDirOkWith (iok : Nat → Nat → Instr → Bool) (db : SDir → Nat → Option (List UInt8)) (a : Nat) (d : SDir) : Bool :=
  match d.directive with
  | .instr i => 0 < d.size && iok a d.size i
  | .label _ => d.size == 0
  | .byteArray arr =>
    if arr.size == d.size then bytesOf R.codeByte a d.size == some arr.toList
    else arr.size == 0 && (bytesOf R.codeByte a d.size).isSome
  | .word _ _ => match db d a with
    | some bs => bytesOf R.codeByte a d.size == some bs
    | none => false

/-! ## Data -/

/-- The directive `d` of our units' `.rodata` or `.data`, at `a`: the
image's data holds its bytes as `db` gives them (`dataDirOk`: as the model
resolves them). -/
def dataDirOkWith (db : SDir → Nat → Option (List UInt8)) (a : Nat) (d : SDir) : Bool :=
  match db d a with
  | some bs => bytesOf R.dataByte a bs.length == some (bs.map (·.toBitVec))
  | none => false

/-- `instrOkWith` with the model's symbol values. -/
def instrOk (a n : Nat) (i : Instr) : Bool := instrOkWith R L.symValue L.modValue a n i

/-- `codeDirOkWith` with the model's instructions and data words. -/
def codeDirOk (a : Nat) (d : SDir) : Bool := codeDirOkWith R (instrOk L R) L.dirBytes a d

/-- `dataDirOkWith` with the model's data bytes. -/
def dataDirOk (a : Nat) (d : SDir) : Bool := dataDirOkWith R L.dirBytes a d

/-- The section `s`, not executable, holds zero at every address of
`[lo, hi)` it contains: it is `@nobits` (zero-filled, checked without
enumerating its bytes), or its file bytes there are zero. -/
def RawSection.zeroData (s : RawSection) (lo hi : Nat) : Bool :=
  !s.exec && (s.nobits ||
    let a := max lo s.addr
    (List.range (min hi (s.addr + s.size) - a)).all fun i => s.bytes[a - s.addr + i]? == some 0)

/-- Our units' `.bss` piece is zero in the image. -/
def bssOk (p : Piece) : Bool :=
  R.covers p.base p.hi && R.sections.all fun s => !s.meets p.base p.hi || s.zeroData p.base p.hi

/-- The content errors with instructions checked by `iok`, data words'
bytes from `db` and each piece's directives numbered by `dirs`
(`contentErrors`: the model's, and `Piece.withAddrs`). -/
def contentErrorsWith (iok : Nat → Nat → Instr → Bool) (db : SDir → Nat → Option (List UInt8))
    (dirs : Piece → List (Nat × SDir)) : List ImageError :=
  L.pieces.flatMap fun p =>
    if p.foreign then []
    else match p.kind with
      | .text => (dirs p).filterMap fun (a, d) => if codeDirOkWith R iok db a d then none else some (ImageError.code a)
      | .rodata | .data => (dirs p).filterMap fun (a, d) =>
          if dataDirOkWith R db a d then none else some (ImageError.data a)
      | .bss => if bssOk R p then [] else [ImageError.data p.base]

def contentErrors : List ImageError := contentErrorsWith L R (instrOk L R) L.dirBytes Piece.withAddrs

/-! ## Symbols -/

/-- The symbol `d` of the model is in the image's symbol table, at its
label's address; our units' symbols with the model's size, type and
binding. -/
def symOkWith (find : String → Option RawSym) (addr : Label → Option Int64) (isExt : Label → Bool) (d : SymDef) :
    Bool :=
  match find d.name, addr d.name with
  | some s, some a =>
    s.value == a.toBitVec.toNat &&
      (isExt d.name || (s.size == d.size && s.func == d.func && s.weak == d.weak))
  | _, _ => false

/-- `symOkWith` with the image's first symbol of the name, the model's
address and its external functions. -/
def symOk (d : SymDef) : Bool :=
  symOkWith (fun n => R.symbols.find? (·.name == n)) L.addr (fun n => L.externs.any (·.1 == n)) d

/-- The symbol errors with `symOkWith find addr isExt` (`symErrors`: the
image's and the model's). -/
def symErrorsWith (find : String → Option RawSym) (addr : Label → Option Int64) (isExt : Label → Bool) :
    List ImageError :=
  L.symbols.filterMap fun d => if symOkWith find addr isExt d then none else some (ImageError.symbol d.name)

def symErrors : List ImageError :=
  symErrorsWith L (fun n => R.symbols.find? (·.name == n)) L.addr (fun n => L.externs.any (·.1 == n))

/-- **The linked-image check**: every disagreement between the produced
image `R` and the linked program `L`; `[]` when the image is the one the
theorem talks about (see the module documentation). -/
def check : List ImageError :=
  sectionErrors L R ++ pieceErrors L R ++ contentErrors L R ++ symErrors L R

/-- **The sections' alignment** (integration round 3): each of our units'
sections, given as its alignment and the base the image places it at
(`Backend.X64.Obj.placements`, from the driver's bases, which it reads
from the produced image), is placed at a multiple of its alignment. The
statements' `LinkedFrom` premise asks it (`Main.basesAligned_of_alignErrors`):
our objects are aligned relative to their section's start, and the linker
honours the section's `sh_addralign`, which this checks on real images
(`ImageCheck.model`, of `ImageCheck.placements`: the compiled sections'
`ObjSection.align`, carried as `UnitPiece.align`). -/
def alignErrors (placed : List (Nat × Nat)) : List ImageError :=
  placed.filterMap fun (al, base) => if base % al == 0 then none else some (.misaligned base)

/-! ## What a passing check establishes -/

theorem filterMap_nil {α β : Type} {l : List α} {p : α → Bool} {f : α → β}
    (h : (l.filterMap fun x => if p x then none else some (f x)) = []) : ∀ x ∈ l, p x = true := by
  intro x hx
  have := List.filterMap_eq_nil_iff.mp h x hx
  revert this; cases p x <;> simp

theorem mapM_range_get {α : Type} {f : Nat → Option α} :
    ∀ (n : Nat) {l : List α}, (List.range n).mapM f = some l → l.length = n ∧ ∀ i (h : i < l.length), f i = some l[i]
  | 0, l, h => by simp at h; subst h; simp
  | n + 1, l, h => by
    rw [List.range_succ, List.mapM_append] at h
    cases h1 : (List.range n).mapM f with
    | none => rw [h1] at h; cases h
    | some l1 =>
      cases h2 : f n with
      | none => simp [h1, h2] at h
      | some v =>
        simp [h1, h2] at h
        subst h
        obtain ⟨hl, hk⟩ := mapM_range_get n h1
        refine ⟨by simp [hl], fun i hi => ?_⟩
        by_cases hin : i < l1.length
        · rw [List.getElem_append_left hin]; exact hk i hin
        · have : i = n := by simp at hi; omega
          subst this
          rw [List.getElem_append_right (by omega)]; simp [hl, h2]

theorem bytesOf_get {α : Type} {f : Nat → Option α} {a n : Nat} {l : List α} (h : bytesOf f a n = some l) :
    l.length = n ∧ ∀ i (h : i < l.length), f (a + i) = some l[i] :=
  mapM_range_get (f := fun i => f (a + i)) n h

theorem range_all {n : Nat} {p : Nat → Bool} (h : (List.range n).all p = true) : ∀ i, i < n → p i = true :=
  fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)

theorem mem_insertBy {α : Type} (key : α → Nat) (x : α) :
    ∀ (l : List α) {y : α}, y ∈ insertBy key x l → y = x ∨ y ∈ l
  | [], y, h => by simp only [insertBy, List.mem_singleton] at h; exact .inl h
  | z :: zs, y, h => by
    unfold insertBy at h
    split at h
    · simpa using h
    · rcases List.mem_cons.mp h with h | h
      · exact .inr (by simp [h])
      · rcases mem_insertBy key x zs h with h | h
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)

theorem mem_sortBy {α : Type} (key : α → Nat) : ∀ (l : List α) {y : α}, y ∈ sortBy key l → y ∈ l
  | [], y, h => by simp [sortBy] at h
  | x :: xs, y, h => by
    simp only [sortBy, List.foldr_cons] at h
    rcases mem_insertBy key x _ h with h | h
    · simp [h]
    · exact List.mem_cons_of_mem _ (mem_sortBy key xs h)

/-- The sweep is sound: every address it covers is in one of the
intervals. -/
theorem coverEnd_sound : ∀ (ivs : List (Nat × Nat)) (c a : Nat), c ≤ a → a < coverEnd ivs c →
    ∃ iv ∈ ivs, iv.1 ≤ a ∧ a < iv.2
  | [], c, a, h1, h2 => by simp only [coverEnd, List.foldl_nil] at h2; omega
  | iv :: ivs, c, a, h1, h2 => by
    by_cases hc : a < (if iv.1 ≤ c then max c iv.2 else c)
    · split at hc
      · exact ⟨iv, List.mem_cons_self, by omega, by omega⟩
      · omega
    · obtain ⟨j, hj, hj'⟩ := coverEnd_sound ivs (if iv.1 ≤ c then max c iv.2 else c) a (by omega) h2
      exact ⟨j, List.mem_cons_of_mem _ hj, hj'⟩

/-- An address the sections cover has a section (`sectionAt`). -/
theorem covers_sectionAt {lo hi : Nat} (h : R.covers lo hi = true) {a : Nat} (h1 : lo ≤ a) (h2 : a < hi) :
    ∃ s, R.sectionAt a = some s ∧ s ∈ R.sections ∧ s.Contains a := by
  unfold RawImage.covers at h
  have h := of_decide_eq_true h
  obtain ⟨iv, hiv, c1, c2⟩ :=
    coverEnd_sound ((sortBy (·.addr) R.sections).map fun s => (s.addr, s.addr + s.size)) lo a h1 (by omega)
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hiv
  have hs := mem_sortBy _ _ hs
  cases hf : R.sections.find? (fun s => decide (s.Contains a)) with
  | none =>
    have := List.find?_eq_none.mp hf s hs
    exact absurd (decide_eq_true (show s.Contains a from ⟨c1, c2⟩)) this
  | some t =>
    have ht := List.find?_some hf
    exact ⟨t, hf, List.mem_of_find?_eq_some hf, of_decide_eq_true ht⟩

theorem all_meets {q : RawSection → Bool} {lo hi a : Nat} {s : RawSection}
    (h : R.sections.all (fun s => !s.meets lo hi || q s) = true) (hs : s ∈ R.sections) (hc : s.Contains a)
    (h1 : lo ≤ a) (h2 : a < hi) : q s = true := by
  have := List.all_eq_true.mp h s hs
  have hm : s.meets lo hi = true := by
    obtain ⟨c1, c2⟩ := hc
    simp only [RawSection.meets, Bool.and_eq_true, decide_eq_true_eq]; omega
  simpa [hm] using this

/-- `pieceMapped`: every byte of the piece is mapped data. -/
theorem pieceMapped_spec {p : Piece} (h : pieceMapped R p = true) :
    ∀ a, p.base ≤ a → a < p.hi → (R.dataByte a).isSome := by
  intro a h1 h2
  simp only [pieceMapped, Bool.and_eq_true] at h
  obtain ⟨s, hsa, hs, hc⟩ := covers_sectionAt R h.1 h1 h2
  have hd := all_meets R h.2 hs hc h1 h2
  simp only [RawSection.mapsData, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    Bool.or_eq_true, decide_eq_true_eq] at hd
  obtain ⟨he, hn | hb⟩ := hd
  · simp [RawImage.dataByte, hsa, he, RawSection.byteAt, hn]
  · obtain ⟨c1, c2⟩ := hc
    have hlt : a - s.addr < s.bytes.size := by omega
    simp [RawImage.dataByte, hsa, he, RawSection.byteAt, hlt]
    split <;> rfl

/-- `bssOk`: every byte of the piece is mapped data holding zero. -/
theorem bssOk_spec {p : Piece} (h : bssOk R p = true) :
    ∀ a, p.base ≤ a → a < p.hi → R.dataByte a = some 0 := by
  intro a h1 h2
  simp only [bssOk, Bool.and_eq_true] at h
  obtain ⟨s, hsa, hs, hc⟩ := covers_sectionAt R h.1 h1 h2
  have hd := all_meets R h.2 hs hc h1 h2
  simp only [RawSection.zeroData, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    Bool.or_eq_true] at hd
  obtain ⟨he, hn | hb⟩ := hd
  · simp [RawImage.dataByte, hsa, he, RawSection.byteAt, hn]
  · obtain ⟨c1, c2⟩ := hc
    have hz := range_all hb (a - max p.base s.addr) (by omega)
    have ha : max p.base s.addr - s.addr + (a - max p.base s.addr) = a - s.addr := by omega
    rw [ha] at hz
    have hz : s.bytes[a - s.addr]? = some 0 := by simpa using hz
    by_cases hnb : s.nobits = true
    · simp [RawImage.dataByte, hsa, he, RawSection.byteAt, hnb]
    · simp [RawImage.dataByte, hsa, he, RawSection.byteAt, hnb, hz]

theorem pieceErrors_nil (h : pieceErrors L R = []) :
    ∀ p ∈ L.pieces, pieceOk R p = true ∧ (p.kind = .text ∨ pieceMapped R p = true) := by
  intro p hp
  have := filterMap_nil h p hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
  exact this

theorem contentErrors_nil (h : contentErrors L R = []) (p : Piece) (hp : p ∈ L.pieces) (hf : p.foreign = false) :
    (p.kind = .text → ∀ x ∈ p.withAddrs, codeDirOk L R x.1 x.2 = true) ∧
    (p.kind = .rodata ∨ p.kind = .data → ∀ x ∈ p.withAddrs, dataDirOk L R x.1 x.2 = true) ∧
    (p.kind = .bss → bssOk R p = true) := by
  unfold contentErrors contentErrorsWith at h
  have h' := List.flatMap_eq_nil_iff.mp h p hp
  simp only [hf] at h'
  refine ⟨fun hk x hx => ?_, fun hk x hx => ?_, fun hk => ?_⟩
  · rw [hk] at h'; exact filterMap_nil (p := fun x : Nat × SDir => codeDirOk L R x.1 x.2) h' x hx
  · rcases hk with hk | hk <;> rw [hk] at h' <;>
      exact filterMap_nil (p := fun x : Nat × SDir => dataDirOk L R x.1 x.2) h' x hx
  · rw [hk] at h'; revert h'; cases bssOk R p <;> simp

/-- **A passing check gives the initial memory**: the data the loader maps
from the image is the linked program's initial memory. -/
theorem check_initMem (h : check L R = []) : InitMem L R.dataByte := by
  simp only [check, List.append_eq_nil_iff] at h
  obtain ⟨⟨⟨-, hp⟩, hc⟩, -⟩ := h
  refine ⟨fun p hp' hk a h1 h2 => ?_, fun p hp' hf hk x hx => ?_, fun p hp' hf hk a h1 h2 => ?_⟩
  · obtain ⟨-, hm⟩ := pieceErrors_nil L R hp p hp'
    exact pieceMapped_spec R (hm.resolve_left hk) a h1 h2
  · have hd := (contentErrors_nil L R hc p hp' hf).2.1 hk x hx
    unfold dataDirOk dataDirOkWith at hd
    revert hd
    cases e : L.dirBytes x.2 x.1 with
    | none => simp
    | some bs =>
      intro hd
      have hd : bytesOf R.dataByte x.1 bs.length = some (bs.map (·.toBitVec)) := by simpa using hd
      obtain ⟨hl, hb⟩ := bytesOf_get hd
      refine ⟨bs, rfl, fun i hi => ?_⟩
      have := hb i (by simp [hi])
      simpa using this
  · have hz := bssOk_spec R ((contentErrors_nil L R hc p hp' hf).2.2 hk) a h1 h2
    simp [hz]

/-- **A passing check leaves the code unmapped as data**: no byte of the
model's code range is in the data the loader maps from the image (the
image's part of `X64.Loaded.code`). -/
theorem check_code_unmapped (h : check L R = []) :
    ∀ a, (L.hull .text).1 ≤ a → a < (L.hull .text).2 → R.dataByte a = none := by
  simp only [check, List.append_eq_nil_iff] at h
  have h := h.1.1.1
  unfold sectionErrors at h
  have h := (List.append_eq_nil_iff.mp h).2
  have hall : codeUnmappedOk L R = true := by revert h; cases codeUnmappedOk L R <;> simp
  intro a h1 h2
  simp only [RawImage.dataByte, RawImage.sectionAt]
  cases hs : R.sections.find? (fun s => decide (s.Contains a)) with
  | none => rfl
  | some s =>
    have hc := List.find?_some hs
    have hc : s.Contains a := of_decide_eq_true hc
    obtain ⟨c1, c2⟩ := hc
    have := List.all_eq_true.mp hall s (List.mem_of_find?_eq_some hs)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    simp only [Option.bind_some]
    rcases this with (he | hlo) | hhi
    · simp [he]
    · omega
    · omega

/-- A passing check: every directive of our units' code is in the image. -/
theorem check_code (h : check L R = []) :
    ∀ p ∈ L.pieces, p.foreign = false → p.kind = .text → ∀ x ∈ p.withAddrs, codeDirOk L R x.1 x.2 = true := by
  simp only [check, List.append_eq_nil_iff] at h
  exact fun p hp hf => (contentErrors_nil L R h.1.2 p hp hf).1

/-- A passing check: every symbol of the model is in the image's symbol
table at its label's address. -/
theorem check_symbols (h : check L R = []) : ∀ d ∈ L.symbols, symOk L R d = true := by
  simp only [check, List.append_eq_nil_iff] at h
  exact filterMap_nil h.2

end VerifiedCC.Target.LinkCheck
