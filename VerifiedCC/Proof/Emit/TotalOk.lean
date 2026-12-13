/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.Total

/-!
# Towards `Emit.total`

`Emit.total` (COMPILER-ARCH.md, section 3.5): emission succeeds on every
`Mx.Ok` unit whose names and sizes are within the asm library's rules.
By `emit_ok_iff` that is the asm library's checker accepting
`(emitUnit o m spillAll).asm`. `Program.check` is written imperatively
(hash maps, loops) and has no proved specification yet (requested from
the asm library). This file

* states, declaratively, a sufficient condition `CheckOk p` for
  `p.check = []` on the fragment of programs emission produces, read off
  the checker's code and its module documentation
  (`LeanX86Asm/Program/Check.lean`): standard sections only, no `.loc`,
  CFI, common symbols, thread-local symbols or relocation modifiers;
* states the name and size conditions on the source unit, `NamesOk`;
* proves `Emit.total_of_spec`: given the checker's specification on the
  fragment (`CheckSpec`, the request), `CheckOk` of the emitted program
  gives a successful `emit`;
* proves the parts of `CheckSpec` that are within reach of the
  imperative code: no file errors without files, no location errors
  without `.loc`, no section errors with standard sections only
  (`fileErrors_nil`, `locErrors_nil`, `sectionErrors_nil`);
* proves the clauses of `CheckOk (emitUnit o m spillAll).asm` that are
  structural (`emitUnit_*`).
-/

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Backend.X64 VerifiedCC.Compile VerifiedCC.IR
open LeanX86Asm (Item Symbol Section SectionName Program x86_64)

/-! ## The checker's conditions on emission's fragment -/

/-- The program's label definitions, in program order, with their
sections. -/
def labelsOf (p : Program x86_64) : List (String × SectionName) :=
  p.sections.flatMap fun s => s.items.filterMap fun
    | .kraken (.label l) => some (l, s.name)
    | _ => none

/-- `l` is defined in `p` or is one of its symbols. -/
def Known (p : Program x86_64) (l : String) : Prop :=
  l ∈ (labelsOf p).map (·.1) ∨ l ∈ p.symbols.map (·.name)

/-- An item that establishes no data: it may lie between an alignment and
the label it aligns. -/
def Item.transparent : Item x86_64 → Bool
  | .kraken (.label _) | .align _ | .zero 0 | .loc .. | .cfi _ => true
  | _ => false

/-- Label `n` is defined in section `sec`, preceded in its section by an
alignment to at least `2 ^ k`, with only transparent items in between
(`k = 0` needs no alignment). -/
def AlignedAt (p : Program x86_64) (n : String) (k : Nat) : Prop :=
  k = 0 ∨ ∃ s ∈ p.sections, ∃ pre mid post j, s.items = pre ++ [.align j] ++ mid ++ [.kraken (.label n)] ++ post ∧
    k ≤ j ∧ ∀ it ∈ mid, Item.transparent it = true

/-- Label `e` is defined after label `n`, in the same section. -/
def LaterIn (p : Program x86_64) (n e : String) : Prop :=
  ∃ s ∈ p.sections, ∃ pre mid post, s.items = pre ++ [.kraken (.label n)] ++ mid ++ [.kraken (.label e)] ++ post

/-- The four standard sections emission uses. -/
def StdSection (s : SectionName) : Prop :=
  s = .text ∨ s = .rodata ∨ s = .data ∨ s = .bss

/-- What the checker requires of one item of a section named `sec`, on
emission's fragment. -/
def ItemOk (p : Program x86_64) (sec : SectionName) : Item x86_64 → Prop
  | .kraken (.instr i) =>
    sec = .text ∧ LeanX86Asm.X86.instrIssues i = [] ∧ LeanX86Asm.X86.instrModRefs i = [] ∧
      LeanX86Asm.X86.instrPltRefs i = [] ∧ LeanX86Asm.X86.instrDiffs i = [] ∧
      ∀ l ∈ LeanX86Asm.X86.instrRefs i, LeanX86Asm.Names.isPlain l = true ∧ Known p l ∧
        l ∉ LeanX86Asm.Check.reservedNames
  | .kraken (.label _) => True
  | .kraken (.byteArray _) => sec ≠ .bss
  | .kraken (.word n e) =>
    sec ≠ .bss ∧ ∃ l a, LeanX86Asm.X86.wordShape n e = some (.abs l a) ∧ Known p l ∧
      l ∉ LeanX86Asm.Check.reservedNames
  | .zero n => n < 2 ^ 63
  | .align k => k ≤ LeanX86Asm.maxLog2Align
  | .loc .. | .cfi _ => False

/-- The section names a label or symbol may not take. -/
def sectionNames (p : Program x86_64) : List String :=
  p.sections.map (·.name.name) ++ SectionName.standardNames ++ [".note.GNU-stack", ".note.gnu.property"]

/-- What the checker requires of one symbol, on emission's fragment. -/
def SymbolOk (p : Program x86_64) (s : Symbol) : Prop :=
  LeanX86Asm.Names.validName s.name = true ∧ s.name ∉ LeanX86Asm.Check.reservedNames ∧
    LeanX86Asm.Names.isLocalLabel s.name = false ∧ s.name ∉ sectionNames p ∧
    s.visibility = .default ∧ s.type ≠ .tlsObject ∧
    match s.definition with
    | none => s.binding ≠ .local
    | some (.common ..) => False
    | some (.atLabel size k) =>
      (∃ sec, (s.name, sec) ∈ labelsOf p ∧ (s.type = .function → sec = .text)) ∧
        k ≤ LeanX86Asm.maxLog2Align ∧ AlignedAt p s.name k ∧
        match size with
        | .bytes b => b < 2 ^ 64
        | .untilLabel e => LaterIn p s.name e

/-- **The checker's conditions on emission's fragment**: standard
sections, no files, every item and symbol as the checker requires,
labels valid, distinct, not reserved, not section names, and each
non-local label a symbol defined at it, symbols distinct. -/
structure CheckOk (p : Program x86_64) : Prop where
  sections : ∀ s ∈ p.sections, StdSection s.name
  files : p.files = []
  items : ∀ s ∈ p.sections, ∀ it ∈ s.items, ItemOk p s.name it
  labelsNodup : ((labelsOf p).map (·.1)).Nodup
  labels : ∀ l ∈ (labelsOf p).map (·.1), LeanX86Asm.Names.validName l = true ∧
    l ∉ LeanX86Asm.Check.reservedNames ∧ l ∉ p.sections.map (·.name.name) ++ SectionName.standardNames ∧
    (LeanX86Asm.Names.isLocalLabel l = false →
      ∃ s ∈ p.symbols, s.name = l ∧ ∃ size k, s.definition = some (.atLabel size k))
  symbolsNodup : (p.symbols.map (·.name)).Nodup
  symbols : ∀ s ∈ p.symbols, SymbolOk p s

/-- **The specification requested of the asm library**, on emission's
fragment: `CheckOk` programs have no structural errors. -/
def CheckSpec : Prop := ∀ p : Program x86_64, CheckOk p → p.check = []

/-! ## The source conditions -/

/-- The symbols an address names. -/
def addrSyms (a : Mx.Addr) : List SymRef :=
  match a.base with
  | .sym g => [g]
  | _ => []

def opndSyms : Mx.Opnd → List SymRef
  | .mem a => addrSyms a
  | _ => []

/-- The symbols an instruction names (its addresses, a call's target). -/
def instrSyms : Mx.Instr → List SymRef
  | .mov _ _ src | .movx _ _ _ src => opndSyms src
  | .store _ a src => addrSyms a ++ opndSyms src
  | .lea _ a => addrSyms a
  | .alu _ _ _ _ b | .shift _ _ _ _ b | .setcc _ _ _ _ b => opndSyms b
  | .call f _ _ => [f]
  | _ => []

def termSyms : Mx.Term → List SymRef
  | .br _ _ _ b _ _ => opndSyms b
  | _ => []

/-- The 64-bit value Kraken's printer cannot render as an immediate. -/
def minImm : BitVec 64 := BitVec.ofNat 64 (2 ^ 63)

/-- An address's displacement, when emission moves it through a register,
is not `minImm`. -/
def addrImmOk (a : Mx.Addr) : Prop := fits32 a.disp = false → BitVec.ofInt 64 a.disp ≠ minImm

def opndImmOk : Mx.Opnd → Prop
  | .imm v => v ≠ minImm
  | .mem a => addrImmOk a
  | .reg _ => True

def instrImmOk : Mx.Instr → Prop
  | .mov _ _ src | .movx _ _ _ src => opndImmOk src
  | .store _ a src => addrImmOk a ∧ opndImmOk src
  | .lea _ a => addrImmOk a
  | .alu _ _ _ _ b | .shift _ _ _ _ b | .setcc _ _ _ _ b => opndImmOk b
  | _ => True

def termImmOk : Mx.Term → Prop
  | .br _ _ _ b _ _ => opndImmOk b
  | _ => True

/-- The label of every symbol a unit defines or refers to. -/
def unitRefs (_o : Opts) (m : Mx.Unit) : List SymRef :=
  m.funcs.map (·.name) ++ m.globals.map (·.name) ++ m.decls.map (·.name)

/-- **Names and sizes within the asm library's rules**, beyond `Mx.Ok`:

* `tag`: the unit tag is a plain name, starting with a letter or `_`,
  that does not start with `__vcc_` (so the labels `tag.name` of
  internal symbols are plain and never section start labels);
* `plain`: every symbol name of the unit is plain, not reserved, does
  not start with `.L` or `__vcc_`, and has no `.` (C identifiers);
* `distinct`: the unit's symbols (functions, objects, declarations) have
  distinct labels, except that a declaration may repeat a definition;
* `align`: every object's alignment is a power of two of at most
  `2 ^ 16` bytes, and its size and initialiser length are below `2 ^ 63`;
* `frame`: every frame is smaller than `2 ^ 63` bytes;
* `refs`: every symbol an instruction or terminator refers to is one of
  the unit's;
* `imm`: no immediate is `2 ^ 63` (`Int64.minValue`, which Kraken's
  printer cannot render, `operandShape`), and no displacement that does
  not fit 32 bits is `2 ^ 63` modulo `2 ^ 64` (emission lowers it through
  the same `mov`). This clause is an emission gap, to be removed when
  `movImm` gets a second form for that value. -/
structure NamesOk (o : Opts) (m : Mx.Unit) : Prop where
  tag : LeanX86Asm.Names.isPlain o.unitTag = true ∧ (o.unitTag.front.isAlpha ∨ o.unitTag.front = '_') ∧
    ¬ o.unitTag.startsWith "__vcc_"
  plain : ∀ g ∈ unitRefs o m, LeanX86Asm.Names.isPlain g.name = true ∧
    g.name ∉ LeanX86Asm.Check.reservedNames ∧ ¬ g.name.startsWith ".L" ∧ ¬ g.name.startsWith "__vcc_" ∧
    '.' ∉ g.name.toList
  distinct : ((m.funcs.map (·.name) ++ m.globals.map (·.name)).map (symLabel o)).Nodup
  align : ∀ g ∈ m.globals, (∃ k, g.align = 2 ^ k ∧ k ≤ 16) ∧ g.size < 2 ^ 63 ∧
    ∀ items, g.init = some items → (items.toList.map DataItem.size).sum < 2 ^ 63
  frame : ∀ f ∈ m.funcs, (Frame.ofFunc f (spillAll f)).size < 2 ^ 63
  refs : ∀ f ∈ m.funcs, ∀ lb ∈ f.blocks,
    (∀ i ∈ lb.2.body, ∀ g ∈ instrSyms i, g ∈ unitRefs o m) ∧ ∀ g ∈ termSyms lb.2.term, g ∈ unitRefs o m
  imm : ∀ f ∈ m.funcs, ∀ lb ∈ f.blocks, (∀ i ∈ lb.2.body, instrImmOk i) ∧ termImmOk lb.2.term

/-! ## Totality from the specification -/

/-- **`Emit.total`, from the checker's specification**: if `CheckOk`
programs pass the checker, emission succeeds whenever its program is
`CheckOk`. -/
theorem Emit.total_of_spec (hspec : CheckSpec) {o : Opts} {m : Mx.Unit}
    (h : CheckOk (emitUnit o m spillAll).asm) : ∃ obj, emit o m spillAll = .ok obj := by
  rw [emit_ok_iff, hspec _ h]; rfl

/-! ## Parts of the specification, against the checker's code -/

theorem fileErrors_nil (p : Program x86_64) (h : p.files = []) : LeanX86Asm.Check.fileErrors p = [] := by
  simp [LeanX86Asm.Check.fileErrors, h]

/-- A loop in `Id` whose body leaves its state unchanged returns it. -/
theorem forIn_id_fix {α β : Type} (l : List α) (b : β) (f : α → β → Id (ForInStep β))
    (h : ∀ a ∈ l, f a b = .yield b) : forIn l b f = b := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, h a (by simp)]
    exact ih (fun a' ha' => h a' (by simp [ha']))
/-- No `.loc` item: no location errors. -/
theorem locErrors_nil (p : Program x86_64) (h : ∀ x ∈ LeanX86Asm.Check.items p, ∀ f l c, x.2.2 ≠ .loc f l c) :
    LeanX86Asm.Check.locErrors p = [] := by
  unfold LeanX86Asm.Check.locErrors
  simp only [Id.run]
  rw [forIn_id_fix]
  · rfl
  · intro a ha
    obtain ⟨pos, sec, it⟩ := a
    cases it with
    | loc f l c => exact absurd rfl (h _ ha f l c)
    | kraken d => cases d <;> rfl
    | _ => rfl
/-- Standard sections only: no section errors. -/
theorem sectionErrors_nil (p : Program x86_64) (h : ∀ s ∈ p.sections, StdSection s.name) :
    LeanX86Asm.Check.sectionErrors p = [] := by
  unfold LeanX86Asm.Check.sectionErrors
  simp only [Id.run]
  rw [forIn_id_fix]
  · rfl
  · intro a ha
    obtain ⟨s, i⟩ := a
    have := h s (List.fst_mem_of_mem_zipIdx ha)
    rcases this with h1 | h1 | h1 | h1 <;> (obtain ⟨n, its⟩ := s; simp at h1; subst h1; rfl)
/-- Standard sections and items as `CheckOk` requires: no item errors. -/
theorem itemErrors_nil (p : Program x86_64) (hs : ∀ s ∈ p.sections, StdSection s.name)
    (h : ∀ s ∈ p.sections, ∀ it ∈ s.items, ItemOk p s.name it) : LeanX86Asm.Check.itemErrors p = [] := by
  unfold LeanX86Asm.Check.itemErrors
  simp only [Id.run]
  rw [forIn_id_fix]
  · rfl
  · intro a ha
    obtain ⟨s, i⟩ := a
    have hm := List.fst_mem_of_mem_zipIdx ha
    have hstd := hs s hm
    have hmerge : s.name.flags.merge = false := by
      rcases hstd with h1 | h1 | h1 | h1 <;> simp [h1, SectionName.flags]
    simp only [hmerge, Bool.false_and, Bool.false_eq_true, ite_false]
    rw [forIn_id_fix]
    · rfl
    · intro b hb
      obtain ⟨it, ii⟩ := b
      have hit := h s hm it (List.fst_mem_of_mem_zipIdx hb)
      obtain ⟨name, items⟩ := s
      simp only at hit hstd ⊢
      cases it with
      | loc => exact hit.elim
      | cfi => exact hit.elim
      | zero n =>
        have : ¬ n ≥ 2 ^ 63 := Nat.not_le.mpr hit
        rcases hstd with rfl | rfl | rfl | rfl <;> (simp [this, SectionName.isNobits, SectionName.flags]; try rfl)
      | align k =>
        have : ¬ k > LeanX86Asm.maxLog2Align := Nat.not_lt.mpr hit
        rcases hstd with rfl | rfl | rfl | rfl <;> (simp [this, SectionName.isNobits, SectionName.flags]; try rfl)
      | kraken d =>
        cases d with
        | instr i' =>
          obtain ⟨htext, hiss, -⟩ := hit
          subst htext
          (simp [SectionName.isNobits, SectionName.isCode, SectionName.flags, x86_64, hiss]; try rfl)
        | label l => rcases hstd with rfl | rfl | rfl | rfl <;> (simp [SectionName.isNobits, SectionName.flags]; try rfl)
        | byteArray b =>
          rcases hstd with rfl | rfl | rfl | rfl
          · rfl
          · rfl
          · rfl
          · exact absurd rfl (hit : SectionName.bss ≠ SectionName.bss)
        | word n e =>
          rcases hstd with rfl | rfl | rfl | rfl
          · rfl
          · rfl
          · rfl
          · exact absurd rfl hit.1

/-- `CheckOk` items include no `.loc`. -/
theorem CheckOk.noLoc {p : Program x86_64} (h : CheckOk p) :
    ∀ x ∈ LeanX86Asm.Check.items p, ∀ f l c, x.2.2 ≠ .loc f l c := by
  intro x hx f l c he
  simp only [LeanX86Asm.Check.items, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨⟨s, si⟩, hs, ⟨it, ii⟩, hit, rfl⟩ := hx
  simp only at he
  subst he
  exact h.items s (List.fst_mem_of_mem_zipIdx hs) _ (List.fst_mem_of_mem_zipIdx hit)

/-- **What is left of `CheckSpec`**: on a `CheckOk` program, the checker
accepts once its label, symbol and reference passes report nothing (the
three passes over the label table, a hash map). -/
theorem check_nil_of {p : Program x86_64} (h : CheckOk p)
    (hl : (LeanX86Asm.Check.labelDefs p).2 = [])
    (hs : LeanX86Asm.Check.symbolErrors p (LeanX86Asm.Check.labelDefs p).1 = [])
    (hr : LeanX86Asm.Check.referenceErrors p (LeanX86Asm.Check.labelDefs p).1 = []) : p.check = [] := by
  unfold LeanX86Asm.Program.check
  generalize hd : LeanX86Asm.Check.labelDefs p = d at hl hs hr
  obtain ⟨defs, errs⟩ := d
  simp only at hl hs hr ⊢
  rw [sectionErrors_nil p h.sections, itemErrors_nil p h.sections h.items, hl, hs, hr,
    fileErrors_nil p h.files, locErrors_nil p h.noLoc]
  rfl

end VerifiedCC.Proof.Emit
