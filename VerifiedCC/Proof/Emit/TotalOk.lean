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
* proves five of the checker's seven passes against its code, on
  `CheckOk` programs (`sectionErrors_nil`, `itemErrors_nil`,
  `fileErrors_nil`, `locErrors_nil`, `CheckOk.labelDefs`, the last also
  giving the label table's keys), so that `CheckSpec` reduces to the
  symbol and reference passes (`check_nil_of`);
* proves the clauses of `CheckOk (emitUnit o m spillAll).asm` about
  sections, files and data items (`emitUnit_items`), leaving the code's
  items and the label and symbol tables as `EmitResidual`;
* states `Emit.total` from `CheckSpec`, `NamesOk` and `EmitResidual`.
-/

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Backend.X64 VerifiedCC.Compile VerifiedCC.IR
open LeanX86Asm (Item Symbol Section SectionName Program x86_64 Pos)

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
  the unit's; `dataRefs`: no initialiser refers to a reserved name
  (`_GLOBAL_OFFSET_TABLE_`);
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
  dataRefs : ∀ g ∈ m.globals, ∀ items, g.init = some items → ∀ s off,
    CFrontend.Ast.DataItem.addr s off ∈ items.toList → s ∉ LeanX86Asm.Check.reservedNames

/-! ## Totality from the specification -/

/-- **`Emit.total`, from the checker's specification**: if `CheckOk`
programs pass the checker, emission succeeds whenever its program is
`CheckOk`. -/
theorem Emit.total_of_spec (hspec : CheckSpec) {o : Opts} {m : Mx.Unit}
    (h : CheckOk (emitUnit o m spillAll).asm) (hc : unitChecks m (emitUnit o m spillAll).sections = true) :
    ∃ obj, emit o m spillAll = .ok obj := by
  rw [emit_ok_iff, hspec _ h]; exact ⟨rfl, hc⟩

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


/-- An invariant of a loop in `Id` whose body always continues. -/
theorem forIn_id_inv {α β : Type} (P : List α → β → Prop) :
    ∀ (l pre : List α) (b : β) (f : α → β → Id (ForInStep β)), P pre b →
      (∀ pre' a suf b, pre ++ l = pre' ++ a :: suf → P pre' b → ∃ b', f a b = .yield b' ∧ P (pre' ++ [a]) b') →
      P (pre ++ l) (forIn l b f)
  | [], pre, b, f, h, _ => by simp only [List.append_nil]; exact h
  | a :: l, pre, b, f, h, hs => by
    obtain ⟨b', hb', hP⟩ := hs pre a l b rfl h
    rw [List.forIn_cons, hb']
    have := forIn_id_inv P l (pre ++ [a]) b' f hP (fun pre' a' suf b hp => hs pre' a' suf b (by simpa using hp))
    simp only [List.append_assoc, List.singleton_append] at this
    exact this

theorem forIn_id_inv' {α β : Type} (P : List α → β → Prop) (Q : β → Prop) {l : List α} {b : β}
    {f : α → β → Id (ForInStep β)} (h0 : P [] b)
    (hs : ∀ pre a suf b, l = pre ++ a :: suf → P pre b → ∃ b', f a b = .yield b' ∧ P (pre ++ [a]) b')
    (hQ : ∀ b, P l b → Q b) : Q (forIn l b f) :=
  hQ _ (by simpa using forIn_id_inv P l [] b f h0 (fun pre a suf b h => hs pre a suf b (by simpa using h)))

/-- The label an item defines. -/
def itemLabel : Item x86_64 → Option String
  | .kraken (.label l) => some l
  | _ => none

/-- The labels the items of a list define. -/
def labelsIn (xs : List ((LeanX86Asm.Pos × SectionName × Item x86_64) × Nat)) : List String :=
  xs.filterMap fun x => itemLabel x.1.2.2

/-- The label pass, on labels that are distinct, valid, not reserved and no
section's name: no errors, and the table's keys are the labels. -/
theorem labelDefs_of (p : Program x86_64) (hnd : (labelsIn (LeanX86Asm.Check.items p).zipIdx).Nodup)
    (hok : ∀ l ∈ labelsIn (LeanX86Asm.Check.items p).zipIdx, LeanX86Asm.Names.validName l = true ∧ l ∉ LeanX86Asm.Check.reservedNames ∧
      l ∉ p.sections.map (·.name.name) ++ SectionName.standardNames) :
    (LeanX86Asm.Check.labelDefs p).2 = [] ∧
      ∀ l, (LeanX86Asm.Check.labelDefs p).1.contains l = true ↔ l ∈ labelsIn (LeanX86Asm.Check.items p).zipIdx := by
  unfold LeanX86Asm.Check.labelDefs
  change (forIn (m := Id) (LeanX86Asm.Check.items p).zipIdx
    (((∅ : Std.HashMap String LeanX86Asm.Check.LabelDef), (#[] : Array LeanX86Asm.CheckError), (0 : Nat), (none : Option Nat))) _).2.1.toList = [] ∧
    ∀ l, (forIn (m := Id) (LeanX86Asm.Check.items p).zipIdx
    (((∅ : Std.HashMap String LeanX86Asm.Check.LabelDef), (#[] : Array LeanX86Asm.CheckError), (0 : Nat), (none : Option Nat))) _).1.contains l = true ↔ _
  refine forIn_id_inv' (fun pre (st : Std.HashMap String LeanX86Asm.Check.LabelDef × Array LeanX86Asm.CheckError × Nat × Option Nat) =>
      st.2.1 = #[] ∧ ∀ l, st.1.contains l = true ↔ l ∈ labelsIn pre)
    (fun r => r.2.1.toList = [] ∧ ∀ l, r.1.contains l = true ↔ l ∈ labelsIn (LeanX86Asm.Check.items p).zipIdx)
    ⟨rfl, by simp [labelsIn]⟩ ?_ ?_
  · intro pre a suf b hsplit hP
    obtain ⟨⟨pos, sec, it⟩, rank⟩ := a
    obtain ⟨defs, errs, al, fr⟩ := b
    obtain ⟨he, hc⟩ := hP
    simp only at he hc
    subst he
    have hrest : ∀ l, l ∈ labelsIn (pre ++ [((pos, sec, it), rank)]) ↔ l ∈ labelsIn pre ∨ itemLabel it = some l := by
      intro l; simp [labelsIn, List.filterMap_append]
    by_cases hlab : ∃ l, it = .kraken (.label l)
    · obtain ⟨l, rfl⟩ := hlab
      have hmem : l ∈ labelsIn (LeanX86Asm.Check.items p).zipIdx := by
        rw [hsplit]; simp [labelsIn, List.filterMap_append, itemLabel]
      obtain ⟨hv, hr, hsn⟩ := hok l hmem
      have hnd' := hnd
      rw [hsplit] at hnd'
      simp only [labelsIn, List.filterMap_append, List.filterMap_cons, itemLabel] at hnd'
      have hfresh : l ∉ labelsIn pre := by
        intro h
        exact (List.nodup_append.mp hnd').2.2 l h l (by simp) rfl
      have hcl : defs.contains l = false := by
        cases h : defs.contains l
        · rfl
        · exact absurd ((hc l).mp h) hfresh
      simp only [hv, hcl, Bool.not_true, Bool.false_eq_true, ite_false]
      have hr' : LeanX86Asm.Check.reservedNames.contains l = false := by
        cases h : LeanX86Asm.Check.reservedNames.contains l
        · rfl
        · exact absurd (List.contains_iff_mem.mp h) hr
      have hsn' : (List.map (fun x => x.name.name) p.sections ++ SectionName.standardNames).contains l = false := by
        cases h : (List.map (fun x => x.name.name) p.sections ++ SectionName.standardNames).contains l
        · rfl
        · exact absurd (List.contains_iff_mem.mp h) hsn
      simp only [hr', hsn', Bool.false_eq_true, ite_false]
      (repeat' split) <;> refine ⟨_, rfl, by exact rfl, fun l' => ?_⟩ <;>
        simp only [Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq, hc, hrest, itemLabel,
          Option.some.injEq] <;> exact Or.comm
    · have hnone : itemLabel it = none := by
        cases it with
        | kraken d => cases d with
          | label l => exact absurd ⟨l, rfl⟩ hlab
          | _ => rfl
        | _ => rfl
      have hc' : ∀ l, defs.contains l = true ↔ l ∈ labelsIn (pre ++ [((pos, sec, it), rank)]) := by
        intro l; rw [hrest, hnone, hc]; simp
      cases it with
      | kraken d =>
        cases d with
        | label l => exact absurd ⟨l, rfl⟩ hlab
        | _ => (dsimp only; repeat' split) <;> exact ⟨_, rfl, by exact rfl, by exact hc'⟩
      | zero n => cases n <;> (dsimp only; repeat' split) <;> exact ⟨_, rfl, by exact rfl, by exact hc'⟩
      | _ => (dsimp only; repeat' split) <;> exact ⟨_, rfl, by exact rfl, by exact hc'⟩
  · intro b hb
    exact ⟨by rw [hb.1], hb.2⟩
theorem filterMap_zipIdx_fst {α γ : Type} (l : List α) (g : α → Option γ) :
    l.zipIdx.filterMap (fun x => g x.1) = l.filterMap g := by
  have := List.filterMap_map (f := Prod.fst) (g := g) (l := l.zipIdx)
  rw [List.zipIdx_map_fst] at this
  exact this.symm

theorem filterMap_label_map (s : Section x86_64) (si : Nat) :
    (s.items.zipIdx.map (fun (x : Item x86_64 × Nat) => (LeanX86Asm.Pos.item si x.2, s.name, x.1))).filterMap
      (fun x => itemLabel x.2.2) = s.items.filterMap itemLabel := by
  rw [List.filterMap_map]
  exact filterMap_zipIdx_fst s.items itemLabel

theorem labelsOf_sec (s : Section x86_64) :
    (s.items.filterMap fun
      | .kraken (.label l) => some (l, s.name)
      | _ => none).map (·.1) = s.items.filterMap itemLabel := by
  induction s.items with
  | nil => rfl
  | cons it its ih =>
    cases it with
    | kraken d => cases d <;> simp [List.filterMap_cons, itemLabel, ih]
    | _ => simp [List.filterMap_cons, itemLabel, ih]

theorem flatMap_zipIdx_fst {α γ : Type} (l : List α) (k : Nat) (F : α × Nat → List γ) (g : α → List γ)
    (h : ∀ a i, F (a, i) = g a) : (l.zipIdx k).flatMap F = l.flatMap g := by
  induction l generalizing k with
  | nil => rfl
  | cons s l ih => simp only [List.zipIdx_cons, List.flatMap_cons, h, ih]

theorem labelsIn_items (p : Program x86_64) : labelsIn (LeanX86Asm.Check.items p).zipIdx = (labelsOf p).map (·.1) := by
  have h1 : labelsIn (LeanX86Asm.Check.items p).zipIdx = (LeanX86Asm.Check.items p).filterMap (fun x => itemLabel x.2.2) := by
    unfold labelsIn
    exact filterMap_zipIdx_fst _ (fun (x : Pos × SectionName × Item x86_64) => itemLabel x.2.2)
  rw [h1]
  unfold LeanX86Asm.Check.items labelsOf
  rw [List.filterMap_flatMap, List.map_flatMap]
  exact flatMap_zipIdx_fst _ _ _ _ (fun s si => (filterMap_label_map s si).trans (labelsOf_sec s).symm)

/-- On a `CheckOk` program the label pass reports nothing, and the label
table's keys are the program's labels. -/
theorem CheckOk.labelDefs {p : Program x86_64} (h : CheckOk p) :
    (LeanX86Asm.Check.labelDefs p).2 = [] ∧
      ∀ l, (LeanX86Asm.Check.labelDefs p).1.contains l = true ↔ l ∈ (labelsOf p).map (·.1) := by
  have := labelDefs_of p (by rw [labelsIn_items]; exact h.labelsNodup)
    (fun l hl => by
      rw [labelsIn_items] at hl
      obtain ⟨h1, h2, h3, -⟩ := h.labels l hl
      exact ⟨h1, h2, h3⟩)
  rw [labelsIn_items] at this
  exact this

/-- **What is left of `CheckSpec`**: on a `CheckOk` program, the checker
accepts once its symbol and reference passes report nothing (the two
passes that read the label table's entries: sections, ranks, alignments). -/
theorem check_nil_of {p : Program x86_64} (h : CheckOk p)
    (hs : LeanX86Asm.Check.symbolErrors p (LeanX86Asm.Check.labelDefs p).1 = [])
    (hr : LeanX86Asm.Check.referenceErrors p (LeanX86Asm.Check.labelDefs p).1 = []) : p.check = [] := by
  have hl := h.labelDefs.1
  unfold LeanX86Asm.Program.check
  generalize hd : LeanX86Asm.Check.labelDefs p = d at hl hs hr
  obtain ⟨defs, errs⟩ := d
  simp only at hl hs hr ⊢
  rw [sectionErrors_nil p h.sections, itemErrors_nil p h.sections h.items, hl, hs, hr,
    fileErrors_nil p h.files, locErrors_nil p h.noLoc]
  rfl

/-! ## The emitted program's structural clauses -/

/-- The program item of an item. -/
def EItem.toItem : EItem → Item x86_64
  | .dir d => .kraken d
  | .zero n => .zero n
  | .align k => .align k

theorem EItem.lower_fst (pos : Nat) (es : List EItem) : (EItem.lower pos es).1 = es.map EItem.toItem := by
  induction es generalizing pos with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp [EItem.lower, ih, EItem.toItem]

theorem emitUnit_sections (o : Opts) (m : Mx.Unit) (alloc : Mx.Func → Assignment) :
    ∀ s ∈ (emitUnit o m alloc).asm.sections, StdSection s.name := by
  intro s hs
  simp only [emitUnit, List.mem_map] at hs
  obtain ⟨⟨k, _⟩, -, rfl⟩ := hs
  cases k <;> simp [secName, StdSection]

theorem emitUnit_files (o : Opts) (m : Mx.Unit) (alloc : Mx.Func → Assignment) :
    (emitUnit o m alloc).asm.files = [] := rfl
theorem emitUnit_mem_sections {o : Opts} {m : Mx.Unit} {alloc : Mx.Func → Assignment} {s : Section x86_64}
    (hs : s ∈ (emitUnit o m alloc).asm.sections) :
    ∃ k es, s = { name := secName k, items := (EItem.dir (.label (startLabel o k)) :: es).map EItem.toItem } ∧
      (k = .text ∧ es = (m.funcs.zipIdx.map fun (f, fi) => (f, emitFunc o fi f (alloc f))).flatMap
          (fun (_, c) => EItem.ofCode c) ∨
       k ≠ .text ∧ es = ((m.globals.filterMap fun g => g.init.map fun items => (g, items, globalKind g items)).filter
          (·.2.2 == k)).flatMap fun (g, items, _) => emitGlobal o m g items (k == .bss)) := by
  simp only [emitUnit, List.mem_map, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hs
  obtain ⟨_, ⟨⟨k, es⟩, ⟨hk, -⟩, rfl⟩, rfl⟩ := hs
  refine ⟨k, es, by simp [EItem.lower_fst], ?_⟩
  rcases hk with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨by decide, rfl⟩
  · exact .inr ⟨by decide, rfl⟩
  · exact .inr ⟨by decide, rfl⟩

theorem wordShape_addr (l : String) (x : Int64) :
    LeanX86Asm.X86.wordShape 8 (.add (.label l) (.int64 x)) = some (.abs l x.toInt) := rfl
theorem wordShape_addr_sub (l : String) (x : Int64) :
    LeanX86Asm.X86.wordShape 8 (.sub (.label l) (.int64 x)) = some (.abs l (-x.toInt)) := rfl

theorem mem_names_undef {A : List Symbol} {R : List String} {n : String} (hn : n ∈ R) :
    n ∈ (A ++ (R.eraseDups.filter (· ∉ A.map (·.name))).map
      (fun n => ({ name := n, binding := .global } : Symbol))).map (·.name) := by
  by_cases h : n ∈ A.map (·.name)
  · simp only [List.map_append, List.mem_append]; exact .inl h
  · simp only [List.map_append, List.mem_append, List.map_map]
    refine .inr ?_
    simp only [List.mem_map, List.mem_filter, Function.comp_def]
    exact ⟨n, ⟨List.mem_eraseDups.mpr hn, by simpa using h⟩, rfl⟩

/-- A name a defined object's initialiser refers to is a symbol of the
emitted program. -/
theorem emitUnit_ref_symbol {o : Opts} {m : Mx.Unit} {alloc : Mx.Func → Assignment}
    {g : Lc.Global} {items : Array CFrontend.Ast.DataItem} (hg : g ∈ m.globals) (hi : g.init = some items)
    {s : String} {off : Int} (hs : CFrontend.Ast.DataItem.addr s off ∈ items.toList) :
    refLabel o m s ∈ (emitUnit o m alloc).asm.symbols.map (·.name) := by
  simp only [emitUnit]
  apply mem_names_undef
  simp only [List.mem_append, List.mem_flatMap, List.mem_filterMap]
  refine .inr ⟨(g, items, globalKind g items), ⟨g, hg, by simp [hi]⟩, ?_⟩
  exact ⟨_, hs, rfl⟩

theorem localLabel_not_reserved (t s : String) : t ++ "." ++ s ∉ LeanX86Asm.Check.reservedNames := by
  intro h
  simp only [LeanX86Asm.Check.reservedNames, List.mem_cons, List.not_mem_nil, or_false] at h
  have := congrArg (fun x => '.' ∈ String.toList x) h
  simp at this

theorem refLabel_not_reserved {o : Opts} {m : Mx.Unit} {s : String} (hs : s ∉ LeanX86Asm.Check.reservedNames) :
    refLabel o m s ∉ LeanX86Asm.Check.reservedNames := by
  unfold refLabel symLabel
  dsimp only
  split
  · exact localLabel_not_reserved _ _
  · exact hs

theorem sum_le_of_mem {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem emitGlobal_itemOk {o : Opts} {m : Mx.Unit} {p : Program x86_64} {g : Lc.Global}
    {items : Array CFrontend.Ast.DataItem} {k : Target.Link.SecKind}
    (halign : ∃ j, g.align = 2 ^ j ∧ j ≤ 16) (hsize : g.size < 2 ^ 63)
    (hlen : (items.toList.map DataItem.size).sum < 2 ^ 63)
    (hrefs : ∀ s off, CFrontend.Ast.DataItem.addr s off ∈ items.toList →
      refLabel o m s ∈ p.symbols.map (·.name) ∧ s ∉ LeanX86Asm.Check.reservedNames) :
    ∀ e ∈ emitGlobal o m g items (k == .bss), ItemOk p (secName k) (EItem.toItem e) := by
  intro e he
  simp only [emitGlobal, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((rfl | rfl) | he) | he
  · obtain ⟨j, hj, hj16⟩ := halign
    simp only [EItem.toItem, ItemOk, hj, Nat.log2_two_pow]
    exact hj16
  · exact trivial
  · cases hk : (k == .bss)
    · rw [hk] at he
      simp only [Bool.false_eq_true, ite_false, List.mem_map] at he
      obtain ⟨d, hd, rfl⟩ := he
      have hkb : secName k ≠ .bss := by
        intro h; cases k <;> simp_all [secName]
      cases d with
      | zeros n =>
        have := sum_le_of_mem (List.mem_map_of_mem (f := DataItem.size) hd)
        simp only [DataItem.size] at this
        exact Nat.lt_of_le_of_lt this hlen
      | int w v => exact hkb
      | float32 b => exact hkb
      | float64 b => exact hkb
      | addr s off =>
        obtain ⟨hk1, hk2⟩ := hrefs s off hd
        simp only [dataItem, EItem.toItem]
        split
        · exact ⟨hkb, _, _, wordShape_addr_sub _ _, .inr hk1, refLabel_not_reserved hk2⟩
        · exact ⟨hkb, _, _, wordShape_addr _ _, .inr hk1, refLabel_not_reserved hk2⟩
    · rw [hk] at he
      simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      exact hlen
  · split at he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hsize
    · cases he

/-- Every item of the emitted program is as `CheckOk` requires, given that
the items of the functions' code are (`text`, owed: the instruction forms
and references of `Backend/X64/Seq.lean`'s sequences). -/
theorem emitUnit_items {o : Opts} {m : Mx.Unit} {alloc : Mx.Func → Assignment} (hn : NamesOk o m)
    (text : ∀ fi f, (f, fi) ∈ m.funcs.zipIdx → ∀ d ∈ emitFunc o fi f (alloc f),
      ItemOk (emitUnit o m alloc).asm .text (.kraken d)) :
    ∀ s ∈ (emitUnit o m alloc).asm.sections, ∀ it ∈ s.items, ItemOk (emitUnit o m alloc).asm s.name it := by
  intro s hs it hit
  obtain ⟨k, es, rfl, hk⟩ := emitUnit_mem_sections hs
  simp only [List.map_cons, List.mem_cons] at hit
  rcases hit with rfl | hit
  · exact trivial
  rcases hk with ⟨rfl, rfl⟩ | ⟨-, rfl⟩
  · simp only [List.mem_map, List.mem_flatMap, EItem.ofCode] at hit
    obtain ⟨e, ⟨⟨f, c⟩, hfc, he⟩, rfl⟩ := hit
    obtain ⟨⟨f', fi⟩, hf', hfc'⟩ := hfc
    simp only [Prod.mk.injEq] at hfc'
    obtain ⟨rfl, rfl⟩ := hfc'
    obtain ⟨d, hd, rfl⟩ := he
    exact text fi _ hf' d hd
  · simp only [List.mem_map, List.mem_flatMap, List.mem_filter, List.mem_filterMap] at hit
    obtain ⟨e, ⟨⟨g, items, kd⟩, ⟨⟨g', hg', hgi⟩, -⟩, he⟩, rfl⟩ := hit
    cases hi : g'.init with
    | none => rw [hi] at hgi; cases hgi
    | some its =>
      rw [hi] at hgi
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hgi
      obtain ⟨rfl, rfl, rfl⟩ := hgi
      obtain ⟨ha, hsz, hlen⟩ := hn.align g' hg'
      exact emitGlobal_itemOk ha hsz (hlen _ hi)
        (fun s off hd => ⟨emitUnit_ref_symbol hg' hi hd, hn.dataRefs g' hg' _ hi s off hd⟩) e he

/-- The clauses of `CheckOk` of the emitted program not yet proved from
`NamesOk`: the items of the functions' code (instruction forms and
references), and the label and symbol tables (validity and distinctness
of the generated names). -/
structure EmitResidual (o : Opts) (m : Mx.Unit) : Prop where
  text : ∀ fi f, (f, fi) ∈ m.funcs.zipIdx → ∀ d ∈ emitFunc o fi f (spillAll f),
    ItemOk (emitUnit o m spillAll).asm .text (.kraken d)
  labelsNodup : ((labelsOf (emitUnit o m spillAll).asm).map (·.1)).Nodup
  labels : ∀ l ∈ (labelsOf (emitUnit o m spillAll).asm).map (·.1), LeanX86Asm.Names.validName l = true ∧
    l ∉ LeanX86Asm.Check.reservedNames ∧
    l ∉ (emitUnit o m spillAll).asm.sections.map (·.name.name) ++ SectionName.standardNames ∧
    (LeanX86Asm.Names.isLocalLabel l = false →
      ∃ s ∈ (emitUnit o m spillAll).asm.symbols, s.name = l ∧ ∃ size k, s.definition = some (.atLabel size k))
  symbolsNodup : ((emitUnit o m spillAll).asm.symbols.map (·.name)).Nodup
  symbols : ∀ s ∈ (emitUnit o m spillAll).asm.symbols, SymbolOk (emitUnit o m spillAll).asm s

theorem checkOk_emitUnit {o : Opts} {m : Mx.Unit} (hn : NamesOk o m) (hr : EmitResidual o m) :
    CheckOk (emitUnit o m spillAll).asm where
  sections := emitUnit_sections o m spillAll
  files := emitUnit_files o m spillAll
  items := emitUnit_items hn hr.text
  labelsNodup := hr.labelsNodup
  labels := hr.labels
  symbolsNodup := hr.symbolsNodup
  symbols := hr.symbols

/-- **`Emit.total`**, as far as it is proved: from the checker's
specification on emission's fragment (`CheckSpec`, requested from the asm
library) and the clauses of `EmitResidual` (owed), emission succeeds on
every `Mx.Ok` unit satisfying `NamesOk` and emission's checks
(`unitChecks`, owed: at most six parameters from the source's `Bounds1`,
the return widths from the pipeline's `progExtra`, the internal calls from
the lowering, the declared external calls (`callDeclared`) from the
lowering, which gives a direct call `sigOf?` of its type, compatible with
the callee's declaration in its unit by `Typed1.calleeCompat`, and the
encoder's success on every emitted instruction). -/
theorem Emit.total (hspec : CheckSpec) {o : Opts} {m : Mx.Unit} (_hok : Mx.Unit.Ok m) (hn : NamesOk o m)
    (hr : EmitResidual o m) (hc : unitChecks m (emitUnit o m spillAll).sections = true) :
    ∃ obj, emit o m spillAll = .ok obj :=
  Emit.total_of_spec hspec (checkOk_emitUnit hn hr) hc

end VerifiedCC.Proof.Emit
