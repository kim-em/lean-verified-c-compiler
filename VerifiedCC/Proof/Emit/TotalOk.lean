/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.Total
import VerifiedCC.Proof.Emit.FrameFacts

/-!
# Towards `Emit.total`

`Emit.total` (COMPILER-ARCH.md, section 3.5): emission succeeds on every
`Mx.Ok` unit whose names and sizes are within the asm library's rules.
By `emit_ok_iff` that is the asm library's checker accepting
`(emitUnit o m al).asm`, with emission's checks (`unitChecks`), no
section label of a common symbol (`commLabelFree`) and no dynamic-stack
instruction (`Emit.NoDynForms`, the interim condition). `Program.check` is
written imperatively (hash maps, loops); its specification on emission's
fragment is `CheckSpec`, proved in Proof/Asm/CheckSpec.lean
(`checkSpec`). This file

* states, declaratively, a sufficient condition `CheckOk p` for
  `p.check = []` on the fragment of programs emission produces, read off
  the checker's code and its module documentation
  (`VerifiedAsm/Program/Check.lean`): standard sections only, `.loc`
  rows only in `.text`, each naming a file of the table at a line the
  checker accepts and followed at once by an instruction, file names
  the checker accepts, common symbols only global objects of a size
  below 2^64 and an alignment the checker accepts (a label of the name is ruled out by the
  label and symbol tables), no thread-local symbols or
  relocation modifiers, and CFI
  directives only in `.text`, of the absolute forms emission writes with
  operands in range (`CfiOk`), nested in each section (`cfiNest`: every
  procedure closed, with its remembered states restored);
* states the name and size conditions on the source unit, `NamesOk`;
* proves `Emit.total_of_spec`: given the checker's specification on the
  fragment (`CheckSpec`), `CheckOk` of the emitted program, `unitChecks`,
  `commLabelFree` and `Emit.NoDynForms` give a successful `emit` (`Emit.total'` derives
  `commLabelFree` from `NamesOk`);
* proves five of the checker's seven passes against its code, on
  `CheckOk` programs (`sectionErrors_nil`, `itemErrors_nil`,
  `fileErrors_nil`, `locErrors_nil`, `CheckOk.labelDefs`, the last also
  giving the label table's keys), so that `CheckSpec` reduces to the
  symbol and reference passes (`check_nil_of`);
* proves the clauses of `CheckOk (emitUnit o m al).asm` about
  sections, files, data items, the emitted CFI and the line rows
  (`emitUnit_items`, `funcItems_cfi`, `emitUnit_cfiNested`,
  `emitUnit_filesOk`, `textItems_loc`, `emitUnit_locs`), leaving the code's
  items and the label and symbol tables as `EmitResidual`;
* states `Emit.total` from `CheckSpec`, `NamesOk`, `EmitResidual` and
  `Emit.NoDynForms`.
-/

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Backend.X64 VerifiedCC.Compile VerifiedCC.IR
open VerifiedAsm (Item Symbol Section SectionName Program Pos)
open X86Asm (x86_64)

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
  | .kraken (.label _) | .align .. | .zero 0 | .loc .. | .cfi _ | .comment _ | .comm _ => true
  | _ => false

/-- Label `n` is defined in section `sec`, preceded in its section by an
alignment to at least `2 ^ k`, with only transparent items in between
(`k = 0` needs no alignment). -/
def AlignedAt (p : Program x86_64) (n : String) (k : Nat) : Prop :=
  k = 0 ∨ ∃ s ∈ p.sections, ∃ pre mid post j f, s.items = pre ++ [.align j f] ++ mid ++ [.kraken (.label n)] ++ post ∧
    k ≤ j ∧ ∀ it ∈ mid, Item.transparent it = true

/-- Label `e` is defined after label `n`, in the same section. -/
def LaterIn (p : Program x86_64) (n e : String) : Prop :=
  ∃ s ∈ p.sections, ∃ pre mid post, s.items = pre ++ [.kraken (.label n)] ++ mid ++ [.kraken (.label e)] ++ post

/-- The four standard sections emission uses. -/
def StdSection (s : SectionName) : Prop :=
  s = .text ∨ s = .rodata ∨ s = .data ∨ s = .bss

/-- The CFI directives emission writes, with the operands the checker
accepts (`Check.itemErrors`): the absolute forms only, a non-negative
CFA offset below `2 ^ 31`, a register save offset in `[-2 ^ 31, 2 ^ 31)`
that is a multiple of the data alignment 8, registers below `2 ^ 16`. -/
def CfiOk : VerifiedAsm.CfiDirective → Prop
  | .startproc | .endproc | .rememberState | .restoreState => True
  | .defCfaOffset o => 0 ≤ o ∧ o < 2 ^ 31
  | .offset r o => r < 2 ^ 16 ∧ -2 ^ 31 ≤ o ∧ o < 2 ^ 31 ∧ o % 8 = 0
  | .restore r => r < 2 ^ 16
  | _ => False

/-- The CFI directive of an item. -/
def itemCfi : Item x86_64 → Option VerifiedAsm.CfiDirective
  | .cfi c => some c
  | _ => none

/-- The procedure state after a CFI directive: `none` outside a
procedure, `some d` inside one with `d` remembered states not yet
restored; `none` (the outer option) when the checker reports the
directive (unbalanced, or a restore without a remember), and, stricter
than the checker, for a `.cfi_endproc` with a remembered state not
restored. -/
def cfiStep : Option Nat → VerifiedAsm.CfiDirective → Option (Option Nat)
  | none, .startproc => some (some 0)
  | some _, .startproc => none
  | some 0, .endproc => some none
  | some (_ + 1), .endproc => none
  | none, _ => none
  | some d, .rememberState => some (some (d + 1))
  | some 0, .restoreState => none
  | some (d + 1), .restoreState => some (some d)
  | some d, _ => some (some d)

/-- A section's CFI directives are nested, from the state `st`: every
directive is allowed in its state (`cfiStep`), so that each procedure
is closed with each of its remembered states restored, and the section
ends outside a procedure. -/
def cfiNest : Option Nat → List (Item x86_64) → Bool
  | st, [] => st.isNone
  | st, it :: its => match itemCfi it with
    | none => cfiNest st its
    | some c => match cfiStep st c with
      | some st' => cfiNest st' its
      | none => false

/-- The procedure state after some items (`cfiStep`, ignoring errors). -/
def cfiAfter : Option Nat → List (Item x86_64) → Option Nat
  | st, [] => st
  | st, it :: its => match itemCfi it with
    | none => cfiAfter st its
    | some c => cfiAfter ((cfiStep st c).getD st) its

theorem cfiNest_append {st : Option Nat} {pre rest : List (Item x86_64)} (h : cfiNest st (pre ++ rest) = true) :
    cfiNest (cfiAfter st pre) rest = true := by
  induction pre generalizing st with
  | nil => exact h
  | cons it pre ih =>
    simp only [List.cons_append, cfiNest] at h
    simp only [cfiAfter]
    split at h
    · exact ih h
    · split at h
      · rename_i st' hs; rw [hs]; exact ih h
      · cases h

theorem cfiAfter_append (st : Option Nat) (xs ys : List (Item x86_64)) :
    cfiAfter st (xs ++ ys) = cfiAfter (cfiAfter st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons it xs ih => simp only [List.cons_append, cfiAfter]; split <;> exact ih _

/-- What the checker requires of one item of a section named `sec`, on
emission's fragment. -/
def ItemOk (p : Program x86_64) (sec : SectionName) : Item x86_64 → Prop
  | .kraken (.instr i) =>
    sec = .text ∧ X86Asm.X86.instrIssues i = [] ∧ X86Asm.X86.instrModRefs i = [] ∧
      X86Asm.X86.instrPltRefs i = [] ∧ X86Asm.X86.instrDiffs i = [] ∧
      ∀ l ∈ X86Asm.X86.instrRefs i, VerifiedAsm.Names.isPlain l = true ∧ Known p l ∧
        l ∉ VerifiedAsm.Check.reservedNames
  | .kraken (.label _) => True
  | .kraken (.byteArray _) => sec ≠ .bss
  | .kraken (.word n e) =>
    sec ≠ .bss ∧ ∃ l a, X86Asm.X86.wordShape n e = some (.abs l a) ∧ Known p l ∧
      l ∉ VerifiedAsm.Check.reservedNames
  | .zero n => n < 2 ^ 63
  | .align k _ => k ≤ VerifiedAsm.maxLog2Align
  | .cfi c => sec = .text ∧ CfiOk c
  | .loc f l c => sec = .text ∧ 0 < f ∧ f ≤ p.files.length ∧ 0 < l ∧ l < 2 ^ 31 ∧ c < 2 ^ 32
  | .comment _ | .comm _ => False

/-- The section names a label or symbol may not take. -/
def sectionNames (p : Program x86_64) : List String :=
  p.sections.map (·.name.name) ++ SectionName.standardNames ++ [".note.GNU-stack", ".note.gnu.property"]

/-- What the checker requires of one symbol, on emission's fragment. -/
def SymbolOk (p : Program x86_64) (s : Symbol) : Prop :=
  VerifiedAsm.Names.validName s.name = true ∧ s.name ∉ VerifiedAsm.Check.reservedNames ∧
    VerifiedAsm.Names.isLocalLabel s.name = false ∧ s.name ∉ sectionNames p ∧
    (s.visibility = .default ∨ (s.visibility = .hidden ∧ s.binding = .global)) ∧ s.type ≠ .tlsObject ∧
    match s.definition with
    | none => s.binding ≠ .local
    | some (.common size align) =>
      s.binding = .global ∧ s.type = .object ∧ size < 2 ^ 64 ∧ ∃ k, align = 2 ^ k ∧ k ≤ VerifiedAsm.maxLog2Align
    | some (.atLabel size k) =>
      (∃ sec, (s.name, sec) ∈ labelsOf p ∧ (s.type = .function → sec = .text)) ∧
        k ≤ VerifiedAsm.maxLog2Align ∧ AlignedAt p s.name k ∧
        match size with
        | .bytes b => b < 2 ^ 64
        | .untilLabel e => LaterIn p s.name e

/-- **The checker's conditions on emission's fragment**: standard
sections, file names the checker accepts, every item and symbol as the
checker requires, each `.loc` followed at once by an instruction,
labels valid, distinct, not reserved, not section names, and each
non-local label a symbol defined at it, symbols distinct. -/
structure CheckOk (p : Program x86_64) : Prop where
  sections : ∀ s ∈ p.sections, StdSection s.name
  /-- Every file name is one the checker accepts (`fileNameOk`). -/
  files : ∀ f ∈ p.files, fileNameOk f = true
  items : ∀ s ∈ p.sections, ∀ it ∈ s.items, ItemOk p s.name it
  /-- Each section's CFI directives are nested (`cfiNest`): each procedure closed, its remembered states restored. -/
  cfiNested : ∀ s ∈ p.sections, cfiNest none s.items = true
  /-- Each `.loc` is followed at once by the instruction `as` attaches it to (`locsFollowed`). -/
  locs : ∀ s ∈ p.sections, locsFollowed s.items = true
  labelsNodup : ((labelsOf p).map (·.1)).Nodup
  labels : ∀ l ∈ (labelsOf p).map (·.1), VerifiedAsm.Names.validName l = true ∧
    l ∉ VerifiedAsm.Check.reservedNames ∧ l ∉ p.sections.map (·.name.name) ++ SectionName.standardNames ∧
    (VerifiedAsm.Names.isLocalLabel l = false →
      ∃ s ∈ p.symbols, s.name = l ∧ ∃ size k, s.definition = some (.atLabel size k))
  symbolsNodup : (p.symbols.map (·.name)).Nodup
  symbols : ∀ s ∈ p.symbols, SymbolOk p s

/-- Two members of a list with an injective-on-it map of distinct values
are equal when their images are. -/
theorem eq_of_nodup_map' {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: t, h, a, b, ha, hb, he => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (he ▸ List.mem_map_of_mem hb') h.1
    · exact absurd (he.symm ▸ List.mem_map_of_mem ha') h.1
    · exact eq_of_nodup_map' h.2 ha' hb' he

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
  | .vload _ _ a => addrSyms a
  | .vstore _ a src => addrSyms a ++ opndSyms src
  | .aload _ _ a | .astore _ _ a _ | .axchg _ _ a _ | .axadd _ _ _ a _ | .alock _ _ a _ => addrSyms a
  | _ => []

def termSyms : Mx.Term → List SymRef
  | .br _ _ _ b _ _ => opndSyms b
  | _ => []

/-- The label of every symbol a unit defines or refers to. -/
def unitRefs (_o : Opts) (m : Mx.Unit) : List SymRef :=
  m.funcs.map (·.name) ++ m.globals.map (·.name) ++ m.decls.map (·.name)

/-- The tail `owner.N` of a generated symbol (`Frontend.Slice.ownedTail`):
a nonempty owner of plain characters without `.`, `.`, and a nonempty
decimal number. -/
def OwnedTail (r : List Char) : Prop :=
  ∃ w c cs, r = w ++ '.' :: c :: cs ∧ w ≠ [] ∧ '.' ∉ w ∧
    (∀ x ∈ w, VerifiedAsm.Names.isPlainChar x = true) ∧ ∀ x ∈ c :: cs, x.isDigit = true

/-- The name of a string literal's object, `.str.owner.N`
(`Frontend.Slice.litName`, `OwnedTail`): its label `tag..str.owner.N` is
no other symbol's, since the part after its last `.` starts with a
digit, as no plain name does, the owner before it has no `.`, and the
part before the owner ends in `..str`, as a block-scope static's
(`StaticName`, `tag'.n`) does only for `n = str`, which is excluded. -/
def LitName (s : String) : Prop :=
  ∃ r, s.toList = '.' :: 's' :: 't' :: 'r' :: '.' :: r ∧ OwnedTail r

/-- The name of a block-scope static object, `name.owner.N`
(`Frontend.Names.blockStatic`): a part `n` of plain characters without
`.`, other than `str`, then `.` and an `OwnedTail`. In its label
`tag.n.owner.N` the part after the last `.` is nonempty and decimal, as
in a literal's, the owner before it has no `.`, and it is apart from a
literal's by the part before the owner: a literal's is `tag..str`, and
`tag'.n` is that only for `n = str`. -/
def StaticName (s : String) : Prop :=
  ∃ n r, s.toList = n ++ '.' :: r ∧ '.' ∉ n ∧ n ≠ ['s', 't', 'r'] ∧
    (∀ x ∈ n, VerifiedAsm.Names.isPlainChar x = true) ∧ OwnedTail r

/-- **Names and sizes within the asm library's rules**, beyond `Mx.Ok`:

* `tag`: the unit tag is a plain name, starting with a letter or `_`,
  that does not start with `__vcc_` (so the labels `tag.name` of
  internal symbols are plain and never section start labels);
* `plain`: every symbol name of the unit is plain, not reserved, does
  not start with `.L` or `__vcc_`, and has no `.` (C identifiers), or
  is an internal symbol's `.str.owner.N` with `N` decimal (`LitName`, a
  string literal's object, labelled `tag..str.owner.N`), or an internal
  symbol's `name.owner.N` (`StaticName`, a block-scope static object,
  labelled `tag.name.owner.N`);
* `distinct`: the unit's symbols (functions, objects, declarations) have
  distinct labels, except that a declaration may repeat a definition;
* `align`: every object the unit defines (with an initialiser) has an alignment that is a power of two of at most
  `2 ^ 16` bytes, and its size and initialiser length are below `2 ^ 63`;
* `refs`: every symbol an instruction or terminator refers to is one of
  the unit's; `dataRefs`: no initialiser refers to a reserved name
  (`_GLOBAL_OFFSET_TABLE_`).

No frame or immediate is bounded: emission loads every large offset and
every immediate through `ldImm`, which has a second form for `2 ^ 63`
(`Int64.minValue`, which Kraken's printer cannot render), so frames of
any size, `2 ^ 64` and above included (offsets taken modulo `2 ^ 64`),
emit printable code. -/
structure NamesOk (o : Opts) (m : Mx.Unit) : Prop where
  tag : VerifiedAsm.Names.isPlain o.unitTag = true ∧ (o.unitTag.front.isAlpha ∨ o.unitTag.front = '_') ∧
    ¬ o.unitTag.startsWith "__vcc_"
  plain : ∀ g ∈ unitRefs o m, (VerifiedAsm.Names.isPlain g.name = true ∧
    g.name ∉ VerifiedAsm.Check.reservedNames ∧ ¬ g.name.startsWith ".L" ∧ ¬ g.name.startsWith "__vcc_" ∧
    '.' ∉ g.name.toList) ∨ (g.internal = true ∧ LitName g.name) ∨ (g.internal = true ∧ StaticName g.name)
  distinct : ((m.funcs.map (·.name) ++ m.globals.map (·.name)).map (symLabel o)).Nodup
  align : ∀ g ∈ m.globals, ∀ items, g.init = some items → (∃ k, g.align = 2 ^ k ∧ k ≤ 16) ∧ g.size < 2 ^ 63 ∧
    (items.toList.map DataItem.size).sum < 2 ^ 63
  refs : ∀ f ∈ m.funcs, ∀ lb ∈ f.blocks,
    (∀ i ∈ lb.2.body, ∀ g ∈ instrSyms i, g ∈ unitRefs o m) ∧ ∀ g ∈ termSyms lb.2.term, g ∈ unitRefs o m
  dataRefs : ∀ g ∈ m.globals, ∀ items, g.init = some items → ∀ s off,
    LeanCFrontend.Ast.DataItem.addr s off ∈ items.toList → s ∉ VerifiedAsm.Check.reservedNames

/-! ## Totality from the specification -/

-- atom: removed by A3-ii (the `Emit.NoAtomForms` premise)
/-- **`Emit.total`, from the checker's specification**: if `CheckOk`
programs pass the checker, emission succeeds whenever its program is
`CheckOk` and the unit passes `unitChecks` and `commLabelFree` and has
no dynamic-stack instruction (`Emit.NoDynForms`) and no atomic operation
(`Emit.NoAtomForms`), the interim conditions. -/
theorem Emit.total_of_spec (hspec : CheckSpec) {o : Opts} {m : Mx.Unit} {al : Mx.Func → Assignment}
    (h : CheckOk (emitUnit o m al).asm) (hc : unitChecks m (emitUnit o m al).sections = true)
    (hl : commLabelFree o m (emitUnit o m al).sections = true) (hd : Emit.NoDynForms m) (ha : Emit.NoAtomForms m) :
    ∃ obj, emit o m al = .ok obj := by
  rw [emit_ok_iff, hspec _ h]; exact ⟨rfl, hc, hl, emitUnit_defNames o m al h.symbolsNodup, hd, ha⟩

/-! ## Parts of the specification, against the checker's code -/

theorem fileErrors_nil (p : Program x86_64) (h : ∀ f ∈ p.files, fileNameOk f = true) :
    VerifiedAsm.Check.fileErrors p = [] := by
  unfold VerifiedAsm.Check.fileErrors
  refine List.filterMap_eq_nil_iff.mpr fun ⟨f, i⟩ hf => ?_
  have := h f (List.fst_mem_of_mem_zipIdx hf)
  simp only [fileNameOk, Bool.and_eq_true, Bool.not_eq_true'] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  have h3' : '\x00' ∉ f.toList := by simpa using h3
  simp [h1, h2, h3']

/-- A loop in `Id` whose body leaves its state unchanged returns it. -/
theorem forIn_id_fix {α β : Type} (l : List α) (b : β) (f : α → β → Id (ForInStep β))
    (h : ∀ a ∈ l, f a b = .yield b) : forIn l b f = b := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, h a (by simp)]
    exact ih (fun a' ha' => h a' (by simp [ha']))
/-- Standard sections only: no section errors. -/
theorem sectionErrors_nil (p : Program x86_64) (h : ∀ s ∈ p.sections, StdSection s.name) :
    VerifiedAsm.Check.sectionErrors p = [] := by
  unfold VerifiedAsm.Check.sectionErrors
  simp only [Id.run]
  rw [forIn_id_fix]
  · rfl
  · intro a ha
    obtain ⟨s, i⟩ := a
    have := h s (List.fst_mem_of_mem_zipIdx ha)
    rcases this with h1 | h1 | h1 | h1 <;> (obtain ⟨n, its⟩ := s; simp at h1; subst h1; rfl)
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

theorem id_pure {α : Type} (a : α) : (pure a : Id α) = a := rfl
theorem id_bind {α β : Type} (x : Id α) (f : α → Id β) : x >>= f = f x := rfl

theorem id_bind_of {β γ : Type} {X : Id β} {k : β → Id γ} {c : γ} (Q : β → Prop) (hX : Q X)
    (hk : ∀ b, Q b → k b = c) : (X >>= k) = c := hk _ hX
/-- Standard sections and items as `CheckOk` requires: no item errors. -/
theorem itemErrors_nil (p : Program x86_64) (hs : ∀ s ∈ p.sections, StdSection s.name)
    (h : ∀ s ∈ p.sections, ∀ it ∈ s.items, ItemOk p s.name it)
    (hc : ∀ s ∈ p.sections, cfiNest none s.items = true) : VerifiedAsm.Check.itemErrors p = [] := by
  unfold VerifiedAsm.Check.itemErrors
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
    refine id_bind_of (fun (r : Array VerifiedAsm.CheckError × Option Nat × Nat × VerifiedAsm.Cfi.State) =>
      r.1 = #[] ∧ r.2.1 = none) ?_ ?_
    · refine forIn_id_inv' (fun (pre : List (Item x86_64 × Nat))
          (b : Array VerifiedAsm.CheckError × Option Nat × Nat × VerifiedAsm.Cfi.State) =>
          b.1 = #[] ∧ b.2.1.map (fun _ => b.2.2.1) = cfiAfter none (pre.map (·.1)))
        (fun (r : Array VerifiedAsm.CheckError × Option Nat × Nat × VerifiedAsm.Cfi.State) =>
          r.1 = #[] ∧ r.2.1 = none) ?_ ?_ ?_
      · exact ⟨rfl, rfl⟩
      · intro pre a suf b hl hb
        obtain ⟨hb1, hb2⟩ := hb
        obtain ⟨it, ii⟩ := a
        obtain ⟨e, o, d, cfa⟩ := b
        simp only at hb1 hb2
        subst hb1
        have hit : ItemOk p s.name it := h s hm it (List.fst_mem_of_mem_zipIdx (by rw [hl]; simp : (it, ii) ∈ s.items.zipIdx))
        have hn : cfiNest (o.map fun _ => d) (it :: suf.map (·.1)) = true := by
          have h0 := hc s hm
          rw [← List.zipIdx_map_fst 0 s.items, hl, List.map_append, List.map_cons] at h0
          rw [hb2]; exact cfiNest_append h0
        simp only [List.map_append, List.map_cons, List.map_nil, cfiAfter_append, ← hb2]
        obtain ⟨name, items⟩ := s
        simp only at hit hstd ⊢
        cases it with
        | loc f l c =>
          obtain ⟨htext, hf0, hfl, hl0, hl, hc⟩ := hit
          subst htext
          have e1 : (f == 0 || decide (f > p.files.length)) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
          have e2 : (l == 0 || decide (l ≥ 2 ^ 31) || decide (c ≥ 2 ^ 32)) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
          simp [SectionName.isNobits, SectionName.isCode, SectionName.flags, cfiAfter, itemCfi, e1, e2]
          exact ⟨_, _, _, ⟨_, rfl⟩, rfl, rfl⟩
        | comment => exact hit.elim
        | comm => exact hit.elim
        | cfi c =>
          obtain ⟨rfl, hc'⟩ := hit
          cases c with
          | startproc | rememberState =>
            cases o <;> simp [cfiNest, itemCfi, cfiStep, cfiAfter, SectionName.isNobits, SectionName.isCode,
              SectionName.flags, x86_64, VerifiedAsm.CfiDirective.isRelative, id_pure, id_bind] at hn ⊢ <;>
              first | exact ⟨_, _, _, ⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl⟩ | exact ⟨_, _, rfl⟩
          | restoreState | endproc =>
            cases o <;> (try cases d) <;> simp [cfiNest, itemCfi, cfiStep, cfiAfter, SectionName.isNobits,
              SectionName.isCode, SectionName.flags, x86_64, VerifiedAsm.CfiDirective.isRelative, id_pure, id_bind] at hn ⊢ <;>
              first | exact ⟨_, _, _, ⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl⟩ | exact ⟨_, _, rfl⟩
          | defCfaOffset q =>
            have f1 : ¬ (q < -2147483648 ∨ 2147483648 ≤ q) := by simp only [CfiOk] at hc'; omega
            have f2 : ¬ q < 0 := by simp only [CfiOk] at hc'; omega
            cases o <;> simp [cfiNest, itemCfi, cfiStep, cfiAfter, SectionName.isNobits, SectionName.isCode,
              SectionName.flags, x86_64, VerifiedAsm.CfiDirective.isRelative, id_pure, id_bind, f1, f2] at hn ⊢ <;>
              first | exact ⟨_, _, _, ⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl⟩ | exact ⟨_, _, rfl⟩
          | offset r q =>
            have f0 : ¬ 65536 ≤ r := by simp only [CfiOk] at hc'; omega
            have f1 : ¬ (q < -2147483648 ∨ 2147483648 ≤ q) := by simp only [CfiOk] at hc'; omega
            have f2 : q % 8 = 0 := by simp only [CfiOk] at hc'; omega
            cases o <;> simp [cfiNest, itemCfi, cfiStep, cfiAfter, SectionName.isNobits, SectionName.isCode,
              SectionName.flags, x86_64, VerifiedAsm.CfiDirective.isRelative, id_pure, id_bind, f0, f1, f2] at hn ⊢ <;>
              first | exact ⟨_, _, _, ⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl⟩ | exact ⟨_, _, rfl⟩
          | restore r =>
            have f0 : ¬ 65536 ≤ r := by simp only [CfiOk] at hc'; omega
            cases o <;> simp [cfiNest, itemCfi, cfiStep, cfiAfter, SectionName.isNobits, SectionName.isCode,
              SectionName.flags, x86_64, VerifiedAsm.CfiDirective.isRelative, id_pure, id_bind, f0] at hn ⊢ <;>
              first | exact ⟨_, _, _, ⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl⟩ | exact ⟨_, _, rfl⟩
          | _ => exact hc'.elim
        | zero n =>
          have : ¬ n ≥ 2 ^ 63 := Nat.not_le.mpr hit
          rcases hstd with rfl | rfl | rfl | rfl <;> simp [this, SectionName.isNobits, SectionName.flags, cfiAfter, itemCfi] <;>
            exact ⟨_, _, _, ⟨_, rfl⟩, rfl, rfl⟩
        | align k _ =>
          have : ¬ k > VerifiedAsm.maxLog2Align := Nat.not_lt.mpr hit
          rcases hstd with rfl | rfl | rfl | rfl <;> simp [this, SectionName.isNobits, SectionName.flags, cfiAfter, itemCfi] <;>
            exact ⟨_, _, _, ⟨_, rfl⟩, rfl, rfl⟩
        | kraken d =>
          cases d with
          | instr i' =>
            obtain ⟨htext, hiss, -⟩ := hit
            subst htext
            simp [SectionName.isNobits, SectionName.isCode, SectionName.flags, hiss, cfiAfter, itemCfi]
            exact ⟨_, _, _, ⟨_, rfl⟩, rfl, rfl⟩
          | label l =>
            rcases hstd with rfl | rfl | rfl | rfl <;>
              simp [SectionName.isNobits, SectionName.flags, cfiAfter, itemCfi] <;>
              exact ⟨_, _, _, ⟨_, rfl⟩, rfl, rfl⟩
          | byteArray b =>
            rcases hstd with rfl | rfl | rfl | rfl
            · exact ⟨_, rfl, rfl, rfl⟩
            · exact ⟨_, rfl, rfl, rfl⟩
            · exact ⟨_, rfl, rfl, rfl⟩
            · exact absurd rfl (hit : SectionName.bss ≠ SectionName.bss)
          | word n e =>
            rcases hstd with rfl | rfl | rfl | rfl
            · exact ⟨_, rfl, rfl, rfl⟩
            · exact ⟨_, rfl, rfl, rfl⟩
            · exact ⟨_, rfl, rfl, rfl⟩
            · exact absurd rfl hit.1
      · rintro ⟨e, o, d, cfa⟩ ⟨hb1, hb2⟩
        refine ⟨hb1, ?_⟩
        have h0 := hc s hm
        rw [← List.zipIdx_map_fst 0 s.items] at h0
        have h1 := cfiNest_append (rest := []) (by simpa using h0)
        simp only [show (fun x : Item x86_64 × Nat => x.fst) = Prod.fst from rfl, List.zipIdx_map_fst] at hb2
        rw [← hb2] at h1
        cases o <;> simp_all [cfiNest]
    · rintro ⟨e, o, d, cfa⟩ ⟨hb1, hb2⟩
      simp only at hb1 hb2
      subst hb1 hb2
      rfl

/-- Each `.loc` followed at once by an instruction, and every
instruction in `.text`: no location errors. -/
theorem locErrors_nil (p : Program x86_64)
    (hl : locsFollowed ((VerifiedAsm.Check.items p).map (·.2.2)) = true)
    (hi : ∀ x ∈ VerifiedAsm.Check.items p, isInstr x.2.2 = true → x.2.1 = .text) :
    VerifiedAsm.Check.locErrors p = [] := by
  have hnext : ∀ pre x y suf, VerifiedAsm.Check.items p = pre ++ x :: y :: suf → isLoc x.2.2 = true →
      isInstr y.2.2 = true := by
    intro pre x y suf he hx
    rw [he] at hl
    simp only [List.map_append, List.map_cons] at hl
    exact locsFollowed_next hl hx
  have hlast : ∀ pre x, VerifiedAsm.Check.items p = pre ++ [x] → isLoc x.2.2 = false := by
    intro pre x he
    rw [he] at hl
    simp only [List.map_append, List.map_cons, List.map_nil] at hl
    exact locsFollowed_last hl
  unfold VerifiedAsm.Check.locErrors
  simp only [Id.run]
  refine id_bind_of (fun (b : Array VerifiedAsm.CheckError × Option Pos) => b.1 = #[] ∧ b.2 = none) ?_ ?_
  · refine forIn_id_inv' (fun pre (b : Array VerifiedAsm.CheckError × Option Pos) => b.1 = #[] ∧
        (b.2.isSome = true → ∃ pre' x, pre = pre' ++ [x] ∧ isLoc x.2.2 = true))
      (fun (b : Array VerifiedAsm.CheckError × Option Pos) => b.1 = #[] ∧ b.2 = none) ⟨rfl, by simp⟩ ?_ ?_
    · intro pre a suf b hsplit hb
      obtain ⟨e, pend⟩ := b
      obtain ⟨hb1, hb2⟩ := hb
      simp only at hb1 hb2
      subst hb1
      have hpend : pend.isSome = true → isInstr a.2.2 = true := fun h => by
        obtain ⟨pre', x, rfl, hx⟩ := hb2 h
        exact hnext pre' x a suf (by rw [hsplit]; simp) hx
      obtain ⟨pos, sec, it⟩ := a
      cases it with
      | loc f l c =>
        cases pend with
        | some lp => exact absurd (hpend rfl) (by simp [isInstr])
        | none => exact ⟨_, rfl, rfl, fun _ => ⟨pre, _, rfl, rfl⟩⟩
      | kraken d =>
        cases d with
        | instr i =>
          have hsec : sec = .text := hi (pos, sec, .kraken (.instr i)) (by rw [hsplit]; simp) rfl
          subst hsec
          cases pend with
          | some lp => exact ⟨_, rfl, rfl, by simp⟩
          | none => exact ⟨_, rfl, rfl, by simp⟩
        | _ =>
          cases pend with
          | some lp => exact absurd (hpend rfl) (by simp [isInstr])
          | none => exact ⟨_, rfl, rfl, by simp⟩
      | _ =>
        cases pend with
        | some lp => exact absurd (hpend rfl) (by simp [isInstr])
        | none => exact ⟨_, rfl, rfl, by simp⟩
    · rintro ⟨e, pend⟩ ⟨hb1, hb2⟩
      refine ⟨hb1, ?_⟩
      cases pend with
      | none => rfl
      | some lp =>
        obtain ⟨pre', x, hpx, hx⟩ := hb2 rfl
        have := hlast pre' x hpx
        simp_all
  · rintro ⟨e, pend⟩ ⟨he, hp⟩
    simp only at he hp
    subst he hp
    rfl

/-- `CheckOk`'s `.loc` clauses, over the checker's list of all the
program's items: each `.loc` followed at once by an instruction, and
every instruction in `.text`. -/
theorem CheckOk.locsAll {p : Program x86_64} (h : CheckOk p) :
    locsFollowed ((VerifiedAsm.Check.items p).map (·.2.2)) = true ∧
      ∀ x ∈ VerifiedAsm.Check.items p, isInstr x.2.2 = true → x.2.1 = .text := by
  refine ⟨?_, ?_⟩
  · have : (VerifiedAsm.Check.items p).map (·.2.2) = p.sections.zipIdx.flatMap fun x => x.1.items := by
      simp only [VerifiedAsm.Check.items, List.map_flatMap, List.map_map]
      congr 1; funext x
      rw [← List.zipIdx_map_fst 0 x.1.items]
      simp [Function.comp_def]
    rw [this]
    exact locsFollowed_flatMap _ _ fun x hx => h.locs x.1 (List.fst_mem_of_mem_zipIdx hx)
  · intro x hx hi
    simp only [VerifiedAsm.Check.items, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨⟨s, si⟩, hs, ⟨it, ii⟩, hit, rfl⟩ := hx
    simp only at hi ⊢
    have hok := h.items s (List.fst_mem_of_mem_zipIdx hs) _ (List.fst_mem_of_mem_zipIdx hit)
    cases it with
    | kraken d => cases d with
      | instr i => exact hok.1
      | _ => cases hi
    | _ => cases hi

/-- The label an item defines. -/
def itemLabel : Item x86_64 → Option String
  | .kraken (.label l) => some l
  | _ => none

/-- The labels the items of a list define. -/
def labelsIn (xs : List ((VerifiedAsm.Pos × SectionName × Item x86_64) × Nat)) : List String :=
  xs.filterMap fun x => itemLabel x.1.2.2

/-- The label pass, on labels that are distinct, valid, not reserved and no
section's name: no errors, and the table's keys are the labels. -/
theorem labelDefs_of (p : Program x86_64) (hnd : (labelsIn (VerifiedAsm.Check.items p).zipIdx).Nodup)
    (hok : ∀ l ∈ labelsIn (VerifiedAsm.Check.items p).zipIdx, VerifiedAsm.Names.validName l = true ∧ l ∉ VerifiedAsm.Check.reservedNames ∧
      l ∉ p.sections.map (·.name.name) ++ SectionName.standardNames) :
    (VerifiedAsm.Check.labelDefs p).2 = [] ∧
      ∀ l, (VerifiedAsm.Check.labelDefs p).1.contains l = true ↔ l ∈ labelsIn (VerifiedAsm.Check.items p).zipIdx := by
  unfold VerifiedAsm.Check.labelDefs
  change (forIn (m := Id) (VerifiedAsm.Check.items p).zipIdx
    (((∅ : Std.HashMap String VerifiedAsm.Check.LabelDef), (#[] : Array VerifiedAsm.CheckError), (0 : Nat), (none : Option Nat))) _).2.1.toList = [] ∧
    ∀ l, (forIn (m := Id) (VerifiedAsm.Check.items p).zipIdx
    (((∅ : Std.HashMap String VerifiedAsm.Check.LabelDef), (#[] : Array VerifiedAsm.CheckError), (0 : Nat), (none : Option Nat))) _).1.contains l = true ↔ _
  refine forIn_id_inv' (fun pre (st : Std.HashMap String VerifiedAsm.Check.LabelDef × Array VerifiedAsm.CheckError × Nat × Option Nat) =>
      st.2.1 = #[] ∧ ∀ l, st.1.contains l = true ↔ l ∈ labelsIn pre)
    (fun r => r.2.1.toList = [] ∧ ∀ l, r.1.contains l = true ↔ l ∈ labelsIn (VerifiedAsm.Check.items p).zipIdx)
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
      have hmem : l ∈ labelsIn (VerifiedAsm.Check.items p).zipIdx := by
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
      have hr' : VerifiedAsm.Check.reservedNames.contains l = false := by
        cases h : VerifiedAsm.Check.reservedNames.contains l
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
    (s.items.zipIdx.map (fun (x : Item x86_64 × Nat) => (VerifiedAsm.Pos.item si x.2, s.name, x.1))).filterMap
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

theorem labelsIn_items (p : Program x86_64) : labelsIn (VerifiedAsm.Check.items p).zipIdx = (labelsOf p).map (·.1) := by
  have h1 : labelsIn (VerifiedAsm.Check.items p).zipIdx = (VerifiedAsm.Check.items p).filterMap (fun x => itemLabel x.2.2) := by
    unfold labelsIn
    exact filterMap_zipIdx_fst _ (fun (x : Pos × SectionName × Item x86_64) => itemLabel x.2.2)
  rw [h1]
  unfold VerifiedAsm.Check.items labelsOf
  rw [List.filterMap_flatMap, List.map_flatMap]
  exact flatMap_zipIdx_fst _ _ _ _ (fun s si => (filterMap_label_map s si).trans (labelsOf_sec s).symm)

/-- On a `CheckOk` program the label pass reports nothing, and the label
table's keys are the program's labels. -/
theorem CheckOk.labelDefs {p : Program x86_64} (h : CheckOk p) :
    (VerifiedAsm.Check.labelDefs p).2 = [] ∧
      ∀ l, (VerifiedAsm.Check.labelDefs p).1.contains l = true ↔ l ∈ (labelsOf p).map (·.1) := by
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
    (hs : VerifiedAsm.Check.symbolErrors p (VerifiedAsm.Check.labelDefs p).1 = [])
    (hr : VerifiedAsm.Check.referenceErrors p (VerifiedAsm.Check.labelDefs p).1 = []) : p.check = [] := by
  have hl := h.labelDefs.1
  unfold VerifiedAsm.Program.check
  generalize hd : VerifiedAsm.Check.labelDefs p = d at hl hs hr
  obtain ⟨defs, errs⟩ := d
  simp only at hl hs hr ⊢
  rw [sectionErrors_nil p h.sections, itemErrors_nil p h.sections h.items h.cfiNested, hl, hs, hr,
    fileErrors_nil p h.files, locErrors_nil p h.locsAll.1 h.locsAll.2]
  rfl

/-! ## The emitted program's structural clauses -/

/-- The program item of an item. -/
def EItem.toItem : EItem → Item x86_64
  | .dir d => .kraken d
  | .zero n => .zero n
  | .align k => .align k .explicit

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
    (emitUnit o m alloc).asm.files = if o.debugLines then filesOf (lineTbl o m) (textItems o m alloc) else [] := rfl

/-- **The file table's names are ones the checker accepts.** -/
theorem emitUnit_filesOk (o : Opts) (m : Mx.Unit) (alloc : Mx.Func → Assignment) :
    ∀ f ∈ (emitUnit o m alloc).asm.files, fileNameOk f = true := by
  rw [emitUnit_files]
  intro f hf
  by_cases hlin : o.debugLines = true
  case neg => simp [hlin] at hf
  simp only [hlin, if_true, filesOf, List.mem_append, lineTbl] at hf
  rcases hf with hf | hf
  · exact (List.mem_filter.mp hf).2
  · split at hf
    · simp only [List.mem_singleton] at hf; subst hf; exact fileNameOk_placeholder
    · cases hf

/-- **The rows are ones the checker accepts**: each `.loc` of the
`.text` items names a file of the table (which has entries only when the
unit asks for rows), at a line it accepts, column 0. -/
theorem textItems_loc {o : Opts} {m : Mx.Unit} {alloc : Mx.Func → Assignment} {f l c : Nat}
    (h : Item.loc f l c ∈ textItems o m alloc) :
    0 < f ∧ f ≤ (if o.debugLines then filesOf (lineTbl o m) (textItems o m alloc) else []).length ∧
      0 < l ∧ l < 2 ^ 31 ∧ c = 0 := by
  have hrow : (RowOk (lineTbl o m).length (f, l) ∧ c = 0) ∧ o.debugLines = true := by
    have h' := h
    unfold textItems at h'
    simp only [List.mem_cons, reduceCtorEq, false_or, List.mem_flatMap] at h'
    obtain ⟨⟨fn, fi⟩, -, hm⟩ := h'
    split at hm
    next hlin =>
      refine ⟨?_, hlin⟩
      simp only [funcLines] at hm
      refine locate_rows (RowOk (lineTbl o m).length) _ ?_ none _ _ (fun _ h => nomatch h) ?_
        (funcItems_noLoc _ _ _ _ _) f l c hm
      · cases fn.declPos with
        | none => simp [RowOk, placeholderLine]
        | some q => exact rowOf_ok _ _ _
      · intro r hr
        simp only [List.mem_map] at hr
        obtain ⟨q, -, hq⟩ := hr
        cases q with
        | none => cases hq
        | some q => simp only [Option.map_some, Option.some.injEq] at hq; subst hq; exact rowOf_ok _ _ _
    · exact absurd (funcItems_noLoc _ _ _ _ _ _ hm) (by simp [isLoc])
  obtain ⟨⟨⟨h0, hle, hl0, hl⟩, rfl⟩, hlin⟩ := hrow
  refine ⟨h0, ?_, hl0, hl, rfl⟩
  simp only at hle h0 hl0 hl
  simp only [hlin, if_true, filesOf, List.length_append]
  by_cases hf : f = (lineTbl o m).length + 1
  · have : (textItems o m alloc).any (isPlaceholderLoc (lineTbl o m).length) = true :=
      List.any_eq_true.mpr ⟨_, h, by simp [isPlaceholderLoc, hf]⟩
    rw [this]; simp; omega
  · omega

/-- **No row of the `.text` items is left pending.** -/
theorem textItems_locsFollowed (o : Opts) (m : Mx.Unit) (alloc : Mx.Func → Assignment) :
    locsFollowed (textItems o m alloc) = true := by
  unfold textItems
  rw [locsFollowed_cons]
  simp only [isLoc, Bool.not_false, Bool.true_or, Bool.true_and]
  refine locsFollowed_flatMap _ _ fun x _ => ?_
  split
  · exact locsFollowed_locate _ _ _ _ (funcItems_noLoc _ _ _ _ _)
  · exact locsFollowed_of_noLoc (funcItems_noLoc _ _ _ _ _)

theorem emitUnit_mem_sections {o : Opts} {m : Mx.Unit} {alloc : Mx.Func → Assignment} {s : Section x86_64}
    (hs : s ∈ (emitUnit o m alloc).asm.sections) :
    ∃ k es, s.name = secName k ∧
      (k = .text ∧ s.items = textItems o m alloc ∨
       k ≠ .text ∧ s.items = (EItem.dir (.label (startLabel o k)) :: es).map EItem.toItem ∧
        es = ((m.globals.filterMap fun g => (stored g).map fun items => (g, items, globalKind g items)).filter
          (·.2.2 == k)).flatMap fun (g, items, _) => emitGlobal o m g items (k == .bss)) := by
  simp only [emitUnit, List.mem_map, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hs
  obtain ⟨_, ⟨⟨k, es⟩, ⟨hk, -⟩, rfl⟩, rfl⟩ := hs
  refine ⟨k, es, rfl, ?_⟩
  rcases hk with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  · exact .inl ⟨rfl, by simp⟩
  · exact .inr ⟨by decide, by simp [EItem.lower_fst], rfl⟩
  · exact .inr ⟨by decide, by simp [EItem.lower_fst], rfl⟩
  · exact .inr ⟨by decide, by simp [EItem.lower_fst], rfl⟩

theorem wordShape_addr (l : String) (x : Int64) :
    X86Asm.X86.wordShape 8 (.add (.label l) (.int64 x)) = some (.abs l x.toInt) := rfl
theorem wordShape_addr_sub (l : String) (x : Int64) :
    X86Asm.X86.wordShape 8 (.sub (.label l) (.int64 x)) = some (.abs l (-x.toInt)) := rfl

theorem mem_names_undef {A : List Symbol} {R : List String} {v : String → VerifiedAsm.Visibility} {n : String}
    (hn : n ∈ R) :
    n ∈ (A ++ (R.eraseDups.filter (· ∉ A.map (·.name))).map
      (fun n => ({ name := n, binding := .global, visibility := v n } : Symbol))).map (·.name) := by
  by_cases h : n ∈ A.map (·.name)
  · simp only [List.map_append, List.mem_append]; exact .inl h
  · simp only [List.map_append, List.mem_append, List.map_map]
    refine .inr ?_
    simp only [List.mem_map, List.mem_filter, Function.comp_def]
    exact ⟨n, ⟨List.mem_eraseDups.mpr hn, by simpa using h⟩, rfl⟩

/-- A name a stored object's (`stored`) initialiser refers to is a symbol of the
emitted program. -/
theorem emitUnit_ref_symbol {o : Opts} {m : Mx.Unit} {alloc : Mx.Func → Assignment}
    {g : Lc.Global} {items : Array LeanCFrontend.Ast.DataItem} (hg : g ∈ m.globals) (hi : stored g = some items)
    {s : String} {off : Int} (hs : LeanCFrontend.Ast.DataItem.addr s off ∈ items.toList) :
    refLabel o m s ∈ (emitUnit o m alloc).asm.symbols.map (·.name) := by
  simp only [emitUnit]
  apply mem_names_undef
  simp only [List.mem_append, List.mem_flatMap, List.mem_filterMap]
  refine .inr ⟨(g, items, globalKind g items), ⟨g, hg, by simp [hi]⟩, ?_⟩
  exact ⟨_, hs, rfl⟩

theorem localLabel_not_reserved (t s : String) : t ++ "." ++ s ∉ VerifiedAsm.Check.reservedNames := by
  intro h
  simp only [VerifiedAsm.Check.reservedNames, List.mem_cons, List.not_mem_nil, or_false] at h
  have := congrArg (fun x => '.' ∈ String.toList x) h
  simp at this

theorem refLabel_not_reserved {o : Opts} {m : Mx.Unit} {s : String} (hs : s ∉ VerifiedAsm.Check.reservedNames) :
    refLabel o m s ∉ VerifiedAsm.Check.reservedNames := by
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
    {items : Array LeanCFrontend.Ast.DataItem} {k : Target.Link.SecKind}
    (halign : ∃ j, g.align = 2 ^ j ∧ j ≤ 16) (hsize : g.size < 2 ^ 63)
    (hlen : (items.toList.map DataItem.size).sum < 2 ^ 63)
    (hrefs : ∀ s off, LeanCFrontend.Ast.DataItem.addr s off ∈ items.toList →
      refLabel o m s ∈ p.symbols.map (·.name) ∧ s ∉ VerifiedAsm.Check.reservedNames) :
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
      | float80 b => exact hkb
      | float128 b => exact hkb
      | labelAddr f l =>
        have := sum_le_of_mem (List.mem_map_of_mem (f := DataItem.size) hd)
        simp only [DataItem.size] at this
        exact Nat.lt_of_le_of_lt this hlen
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

/-! ### The emitted CFI -/

/-- The checker's procedure state after some items (`cfiStep`), or `none`
if one of their CFI directives is not allowed in its state. -/
def cfiRun : Option Nat → List (Item x86_64) → Option (Option Nat)
  | st, [] => some st
  | st, it :: its => match itemCfi it with
    | none => cfiRun st its
    | some c => (cfiStep st c).bind (cfiRun · its)

theorem cfiRun_append (st : Option Nat) (xs ys : List (Item x86_64)) :
    cfiRun st (xs ++ ys) = (cfiRun st xs).bind (cfiRun · ys) := by
  induction xs generalizing st with
  | nil => rfl
  | cons it xs ih =>
    simp only [List.cons_append, cfiRun]
    split
    · exact ih st
    · cases cfiStep st _ <;> simp [ih]

/-- The procedure state passes over `.loc` rows. -/
theorem cfiRun_eraseLocs (st : Option Nat) (xs : List (Item x86_64)) : cfiRun st xs = cfiRun st (eraseLocs xs) := by
  induction xs generalizing st with
  | nil => rfl
  | cons it xs ih =>
    rw [eraseLocs_cons]
    cases it <;> simp only [isLoc, ite_true, ite_false, Bool.false_eq_true] <;> simp only [cfiRun, itemCfi] <;>
      first | exact ih st | simp only [ih]

theorem cfiNest_of_run {st : Option Nat} {xs : List (Item x86_64)} (h : cfiRun st xs = some none) :
    cfiNest st xs = true := by
  induction xs generalizing st with
  | nil => simp only [cfiRun, Option.some.injEq] at h; subst h; rfl
  | cons it xs ih =>
    simp only [cfiRun] at h
    simp only [cfiNest]
    split
    · rename_i hc; simp only [hc] at h; exact ih h
    · rename_i c hc
      simp only [hc] at h
      cases hs : cfiStep st c with
      | none => rw [hs] at h; cases h
      | some st' => rw [hs] at h; exact ih h

/-- A CFI directive that leaves the procedure state as it is, inside a
procedure. -/
def CfiDirective.neutral : VerifiedAsm.CfiDirective → Prop
  | .startproc | .endproc | .rememberState | .restoreState => False
  | _ => True

theorem cfiRun_neutral {d : Nat} {xs : List (Item x86_64)}
    (h : ∀ it ∈ xs, ∀ c, itemCfi it = some c → CfiDirective.neutral c) : cfiRun (some d) xs = some (some d) := by
  induction xs with
  | nil => rfl
  | cons it xs ih =>
    simp only [cfiRun]
    have ih' := ih (fun it' h' => h it' (List.mem_cons_of_mem _ h'))
    split
    · exact ih'
    · rename_i c hc
      have hn := h it List.mem_cons_self c hc
      cases c <;> simp_all [CfiDirective.neutral, cfiStep]

theorem cfiRun_kraken {st : Option Nat} {xs : List (Item x86_64)} (h : ∀ it ∈ xs, itemCfi it = none) :
    cfiRun st xs = some st := by
  induction xs with
  | nil => rfl
  | cons it xs ih =>
    simp only [cfiRun, h it List.mem_cons_self]
    exact ih (fun it' h' => h it' (List.mem_cons_of_mem _ h'))

theorem cfiRun_flatMap {α : Type} (l : List α) (F : α → List (Item x86_64))
    (h : ∀ x ∈ l, cfiRun none (F x) = some none) : cfiRun none (l.flatMap F) = some none := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, cfiRun_append, h x List.mem_cons_self]
    exact ih (fun x' h' => h x' (List.mem_cons_of_mem _ h'))

theorem mem_krItems {it : Item x86_64} {c : Code} (h : it ∈ krItems c) : ∃ d ∈ c, it = .kraken d := by
  simp only [krItems, List.mem_map] at h
  obtain ⟨d, hd, rfl⟩ := h
  exact ⟨d, hd, rfl⟩

theorem growCfi_mem (n cur : Nat) (it : Item x86_64) (h : it ∈ growCfi cur n) :
    (∃ d, it = .kraken d) ∨ ∃ x : Nat, x ≤ cur + n ∧ it = .cfi (.defCfaOffset x) := by
  induction n using Nat.strongRecOn generalizing cur with
  | _ n ih =>
  rw [growCfi] at h
  split at h
  · split at h
    · cases h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h
      · exact .inl ⟨_, h⟩
      · exact .inr ⟨cur + n, Nat.le_refl _, h⟩
      · exact .inl ⟨_, h⟩
  · simp only [List.cons_append, List.mem_cons, List.nil_append] at h
    rcases h with h | h | h | h
    · exact .inl ⟨_, h⟩
    · exact .inr ⟨cur + guardSize, by omega, h⟩
    · exact .inl ⟨_, h⟩
    · rcases ih (n - guardSize) (by unfold guardSize at *; omega) (cur + guardSize) h with h | ⟨x, hx, h⟩
      · exact .inl h
      · exact .inr ⟨x, by omega, h⟩

theorem shrinkCfi_mem (n cur : Nat) (hn : n ≤ cur) (it : Item x86_64) (h : it ∈ shrinkCfi cur n) :
    (∃ d, it = .kraken d) ∨ ∃ x : Int, 0 ≤ x ∧ x ≤ cur ∧ it = .cfi (.defCfaOffset x) := by
  induction n using Nat.strongRecOn generalizing cur with
  | _ n ih =>
  rw [shrinkCfi] at h
  split at h
  · split at h
    · cases h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact .inl ⟨_, h⟩
      · exact .inr ⟨_, by omega, by omega, h⟩
  · simp only [List.mem_cons] at h
    rcases h with h | h | h
    · exact .inl ⟨_, h⟩
    · exact .inr ⟨_, by unfold shrinkMax at *; omega, by omega, h⟩
    · rcases ih (n - shrinkMax) (by unfold shrinkMax at *; omega) (cur - shrinkMax) (by omega) h with h | ⟨x, hx0, hx, h⟩
      · exact .inl h
      · exact .inr ⟨x, hx0, by omega, h⟩

theorem withEpilogues_mem (E : Code) (A : List (Item x86_64)) (code : Code) {it : Item x86_64}
    (h : it ∈ withEpilogues E A code) : it ∈ A ∨ ∃ d, it = .kraken d := by
  match code with
  | [] => simp [withEpilogues] at h
  | d :: ds =>
    rw [withEpilogues] at h
    split at h
    · rename_i hE
      have hpos : 0 < E.length := List.length_pos_iff.mpr hE.1
      rcases List.mem_append.mp h with h | h
      · exact .inl h
      · exact withEpilogues_mem E A _ h
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr ⟨d, rfl⟩
      · exact withEpilogues_mem E A ds h
termination_by code.length
decreasing_by all_goals simp only [List.length_drop, List.length_cons]; omega

theorem cfiRun_withEpilogues (E : Code) (A : List (Item x86_64)) (hA : cfiRun (some 0) A = some (some 0))
    (code : Code) : cfiRun (some 0) (withEpilogues E A code) = some (some 0) := by
  match code with
  | [] => simp [withEpilogues, cfiRun]
  | d :: ds =>
    rw [withEpilogues]
    split
    · rename_i hE
      have hpos : 0 < E.length := List.length_pos_iff.mpr hE.1
      rw [cfiRun_append, hA]
      exact cfiRun_withEpilogues E A hA _
    · simp only [cfiRun, itemCfi]
      exact cfiRun_withEpilogues E A hA ds
termination_by code.length
decreasing_by all_goals simp only [List.length_drop, List.length_cons]; omega

theorem dwarfReg_lt (r : Reg64) : dwarfReg r < 2 ^ 16 := by cases r <;> decide

/-- The items of a function with its CFI (`funcItems`): its code's
directives, and CFI directives of the forms `CfiOk` allows, nested (`cfiRun` ends outside a procedure). -/
theorem funcItems_cfi (o : Opts) (fns : List SymRef) (fi : Nat) (f : Mx.Func) (a : Assignment) :
    (∀ c, .cfi c ∈ funcItems o fns fi f a → CfiOk c) ∧ cfiRun none (funcItems o fns fi f a) = some none := by
  let c := (SCtx.ofFunc o fns fi f a).toFCtx
  have hfr : c.fr = Frame.ofFunc f a := rfl
  have L := ofFunc_layout f a
  have hsave : ∀ r o', (r, o') ∈ c.fr.saves → o' % 8 = 0 ∧ o' ≤ c.fr.size := by
    intro r o' h
    rw [hfr] at h ⊢
    obtain ⟨i, -, rfl⟩ := L.saves r o' h
    have := (save_at h).2
    have := L.saveBase8; have := L.edgeEnd; rw [L.edgeBase] at *; omega
  unfold funcItems
  dsimp only
  split
  · rename_i hfit
    simp only [cfiFits, cfiFitsN, Bool.and_eq_true, decide_eq_true_eq] at hfit
    have hsz : c.fr.size < 2 ^ 31 := hfit.1
    have h8 : 8 ≤ c.fr.size := L.size8
    -- the prologue's and the epilogue's CFI
    have hpro : ∀ it ∈ prologueCfi c f.params f.pflt, (∃ d, it = .kraken d) ∨
        (∃ x : Nat, x ≤ c.fr.size ∧ it = .cfi (.defCfaOffset x)) ∨
        ∃ r o', (r, o') ∈ c.fr.saves ∧ it = .cfi (.offset (dwarfReg r) (-(o' : Int))) := by
      intro it h
      simp only [prologueCfi, List.mem_append, List.mem_flatMap] at h
      rcases h with (((h | ⟨⟨r, o'⟩, hro, h⟩) | h) | h) | h
      · rcases growCfi_mem _ 8 _ h with h | ⟨x, hx, rfl⟩
        · exact .inl h
        · exact .inr (.inl ⟨x, by omega, rfl⟩)
      · rcases h with h | h
        · obtain ⟨d, -, rfl⟩ := mem_krItems h; exact .inl ⟨d, rfl⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          exact .inr (.inr ⟨r, o', hro, h⟩)
      · obtain ⟨d, -, rfl⟩ := mem_krItems h; exact .inl ⟨d, rfl⟩
      · obtain ⟨d, -, rfl⟩ := mem_krItems h; exact .inl ⟨d, rfl⟩
      · obtain ⟨d, -, rfl⟩ := mem_krItems h; exact .inl ⟨d, rfl⟩
    have hepi : ∀ it ∈ epilogueCfi c, (∃ d, it = .kraken d) ∨
        (∃ x : Int, 0 ≤ x ∧ x ≤ c.fr.size ∧ it = .cfi (.defCfaOffset x)) ∨
        (∃ r, it = .cfi (.restore (dwarfReg r))) ∨ it = .cfi .rememberState ∨ it = .cfi .restoreState := by
      intro it h
      simp only [epilogueCfi, List.mem_cons, List.mem_append, List.mem_flatMap, List.not_mem_nil,
        or_false] at h
      rcases h with ((h | ⟨⟨r, o'⟩, -, h | h⟩) | h) | h | h
      · exact .inr (.inr (.inr (.inl h)))
      · obtain ⟨d, -, rfl⟩ := mem_krItems h; exact .inl ⟨d, rfl⟩
      · exact .inr (.inr (.inl ⟨r, h⟩))
      · rcases shrinkCfi_mem _ _ (by omega) _ h with h | ⟨x, hx0, hx, h⟩
        · exact .inl h
        · exact .inr (.inl ⟨x, hx0, hx, h⟩)
      · exact .inl ⟨_, h⟩
      · exact .inr (.inr (.inr (.inr h)))
    have hepiRun : cfiRun (some 0) (epilogueCfi c) = some (some 0) := by
      have hX : cfiRun (some 1) (c.fr.saves.flatMap (fun (r, o) =>
          krItems (ldRsp r (c.fr.rspOff o)) ++ [.cfi (.restore (dwarfReg r))])) = some (some 1) := by
        apply cfiRun_neutral
        intro it hit c' hc'
        simp only [List.mem_flatMap, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
        obtain ⟨_, -, h | rfl⟩ := hit
        · obtain ⟨d, -, rfl⟩ := mem_krItems h; cases hc'
        · cases hc'; trivial
      have hS : cfiRun (some 1) (shrinkCfi c.fr.size (c.fr.size - 8)) = some (some 1) := by
        apply cfiRun_neutral
        intro it hit c' hc'
        rcases shrinkCfi_mem _ _ (by omega) _ hit with ⟨d, rfl⟩ | ⟨x, -, -, rfl⟩
        · cases hc'
        · cases hc'; trivial
      rw [epilogueCfi, cfiRun_append, cfiRun_append]
      simp only [cfiRun, itemCfi, cfiStep, Option.bind_some]
      rw [hX, Option.bind_some, hS]
      rfl
    refine ⟨?_, ?_⟩
    · intro d hd
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with ((((hd | hd) | hd) | hd) | hd)
      · obtain ⟨_, -, h⟩ := mem_krItems hd; cases h
      · cases hd; trivial
      · rcases hpro _ hd with ⟨_, h⟩ | ⟨x, hx, h⟩ | ⟨r, o', hro, h⟩
        · cases h
        · cases h; simp only [CfiOk]; omega
        · cases h
          obtain ⟨h1, h2⟩ := hsave r o' hro
          simp only [CfiOk]
          exact ⟨dwarfReg_lt r, by omega, by omega, by omega⟩
      · rcases withEpilogues_mem _ _ _ hd with hd | ⟨_, h⟩
        · rcases hepi _ hd with ⟨_, h⟩ | ⟨x, hx0, hx, h⟩ | ⟨r, h⟩ | h | h
          · cases h
          · cases h; simp only [CfiOk]; omega
          · cases h; exact dwarfReg_lt r
          · cases h; trivial
          · cases h; trivial
        · cases h
      · cases hd; trivial
    · rw [cfiRun_append, cfiRun_append, cfiRun_append, cfiRun_append,
        cfiRun_kraken (fun it h => by obtain ⟨d, -, rfl⟩ := mem_krItems h; rfl)]
      simp only [Option.bind_some, cfiRun, itemCfi, cfiStep]
      rw [cfiRun_neutral, Option.bind_some, cfiRun_withEpilogues _ _ hepiRun]
      · rfl
      · intro it hit c' hc'
        rcases hpro it hit with ⟨d, rfl⟩ | ⟨x, -, rfl⟩ | ⟨r, o', -, rfl⟩
        · cases hc'
        · cases hc'; trivial
        · cases hc'; trivial
  · refine ⟨fun c' h => ?_, cfiRun_kraken fun it h => ?_⟩
    · obtain ⟨_, -, h⟩ := mem_krItems h; cases h
    · obtain ⟨d, -, rfl⟩ := mem_krItems h; rfl

/-- Every item of the emitted program is as `CheckOk` requires, given that
the items of the functions' code are (`text`, owed: the instruction forms
and references of `Backend/X64/Seq.lean`'s sequences); the CFI directives
emission adds are (`funcItems_cfi`). -/
theorem emitUnit_items {o : Opts} {m : Mx.Unit} {alloc : Mx.Func → Assignment} (hn : NamesOk o m)
    (text : ∀ fi f, (f, fi) ∈ m.funcs.zipIdx → ∀ d ∈ emitFunc o (funcNames m) fi f (alloc f),
      ItemOk (emitUnit o m alloc).asm .text (.kraken d)) :
    ∀ s ∈ (emitUnit o m alloc).asm.sections, ∀ it ∈ s.items, ItemOk (emitUnit o m alloc).asm s.name it := by
  intro s hs it hit
  obtain ⟨k, es, hname, hk⟩ := emitUnit_mem_sections hs
  rw [hname]
  rcases hk with ⟨rfl, hits⟩ | ⟨-, hits, rfl⟩
  · rw [hits] at hit
    by_cases hl : isLoc it = true
    · cases it with
      | loc f l c =>
        show _ ∧ _ ∧ f ≤ (emitUnit o m alloc).asm.files.length ∧ _
        obtain ⟨h0, hle, hl0, hl31, rfl⟩ := textItems_loc hit
        rw [emitUnit_files]; exact ⟨rfl, h0, hle, hl0, hl31, by decide⟩
      | _ => cases hl
    have hit : it ∈ eraseLocs (textItems o m alloc) := List.mem_filter.mpr ⟨hit, by simpa using hl⟩
    rw [eraseLocs_textItems] at hit
    simp only [List.mem_cons, List.mem_flatMap] at hit
    rcases hit with rfl | ⟨⟨f, fi⟩, hf, hit⟩
    · exact trivial
    · cases it with
      | cfi c => exact ⟨rfl, (funcItems_cfi o _ fi f (alloc f)).1 c hit⟩
      | kraken d =>
        have h' : Item.kraken d ∈ eraseCfi (funcItems o (funcNames m) fi f (alloc f)) :=
          List.mem_filter.mpr ⟨hit, rfl⟩
        rw [eraseCfi_funcItems] at h'
        obtain ⟨d', hd', he⟩ := mem_krItems h'
        injection he with he
        subst he
        exact text fi f hf _ hd'
      | _ =>
        have h' : _ ∈ eraseCfi (funcItems o (funcNames m) fi f (alloc f)) := List.mem_filter.mpr ⟨hit, rfl⟩
        rw [eraseCfi_funcItems] at h'
        obtain ⟨_, -, he⟩ := mem_krItems h'
        cases he
  · rw [hits] at hit
    simp only [List.map_cons, List.mem_cons] at hit
    rcases hit with rfl | hit
    · exact trivial
    simp only [List.mem_map, List.mem_flatMap, List.mem_filter, List.mem_filterMap] at hit
    obtain ⟨e, ⟨⟨g, items, kd⟩, ⟨⟨g', hg', hgi⟩, -⟩, he⟩, rfl⟩ := hit
    cases hi : stored g' with
    | none => rw [hi] at hgi; cases hgi
    | some its =>
      rw [hi] at hgi
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hgi
      obtain ⟨rfl, rfl, rfl⟩ := hgi
      have hi' := (stored_some hi).1
      obtain ⟨ha, hsz, hlen⟩ := hn.align g' hg' _ hi'
      exact emitGlobal_itemOk ha hsz hlen
        (fun s off hd => ⟨emitUnit_ref_symbol hg' hi hd, hn.dataRefs g' hg' _ hi' s off hd⟩) e he

/-- The emitted program's CFI directives are nested (`cfiNest`). -/
theorem emitUnit_cfiNested (o : Opts) (m : Mx.Unit) (alloc : Mx.Func → Assignment) :
    ∀ s ∈ (emitUnit o m alloc).asm.sections, cfiNest none s.items = true := by
  intro s hs
  apply cfiNest_of_run
  obtain ⟨k, es, -, hk⟩ := emitUnit_mem_sections hs
  rcases hk with ⟨-, hits⟩ | ⟨-, hits, -⟩ <;> rw [hits]
  · rw [cfiRun_eraseLocs, eraseLocs_textItems]
    simp only [cfiRun, itemCfi]
    exact cfiRun_flatMap _ _ fun x _ => (funcItems_cfi o _ x.2 x.1 (alloc x.1)).2
  · apply cfiRun_kraken
    intro it hit
    simp only [List.mem_map] at hit
    obtain ⟨e, -, rfl⟩ := hit
    cases e <;> rfl

/-- Each `.loc` of the emitted program is followed at once by an instruction. -/
theorem emitUnit_locs (o : Opts) (m : Mx.Unit) (alloc : Mx.Func → Assignment) :
    ∀ s ∈ (emitUnit o m alloc).asm.sections, locsFollowed s.items = true := by
  intro s hs
  obtain ⟨k, es, -, hk⟩ := emitUnit_mem_sections hs
  rcases hk with ⟨-, hits⟩ | ⟨-, hits, -⟩ <;> rw [hits]
  · exact textItems_locsFollowed o m alloc
  · apply locsFollowed_of_noLoc
    intro it hit
    simp only [List.mem_map] at hit
    obtain ⟨e, -, rfl⟩ := hit
    cases e <;> rfl

/-- The clauses of `CheckOk` of the emitted program not yet proved from
`NamesOk`: the items of the functions' code (instruction forms and
references), and the label and symbol tables (validity and distinctness
of the generated names). -/
structure EmitResidual (o : Opts) (m : Mx.Unit) (al : Mx.Func → Assignment) : Prop where
  text : ∀ fi f, (f, fi) ∈ m.funcs.zipIdx → ∀ d ∈ emitFunc o (funcNames m) fi f (al f),
    ItemOk (emitUnit o m al).asm .text (.kraken d)
  labelsNodup : ((labelsOf (emitUnit o m al).asm).map (·.1)).Nodup
  labels : ∀ l ∈ (labelsOf (emitUnit o m al).asm).map (·.1), VerifiedAsm.Names.validName l = true ∧
    l ∉ VerifiedAsm.Check.reservedNames ∧
    l ∉ (emitUnit o m al).asm.sections.map (·.name.name) ++ SectionName.standardNames ∧
    (VerifiedAsm.Names.isLocalLabel l = false →
      ∃ s ∈ (emitUnit o m al).asm.symbols, s.name = l ∧ ∃ size k, s.definition = some (.atLabel size k))
  symbolsNodup : ((emitUnit o m al).asm.symbols.map (·.name)).Nodup
  symbols : ∀ s ∈ (emitUnit o m al).asm.symbols, SymbolOk (emitUnit o m al).asm s

theorem checkOk_emitUnit {o : Opts} {m : Mx.Unit} {al : Mx.Func → Assignment} (hn : NamesOk o m)
    (hr : EmitResidual o m al) :
    CheckOk (emitUnit o m al).asm where
  sections := emitUnit_sections o m al
  files := emitUnit_filesOk o m al
  items := emitUnit_items hn hr.text
  cfiNested := emitUnit_cfiNested o m al
  locs := emitUnit_locs o m al
  labelsNodup := hr.labelsNodup
  labels := hr.labels
  symbolsNodup := hr.symbolsNodup
  symbols := hr.symbols

-- atom: removed by A3-ii (the `Emit.NoAtomForms` premise)
/-- **`Emit.total`**, as far as it is proved: from the checker's
specification on emission's fragment (`CheckSpec`, requested from the asm
library) and the clauses of `EmitResidual` (owed), emission succeeds on
every `Mx.Ok` unit satisfying `NamesOk`, `commLabelFree` and emission's checks
(`unitChecks`, owed: at most 22 INTEGER and eight SSE parameters from
the source's `Bounds`, all INTEGER for flags-off lowering,
the return widths from the pipeline's `progExtra`, the internal calls from
the lowering, the declared external calls (`callDeclared`) from the
lowering, which gives a direct call `sigOf?` of its type, compatible with
the callee's declaration in its unit by `Typed.calleeCompat`, and the
encoder's success on every emitted instruction), and with no
dynamic-stack instruction (`Emit.NoDynForms`) and no atomic operation
(`Emit.NoAtomForms`), the interim conditions. -/
theorem Emit.total (hspec : CheckSpec) {o : Opts} {m : Mx.Unit} {al : Mx.Func → Assignment} (_hok : Mx.Unit.Ok m)
    (hn : NamesOk o m) (hr : EmitResidual o m al) (hc : unitChecks m (emitUnit o m al).sections = true)
    (hl : commLabelFree o m (emitUnit o m al).sections = true) (hd : Emit.NoDynForms m) (ha : Emit.NoAtomForms m) :
    ∃ obj, emit o m al = .ok obj :=
  Emit.total_of_spec hspec (checkOk_emitUnit hn hr) hc hl hd ha

end VerifiedCC.Proof.Emit
