/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Obj

/-!
# Tests of `Object.Models`: the model is the program's

Regression tests of the specification's relation between an object's
asm program and its model (`VerifiedCCSpec/Target/X64/Obj.lean`,
decision 53): each clause rejects a model that differs from the program
in what that clause states (the `m53-*` mutations,
docs/design/MUTATIONS.md). The emitted units satisfy it by
`emitUnit_models` (`Backend/X64/Emit.lean`).
-/

namespace VerifiedCC.Target.ObjModelsTests

open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
open VerifiedAsm (Item Section Symbol)

/-- `ret`, one byte (`c3`). -/
def retD : Directive := .instr (.regular .W64 .W64 .ret false)

/-! ## The items -/

/-- An instruction has the size of its encoding. -/
theorem instr_size : (itemsModel 0 [.kraken retD]).map (·.map (·.size)) = some [1] := by decide +kernel

/-- Alignment padding reaches the next multiple: 7 bytes from offset 1 to 8. -/
theorem align_pad : (itemsModel 1 [.align 3 .explicit]).map (·.map (·.size)) = some [7] := by decide

/-- An item without a model directive (a comment) has no model. -/
theorem comment_none : (itemsModel 0 [.comment "x"]).isNone = true := rfl

/-- A CFI directive has no model directive, and does not refuse the
object: it puts no bytes in its section. -/
theorem cfi_skipped : itemsModel 0 [.cfi .startproc, .zero 2] = some [Link.blank 2] := rfl

/-- At any offset, any CFI directive is passed over: what follows is
modelled from the same offset. -/
theorem cfi_pass (pos : Nat) (c : VerifiedAsm.CfiDirective) (its : List (Item X86Asm.x86_64)) :
    itemsModel pos (.cfi c :: its) = itemsModel pos its := rfl

/-- A whole procedure in `.text` (`.cfi_startproc`, a CFA change,
`ret`, `.cfi_endproc`) models as its label and its instruction. -/
def secCfi : Section X86Asm.x86_64 :=
  { name := .text, items := [.kraken (.label "f"), .cfi .startproc, .cfi (.defCfaOffset 16),
      .kraken retD, .cfi .endproc] }

theorem cfi_procedure_models :
    ObjSection.Models { kind := .text, start := "f", dirs := [⟨.label "f", 0⟩, ⟨retD, 1⟩], align := 1 } secCfi :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A CFI directive between items moves no offset: after three bytes of
zero fill and a `.cfi_def_cfa_offset`, the padding to 4 is one byte. -/
theorem cfi_no_bytes :
    (itemsModel 0 [.zero 3, .cfi (.defCfaOffset 16), .align 2 .explicit]).map (·.map (·.size)) =
      some [3, 1] := rfl

/-! ## Line entries (`.loc`) -/

/-- A `.loc` line entry has no model directive, and does not refuse the
object: it puts no bytes in its section. -/
theorem loc_skipped : itemsModel 0 [.loc 1 2 3, .zero 2] = some [Link.blank 2] := rfl

/-- At any offset, any `.loc` is passed over: what follows is modelled
from the same offset. -/
theorem loc_pass (pos file line col : Nat) (its : List (Item X86Asm.x86_64)) :
    itemsModel pos (.loc file line col :: its) = itemsModel pos its := rfl

/-- A `.loc` between items moves no offset: after three bytes of zero
fill and a `.loc`, the padding to 4 is one byte. -/
theorem loc_no_bytes :
    (itemsModel 0 [.zero 3, .loc 1 7 0, .align 2 .explicit]).map (·.map (·.size)) = some [3, 1] := rfl

/-- The items without their `.loc` entries. -/
def eraseLoc (its : List (Item X86Asm.x86_64)) : List (Item X86Asm.x86_64) :=
  its.filter fun | .loc .. => false | _ => true

/-- The model of any items is that of the same items without their
`.loc` entries, from any offset: the directives, and so their offsets,
are the same. -/
theorem itemsModel_eraseLoc : ∀ (pos : Nat) (its : List (Item X86Asm.x86_64)),
    itemsModel pos its = itemsModel pos (eraseLoc its)
  | _, [] => rfl
  | pos, it :: its => by
    cases it with
    | loc f l c => simp only [eraseLoc, List.filter_cons]; exact itemsModel_eraseLoc pos its
    | cfi d => simp only [eraseLoc, List.filter_cons, ite_true]; exact itemsModel_eraseLoc pos its
    | _ =>
      simp only [eraseLoc, List.filter_cons, ite_true] at *
      simp only [itemsModel]
      congr 1; funext d; rw [itemsModel_eraseLoc]; rfl

/-- A procedure whose labels `f` and `g` share an offset, with a `.loc`
between them and another between `g` and its instruction, and an end
label after it. -/
def locItems : List (Item X86Asm.x86_64) :=
  [.kraken (.label "f"), .loc 1 3 1, .kraken (.label "g"), .loc 1 4 5, .kraken retD, .loc 1 5 1,
    .kraken (.label "e")]

/-- Its model: both labels at offset 0, `ret` there, the end label at 1;
no directive for any `.loc`. -/
def locDirs : List Link.SDir := [⟨.label "f", 0⟩, ⟨.label "g", 0⟩, ⟨retD, 1⟩, ⟨.label "e", 0⟩]

theorem loc_shared_offset : itemsModel 0 locItems = some locDirs := rfl

/-- The same as without the `.loc` entries. -/
theorem loc_shared_offset_erased :
    itemsModel 0 locItems = itemsModel 0 [.kraken (.label "f"), .kraken (.label "g"), .kraken retD,
      .kraken (.label "e")] := rfl

/-- The sections with and without them model the same section. -/
def secLoc : Section X86Asm.x86_64 := { name := .text, items := locItems }

def objLoc : ObjSection := { kind := .text, start := "f", dirs := locDirs, align := 1 }

theorem loc_section_models : objLoc.Models secLoc := ⟨rfl, rfl, loc_shared_offset, rfl⟩

theorem loc_erased_section_models : objLoc.Models { secLoc with items := eraseLoc locItems } :=
  ⟨rfl, rfl, by rw [← itemsModel_eraseLoc]; exact loc_shared_offset, rfl⟩

/-- A symbol sized up to the end label has the one byte of `ret`: the
`.loc` entries between its labels count for nothing. -/
theorem loc_until_models :
    SymDef.Models [objLoc] { name := "g", func := true, size := 1 }
      ⟨"g", .global, .default, .function, some (.atLabel (.untilLabel "e"))⟩ :=
  ⟨rfl, rfl, rfl, .inr ⟨objLoc, List.mem_singleton_self _, [⟨.label "f", 0⟩], [⟨retD, 1⟩], [], rfl, rfl⟩⟩

/-- A section's alignment is its largest alignment item's. -/
theorem alignOf_max : alignOf [.kraken (.label "a"), .align 4 .explicit, .align 2 .explicit] = 16 := rfl

/-- Offsets advance over the items: three bytes of zero fill, then five
of padding to 8, then a label. -/
theorem align_after_items :
    (itemsModel 0 [.zero 3, .align 3 .explicit, .kraken (.label "x")]).map (·.map (·.size)) = some [3, 5, 0] := by
  decide

/-- Zero fill and padding are blank, not data of their size. -/
theorem fill_is_blank :
    (itemsModel 0 [.zero 3, .align 3 .explicit]).map (·.map (·.directive)) =
      some [(Link.blank 3).directive, (Link.blank 5).directive] := by
  decide

/-- A `jmp` to a label is refused: the assembler chooses its size. -/
theorem jmp_refused :
    (itemsModel 0 [.kraken (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label "x") .after_current_instruction))
      false) false))]).isNone = true := rfl

/-- So is a `jcc`. -/
theorem jcc_refused :
    (itemsModel 0 [.kraken (.instr (.regular .W64 .W64 (.jcc .z "x") false))]).isNone = true := rfl

/-- And a `jrcxz`: short only, so the layout decides whether it reaches. -/
theorem jrcxz_refused :
    (itemsModel 0 [.kraken (.instr (.regular .W64 .W64 (.jrcxz "x") false))]).isNone = true := rfl

/-- An instruction at the 32-bit address size, which the printer writes
with an `addr32` prefix the encoder omits, is refused. -/
theorem addr32_refused :
    (itemsModel 0 [.kraken (.instr (.regular .W32 .W64 .ret false))]).isNone = true := by decide +kernel

/-- A word of no bytes, which the assembler does not assemble, is refused. -/
theorem word_zero_refused : (itemsModel 0 [.kraken (.word 0 (.int64 0))]).isNone = true := rfl

/-- A word `label + addend` is kept; a difference of labels, which the
assembler may fold, is refused. -/
theorem word_abs_kept : (itemsModel 0 [.kraken (.word 8 (.add (.label "a") (.int64 1)))]).map (·.map (·.size)) =
    some [8] := rfl

theorem word_diff_refused : (itemsModel 0 [.kraken (.word 8 (.sub (.label "a") (.label "b")))]).isNone = true := rfl

/-- A word relative to its own address, which the assembler may fold, is
refused. -/
theorem word_pcrel_refused :
    (itemsModel 0 [.kraken (.word 4 (.sub (.label "a") .before_current_instruction))]).isNone = true := rfl

/-! ## A section -/

def secA : Section X86Asm.x86_64 :=
  { name := .data, items := [.kraken (.label "s"), .kraken (.byteArray ⟨#[1]⟩)] }

def objA : ObjSection :=
  { kind := .data, start := "s", dirs := [⟨.label "s", 0⟩, ⟨.byteArray ⟨#[1]⟩, 1⟩], align := 1 }

theorem secA_models : objA.Models secA := ⟨rfl, rfl, rfl, rfl⟩

theorem kind_rejected : ¬ ({ objA with kind := .text } : ObjSection).Models secA :=
  fun h => by have := h.kind; simp [secA, secKind?] at this

theorem start_rejected : ¬ ({ objA with start := "t" } : ObjSection).Models secA :=
  fun h => by have := h.start; simp [secA] at this

theorem dirs_rejected :
    ¬ ({ objA with dirs := [⟨.label "s", 0⟩] } : ObjSection).Models secA :=
  fun h => by have := h.dirs; simp [secA, itemsModel, itemDir, dirSize?] at this

theorem align_rejected : ¬ ({ objA with align := 2 } : ObjSection).Models secA :=
  fun h => by have := h.align; simp [secA, alignOf] at this

/-! ## A symbol definition -/

def defF : Link.SymDef := { name := "f", func := true, size := 4 }

def symF (n : String) (b : VerifiedAsm.Binding) (t : VerifiedAsm.SymType)
    (d : Option VerifiedAsm.Definition) : Symbol :=
  ⟨n, b, .default, t, d⟩

theorem name_rejected : ¬ SymDef.Models [] defF (symF "g" .global .function (some (.atLabel (.bytes 4)))) :=
  fun h => by have := h.name; simp [symF, defF] at this

theorem binding_rejected : ¬ SymDef.Models [] defF (symF "f" .local .function (some (.atLabel (.bytes 4)))) :=
  fun h => by have := h.binding; simp [symF, defF] at this

theorem type_rejected : ¬ SymDef.Models [] defF (symF "f" .global .object (some (.atLabel (.bytes 4)))) :=
  fun h => by have := h.type; simp [symF, defF] at this

theorem bytes_rejected : ¬ SymDef.Models [] defF (symF "f" .global .function (some (.atLabel (.bytes 3)))) :=
  fun h => by have := h.size; simp [symF, defF] at this

/-- A size up to an end label needs the end label after the symbol's. -/
theorem until_rejected :
    ¬ SymDef.Models [{ kind := .text, start := "f", dirs := [⟨.label "f", 0⟩] }] defF
      (symF "f" .global .function (some (.atLabel (.untilLabel "e")))) := fun h => by
  rcases h.size with ⟨he, -⟩ | ⟨s, hs, pre, mid, post, hd, -⟩
  · simp [defF] at he
  simp only [List.mem_singleton] at hs; subst hs
  have := congrArg List.length hd
  simp at this; omega

/-- A size up to an end label is the size between the labels. -/
theorem until_size_rejected :
    ¬ SymDef.Models [{ kind := .text, start := "f", dirs := [⟨.label "f", 0⟩, ⟨.label "e", 0⟩] }]
      { defF with size := 1 } (symF "f" .global .function (some (.atLabel (.untilLabel "e")))) := fun h => by
  rcases h.size with ⟨he, -⟩ | ⟨s, hs, pre, mid, post, hd, hsum⟩
  · simp [defF] at he
  simp only [List.mem_singleton] at hs; subst hs
  have := congrArg List.length hd
  simp at this
  have hm : mid = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hm; simp at hsum

/-- A size up to an end label counts bytes, not directives. -/
def spanSec : ObjSection :=
  { kind := .text, start := "f",
    dirs := [⟨.label "f", 0⟩, ⟨.byteArray ⟨#[1, 2, 3]⟩, 3⟩, ⟨.label "e", 0⟩] }

theorem until_span_models :
    SymDef.Models [spanSec] { defF with size := 3 } (symF "f" .global .function (some (.atLabel (.untilLabel "e")))) :=
  ⟨rfl, rfl, rfl, .inr ⟨spanSec, List.mem_singleton_self _, [], [⟨.byteArray ⟨#[1, 2, 3]⟩, 3⟩], [], rfl, rfl⟩⟩

theorem until_count_rejected :
    ¬ SymDef.Models [spanSec] { defF with size := 1 } (symF "f" .global .function (some (.atLabel (.untilLabel "e")))) :=
  fun h => by
  rcases h.size with ⟨he, -⟩ | ⟨s, hs, pre, mid, post, hd, hsum⟩
  · simp [defF] at he
  · simp only [List.mem_singleton] at hs; subst hs
    simp only [spanSec, List.append_eq_cons_iff, List.cons_eq_append_iff, List.cons.injEq,
      List.append_assoc, List.cons_append] at hd
    rcases hd with ⟨rfl, -, hd⟩ | ⟨p, rfl, hd⟩ <;> simp_all
    obtain ⟨_, rfl, rfl, rfl⟩ := hd
    simp at hsum

/-- A size up to the symbol's own label is `0`, and only `0`. -/
theorem until_self_models :
    SymDef.Models [] { defF with size := 0 } (symF "f" .global .function (some (.atLabel (.untilLabel "f")))) :=
  ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩

theorem until_self_size_rejected :
    ¬ SymDef.Models [] defF (symF "f" .global .function (some (.atLabel (.untilLabel "f")))) := fun h => by
  rcases h.size with ⟨-, hs⟩ | ⟨s, hs, -⟩
  · simp [defF] at hs
  · simp at hs

/-! ## An object -/

def asmA : VerifiedAsm.Program X86Asm.x86_64 := { sections := [secA], symbols := [] }

theorem length_rejected : ¬ Object.Models asmA [] [] :=
  fun h => by have := h.length; simp [asmA] at this

theorem secs_rejected : ¬ Object.Models asmA [{ objA with kind := .text }] [] :=
  fun h => kind_rejected (h.secs ({ objA with kind := .text }, secA) (by simp [asmA]))

theorem syms_rejected : ¬ Object.Models asmA [objA] [{ name := "s", func := false, size := 1 }] :=
  fun h => by obtain ⟨_, hs, -⟩ := h.syms _ (List.mem_singleton_self _); simp [asmA] at hs

theorem globals_rejected :
    ¬ Object.Models { asmA with symbols := [symF "s" .global .object (some (.atLabel (.bytes 1)))] } [objA] [] :=
  fun h => by
    obtain ⟨_, hd, -⟩ := h.globals _ (List.mem_singleton_self _) (by simp [symF]) (by simp [symF])
    simp at hd

/-- Two sections of one name: the assembler concatenates them. -/
theorem names_rejected : ¬ Object.Models { asmA with sections := [secA, secA] } [objA, objA] [] :=
  fun h => by have := h.names; simp [secA] at this

/-- One symbol cannot account for two definitions. -/
theorem defNames_rejected :
    ¬ Object.Models { asmA with symbols := [symF "s" .global .object (some (.atLabel (.bytes 1)))] } [objA]
      [{ name := "s", func := false, size := 1 }, { name := "s", func := false, size := 1 }] :=
  fun h => by have := h.defNames; simp at this

/-- A section's start label must be a symbol the assembler keeps. -/
theorem anchors_rejected : ¬ Object.Models asmA [objA] [] :=
  fun h => by obtain ⟨_, hs, -⟩ := h.anchors _ (List.mem_singleton_self _); simp [asmA] at hs

/-- A weak symbol, which another unit can override, cannot anchor a section. -/
theorem anchors_weak_rejected :
    ¬ Object.Models { asmA with symbols := [symF "s" .weak .notype (some (.atLabel (.bytes 0)))] } [objA] [] :=
  fun h => by
    obtain ⟨_, hs, -, hb, -⟩ := h.anchors _ (List.mem_singleton_self _)
    simp only [List.mem_singleton] at hs; subst hs; simp [symF] at hb

/-- A local common symbol allocates storage outside the sections. -/
theorem noCommon_rejected :
    ¬ Object.Models { asmA with symbols := [symF "buf" .local .object (some (.common 8 8))] } [objA] [] :=
  fun h => by have := h.noCommon _ (List.mem_singleton_self _); simp [symF, Symbol.isCommon] at this


/-! ## Sections are matched by position -/

def secB : Section X86Asm.x86_64 :=
  { name := .rodata, items := [.kraken (.label "r"), .kraken (.byteArray ⟨#[2]⟩)] }

def objB : ObjSection :=
  { kind := .rodata, start := "r", dirs := [⟨.label "r", 0⟩, ⟨.byteArray ⟨#[2]⟩, 1⟩], align := 1 }

def asmAB : VerifiedAsm.Program X86Asm.x86_64 :=
  { sections := [secA, secB],
    symbols := [symF "s" .local .notype (some (.atLabel (.bytes 0))),
      symF "r" .local .notype (some (.atLabel (.bytes 0)))] }

/-- Two sections in the program's order model it. -/
theorem two_sections_model : Object.Models asmAB [objA, objB] [] where
  length := rfl
  names := by decide
  secs := by
    intro p hp
    simp only [asmAB, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  syms := by simp
  defNames := by simp
  globals := by simp [asmAB, symF]
  noCommon := by simp [asmAB, symF, Symbol.isCommon]
  anchors := by simp [asmAB, symF, objA, objB]

/-- The same sections in the other order do not: a model section is the
program section of its index, not one of its kind elsewhere. -/
theorem swapped_sections_rejected : ¬ Object.Models asmAB [objB, objA] [] :=
  fun h => by
    have := (h.secs (objB, secA) (by simp [asmAB])).kind
    simp [secA, objB, secKind?] at this

/-! ## The file table -/

/-- The file table (`Program.files`, the `.file` entries `.loc` numbers
into) is not in the model: an object models the same sections and
definitions with any table. -/
theorem files_irrelevant (asm : VerifiedAsm.Program X86Asm.x86_64) (fs : List String)
    (sections : List ObjSection) (defs : List Link.SymDef) :
    Object.Models { asm with files := fs } sections defs ↔ Object.Models asm sections defs :=
  ⟨fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩,
    fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩⟩

/-- A program with `.loc` entries and a file table models its section. -/
def asmLoc : VerifiedAsm.Program X86Asm.x86_64 :=
  { sections := [secLoc], symbols := [symF "f" .local .notype (some (.atLabel (.bytes 0)))],
    files := ["a.c", "b.h"] }

theorem loc_object_models : Object.Models asmLoc [objLoc] [] where
  length := rfl
  names := by decide
  secs := by
    intro p hp
    simp only [asmLoc, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
    subst hp; exact loc_section_models
  syms := by simp
  defNames := by simp
  globals := by simp [asmLoc, symF]
  noCommon := by simp [asmLoc, symF, Symbol.isCommon]
  anchors := by simp [asmLoc, symF, objLoc]

/-- And so does the same program without them, no table and no `.loc`:
the model, and so the placement of its directives, is the same. -/
theorem loc_erased_object_models :
    Object.Models { asmLoc with files := [], sections := [{ secLoc with items := eraseLoc locItems }] }
      [objLoc] [] where
  length := rfl
  names := by decide
  secs := by
    intro p hp
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
    subst hp; exact loc_erased_section_models
  syms := by simp
  defNames := by simp
  globals := by simp [asmLoc, symF]
  noCommon := by simp [asmLoc, symF, Symbol.isCommon]
  anchors := by simp [asmLoc, symF, objLoc]

/-! ## Placement -/

/-- The addresses of a component's directives, piece by piece. -/
def addrs (c : Link.Component) : List (List Nat) := c.pieces.map fun p => p.withAddrs.map (·.1)

/-- Any object whose program is one section `sec` with the items of
`locItems` or without its `.loc` entries, and with any file table, is
placed the same way: at `0x1000`, `f`, `g` and `ret` at `0x1000` and the
end label at `0x1001`, the `.loc` entries taking no address. -/
theorem loc_placed (o : Object) (sec : Section X86Asm.x86_64)
    (hs : sec.items = locItems ∨ sec.items = eraseLoc locItems) (ha : o.asm.sections = [sec]) :
    addrs (o.component [0x1000]) = [[0x1000, 0x1000, 0x1000, 0x1001]] := by
  have hl := o.models.length
  rw [ha] at hl
  obtain ⟨s, hos⟩ : ∃ s, o.sections = [s] := by
    match h : o.sections, hl with
    | [s], _ => exact ⟨s, rfl⟩
  have hm := o.models.secs (s, sec) (by rw [hos, ha]; simp)
  have hd : s.dirs = locDirs := by
    have := hm.dirs
    rcases hs with h | h <;> rw [h] at this
    · rw [loc_shared_offset] at this; exact (Option.some.inj this).symm
    · rw [← itemsModel_eraseLoc, loc_shared_offset] at this; exact (Option.some.inj this).symm
  simp only [addrs, Object.component, hos, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
    List.map_nil, hd]
  rfl

end VerifiedCC.Target.ObjModelsTests
