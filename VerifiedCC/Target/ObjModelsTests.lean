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
    | comm l => simp only [eraseLoc, List.filter_cons, ite_true]; exact itemsModel_eraseLoc pos its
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
  ⟨rfl, rfl, rfl, trivial, .inr ⟨objLoc, List.mem_singleton_self _, [⟨.label "f", 0⟩], [⟨retD, 1⟩], [], rfl, rfl⟩⟩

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
  ⟨rfl, rfl, rfl, trivial, .inr ⟨spanSec, List.mem_singleton_self _, [], [⟨.byteArray ⟨#[1, 2, 3]⟩, 3⟩], [], rfl, rfl⟩⟩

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
  ⟨rfl, rfl, rfl, trivial, .inl ⟨rfl, rfl⟩⟩

theorem until_self_size_rejected :
    ¬ SymDef.Models [] defF (symF "f" .global .function (some (.atLabel (.untilLabel "f")))) := fun h => by
  rcases h.size with ⟨-, hs⟩ | ⟨s, hs, -⟩
  · simp [defF] at hs
  · simp at hs

/-! ## An object

Each rejection below is a valid object (`object_models`, its one section
anchored by a local symbol) varied in the one condition the test names,
so it fails that clause and no other. -/

def asmA : VerifiedAsm.Program X86Asm.x86_64 := { sections := [secA], symbols := [] }

/-- The section's anchor: `s`, a defined local symbol. -/
def symS : Symbol := symF "s" .local .notype (some (.atLabel (.bytes 0)))

/-- The valid baseline: one section, anchored, no definitions. -/
def asmV : VerifiedAsm.Program X86Asm.x86_64 := { sections := [secA], symbols := [symS] }

theorem object_models : Object.Models asmV [objA] [] where
  length := rfl
  names := by decide
  secs := by
    intro p hp
    simp only [asmV, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
    subst hp; exact secA_models
  syms := by simp
  defNames := by simp
  globals := by simp [asmV, symS, symF]
  noLocalCommon := by simp [asmV, symS, symF, Symbol.isCommon]
  noCommonLabel := by simp [Object.noCommonLabel, asmV, symS, symF, Symbol.isCommon]
  anchors := by simp [asmV, symS, symF, objA]

theorem length_rejected : ¬ Object.Models asmV [] [] :=
  fun h => by have := h.length; simp [asmV] at this

theorem secs_rejected : ¬ Object.Models asmV [{ objA with kind := .text }] [] :=
  fun h => kind_rejected (h.secs ({ objA with kind := .text }, secA) (by simp [asmV]))

/-- A definition the program has no symbol for. -/
theorem syms_rejected : ¬ Object.Models asmV [objA] [{ name := "t", func := false, size := 1 }] :=
  fun h => by
    obtain ⟨sym, hs, hm⟩ := h.syms _ (List.mem_singleton_self _)
    have := hm.name
    simp only [asmV, List.mem_singleton] at hs; subst hs; simp [symS, symF] at this

/-- The global object `t`, defined at its label of one byte, and its
model definition. -/
def symT : Symbol := symF "t" .global .object (some (.atLabel (.bytes 1)))

def defT : Link.SymDef := { name := "t", func := false, size := 1 }

/-- The baseline's section with the label `t` before its byte, so `symT`
is defined in it, and its model. -/
def secT : Section X86Asm.x86_64 :=
  { name := .data, items := [.kraken (.label "s"), .kraken (.label "t"), .kraken (.byteArray ⟨#[1]⟩)] }

def objT : ObjSection :=
  { kind := .data, start := "s", dirs := [⟨.label "s", 0⟩, ⟨.label "t", 0⟩, ⟨.byteArray ⟨#[1]⟩, 1⟩], align := 1 }

def asmT : VerifiedAsm.Program X86Asm.x86_64 := { sections := [secT], symbols := [symS, symT] }

/-- The baseline with `t` and its definition models. -/
theorem object_t_models : Object.Models asmT [objT] [defT] where
  length := rfl
  names := by decide
  secs := by
    intro p hp
    simp only [asmT, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
    subst hp; exact ⟨rfl, rfl, rfl, rfl⟩
  syms := by
    intro d hd
    simp only [List.mem_singleton] at hd; subst hd
    exact ⟨symT, by simp [asmT], rfl, rfl, rfl, trivial, rfl⟩
  defNames := by simp
  globals := by simp [asmT, symS, symT, symF, defT]
  noLocalCommon := by simp [asmT, symS, symT, symF, Symbol.isCommon]
  noCommonLabel := by simp [Object.noCommonLabel, asmT, symS, symT, symF, Symbol.isCommon]
  anchors := by simp [asmT, symS, symF, objT]

/-- A global defined symbol with no model definition. -/
theorem globals_rejected : ¬ Object.Models asmT [objT] [] :=
  fun h => by
    obtain ⟨_, hd, -⟩ := h.globals symT (by simp [asmT]) (by simp [symT, symF]) (by simp [symT, symF])
    simp at hd

/-- A second `.data` section, anchored by its own local symbol `s2`. -/
def secA2 : Section X86Asm.x86_64 :=
  { name := .data, items := [.kraken (.label "s2"), .kraken (.byteArray ⟨#[1]⟩)] }

def objA2 : ObjSection :=
  { kind := .data, start := "s2", dirs := [⟨.label "s2", 0⟩, ⟨.byteArray ⟨#[1]⟩, 1⟩], align := 1 }

/-- Two sections of one name, each anchored: the assembler concatenates
them. -/
theorem names_rejected :
    ¬ Object.Models { sections := [secA, secA2], symbols := [symS, symF "s2" .local .notype (some (.atLabel (.bytes 0)))] }
      [objA, objA2] [] :=
  fun h => by have := h.names; simp [secA, secA2] at this

/-- One symbol cannot account for two definitions. -/
theorem defNames_rejected : ¬ Object.Models asmT [objT] [defT, defT] :=
  fun h => by have := h.defNames; simp at this

/-- A section's start label must be a symbol the assembler keeps. -/
theorem anchors_rejected : ¬ Object.Models asmA [objA] [] :=
  fun h => by obtain ⟨_, hs, -⟩ := h.anchors _ (List.mem_singleton_self _); simp [asmA] at hs

/-- A weak symbol, which another unit can override, cannot anchor a
section, even with its model definition. -/
theorem anchors_weak_rejected :
    ¬ Object.Models { asmV with symbols := [symF "s" .weak .object (some (.atLabel (.bytes 0)))] } [objA]
      [{ name := "s", weak := true, func := false, size := 0 }] :=
  fun h => by
    obtain ⟨_, hs, -, hb, -⟩ := h.anchors _ (List.mem_singleton_self _)
    simp only [List.mem_singleton] at hs; subst hs; simp [symF] at hb

/-- A local common symbol: GNU `as` allocates its storage in the object's
own `.bss`, outside the item layout the model describes: refused, though the object models without it
(`object_models`). -/
theorem localCommon_rejected :
    ¬ Object.Models { asmV with symbols := [symS, symF "buf" .local .object (some (.common 8 8))] } [objA] [] :=
  fun h => by
    have := h.noLocalCommon (symF "buf" .local .object (some (.common 8 8))) (by simp) (by simp [symF, Symbol.isCommon])
    simp [symF] at this

/-! ## Common symbols (docs/design/COMMONS.md, section 4) -/

/-- `.comm x,8,16`: a global common object of 8 bytes, aligned to 16. -/
def symX : Symbol := symF "x" .global .object (some (.common 8 16))

/-- Its model definition: a common request of alignment 16 and size 8. -/
def defX : Link.SymDef := { name := "x", func := false, size := 8, form := .common 16 }

/-- `.weak x` with `.comm x,8,16`: a weak common symbol. -/
def symWX : Symbol := symF "x" .weak .object (some (.common 8 16))

/-- **A weak common is refused**, whatever the definitions: its model
definition would be weak (`SymDef.Models.binding`), but a common request
is not (`SymDef.FormModels`), and a regular definition does not model a
common symbol. So a common symbol of a modelled object is global. -/
theorem weakCommon_rejected (defs : List Link.SymDef) :
    ¬ Object.Models { asmV with symbols := [symS, symWX] } [objA] defs :=
  fun h => by
    obtain ⟨d, hd, hn⟩ := h.globals symWX (by simp) (by simp [symWX, symF]) (by simp [symWX, symF])
    obtain ⟨sym, hs, hm⟩ := h.syms d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · have := hm.name; simp [symS, symF] at this; rw [hn] at this; exact absurd this (by decide)
    · have hb := hm.binding; have hf := hm.form
      revert hb hf; unfold SymDef.FormModels
      cases d.form <;> cases d.weak <;> simp [symWX, symF]

/-- **A global common models**: `.comm x,8,16` beside the anchored
section. -/
theorem common_models : Object.Models { asmV with symbols := [symS, symX] } [objA] [defX] where
  length := rfl
  names := by decide
  secs := by
    intro p hp
    simp only [asmV, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
    subst hp; exact secA_models
  syms := by
    intro d hd
    simp only [List.mem_singleton] at hd; subst hd
    exact ⟨symX, by simp, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
  defNames := by simp
  globals := by simp [symS, symX, symF, defX]
  noLocalCommon := by simp [symS, symX, symF, Symbol.isCommon]
  noCommonLabel := by
    simp only [Object.noCommonLabel, List.mem_cons, List.not_mem_nil, or_false]
    rintro sym (rfl | rfl) hc s rfl x hx
    · simp [symS, symF, Symbol.isCommon] at hc
    · simp only [objA, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [symX, symF]
  anchors := by simp [symS, symF, objA]

/-- **The `.comm` item in a section** (`Item.comm`, which prints the
directive there instead of after the sections) occupies no bytes: the
same program with it at the end of the section models the same
sections and definitions (`common_models`). -/
theorem common_models_inline :
    Object.Models { sections := [{ secA with items := secA.items ++ [.comm "x"] }], symbols := [symS, symX] }
      [objA] [defX] where
  length := rfl
  names := by decide
  secs := by
    intro p hp
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
    subst hp; exact ⟨rfl, rfl, rfl, rfl⟩
  syms := by
    intro d hd
    simp only [List.mem_singleton] at hd; subst hd
    exact ⟨symX, by simp, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
  defNames := by simp
  globals := by simp [symS, symX, symF, defX]
  noLocalCommon := by simp [symS, symX, symF, Symbol.isCommon]
  noCommonLabel := by
    simp only [Object.noCommonLabel, List.mem_cons, List.not_mem_nil, or_false]
    rintro sym (rfl | rfl) hc s rfl x hx
    · simp [symS, symF, Symbol.isCommon] at hc
    · simp only [objA, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [symX, symF]
  anchors := by simp [symS, symF, objA]

/-- The `.comm` item moves no offset: between a byte and `.align 2`
(padding to 4), the padding is the same 3 bytes as without it, and the
byte after is at offset 4. -/
def secPad (comm : Bool) : Section X86Asm.x86_64 :=
  { name := .data, items := [.kraken (.label "s"), .kraken (.byteArray ⟨#[1]⟩)] ++
      (if comm then [.comm "x"] else []) ++ [.align 2 .explicit, .kraken (.byteArray ⟨#[2]⟩)] }

def objPad : ObjSection :=
  { kind := .data, start := "s", dirs := [⟨.label "s", 0⟩, ⟨.byteArray ⟨#[1]⟩, 1⟩, Link.blank 3, ⟨.byteArray ⟨#[2]⟩, 1⟩],
    align := 4 }

theorem common_item_offset : objPad.Models (secPad true) ∧ objPad.Models (secPad false) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- A common of the wrong size. -/
theorem common_size_rejected : ¬ Object.Models { asmV with symbols := [symS, symX] } [objA] [{ defX with size := 4 }] :=
  fun h => by
    obtain ⟨sym, hs, hm⟩ := h.syms _ (List.mem_singleton_self _)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · have := hm.name; simp [symS, symF, defX] at this
    · have := hm.size; simp [symX, symF] at this

/-- A common of the wrong alignment. -/
theorem common_align_rejected :
    ¬ Object.Models { asmV with symbols := [symS, symX] } [objA] [{ defX with form := .common 8 }] :=
  fun h => by
    obtain ⟨sym, hs, hm⟩ := h.syms _ (List.mem_singleton_self _)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · have := hm.name; simp [symS, symF, defX] at this
    · have := hm.form; simp [SymDef.FormModels, symX, symF] at this

/-- A common with no model definition. -/
theorem common_undefined_rejected : ¬ Object.Models { asmV with symbols := [symS, symX] } [objA] [] :=
  fun h => by
    obtain ⟨_, hd, -⟩ := h.globals symX (by simp) (by simp [symX, symF]) (by simp [symX, symF])
    simp at hd

/-- The section with a label `x` after its byte. -/
def secAX : Section X86Asm.x86_64 :=
  { name := .data, items := [.kraken (.label "s"), .kraken (.byteArray ⟨#[1]⟩), .kraken (.label "x")] }

def objAX : ObjSection :=
  { kind := .data, start := "s", dirs := [⟨.label "s", 0⟩, ⟨.byteArray ⟨#[1]⟩, 1⟩, ⟨.label "x", 0⟩], align := 1 }

/-- A model common beside a label of the same name: the label would be
a second definition of it (`Object.noCommonLabel`); the section itself
models. -/
theorem common_label_rejected :
    objAX.Models secAX ∧ ¬ Object.Models { sections := [secAX], symbols := [symS, symX] } [objAX] [defX] :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, fun h => by
    have := h.noCommonLabel symX (by simp) (by simp [symX, symF, Symbol.isCommon]) objAX (by simp)
      ⟨.label "x", 0⟩ (by simp [objAX])
    simp [symX, symF] at this⟩

/-- **The form, on `SymDef.Models` directly**, name, size, alignment,
binding and type fixed and `Object.noCommonLabel` not in play: a
regular definition against a `.comm` symbol is refused, and the common
one, differing only in its form, models. -/
theorem form_regular_vs_comm :
    ¬ SymDef.Models [] { defX with form := .regular } symX ∧ SymDef.Models [] defX symX :=
  ⟨fun h => by have := h.form; simp [SymDef.FormModels, symX, symF] at this, ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl⟩⟩

/-- The other direction: a common definition against a symbol defined at
a label, of the same size and alignment, is refused, and the regular
one, differing only in its form, models. -/
theorem form_comm_vs_label :
    ¬ SymDef.Models [] defX (symF "x" .global .object (some (.atLabel (.bytes 8) 4))) ∧
      SymDef.Models [] { defX with form := .regular } (symF "x" .global .object (some (.atLabel (.bytes 8) 4))) :=
  ⟨fun h => by have := h.form; simp [SymDef.FormModels, symF, defX] at this, ⟨rfl, rfl, rfl, trivial, rfl⟩⟩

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
  noLocalCommon := by simp [asmAB, symF, Symbol.isCommon]
  noCommonLabel := by simp [Object.noCommonLabel, asmAB, symF, Symbol.isCommon]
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
  ⟨fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩,
    fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩⟩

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
  noLocalCommon := by simp [asmLoc, symF, Symbol.isCommon]
  noCommonLabel := by simp [Object.noCommonLabel, asmLoc, symF, Symbol.isCommon]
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
  noLocalCommon := by simp [asmLoc, symF, Symbol.isCommon]
  noCommonLabel := by simp [Object.noCommonLabel, asmLoc, symF, Symbol.isCommon]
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
