/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.LinkOk
import Main.DataImage
import VerifiedCC.Proof.Emit.TotalUnit
import VerifiedCC.Proof.Destruct.Names
import VerifiedCC.Proof.Emit.SymPlace
import VerifiedCC.Proof.Emit.SecAlign
import VerifiedCC.Proof.Emit.EmitChecks
import VerifiedCC.C.RetainedFacts
import Main.SrcJ

/-!
# The compiled objects link (Theorem 1's link conjunct)

Part of totality: proved for the objects emitted from the units after
the passes of each unit's level (`mOf`, over `middleAt`), so for any
schedule whose passes meet the contract (docs/design/OPT.md, section 2.4).

`total_of_compiles`: if every accepted unit compiles (`TotalStatement`'s
first conjunct), then units that compile, with distinct tags, that link
as C units (`C.Linked.WF` of `srcJ`), compile to objects that the
model's linker links (`Link.linkWith`, with any common bases `commons`)
with any foreign components fit for them (`ForeignFor`), placed apart
with the common storage at its bases (`Placed`): the second conjunct.

The work is `Setting.oursOk`, `LinkOk.OursOk` of the compiled objects
(`Main/LinkOk.lean` does the rest):

* one emitted unit (`comp_*`): its component's labels are `uLabels`
  (`comp_labels_perm`), its directives opaque bytes, labels of size zero,
  instructions in `.text` the checker accepted (`emitFunc_ok`, so with
  no relocation modifier, `symMods_nil`) or data elsewhere
  (`comp_dir`), its references its own labels, its symbols' labels or
  its initialisers' names (`comp_mention`), its definitions nonweak (a
  function's and a stored object's regular, a common global's a common
  request) and its external symbols' (`comp_defs`);
* labels across units (`uLabels_cross`): distinct tags give distinct
  section-start and local labels (`encTag_inj`, `LocalLbl.tag_eq`,
  `startLabel_tag`) and distinct `tag.name` labels (`sym_cross`), so a
  label of two units is an external name both define, which
  `C.Linked.WF.oneDef` forbids (`Setting.cross_absurd`);
* the source (`Setting.ext_src`, `ext_of_defined`, `ref_label`,
  `data_ref`, `writable_ok`): the names the units define are the
  objects' definitions, a name they refer to is a symbol of the linked
  units (`C.Linked.syms`) or one of their own labels, and a writable
  object is defined writable (`sameObjType`, `constObj_of_decls`), is
  one the foreign components must define so (`writableNames`), or is
  a common our components request with no regular definition of
  theirs, which the source needs as modifiable storage (`writable_comm`);
* `Setting.label_in`: every label the units emit is in the compiler's
  namespace (`Reserved`) or a name they define; `At.label_in_reg`: or
  names a regular definition of its own component.
-/

-- Totality is generic in the schedule: no proof here may unfold it.
attribute [local irreducible] VerifiedCC.Compile.Opt.schedule

set_option linter.unusedVariables false

namespace VerifiedCC.Main.Links

variable {prof : VerifiedCC.Target.Link.Profile}

open VerifiedCC.Target VerifiedCC.Compile VerifiedCC.Proof.Emit VerifiedCC.Backend.X64
open VerifiedCC.IR (SymRef)

/-! ## No modifiers in checked instructions -/

theorem constMods_eq : ∀ c : ConstExpr, c.symMods = X86Asm.X86.constMods c
  | .label _ | .sym _ _ | .int64 _ | .before_current_instruction | .after_current_instruction => rfl
  | .add a b | .sub a b => by
    simp only [ConstExpr.symMods, X86Asm.X86.constMods, constMods_eq a, constMods_eq b]

abbrev cm (l : List (X86Asm.X86.Ctx × ConstExpr)) : List (SymModifier × Label) :=
  l.flatMap fun x => X86Asm.X86.constMods x.2

theorem addr_mods (a : AddrExpr) : a.symMods = cm (X86Asm.X86.addr a) := by
  unfold X86Asm.X86.addr AddrExpr.symMods
  split <;> simp [constMods_eq]

theorem rm_mods {w} (d : RegOrMem w) : d.symMods = cm (X86Asm.X86.rm d) := by
  cases d <;> simp [RegOrMem.symMods, X86Asm.X86.rm, addr_mods]

theorem avxRm_mods {w} (d : AvxRegOrMem w) : d.symMods = cm (X86Asm.X86.avxRm d) := by
  cases d <;> simp [AvxRegOrMem.symMods, X86Asm.X86.avxRm, addr_mods]

theorem elim_mods {w} (d : Option (RegOrMem w)) :
    d.elim [] RegOrMem.symMods = cm (d.elim [] X86Asm.X86.rm) := by
  cases d <;> simp [Option.elim, rm_mods]

theorem target_mods (t : RelRegOrMem) : t.symMods = cm (X86Asm.X86.target t) := by
  cases t <;> simp [RelRegOrMem.symMods, X86Asm.X86.target, addr_mods, constMods_eq]

theorem instr_mods (i : Instr) : i.symMods = cm (X86Asm.X86.instrConsts i) := by
  cases i with
  | regular _ _ op _ =>
    cases op <;> simp [Instr.symMods, X86Asm.X86.instrConsts, Operation.symMods, X86Asm.X86.operation,
      rm_mods, addr_mods, Operand.symMods, X86Asm.X86.operand, X86Asm.X86.operand8, ShiftCountExpr.symMods,
      X86Asm.X86.count, X86Asm.X86.imm, constMods_eq, elim_mods, target_mods] <;>
      first | rfl | (rename_i o; cases o <;> simp [Operand.symMods, X86Asm.X86.operand, X86Asm.X86.operand8,
        rm_mods, constMods_eq]) | skip
  | avx _ _ op =>
    cases op <;> simp [Instr.symMods, X86Asm.X86.instrConsts, AvxOperation.symMods, X86Asm.X86.avxOperation,
      avxRm_mods, rm_mods, X86Asm.X86.imm, constMods_eq]

theorem symMods_nil {i : Instr} (h : X86Asm.X86.instrModRefs i = []) : i.symMods = [] := by
  rw [instr_mods]
  simp only [X86Asm.X86.instrModRefs, List.flatMap_eq_nil_iff, List.map_eq_nil_iff] at h
  simp only [cm, List.flatMap_eq_nil_iff]
  exact fun x hx => h x hx


/-! ## One emitted unit -/

section unit
variable {o : Opts} {m : Mx.Unit} {al : Mx.Func → Assignment} {obj : Obj}

def dlabs (ds : List Link.SDir) : List Label :=
  ds.filterMap fun d => match d.directive with
    | .label l => some l
    | _ => none

theorem lower_labels : ∀ (pos : Nat) (es : List EItem), dlabs (EItem.lower pos es).2 = elabs es
  | _, [] => rfl
  | pos, e :: es => by
    cases e with
    | dir d =>
      cases d <;> simp [EItem.lower, dlabs, elabs, EItem.toItem, itemLabel] at * <;>
        first | exact lower_labels _ es | simpa [dlabs, elabs] using lower_labels _ es
    | zero n => exact lower_labels _ es
    | align k => exact lower_labels _ es

theorem lower_mem : ∀ (pos : Nat) (es : List EItem) (d : Link.SDir), d ∈ (EItem.lower pos es).2 →
    (∃ x, EItem.dir x ∈ es ∧ d = ⟨x, dirSize x⟩) ∨ d.directive = .byteArray ByteArray.empty
  | _, [], _, h => by simp [EItem.lower] at h
  | pos, e :: es, d, h => by
    cases e with
    | dir x =>
      simp only [EItem.lower, List.mem_cons] at h
      rcases h with rfl | h
      · exact .inl ⟨x, List.mem_cons_self, rfl⟩
      · rcases lower_mem _ es d h with ⟨y, hy, rfl⟩ | h
        · exact .inl ⟨y, List.mem_cons_of_mem _ hy, rfl⟩
        · exact .inr h
    | zero n =>
      simp only [EItem.lower, List.mem_cons] at h
      rcases h with rfl | h
      · exact .inr rfl
      · rcases lower_mem _ es d h with ⟨y, hy, rfl⟩ | h
        · exact .inl ⟨y, List.mem_cons_of_mem _ hy, rfl⟩
        · exact .inr h
    | align k =>
      simp only [EItem.lower, List.mem_cons] at h
      rcases h with rfl | h
      · exact .inr rfl
      · rcases lower_mem _ es d h with ⟨y, hy, rfl⟩ | h
        · exact .inl ⟨y, List.mem_cons_of_mem _ hy, rfl⟩
        · exact .inr h

-- atom: removed by A3-ii (the extra split: `emit`'s `Emit.noAtomForms` branch)
/-- The fields of an emitted object. -/
theorem emit_fields (h : emit o m al = .ok obj) :
    obj.sections = (emitUnit o m al).sections ∧ obj.defs = (emitUnit o m al).defs ∧
      obj.writable = (emitUnit o m al).writable := by
  unfold emit at h
  simp only [] at h
  split at h
  · split at h
    · split at h
      · split at h
        · split at h
          · split at h
            · cases h; exact ⟨rfl, rfl, rfl⟩
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem emitUnit_sections : (emitUnit o m al).sections = (uParts o m al).map fun x =>
    { kind := x.1, start := startLabel o x.1, dirs := (EItem.lower 0 (.dir (.label (startLabel o x.1)) :: x.2)).2,
      align := secAlign m x.1 } := by
  simp only [emitUnit, List.map_map]; rfl

theorem mem_zip_map {α β γ : Type} {l : List α} {b : List β} {f : α × β → γ} {y : γ}
    (h : y ∈ (l.zip b).map f) : ∃ a ∈ l, ∃ x, y = f (a, x) := by
  obtain ⟨⟨a, x⟩, hm, rfl⟩ := List.mem_map.mp h
  exact ⟨a, List.of_mem_zip hm |>.1, x, rfl⟩

theorem zip_flatMap {α β γ δ : Type} (F : α × β → δ) (H : δ → List γ) (G : α → List γ)
    (hG : ∀ a x, H (F (a, x)) = G a) : ∀ (l : List α) (b : List β), b.length = l.length →
    ((l.zip b).map F).flatMap H = l.flatMap G
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | a :: l, x :: b, h => by
    simp only [List.zip_cons_cons, List.map_cons, List.flatMap_cons, hG]
    rw [zip_flatMap F H G hG l b (by simpa using h)]

theorem mem_zip_map_of {α β γ : Type} {f : α × β → γ} : ∀ {l : List α} {b : List β}, b.length = l.length →
    ∀ {a : α}, a ∈ l → ∃ x, f (a, x) ∈ (l.zip b).map f
  | [], _, _, _, h => nomatch h
  | _ :: _, [], h, _, _ => by simp at h
  | a' :: l, x :: b, h, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨x, by simp⟩
    · obtain ⟨y, hy⟩ := mem_zip_map_of (f := f) (by simpa using h) ha
      exact ⟨y, by simp only [List.zip_cons_cons, List.map_cons, List.mem_cons]; exact .inr hy⟩

variable {b : List Nat}

/-- The labels of an emitted unit's component, in the order of its asm
program's. -/
theorem comp_labels_eq (h : emit o m al = .ok obj) (hb : b.length = obj.sections.length) :
    (obj.toObject.component b).labels = (labelsOf (emitUnit o m al).asm).map (·.1) := by
  rw [emitUnit_labels]
  have hs := (emit_fields h).1
  have hb' := hb
  rw [hs, emitUnit_sections, List.length_map] at hb'
  show List.flatMap Link.Piece.labels ((obj.sections.zip b).map _) = _
  rw [hs, emitUnit_sections, List.zip_map_left, List.map_map]
  refine zip_flatMap _ Link.Piece.labels _ (fun x y => ?_) _ b hb'
  show dlabs (EItem.lower 0 (.dir (.label (startLabel o x.1)) :: x.2)).2 = _
  rw [lower_labels]; rfl

theorem comp_labels_perm (h : emit o m al = .ok obj) (hb : b.length = obj.sections.length) :
    (obj.toObject.component b).labels.Perm (uLabels o m al) := by
  rw [comp_labels_eq h hb]; exact emitUnit_labels_perm

/-- A piece of an emitted unit's component: one of its parts, lowered. -/
theorem comp_piece (h : emit o m al = .ok obj) {p : Link.Piece} (hp : p ∈ (obj.toObject.component b).pieces) :
    p.foreign = false ∧ ∃ x ∈ uParts o m al, p.kind = x.1 ∧
      p.dirs = (EItem.lower 0 (.dir (.label (startLabel o x.1)) :: x.2)).2 := by
  have hs := (emit_fields h).1
  change p ∈ (obj.sections.zip b).map _ at hp
  obtain ⟨s, hs', y, rfl⟩ := mem_zip_map hp
  rw [hs, emitUnit_sections] at hs'
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs'
  exact ⟨rfl, x, hx, rfl, rfl⟩

/-- Every part of an emitted unit is a piece of its component. -/
theorem comp_piece_of (h : emit o m al = .ok obj) (hb : b.length = obj.sections.length) {x : Link.SecKind × List EItem}
    (hx : x ∈ uParts o m al) : ∃ p ∈ (obj.toObject.component b).pieces, p.kind = x.1 ∧
      p.dirs = (EItem.lower 0 (.dir (.label (startLabel o x.1)) :: x.2)).2 := by
  have hs := (emit_fields h).1
  have hmem : (⟨x.1, startLabel o x.1, (EItem.lower 0 (.dir (.label (startLabel o x.1)) :: x.2)).2,
      secAlign m x.1⟩ : ObjSection) ∈ obj.sections := by
    rw [hs, emitUnit_sections]; exact List.mem_map_of_mem hx
  obtain ⟨y, hy⟩ := mem_zip_map_of (f := fun (q : ObjSection × Nat) =>
    ({ foreign := false, kind := q.1.kind, base := q.2, dirs := q.1.dirs } : Link.Piece)) hb hmem
  exact ⟨_, hy, rfl, rfl⟩

/-- The directives of an emitted unit's parts: a function's code in
`.text`; elsewhere an object's label or its data. -/
theorem part_dir {x : Link.SecKind × List EItem} (hx : x ∈ uParts o m al) {dd : Directive}
    (hd : EItem.dir dd ∈ x.2) :
    (x.1 = .text ∧ ∃ q ∈ m.funcs.zipIdx, dd ∈ emitFunc o (funcNames m) q.2 q.1 (al q.1)) ∨
    (x.1 ≠ .text ∧ ∃ y ∈ uDefined m, y.2.2 = x.1 ∧
      (dd = .label (symLabel o y.1.name) ∨ (x.1 ≠ .bss ∧ ∃ it ∈ y.2.1.toList, EItem.dir dd = dataItem o m it))) := by
  simp only [uParts, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hx
  have hdata : ∀ k, k ≠ .text → EItem.dir dd ∈ uData o m k → ∃ y ∈ uDefined m, y.2.2 = k ∧
      (dd = .label (symLabel o y.1.name) ∨ (k ≠ .bss ∧ ∃ it ∈ y.2.1.toList, EItem.dir dd = dataItem o m it)) := by
    intro k hk hm
    simp only [uData, List.mem_flatMap, List.mem_filter, beq_iff_eq] at hm
    obtain ⟨y, ⟨hy, hyk⟩, hm⟩ := hm
    refine ⟨y, hy, hyk, ?_⟩
    simp only [emitGlobal, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ((h | h) | h) | h
    · cases h
    · cases h; exact .inl rfl
    · by_cases hb : k = .bss
      · subst hb; simp at h
      · have hb' : (k == .bss) = false := by simpa using hb
        simp only [hb', Bool.false_eq_true, ite_false, List.mem_map] at h
        obtain ⟨it, hit, he⟩ := h
        exact .inr ⟨hb, it, hit, he.symm⟩
    · split at h <;> simp at h
  rcases hx with ⟨rfl | rfl | rfl | rfl, -⟩
  · refine .inl ⟨rfl, ?_⟩
    simp only [uText, List.mem_flatMap, List.mem_map, EItem.ofCode] at hd
    obtain ⟨_, ⟨q, hq, rfl⟩, d', hd', he⟩ := hd
    cases he
    exact ⟨q, hq, hd'⟩
  all_goals exact .inr ⟨nofun, hdata _ nofun hd⟩

/-- **The directives of an emitted unit's component**: opaque bytes,
labels of size zero, instructions in `.text` that the checker accepted,
or data in `.rodata` and `.data`. -/
theorem comp_dir (h : emit o m al = .ok obj) (hm : m.Ok) (hn : NamesOk o m) {p : Link.Piece}
    (hp : p ∈ (obj.toObject.component b).pieces) {d : Link.SDir} (hd : d ∈ p.dirs) :
    d.directive = .byteArray ByteArray.empty ∨ (∃ l, d.directive = .label l ∧ d.size = 0) ∨
    (p.kind = .text ∧ ∃ q ∈ m.funcs.zipIdx, ∃ i, d.directive = .instr i ∧
      InsOk (FuncRef o m (emitFunc o (funcNames m) q.2 q.1 (al q.1))) i) ∨
    (p.kind ≠ .text ∧ p.kind ≠ .bss ∧ ((∃ bs, d.directive = .byteArray bs) ∨
      ∃ y ∈ uDefined m, ∃ s off, LeanCFrontend.Ast.DataItem.addr s off ∈ y.2.1.toList ∧
        d.directive = (match dataItem o m (.addr s off) with | .dir dd => dd | _ => .label "") )) := by
  obtain ⟨-, x, hx, hk, hpd⟩ := comp_piece h hp
  rw [hpd] at hd
  rcases lower_mem _ _ _ hd with ⟨dd, hdd, rfl⟩ | hd
  · rcases List.mem_cons.mp hdd with he | hdd
    · cases he; exact .inr (.inl ⟨_, rfl, rfl⟩)
    · rcases part_dir hx hdd with ⟨hxk, q, hq, hdq⟩ | ⟨hxk, y, hy, hyk, hl | ⟨hbss, it, hit, he⟩⟩
      · have hf := mem_zipIdx_fst hq
        have hc := emitFunc_ok (o := o) (fi := q.2) (a := al q.1) hf (hm.funcs _ hf) hn _ hdq
        cases dd with
        | instr i => exact .inr (.inr (.inl ⟨hk.trans hxk, q, hq, i, rfl, hc⟩))
        | label l => exact .inr (.inl ⟨l, rfl, rfl⟩)
        | byteArray _ => exact absurd hc id
        | word _ _ => exact absurd hc id
      · subst hl; exact .inr (.inl ⟨_, rfl, rfl⟩)
      · refine .inr (.inr (.inr ⟨hk ▸ hxk, hk ▸ hbss, ?_⟩))
        cases it with
        | addr s off => exact .inr ⟨y, hy, s, off, hit, by rw [← he]⟩
        | zeros n => simp [dataItem] at he
        | labelAddr _ _ => simp [dataItem] at he
        | _ => simp only [dataItem, EItem.dir.injEq] at he; subst he; exact .inl ⟨_, rfl⟩
  · exact .inl hd

theorem addr_dir (s : String) (off : Int) :
    (match dataItem o m (.addr s off) with | .dir dd => dd | _ => .label "") =
      .word 8 (if off < 0 then .sub (.label (refLabel o m s)) (.int64 (Int64.ofInt (-off)))
        else .add (.label (refLabel o m s)) (.int64 (Int64.ofInt off))) := rfl

theorem addr_refs (s : String) (off : Int) :
    X86Asm.X86.constRefs (if off < 0 then .sub (.label (refLabel o m s)) (.int64 (Int64.ofInt (-off)))
        else .add (.label (refLabel o m s)) (.int64 (Int64.ofInt off))) = [refLabel o m s] := by
  split <;> rfl

theorem addr_mods' (s : String) (off : Int) :
    ConstExpr.symMods (if off < 0 then .sub (.label (refLabel o m s)) (.int64 (Int64.ofInt (-off)))
        else .add (.label (refLabel o m s)) (.int64 (Int64.ofInt off))) = [] := by
  split <;> rfl

theorem labs_uLabels {q : Mx.Func × Nat} (hq : q ∈ m.funcs.zipIdx) {l : String}
    (hl : l ∈ labs (emitFunc o (funcNames m) q.2 q.1 (al q.1))) : l ∈ uLabels o m al := by
  rw [labs_emitFunc] at hl
  unfold uLabels
  rcases List.mem_append.mp hl with hl | hl
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq,
      List.mem_append_left _ hl⟩))
  rcases List.mem_cons.mp hl with rfl | hl
  · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩)))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq,
      List.mem_append_right _ hl⟩))

/-- **What an emitted unit's component refers to**: its own labels, the
labels of the unit's symbols, and the names its objects' initialisers
take the addresses of. -/
theorem comp_mention (h : emit o m al = .ok obj) (hm : m.Ok) (hn : NamesOk o m) {l : String}
    (hl : l ∈ (obj.toObject.component b).mentions) :
    l ∈ uLabels o m al ∨ (∃ g ∈ unitRefs o m, l = symLabel o g) ∨
      (∃ y ∈ uDefined m, ∃ s off, LeanCFrontend.Ast.DataItem.addr s off ∈ y.2.1.toList ∧ l = refLabel o m s) := by
  simp only [Link.Component.mentions, Link.Piece.mentions, List.mem_flatMap] at hl
  obtain ⟨p, hp, d, hd, hl⟩ := hl
  rcases comp_dir h hm hn hp hd with he | ⟨l', he, -⟩ | ⟨-, q, hq, i, he, hi⟩ | ⟨-, -, ⟨bs, he⟩ | ⟨y, hy, s, off, hs, he⟩⟩
  · rw [he] at hl; cases hl
  · rw [he] at hl; cases hl
  · rw [he] at hl
    rcases hi.2.2.2.2 l hl with hl | hl | ⟨q', hq', ha, rfl⟩
    · exact .inl (labs_uLabels hq (mem_labs hl))
    · exact .inr (.inl hl)
    · exact .inl (labs_uLabels hq' (mem_labs (alias_mem_emitFunc (fns := funcNames m) (a := al q'.1) ha)))
  · rw [he] at hl; cases hl
  · rw [he, addr_dir] at hl
    simp only [addr_refs, List.mem_singleton] at hl
    exact .inr (.inr ⟨y, hy, s, off, hs, hl⟩)

theorem comp_content (h : emit o m al = .ok obj) (hm : m.Ok) (hn : NamesOk o m) {p : Link.Piece}
    (hp : p ∈ (obj.toObject.component b).pieces) : LinkOk.contentOk p = true := by
  unfold LinkOk.contentOk
  rw [List.all_eq_true]
  intro d hd
  rcases comp_dir h hm hn hp hd with he | ⟨l', he, -⟩ | ⟨hk, -, -, i, he, -⟩ | ⟨hk, hb, ⟨bs, he⟩ | ⟨y, -, s, off, -, he⟩⟩
  · rw [he]; cases p.kind <;> rfl
  · rw [he]; cases p.kind <;> rfl
  · rw [he, hk]
  · rw [he]; cases hpk : p.kind <;> simp_all
  · rw [he, addr_dir]; cases hpk : p.kind <;> simp_all

theorem comp_noMods (h : emit o m al = .ok obj) (hm : m.Ok) (hn : NamesOk o m) {p : Link.Piece}
    (hp : p ∈ (obj.toObject.component b).pieces) {d : Link.SDir} (hd : d ∈ p.dirs) :
    Directive.symMods d.directive = [] := by
  rcases comp_dir h hm hn hp hd with he | ⟨l', he, -⟩ | ⟨hk, q, hq, i, he, hi⟩ | ⟨hk, hb, ⟨bs, he⟩ | ⟨y, -, s, off, -, he⟩⟩
  · rw [he]; rfl
  · rw [he]; rfl
  · rw [he]; exact symMods_nil hi.2.1
  · rw [he]; rfl
  · rw [he, addr_dir]; exact addr_mods' s off

theorem comp_labelSize (h : emit o m al = .ok obj) (hm : m.Ok) (hn : NamesOk o m) {p : Link.Piece}
    (hp : p ∈ (obj.toObject.component b).pieces) {d : Link.SDir} (hd : d ∈ p.dirs) {l : String}
    (hl : d.directive = .label l) : d.size = 0 := by
  rcases comp_dir h hm hn hp hd with he | ⟨l', he, hs⟩ | ⟨hk, q, hq, i, he, hi⟩ | ⟨hk, hb, ⟨bs, he⟩ | ⟨y, -, s, off, -, he⟩⟩
  all_goals first | exact hs | (rw [hl] at he; cases he) | (rw [hl, addr_dir] at he; cases he)

theorem comp_defs (h : emit o m al = .ok obj) : (obj.toObject.component b).defs =
    ((m.funcs.zipIdx.map fun q => (q.1, emitFunc o (funcNames m) q.2 q.1 (al q.1))).filter (!·.1.name.internal)).map
      (fun x => ({ name := x.1.name.name, func := true, size := (x.2.map dirSize).sum } : Link.SymDef)) ++
    ((uDefined m).filter (!·.1.name.internal)).map
      (fun x => ({ name := x.1.name.name, func := false, size := x.1.size } : Link.SymDef)) ++
    (m.globals.filter isComm).map
      (fun g => ({ name := g.name.name, func := false, size := g.size, form := .common g.align } : Link.SymDef)) := by
  show obj.defs = _
  rw [(emit_fields h).2.1]; rfl

/-- A common global of external linkage (`isComm`) is a common
definition of its unit's object. -/
theorem comp_def_comm (h : emit o m al = .ok obj) {g : VerifiedCC.IR.Lc.Global} (hg : g ∈ m.globals) (hc : isComm g = true) :
    ({ name := g.name.name, func := false, size := g.size, form := .common g.align } : Link.SymDef) ∈
      (obj.toObject.component b).defs := by
  rw [comp_defs h]
  exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hg, hc⟩))

theorem comp_writable (h : emit o m al = .ok obj) : (obj.toObject.component b).writable =
    (m.globals.filter (!·.readOnly)).map fun g => (symLabel o g.name, g.size) := by
  show obj.writable = _
  rw [(emit_fields h).2.2]; rfl

/-- A definition of an emitted unit: an external function's, an external
stored object's, or a common global's (`isComm`) request. -/
theorem comp_def_all (h : emit o m al = .ok obj) {d : Link.SymDef} (hd : d ∈ (obj.toObject.component b).defs) :
    (∃ f ∈ m.funcs, f.name.internal = false ∧ d.name = f.name.name ∧ d.form = .regular) ∨
      (∃ y ∈ uDefined m, y.1.name.internal = false ∧ d.name = y.1.name.name ∧ d.form = .regular) ∨
      (∃ g ∈ m.globals, isComm g = true ∧
        d = ({ name := g.name.name, func := false, size := g.size, form := .common g.align } : Link.SymDef)) := by
  rw [comp_defs h] at hd
  simp only [List.mem_append, List.mem_map, List.mem_filter, Bool.not_eq_true'] at hd
  rcases hd with (⟨x, ⟨hx, hi⟩, rfl⟩ | ⟨y, ⟨hy, hi⟩, rfl⟩) | ⟨g, ⟨hg, hc⟩, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := hx
    exact .inl ⟨q.1, mem_zipIdx_fst hq, hi, rfl, rfl⟩
  · exact .inr (.inl ⟨y, hy, hi, rfl, rfl⟩)
  · exact .inr (.inr ⟨g, hg, hc, rfl⟩)

/-- A regular definition of an emitted unit is an external function's or
an external stored object's. -/
theorem comp_def_inv (h : emit o m al = .ok obj) {d : Link.SymDef}
    (hd : d ∈ (obj.toObject.component b).defs) (hreg : d.form = .regular) :
    (∃ f ∈ m.funcs, f.name.internal = false ∧ d.name = f.name.name) ∨
      (∃ y ∈ uDefined m, y.1.name.internal = false ∧ d.name = y.1.name.name) := by
  rcases comp_def_all h hd with ⟨f, hf, hi, hn, -⟩ | ⟨y, hy, hi, hn, -⟩ | ⟨g, -, -, rfl⟩
  · exact .inl ⟨f, hf, hi, hn⟩
  · exact .inr ⟨y, hy, hi, hn⟩
  · cases hreg

/-- A common request of an emitted unit is a common global's (`isComm`). -/
theorem comp_def_comm_inv (h : emit o m al = .ok obj) {d : Link.SymDef}
    (hd : d ∈ (obj.toObject.component b).defs) {a : Nat} (ha : d.form = .common a) :
    ∃ g ∈ m.globals, isComm g = true ∧
      d = ({ name := g.name.name, func := false, size := g.size, form := .common g.align } : Link.SymDef) := by
  rcases comp_def_all h hd with ⟨-, -, -, -, hf⟩ | ⟨-, -, -, -, hf⟩ | hc
  · rw [hf] at ha; cases ha
  · rw [hf] at ha; cases ha
  · exact hc

theorem comp_def_func' (h : emit o m al = .ok obj) {f : Mx.Func} (hf : f ∈ m.funcs) (hi : f.name.internal = false) :
    ∃ d ∈ (obj.toObject.component b).defs, d.func = true ∧ d.name = f.name.name ∧ d.form = .regular := by
  rw [comp_defs h]
  obtain ⟨i, hfi⟩ := mem_zipIdx_of hf
  exact ⟨_, List.mem_append_left _ <| List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr
    ⟨List.mem_map_of_mem (f := fun q : Mx.Func × Nat => (q.1, emitFunc o (funcNames m) q.2 q.1 (al q.1))) hfi, by simp [hi]⟩)),
    rfl, rfl, rfl⟩

theorem comp_def_func (h : emit o m al = .ok obj) {f : Mx.Func} (hf : f ∈ m.funcs) (hi : f.name.internal = false) :
    ∃ d ∈ (obj.toObject.component b).defs, d.name = f.name.name := by
  obtain ⟨d, hd, -, hn, -⟩ := comp_def_func' (b := b) h hf hi
  exact ⟨d, hd, hn⟩

/-- A function definition of an object is one of its unit's functions. -/
theorem comp_def_inv_func (h : emit o m al = .ok obj) {d : Link.SymDef} (hd : d ∈ (obj.toObject.component b).defs)
    (hfn : d.func = true) : ∃ f ∈ m.funcs, f.name.internal = false ∧ d.name = f.name.name := by
  rw [comp_defs h] at hd
  simp only [List.mem_append, List.mem_map, List.mem_filter, Bool.not_eq_true'] at hd
  rcases hd with (⟨x, ⟨hx, hi⟩, rfl⟩ | ⟨y, ⟨hy, hi⟩, rfl⟩) | ⟨g, -, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := hx
    exact ⟨q.1, mem_zipIdx_fst hq, hi, rfl⟩
  · cases hfn
  · cases hfn

theorem comp_def_obj (h : emit o m al = .ok obj) {y : DTriple} (hy : y ∈ uDefined m) (hi : y.1.name.internal = false) :
    ∃ d ∈ (obj.toObject.component b).defs, d.name = y.1.name.name := by
  rw [comp_defs h]
  exact ⟨_, List.mem_append_left _ <| List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hy, by simp [hi]⟩)), rfl⟩

theorem filter_map_sublist {α β : Type} (P : α → Bool) (g g' : α → β) (hg : ∀ x, P x = true → g x = g' x) :
    ∀ l : List α, ((l.filter P).map g).Sublist (l.map g')
  | [] => List.Sublist.slnil
  | x :: l => by
    by_cases hp : P x = true
    · simp only [List.filter_cons, hp, ite_true, List.map_cons, hg x hp]
      exact (filter_map_sublist P g g' hg l).cons_cons _
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ite_false, List.map_cons]
      exact (filter_map_sublist P g g' hg l).cons _

theorem comp_defs_names (h : emit o m al = .ok obj) :
    ((obj.toObject.component b).defs.map (·.name)).Sublist
      (m.funcs.zipIdx.map (fun p => symLabel o p.1.name) ++ (uDefined m).map (fun x => symLabel o x.1.name) ++
        (m.globals.filter isComm).map (symLabel o ·.name)) := by
  rw [comp_defs h, List.map_append, List.map_append, List.map_map, List.map_map, List.map_map]
  refine List.Sublist.append (List.Sublist.append ?_ ?_) ?_
  rotate_right
  · refine (List.map_congr_left fun g hg => ?_) ▸ List.Sublist.refl _
    have hc := (List.mem_filter.mp hg).2
    simp only [isComm, Bool.and_eq_true, Bool.not_eq_true'] at hc
    simp [symLabel, hc.1.2]
  · have := filter_map_sublist (fun x : Mx.Func × Code => !x.1.name.internal) (fun x => x.1.name.name)
      (fun x => symLabel o x.1.name) (fun x hx => by simp only [Bool.not_eq_true'] at hx; simp [symLabel, hx])
      (m.funcs.zipIdx.map fun q => (q.1, emitFunc o (funcNames m) q.2 q.1 (al q.1)))
    rw [List.map_map] at this
    exact this
  · exact filter_map_sublist _ _ _ (fun x hx => by simp only [Bool.not_eq_true'] at hx; simp [symLabel, hx]) _

theorem comp_defs_nodup (h : emit o m al = .ok obj) (hn : NamesOk o m) :
    ((obj.toObject.component b).defs.map (·.name)).Nodup :=
  (comp_defs_names h).nodup (syms_comm_nodup hn)

theorem comp_def_label (h : emit o m al = .ok obj) (hb : b.length = obj.sections.length) {d : Link.SymDef}
    (hd : d ∈ (obj.toObject.component b).defs) (hreg : d.form = .regular) :
    d.name ∈ (obj.toObject.component b).labels := by
  rw [(comp_labels_perm h hb).mem_iff]
  unfold uLabels
  refine List.mem_append_right _ (List.mem_append_left _ ?_)
  rcases comp_def_inv h hd hreg with ⟨f, hf, hi, hn⟩ | ⟨y, hy, hi, hn⟩
  · obtain ⟨k, hk⟩ := mem_zipIdx_of hf
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hk, by simp [symLabel, hi, hn]⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨y, hy, by simp [symLabel, hi, hn]⟩)

theorem elabs_uData (k : Link.SecKind) :
    elabs (uData o m k) = ((uDefined m).filter (·.2.2 == k)).map (fun x => symLabel o x.1.name) := by
  simp only [uData, elabs_flatMap, elabs_emitGlobal]
  exact flatMap_single _ _

/-- A stored object's (`stored`) label is in a piece of its section. -/
theorem comp_global_piece (h : emit o m al = .ok obj) (hb : b.length = obj.sections.length) {y : DTriple}
    (hy : y ∈ uDefined m) : ∃ p ∈ (obj.toObject.component b).pieces, p.kind = y.2.2 ∧
      symLabel o y.1.name ∈ p.labels := by
  have hmem : symLabel o y.1.name ∈ elabs (uData o m y.2.2) := by
    rw [elabs_uData]; exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hy, by simp⟩)
  have hne : (uData o m y.2.2).isEmpty = false := by
    cases he : uData o m y.2.2 with
    | nil => rw [he] at hmem; cases hmem
    | cons _ _ => rfl
  have hx : (y.2.2, uData o m y.2.2) ∈ uParts o m al := by
    have ht := (uDefined_mem hy).2.2.2
    simp only [uParts, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, hne, Bool.not_false, and_true]
    cases hk : y.2.2 with
    | text => exact absurd hk ht
    | rodata => exact .inr (.inl rfl)
    | data => exact .inr (.inr (.inl rfl))
    | bss => exact .inr (.inr (.inr rfl))
  obtain ⟨p, hp, hk, hd⟩ := comp_piece_of h hb hx
  refine ⟨p, hp, hk, ?_⟩
  show symLabel o y.1.name ∈ dlabs p.dirs
  rw [hd, lower_labels]
  exact List.mem_cons_of_mem _ hmem

end unit

/-! ## Labels of distinct tags are distinct -/

section tags

theorem split_ch (c : Char) : ∀ {a b x y : List Char}, c ∉ a → c ∉ b → a ++ c :: x = b ++ c :: y → a = b ∧ x = y
  | [], [], _, _, _, _, h => by simpa using h
  | [], d :: b, _, _, _, hb, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) hb
  | d :: a, [], _, _, ha, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) ha
  | d :: a, e :: b, _, _, ha, hb, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have := split_ch c (fun hm => ha (.tail _ hm)) (fun hm => hb (.tail _ hm)) h
    exact ⟨by rw [this.1], this.2⟩

/-- Split at the last occurrence of `c`. -/
theorem split_ch_rev (c : Char) {a b x y : List Char} (hx : c ∉ x) (hy : c ∉ y) (h : a ++ c :: x = b ++ c :: y) :
    a = b ∧ x = y := by
  have h' := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append] at h'
  have := split_ch c (by simpa using hx) (by simpa using hy) h'
  exact ⟨List.reverse_inj.mp this.2, List.reverse_inj.mp this.1⟩

def hexOf (c : Char) : Nat := ((List.range 16).find? (fun d => Nat.digitChar d == c)).getD 0

theorem hexOf_digit : ∀ d, d < 16 → hexOf (Nat.digitChar d) = d := by decide

theorem digit_ne_us : ∀ d, d < 16 → Nat.digitChar d ≠ '_' := by decide

abbrev hexStep (a : Nat) (c : Char) : Nat := 16 * a + hexOf c

theorem hex_toDigits (n : Nat) : (Nat.toDigits 16 n).foldl hexStep 0 = n := by
  induction n using Nat.base_induction 16 (by decide) with
  | single m hm => rw [Nat.toDigits_of_lt_base hm]; simp [hexStep, hexOf_digit m hm]
  | digit m k hk hm ih =>
    rw [← Nat.toDigits_append_toDigits (by decide) hm hk, List.foldl_append, ih, Nat.toDigits_of_lt_base hk]
    simp [hexStep, hexOf_digit k hk]

theorem mem_toDigits16 {c : Char} (n : Nat) (h : c ∈ Nat.toDigits 16 n) : ∃ d, d < 16 ∧ c = Nat.digitChar d := by
  induction n using Nat.base_induction 16 (by decide) with
  | single m hm => rw [Nat.toDigits_of_lt_base hm] at h; exact ⟨m, hm, List.mem_singleton.mp h⟩
  | digit m k hk hm ih =>
    rw [← Nat.toDigits_append_toDigits (by decide) hm hk, Nat.toDigits_of_lt_base hk] at h
    rcases List.mem_append.mp h with h | h
    · exact ih h
    · exact ⟨k, hk, List.mem_singleton.mp h⟩

theorem us_not_toDigits16 (n : Nat) : '_' ∉ Nat.toDigits 16 n := by
  intro h
  obtain ⟨d, hd, he⟩ := mem_toDigits16 n h
  exact digit_ne_us d hd he.symm

theorem toDigits16_inj {a b : Nat} (h : Nat.toDigits 16 a = Nat.toDigits 16 b) : a = b := by
  rw [← hex_toDigits a, ← hex_toDigits b, h]

abbrev encL (c : Char) : List Char := (encChar c).toList

theorem encL_eq (c : Char) : encL c = if c.isAlphanum then [c] else '_' :: (Nat.toDigits 16 c.toNat ++ ['_']) := by
  unfold encL encChar
  split
  · simp [Char.toString]
  · simp [String.toList_append, String.toList_ofList, us_toList]

theorem encTag_toList (t : String) : (encTag t).toList = t.toList.flatMap encL := by
  simp only [encTag, String.toList_join, List.flatMap, List.map_map]; rfl

theorem us_not_alnum : '_'.isAlphanum = false := by decide

theorem encL_ne_nil (c : Char) : encL c ≠ [] := by
  rw [encL_eq]; split <;> simp

theorem encL_inj : ∀ {a b : List Char}, a.flatMap encL = b.flatMap encL → a = b
  | [], [], _ => rfl
  | [], d :: b, h => by
    simp only [List.flatMap_nil, List.flatMap_cons] at h
    exact absurd (List.append_eq_nil_iff.mp h.symm).1 (encL_ne_nil d)
  | c :: a, [], h => by
    simp only [List.flatMap_nil, List.flatMap_cons] at h
    exact absurd (List.append_eq_nil_iff.mp h).1 (encL_ne_nil c)
  | c :: a, d :: b, h => by
    simp only [List.flatMap_cons] at h
    rw [encL_eq, encL_eq] at h
    by_cases hc : c.isAlphanum = true <;> by_cases hd : d.isAlphanum = true <;>
      simp only [hc, hd, ite_true, Bool.false_eq_true, ite_false, List.singleton_append, List.cons_append,
        List.cons.injEq, List.append_assoc] at h
    · obtain ⟨rfl, h⟩ := h; rw [encL_inj h]
    · obtain ⟨rfl, -⟩ := h; rw [us_not_alnum] at hc; cases hc
    · obtain ⟨rfl, -⟩ := h; rw [us_not_alnum] at hd; cases hd
    · obtain ⟨-, h⟩ := h
      obtain ⟨h1, h2⟩ := split_ch '_' (us_not_toDigits16 _) (us_not_toDigits16 _) (by simpa using h)
      have hcd : c = d := (char_eq_iff c d).mpr (toDigits16_inj h1)
      subst hcd; rw [encL_inj h2]

theorem encTag_inj {t t' : String} (h : encTag t = encTag t') : t = t' := by
  have h' := congrArg String.toList h
  rw [encTag_toList, encTag_toList] at h'
  exact String.toList_inj.mp (encL_inj h')

theorem LocalLbl.tail_us (x : LocalLbl) : '_' ∉ x.tail := by
  cases x <;> simp only [LocalLbl.tail]
  · decide
  · exact Nat.underscore_not_in_toDigits
  · simp only [List.mem_cons, not_or]; exact ⟨by decide, Nat.underscore_not_in_toDigits⟩
  · decide
  · simp only [List.mem_cons, List.mem_append, not_or]
    exact ⟨by decide, Nat.underscore_not_in_toDigits, by decide, Nat.underscore_not_in_toDigits⟩

/-- Local labels of two tags agree only for one tag. -/
theorem LocalLbl.tag_eq {o o' : Opts} {x y : LocalLbl} (h : x.str o = y.str o') : o.unitTag = o'.unitTag := by
  have h' := congrArg String.toList h
  rw [LocalLbl.str_toList, LocalLbl.str_toList] at h'
  have e : ∀ (A D T : List Char), A ++ '_' :: D ++ '_' :: T = (A ++ '_' :: D) ++ '_' :: T := by simp
  rw [e, e] at h'
  obtain ⟨h1, -⟩ := split_ch_rev '_' (LocalLbl.tail_us x) (LocalLbl.tail_us y) h'
  obtain ⟨h2, -⟩ := split_ch_rev '_' Nat.underscore_not_in_toDigits Nat.underscore_not_in_toDigits h1
  have h3 := List.append_cancel_left h2
  exact encTag_inj (String.toList_inj.mp h3)

theorem secTagL_head : ∀ k : Link.SecKind, ∃ c r, secTagL k = c :: r ∧ c ≠ '.' ∧
    ∀ k' : Link.SecKind, ∀ r', secTagL k' = c :: r' → k' = k := by
  intro k; cases k <;> refine ⟨_, _, rfl, by decide, fun k' r' h => ?_⟩ <;> cases k' <;> simp [secTagL] at h ⊢

theorem startLabel_tag {o o' : Opts} {k k' : Link.SecKind} (h : startLabel o k = startLabel o' k') :
    o.unitTag = o'.unitTag := by
  have h' := congrArg String.toList h
  rw [startLabel_toList, startLabel_toList, secTag_toList, secTag_toList] at h'
  simp only [List.append_assoc] at h'
  have h1 := List.append_cancel_left h'
  have hk : k = k' := by
    obtain ⟨c, r, hc, -, hu⟩ := secTagL_head k'
    obtain ⟨c', r', hc', -, -⟩ := secTagL_head k
    rw [hc, hc'] at h1
    simp only [List.cons_append, List.cons.injEq] at h1
    rw [h1.1] at hc'
    exact hu k r' hc'
  subst hk
  have h2 := List.append_cancel_left h1
  have h3 := List.append_cancel_left h2
  exact encTag_inj (String.toList_inj.mp h3)

theorem start_ne_loc' (o o' : Opts) (k : Link.SecKind) (x : LocalLbl) : startLabel o k ≠ x.str o' := by
  intro h
  have h' := congrArg String.toList h
  obtain ⟨r, hr⟩ := x.str_cons o'
  rw [hr, startLabel_cons] at h'
  simp at h'

theorem symLabel_toList' (o : Opts) (g : SymRef) (hi : g.internal = true) :
    (symLabel o g).toList = o.unitTag.toList ++ '.' :: g.name.toList := by
  rw [symLabel_toList]; simp [hi]

/-- An internal symbol's label is a prefix, `.`, and a tail without `.`:
the tag and a plain name (`tag ++ "." ++ name`); or a prefix `U`, `.`,
an owner `w` without `.` (`OwnedTail`) and a number, where `U` is
`tag ++ "..str"` (`tag..str.w.N`, a literal's, `LitName`) or
`tag ++ "." ++ n`, `n` without `.` and not `str` (`tag.n.w.N`, a
block-scope static's, `StaticName`). -/
theorem int_split (o : Opts) {g : SymRef} (hi : g.internal = true) (hg : RefOk g) :
    ∃ T tl, (symLabel o g).toList = T ++ '.' :: tl ∧ '.' ∉ tl ∧
      ((T = o.unitTag.toList ∧ NameOk g.name ∧ tl = g.name.toList) ∨
        (∃ U w, T = U ++ '.' :: w ∧ '.' ∉ w ∧ (∃ c cs, tl = c :: cs ∧ c.isDigit = true) ∧
          (U = o.unitTag.toList ++ ['.', '.', 's', 't', 'r'] ∨
            ∃ n, U = o.unitTag.toList ++ '.' :: n ∧ '.' ∉ n ∧ n ≠ ['s', 't', 'r']))) := by
  rcases hg with hg | ⟨-, r, hs, w, c, cs, hr, -, hw, -, hd⟩ |
      ⟨-, n, r, hs, hdot, hstr, -, w, c, cs, hr, -, hw, -, hd⟩
  · exact ⟨_, _, symLabel_toList' o g hi, hg.2.2.2.2, .inl ⟨rfl, hg, rfl⟩⟩
  · refine ⟨(o.unitTag.toList ++ ['.', '.', 's', 't', 'r']) ++ '.' :: w, c :: cs, ?_, fun hm => ?_,
      .inr ⟨_, w, rfl, hw, ⟨c, cs, rfl, hd c List.mem_cons_self⟩, .inl rfl⟩⟩
    · rw [symLabel_toList' o g hi, hs, hr]; simp
    · have := hd _ hm; revert this; decide
  · refine ⟨(o.unitTag.toList ++ '.' :: n) ++ '.' :: w, c :: cs, ?_, fun hm => ?_,
      .inr ⟨_, w, rfl, hw, ⟨c, cs, rfl, hd c List.mem_cons_self⟩, .inr ⟨n, rfl, hdot, hstr⟩⟩⟩
    · rw [symLabel_toList' o g hi, hs, hr]; simp
    · have := hd _ hm; revert this; decide

theorem sym_cross {o o' : Opts} (hne : o.unitTag ≠ o'.unitTag) {g g' : SymRef} (hg : RefOk g)
    (hg' : RefOk g') (h : symLabel o g = symLabel o' g') : g.internal = false ∧ g'.internal = false := by
  have h' := congrArg String.toList h
  have ext : ∀ {x : SymRef}, RefOk x → x.internal = false → '.' ∉ x.name.toList := by
    rintro x (hx | ⟨hx, -⟩ | ⟨hx, -⟩) hxi
    · exact hx.2.2.2.2
    · rw [hx] at hxi; cases hxi
    · rw [hx] at hxi; cases hxi
  cases hi : g.internal <;> cases hi' : g'.internal
  · exact ⟨rfl, rfl⟩
  · rw [symLabel_toList' o' g' hi'] at h'
    simp only [symLabel, hi, Bool.false_eq_true, ite_false] at h'
    exact absurd (h' ▸ List.mem_append_right _ List.mem_cons_self) (ext hg hi)
  · rw [symLabel_toList' o g hi] at h'
    simp only [symLabel, hi', Bool.false_eq_true, ite_false] at h'
    exact absurd (h' ▸ List.mem_append_right _ List.mem_cons_self) (ext hg' hi')
  · exfalso
    obtain ⟨T, tl, he, hd, hc⟩ := int_split o hi hg
    obtain ⟨T', tl', he', hd', hc'⟩ := int_split o' hi' hg'
    rw [he, he'] at h'
    obtain ⟨hT, htl⟩ := split_ch_rev '.' hd hd' h'
    have nstart : ∀ {n : String} {c : Char} {cs : List Char}, NameOk n → n.toList = c :: cs → c.isDigit = true →
        False := by
      intro n c cs hn hs hc
      obtain ⟨c0, cs0, hs0, hc0, -⟩ := isPlain_iff.mp hn.1
      rw [hs] at hs0
      obtain ⟨rfl, rfl⟩ := List.cons.inj hs0
      rw [digit_not_start hc] at hc0; cases hc0
    -- A literal's prefix `t..str` is a static's `t'.n` only for `n = str`.
    have litStatic : ∀ {t t' n : List Char}, '.' ∉ n → n ≠ ['s', 't', 'r'] →
        t ++ ['.', '.', 's', 't', 'r'] = t' ++ '.' :: n → False := by
      intro t t' n hdn hsn e
      have e' : (t ++ ['.']) ++ '.' :: ['s', 't', 'r'] = t' ++ '.' :: n := by simpa using e
      exact hsn (split_ch_rev '.' (by decide) hdn e').2.symm
    rcases hc with ⟨rfl, hn, rfl⟩ | ⟨U, w, rfl, hw, ⟨c, cs, rfl, hcd⟩, hU⟩ <;>
      rcases hc' with ⟨rfl, hn', rfl⟩ | ⟨U', w', rfl, hw', ⟨c', cs', rfl, hcd'⟩, hU'⟩
    · exact hne (String.toList_inj.mp hT)
    · exact nstart hn htl hcd'
    · exact nstart hn' htl.symm hcd
    · -- Past the owner, the prefixes agree: `tag..str` or `tag.n`.
      obtain ⟨E, -⟩ := split_ch_rev '.' hw hw' hT
      rcases hU with hU | ⟨n, hU, hdn, hsn⟩ <;> rcases hU' with hU' | ⟨n', hU', hdn', hsn'⟩ <;>
        rw [hU, hU'] at E
      · exact hne (String.toList_inj.mp (List.append_cancel_right E))
      · exact litStatic hdn' hsn' E
      · exact litStatic hdn hsn E.symm
      · exact hne (String.toList_inj.mp (split_ch_rev '.' hdn hdn' E).1)

end tags

/-! ## Labels across units -/

section cross
variable {o o' : Opts} {m m' : Mx.Unit} {a a' : Mx.Func → Assignment}

/-- `l` is the label of an external symbol the unit defines. -/
def ExtSym (m : Mx.Unit) (l : String) : Prop :=
  (∃ f ∈ m.funcs, f.name.internal = false ∧ l = f.name.name) ∨
    (∃ y ∈ uDefined m, y.1.name.internal = false ∧ l = y.1.name.name)

/-- The classes of an emitted unit's labels. -/
theorem uLabels_cases (hn : NamesOk o m) {l : String} (hl : l ∈ uLabels o m a) :
    (∃ k, l = startLabel o k) ∨ (∃ x : LocalLbl, l = x.str o) ∨
      ∃ g, ((∃ f ∈ m.funcs, f.name = g) ∨ (∃ y ∈ uDefined m, y.1.name = g)) ∧ g ∈ unitRefs o m ∧ l = symLabel o g := by
  rcases mem_uLabels hl with ⟨x, -, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨x, rfl⟩
  · exact .inl ⟨_, rfl⟩
  · exact .inr (.inr ⟨_, .inl ⟨q.1, mem_zipIdx_fst hq, rfl⟩, func_ref (mem_zipIdx_fst hq), rfl⟩)
  · exact .inr (.inr ⟨_, .inr ⟨y, hy, rfl⟩, glob_ref (uDefined_mem hy).1, rfl⟩)
  · exact .inr (.inl ⟨x, rfl⟩)

theorem extSym_of {g : SymRef} (hg : (∃ f ∈ m.funcs, f.name = g) ∨ (∃ y ∈ uDefined m, y.1.name = g))
    (hi : g.internal = false) : ExtSym m (symLabel o g) := by
  have e : symLabel o g = g.name := by simp [symLabel, hi]
  rw [e]
  rcases hg with ⟨f, hf, rfl⟩ | ⟨y, hy, rfl⟩
  · exact .inl ⟨f, hf, hi, rfl⟩
  · exact .inr ⟨y, hy, hi, rfl⟩

/-- **A label of two units of distinct tags** is the name of an external
symbol both define. -/
theorem uLabels_cross (hne : o.unitTag ≠ o'.unitTag) (hn : NamesOk o m) (hn' : NamesOk o' m') {l : String}
    (hl : l ∈ uLabels o m a) (hl' : l ∈ uLabels o' m' a') : ExtSym m l ∧ ExtSym m' l := by
  rcases uLabels_cases hn hl with ⟨k, rfl⟩ | ⟨x, rfl⟩ | ⟨g, hgm, hgr, rfl⟩ <;>
    rcases uLabels_cases hn' hl' with ⟨k', he⟩ | ⟨x', he⟩ | ⟨g', hgm', hgr', he⟩
  · exact absurd (startLabel_tag he) hne
  · exact absurd he (start_ne_loc' _ _ _ _)
  · exact absurd he.symm ((symLabel_facts hn' hgr').ne_start o k)
  · exact absurd he.symm (start_ne_loc' _ _ _ _)
  · exact absurd (LocalLbl.tag_eq he) hne
  · exact absurd he.symm ((symLabel_facts hn' hgr').ne_loc o x)
  · exact absurd he ((symLabel_facts hn hgr).ne_start o' k')
  · exact absurd he ((symLabel_facts hn hgr).ne_loc o' x')
  · obtain ⟨hi, hi'⟩ := sym_cross hne (hn.plain g hgr) (hn'.plain g' hgr') he
    exact ⟨extSym_of hgm hi, he ▸ extSym_of hgm' hi'⟩

end cross

/-! ## The compiled units -/

section setting
open LeanCFrontend VerifiedCC.Proof.Iface
open VerifiedCC.IR hiding Label
open VerifiedCC.Proof.Lower (srcL Profiles lower_ok)

/-- The allocated selected unit of a lowered unit compiled with options
`o`, as emitted: the middle end's output after the passes of `o`'s level
(`middleAt o`), selected with `o`'s optional rules (`selectFor`). -/
abbrev mOf (o : Opts) (U : Lc.Unit) : Mx.Unit := prepare (selectFor o (middleAt o U))

/-- Units that compile to `objs`, placed at `bases`, under Theorem 1's
link premises. -/
structure Setting (units : List (Opts × Ast.Program)) (lcs : List Lc.Unit) (objs : List Obj)
    (bases : List (List Nat)) : Prop where
  pipe : Pipeline units lcs objs
  tags : ∀ u ∈ units, u.1.TagOk
  nodup : (units.map (·.1.unitTag)).Nodup
  /-- The units as resolution among the compiled units leaves them are
  well-formed (Theorem 1's premise): `srcJ`, each shadowed common a
  declaration. `srcAt` also rewrites the common definitions whose winning
  regular provider is foreign. -/
  wf : (srcJ LeanCFrontend.Target.x86_64_linux units).WF
  blen : bases.length = objs.length
  bs : ∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length

/-- Unit `i`: its options and source, lowering, object and bases. -/
structure At (units : List (Opts × Ast.Program)) (lcs : List Lc.Unit) (objs : List Obj) (bases : List (List Nat))
    (i : Nat) (o : Opts) (P : Ast.Program) (U : Lc.Unit) (obj : Obj) (b : List Nat) : Prop where
  unit : units[i]? = some (o, P)
  lc : lcs[i]? = some U
  low : lower P = .ok U
  hobj : objs[i]? = some obj
  base : bases[i]? = some b
  len : b.length = obj.sections.length
  emit : emit o (mOf o U) place = .ok obj
  ok : (mOf o U).Ok
  names : NamesOk' o (mOf o U)
  tag : TagOk o.unitTag

variable {units : List (Opts × Ast.Program)} {lcs : List Lc.Unit} {objs : List Obj} {bases : List (List Nat)}

theorem Setting.lower (hS : Setting units lcs objs bases) : (units.map (·.2)).mapM lower = .ok lcs := by
  rw [List.mapM_map]; exact hS.pipe.1

/-- The interface facts of the selected units at the units as the link
resolves them with no foreign components (`srcJ`, `Proof.Iface.srcAt_nil`). -/
theorem Setting.ifaceJ (hS : Setting units lcs objs bases) :
    Proof.Emit.IfaceMx (units.map (·.1))
      ((Select.selUnits (rulesOf (units.map (·.1))) (middles (units.map (·.1)) lcs)).map prepare)
      (Target.Open.ifaceOf (srcAt LeanCFrontend.Target.x86_64_linux units []) []) :=
  Proof.Iface.ifaceMx_at hS.lower (emit_of_pipeline hS.pipe).1 (emit_of_pipeline hS.pipe).2
    (by rw [Proof.Iface.srcAt_nil]; exact hS.wf) []

theorem Setting.ps_get (hS : Setting units lcs objs bases) {i : Nat} {o : Opts} {P : Ast.Program}
    (h : units[i]? = some (o, P)) : (units.map (·.2))[i]? = some P := by
  simp [List.getElem?_map, h]

/-- Unit `i` of the allocated selected units of the link is `mOf o U`:
the link's selection uses unit `i`'s options' rules and
compare-and-branch mode (`rulesOf`). -/
theorem At.ms_get {i o P U obj b} (hA : At units lcs objs bases i o P U obj b) :
    ((Select.selUnits (rulesOf (units.map (·.1))) (middles (units.map (·.1)) lcs)).map prepare)[i]? =
      some (mOf o U) := by
  have h : rulesOf (units.map (·.1)) i = (rulesFor o, cmpBrFor o) := by simp [rulesOf, optsOf, List.getElem?_map, hA.unit]
  have ho : optsAt (units.map (·.1)) i = o := by simp [optsAt, optsOf, List.getElem?_map, hA.unit]
  rw [ms_get_of hA.lc, h, ho]; rfl

theorem Setting.objs_len (hS : Setting units lcs objs bases) : objs.length = lcs.length := by
  have he := emit_of_pipeline hS.pipe
  rw [objs_length _ _ _ he.1 he.2]; simp

theorem Setting.at_of_lt (hS : Setting units lcs objs bases) {i : Nat} (hi : i < objs.length) :
    ∃ o P U obj b, At units lcs objs bases i o P U obj b := by
  have hlc : i < lcs.length := hS.objs_len ▸ hi
  have hU : lcs[i]? = some lcs[i] := List.getElem?_eq_getElem hlc
  obtain ⟨P, hP, hlow⟩ := lower_get_right hS.lower hU
  have hun : i < units.length := by rw [hS.pipe.2.2.1]; exact hlc
  obtain ⟨⟨o, P'⟩, hu0⟩ : ∃ x, units[i]? = some x := ⟨_, List.getElem?_eq_getElem hun⟩
  have hP' : P' = P := by
    have := hS.ps_get hu0; rw [hP] at this; cases this; rfl
  have hu : units[i]? = some (o, P) := by rw [hu0, hP']
  have he := emit_of_pipeline hS.pipe
  obtain ⟨obj, ho, hem⟩ := objs_get _ _ _ he.1 he.2 i _ (ms_get_of hU)
  have hopt : optsOf (units.map (·.1)) i = o := by simp [optsOf, List.getElem?_map, hu]
  simp only [rulesOf, optsAt, hopt] at hem
  obtain ⟨b, hb⟩ : ∃ b, bases[i]? = some b := ⟨_, List.getElem?_eq_getElem (by rw [hS.blen]; exact hi)⟩
  have hmem : lcs[i] ∈ lcs := List.getElem_mem hlc
  have htag : TagOk o.unitTag := hS.tags _ (List.mem_of_getElem? hu)
  have hm := List.mem_of_getElem? (middles_get (os := units.map (·.1)) hU)
  have hck := hS.pipe.2.2.2.2.2 _ hm
  rw [show optsAt (units.map (·.1)) i = o from hopt] at hck
  refine ⟨o, P, lcs[i], obj, b, hu, hU, hlow, ho, hb, hS.bs i obj b ho hb, hem, ?_, ?_, htag⟩
  · exact Proof.Destruct.prepare_ok (Select.Select.ok_of_cfgOk (middleAt_cfgOk (hS.pipe.2.2.2.2.1 _ hmem).1 hck.2)
      hck.1)
  · exact Proof.Destruct.namesOk'_prepare (namesOk'_of hlow htag)

theorem placedComps_get {i : Nat} {obj : Obj} {b : List Nat} (ho : objs[i]? = some obj) (hb : bases[i]? = some b) :
    (placedComps (objs.map Obj.toObject) bases)[i]? = some (obj.toObject.component b) := by
  unfold placedComps
  rw [List.getElem?_map]
  have : ((objs.map Obj.toObject).zip bases)[i]? = some (obj.toObject, b) := by
    rw [List.getElem?_zip_eq_some]; exact ⟨by simp [List.getElem?_map, ho], hb⟩
  rw [this]; rfl

theorem Setting.at_of_mem (hS : Setting units lcs objs bases) {c : Link.Component}
    (hc : c ∈ placedComps (objs.map Obj.toObject) bases) :
    ∃ i o P U obj b, At units lcs objs bases i o P U obj b ∧ c = obj.toObject.component b ∧
      (placedComps (objs.map Obj.toObject) bases)[i]? = some c := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have hi' : i < objs.length := by simp [placedComps] at hi; omega
  obtain ⟨o, P, U, obj, b, hA⟩ := hS.at_of_lt hi'
  have hg := placedComps_get hA.hobj hA.base
  refine ⟨i, o, P, U, obj, b, hA, ?_, List.getElem?_eq_getElem hi⟩
  rw [List.getElem?_eq_getElem hi] at hg
  exact Option.some.inj hg

theorem At.unique {i o P U obj b o' P' U' obj' b'} (h : At units lcs objs bases i o P U obj b)
    (h' : At units lcs objs bases i o' P' U' obj' b') : o = o' ∧ P = P' ∧ U = U' ∧ obj = obj' ∧ b = b' := by
  have e1 := h.unit.symm.trans h'.unit
  have e2 := h.lc.symm.trans h'.lc
  have e3 := h.hobj.symm.trans h'.hobj
  have e4 := h.base.symm.trans h'.base
  simp only [Option.some.injEq, Prod.mk.injEq] at e1 e2 e3 e4
  exact ⟨e1.1, e1.2, e2, e3, e4⟩

theorem Setting.at_of_ps (hS : Setting units lcs objs bases) {i : Nat} {P : Ast.Program}
    (h : (units.map (·.2))[i]? = some P) : ∃ o U obj b, At units lcs objs bases i o P U obj b := by
  rw [List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨⟨o, P'⟩, hu, rfl⟩ := h
  have hi : i < objs.length := by
    have := (List.getElem?_eq_some_iff.mp hu).1
    rw [hS.objs_len, ← hS.pipe.2.2.1]; exact this
  obtain ⟨o', P'', U, obj, b, hA⟩ := hS.at_of_lt hi
  have e := hA.unit.symm.trans hu
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨o', U, obj, b, hA⟩

theorem At.lowU {i o P U obj b} (hA : At units lcs objs bases i o P U obj b) :
    Lower.unit Target.x86_64_linux P true = .ok U := (lower_ok hA.low).2.2

theorem mOf_funcs (o : Opts) (U : Lc.Unit) :
    (mOf o U).funcs = U.funcs.map fun f => prepareFunc (Select.selFunc (rulesFor o) (cmpBrFor o) (postFunc o U f)) :=
  (unit_select_middleAt o U).2.2

theorem mOf_globals (o : Opts) (U : Lc.Unit) : (mOf o U).globals = U.globals := (unit_select_middleAt o U).1
theorem mOf_decls (o : Opts) (U : Lc.Unit) : (mOf o U).decls = U.decls := (unit_select_middleAt o U).2.1

theorem mem_uDefined {m : Mx.Unit} {y : Lc.Global} (hy : y ∈ m.globals) {items : Array LeanCFrontend.Ast.DataItem}
    (hi : stored y = some items) : (y, items, globalKind y items) ∈ uDefined m := by
  unfold uDefined
  exact List.mem_filterMap.mpr ⟨y, hy, by simp [hi]⟩

/-- A global of internal name is not common (`isComm`). -/
theorem isComm_of_internal {g : Lc.Global} (h : g.name.internal = true) : isComm g = false := by
  simp [isComm, h]

/-- A stored object (`uDefined`) of external name is not common: a
common one (`isComm`) is not stored. -/
theorem common_of_uDefined {m : Mx.Unit} {y : Lc.Global × Array LeanCFrontend.Ast.DataItem × Link.SecKind}
    (hy : y ∈ uDefined m) (hi : y.1.name.internal = false) : y.1.common = false := by
  have hc := (stored_some (uDefined_stored hy)).2
  have hin := (uDefined_mem hy).2.1
  unfold isComm at hc
  rw [hi, hin] at hc
  simpa using hc

/-- **The source of an external symbol a compiled unit defines**: a
symbol of the linked units, of which the unit has a definition. -/
theorem Setting.ext_src_fun (hS : Setting units lcs objs bases) {i o P U obj b} (hA : At units lcs objs bases i o P U obj b)
    {f : Mx.Func} (hf : f ∈ (mOf o U).funcs) (hi : f.name.internal = false) :
    (srcOf LeanCFrontend.Target.x86_64_linux units).funDefs ⟨none, f.name.name⟩ ≠ [] := by
  have hP := hS.ps_get hA.unit
  rw [mOf_funcs] at hf
  obtain ⟨fn, hfn, rfl⟩ := List.mem_map.mp hf
  obtain ⟨fd, hfd, bd, hb, hfb⟩ := funcsOf_mem_right (Proof.Lower.unit_funcs hA.lowU) fn hfn
  have hname : fn.name = Lower.refOf fd.symbol fd.linkage := Proof.Lower.func_name hfb
  have hi' : (Lower.refOf fd.symbol fd.linkage).internal = false := by
    rw [← hname, ← (funcA_post (opt := rulesFor o) (cb := cmpBrFor o) o U fn).1]; exact hi
  have hext := refOf_internal.mp hi'
  have hsym : C.symOf i fd.symbol fd.linkage = ⟨none, (prepareFunc (Select.selFunc (rulesFor o) (cmpBrFor o) (postFunc o U fn))).name.name⟩ := by
    rw [(funcA_post (opt := rulesFor o) (cb := cmpBrFor o) o U fn).1, hname]; simp [C.symOf, hext, Lower.refOf]
  rw [← hsym]
  exact List.ne_nil_of_mem (a := (i, fd, bd)) (List.mem_filterMap.mpr ⟨(i, fd), mem_funDecls hP hfd, by simp [hb]⟩)

theorem Setting.ext_src (hS : Setting units lcs objs bases) {i o P U obj b} (hA : At units lcs objs bases i o P U obj b)
    {l : String} (hx : ExtSym (mOf o U) l) : (⟨none, l⟩ : C.Sym) ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).syms ∧
      ((∃ x ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).funDefs ⟨none, l⟩, x.1 = i) ∨
        (∃ x ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).objDefs ⟨none, l⟩, x.1 = i ∧ x.2.common = false)) := by
  have hP := hS.ps_get hA.unit
  rcases hx with ⟨f, hf, hi, rfl⟩ | ⟨y, hy, hi, rfl⟩
  · rw [mOf_funcs] at hf
    obtain ⟨fn, hfn, rfl⟩ := List.mem_map.mp hf
    obtain ⟨fd, hfd, bd, hb, hfb⟩ := funcsOf_mem_right (Proof.Lower.unit_funcs hA.lowU) fn hfn
    have hname : fn.name = Lower.refOf fd.symbol fd.linkage := Proof.Lower.func_name hfb
    have hi' : (Lower.refOf fd.symbol fd.linkage).internal = false := by
      rw [← hname, ← (funcA_post (opt := rulesFor o) (cb := cmpBrFor o) o U fn).1]; exact hi
    have hext := refOf_internal.mp hi'
    have hsym : C.symOf i fd.symbol fd.linkage = ⟨none, (prepareFunc (Select.selFunc (rulesFor o) (cmpBrFor o) (postFunc o U fn))).name.name⟩ := by
      rw [(funcA_post (opt := rulesFor o) (cb := cmpBrFor o) o U fn).1, hname]; simp [C.symOf, hext, Lower.refOf]
    refine ⟨hsym ▸ mem_syms hP (func_unitSyms hfd (by simp [hb])), .inl ⟨(i, fd, bd), ?_, rfl⟩⟩
    rw [← hsym]
    exact List.mem_filterMap.mpr ⟨(i, fd), mem_funDecls hP hfd, by simp [hb]⟩
  · obtain ⟨hy1, hyi, -, -⟩ := uDefined_mem hy
    rcases global_of_mem hA.lowU (mOf_globals o U ▸ hy1) with ⟨g, hg, hk, hgy⟩ | ⟨d, -, hd⟩
    rotate_left
    · rw [hd] at hi; cases hi
    obtain ⟨hn, -, -, hst⟩ := global_ok hgy
    have hst' : g.status ≠ .declaration := hst.mp (by rw [hyi]; rfl)
    have hi' : (Lower.refOf g.symbol g.linkage).internal = false := by rw [← hn]; exact hi
    have hext := refOf_internal.mp hi'
    have hsym : C.symOf i g.symbol g.linkage = ⟨none, y.1.name.name⟩ := by
      rw [hn]; simp [C.symOf, hext, Lower.refOf]
    have hs := hsym ▸ mem_syms hP (global_unitSyms hg hk)
    have hdec := hsym ▸ mem_objDecls hP hg
    have hcm := SrcJ.common_false hS.wf hs hdec
      (by rw [← global_common hgy]; exact common_of_uDefined hy (by rw [hn]; exact hi')) hext
    exact ⟨hs, .inr ⟨(i, g), objDefs_of hdec hst' hcm, rfl, hcm⟩⟩

theorem Setting.defined_of_ext (hS : Setting units lcs objs bases) {i o P U obj b}
    (hA : At units lcs objs bases i o P U obj b) {l : String} (hx : ExtSym (mOf o U) l) : l ∈ definedNames units := by
  obtain ⟨hs, hd⟩ := hS.ext_src hA hx
  refine LinkOk.mem_definedNames.mpr ⟨_, hs, rfl, rfl, ?_⟩
  rcases hd with ⟨x, hx, -⟩ | ⟨x, hx, -⟩
  · exact .inr (List.ne_nil_of_mem hx)
  · exact .inl (List.ne_nil_of_mem hx)

/-- **A name the units define is defined by a compiled unit.** -/
theorem Setting.ext_of_defined (hS : Setting units lcs objs bases) {n : String} (hn : n ∈ definedNames units) :
    ∃ i o P U obj b, At units lcs objs bases i o P U obj b ∧
      (ExtSym (mOf o U) n ∨ ∃ y ∈ (mOf o U).globals, isComm y = true ∧ y.name.name = n) := by
  obtain ⟨s, hs, hu, rfl, hd⟩ := LinkOk.mem_definedNames.mp hn
  obtain ⟨su, sn⟩ := s
  simp only at hu; subst hu
  rcases hd with hd | hd
  · obtain ⟨⟨i, g⟩, hx⟩ := List.exists_mem_of_ne_nil _ hd
    obtain ⟨hdec, hst⟩ := objDefs_mem hx
    obtain ⟨P, hP, hg, hsym⟩ := objDecls_inv hdec
    obtain ⟨hext, hsn⟩ := symOf_none hsym
    obtain ⟨o, U, obj, b, hA⟩ := hS.at_of_ps hP
    obtain ⟨y, hy, hgy⟩ := mem_of_global hA.lowU hg (kept_of_def hst)
    obtain ⟨hyn, -, -, hyi⟩ := global_ok hgy
    obtain ⟨items, hitems⟩ := Option.isSome_iff_exists.mp (hyi.mpr hst)
    have hy' : y ∈ (mOf o U).globals := by rw [mOf_globals]; exact hy
    have hyx : y.name.internal = false := by rw [hyn]; exact refOf_internal.mpr hext
    have hyn' : y.name.name = sn := by rw [hyn]; exact hsn
    cases hcm : isComm y with
    | true => exact ⟨i, o, P, U, obj, b, hA, .inr ⟨y, hy', hcm, hyn'⟩⟩
    | false =>
      exact ⟨i, o, P, U, obj, b, hA, .inl (.inr ⟨_, mem_uDefined hy' ((stored_of_not_comm hcm).trans hitems),
        hyx, hyn'.symm⟩)⟩
  · obtain ⟨⟨i, f, bd⟩, hx⟩ := List.exists_mem_of_ne_nil _ hd
    obtain ⟨hdec, hb⟩ := funDefs_inv hx
    obtain ⟨P, hP, hf, hsym⟩ := funDecls_inv hdec
    obtain ⟨hext, hsn⟩ := symOf_none hsym
    obtain ⟨o, U, obj, b, hA⟩ := hS.at_of_ps hP
    obtain ⟨fn, hfn, hffn⟩ := funcsOf_mem_left (Proof.Lower.unit_funcs hA.lowU) f hf bd hb
    have hname : fn.name = Lower.refOf f.symbol f.linkage := Proof.Lower.func_name hffn
    refine ⟨i, o, P, U, obj, b, hA, .inl (.inl ⟨prepareFunc (Select.selFunc (rulesFor o) (cmpBrFor o) (postFunc o U fn)), ?_, ?_, ?_⟩)⟩
    · rw [mOf_funcs]; exact List.mem_map_of_mem hfn
    · rw [(funcA_post (opt := rulesFor o) (cb := cmpBrFor o) o U fn).1, hname]; exact refOf_internal.mpr hext
    · rw [(funcA_post (opt := rulesFor o) (cb := cmpBrFor o) o U fn).1, hname]; exact hsn.symm

theorem mem_definedFuns {n : String} :
    n ∈ definedFuns units ↔ ∃ s ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).syms, s.unit = none ∧ s.name = n ∧
      (srcOf LeanCFrontend.Target.x86_64_linux units).funDefs s ≠ [] := by
  unfold definedFuns
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true',
    List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨s, ⟨hs, hu, hf⟩, rfl⟩; exact ⟨s, hs, hu, rfl, hf⟩
  · rintro ⟨s, hs, hu, rfl, hf⟩; exact ⟨s, ⟨hs, hu, hf⟩, rfl⟩

theorem syms_cases {s : C.Sym} (hs : s ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).syms) (hu : s.unit = none) :
    s.name ∈ definedNames units ∨ s.name ∈ foreignSyms units := by
  by_cases h : (srcOf LeanCFrontend.Target.x86_64_linux units).objDefs s = [] ∧ (srcOf LeanCFrontend.Target.x86_64_linux units).funDefs s = []
  · exact .inr (LinkOk.mem_foreignSyms.mpr ⟨s, hs, hu, rfl, h.1, h.2⟩)
  · refine .inl (LinkOk.mem_definedNames.mpr ⟨s, hs, hu, rfl, ?_⟩)
    by_cases h1 : (srcOf LeanCFrontend.Target.x86_64_linux units).objDefs s = []
    · exact .inr fun h2 => h ⟨h1, h2⟩
    · exact .inl h1

theorem symLabel_func_uLabels {o : Opts} {m : Mx.Unit} {f : Mx.Func} (hf : f ∈ m.funcs) :
    symLabel o f.name ∈ uLabels o m place := by
  obtain ⟨j, hj⟩ := mem_zipIdx_of hf
  unfold uLabels
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hj, rfl⟩)))

theorem symLabel_obj_uLabels {o : Opts} {m : Mx.Unit} {y : DTriple} (hy : y ∈ uDefined m) :
    symLabel o y.1.name ∈ uLabels o m place := by
  unfold uLabels
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hy, rfl⟩)))

theorem defIn_uLabels {o : Opts} {m : Mx.Unit} {r : SymRef} (h : DefIn m r) : symLabel o r ∈ uLabels o m place := by
  rcases h with ⟨fn, hf, rfl⟩ | ⟨y, hy, items, hi, rfl⟩
  · exact symLabel_func_uLabels hf
  · exact symLabel_obj_uLabels (y := (y, items, globalKind y items)) (mem_uDefined hy hi)

/-- **A symbol a compiled unit refers to** is one of its own labels, or of
external linkage and a symbol of the linked units. -/
theorem Setting.ref_label (hS : Setting units lcs objs bases) {i o P U obj b}
    (hA : At units lcs objs bases i o P U obj b) {g : SymRef} (hg : g ∈ unitRefs o (mOf o U)) :
    symLabel o g ∈ uLabels o (mOf o U) place ∨ (g.internal = false ∧ (⟨none, g.name⟩ : C.Sym) ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).syms) := by
  have hP := hS.ps_get hA.unit
  simp only [unitRefs, List.mem_append, List.mem_map] at hg
  rcases hg with (⟨f, hf, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨d, hd, rfl⟩
  · exact .inl (symLabel_func_uLabels hf)
  · cases hint : y.name.internal
    · rcases global_of_mem hA.lowU (mOf_globals o U ▸ hy) with ⟨g0, hg0, hk, hgy⟩ | ⟨d, -, hd⟩
      rotate_left
      · rw [hd] at hint; cases hint
      have hn := (global_ok hgy).1
      have hext := refOf_internal.mp (hn ▸ hint)
      refine .inr ⟨rfl, ?_⟩
      have hsym : C.symOf i g0.symbol g0.linkage = ⟨none, y.name.name⟩ := by
        rw [hn]; simp [C.symOf, hext, Lower.refOf]
      exact hsym ▸ mem_syms hP (global_unitSyms hg0 hk)
    · obtain ⟨y', hy', hn, hi⟩ := hS.ifaceJ.objLocalDef i (mOf o U) y hA.ms_get hy hint
      obtain ⟨items, hitems⟩ := Option.isSome_iff_exists.mp hi
      have := symLabel_obj_uLabels (o := o) (y := (y', items, globalKind y' items)) (mem_uDefined hy' ((stored_of_not_comm (isComm_of_internal (by rw [hn]; exact hint))).trans hitems))
      rw [hn] at this
      exact .inl this
  · have hint := hS.ifaceJ.declExt i (mOf o U) d hA.ms_get hd
    obtain ⟨f0, hf0, -, hused, -, hn⟩ := decl_of_mem hA.lowU (mOf_decls o U ▸ hd)
    have hext := refOf_internal.mp (hn ▸ hint)
    refine .inr ⟨hint, ?_⟩
    have hsym : C.symOf i f0.symbol f0.linkage = ⟨none, d.name.name⟩ := by
      rw [hn]; simp [C.symOf, hext, Lower.refOf]
    exact hsym ▸ mem_syms hP (func_unitSyms hf0 (by rw [hused, Bool.or_true]))

theorem mapM_some_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ x ∈ l, ∃ y, f x = some y
  | [], _, _, _, h => nomatch h
  | a :: l, r, h, x, hx => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some y =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some ys =>
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨y, ha⟩
        · exact mapM_some_mem hl x hx

/-- **A name a compiled unit's initialiser takes the address of** is one
of its own labels, or a symbol of external linkage of the linked units. -/
theorem Setting.data_ref (hS : Setting units lcs objs bases) {i o P U obj b}
    (hA : At units lcs objs bases i o P U obj b) {y : DTriple} (hy : y ∈ uDefined (mOf o U)) {s : String} {off : Int}
    (hs : LeanCFrontend.Ast.DataItem.addr s off ∈ y.2.1.toList) :
    refLabel o (mOf o U) s ∈ uLabels o (mOf o U) place ∨ (⟨none, refLabel o (mOf o U) s⟩ : C.Sym) ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).syms := by
  have hP := hS.ps_get hA.unit
  obtain ⟨hy1, hyi, -, -⟩ := uDefined_mem hy
  rcases mglobal_src (opt := rulesFor o) (cb := cmpBrFor o) (oa := o) hA.lowU hy1 hyi with ⟨g0, hg0, hk, hgy, hst, hit⟩ | ⟨d, -, -, hit⟩
  rotate_left
  · rw [hit, Array.toList_map] at hs
    obtain ⟨v, -, hv⟩ := List.mem_map.1 hs
    cases hv
  obtain ⟨ini, hini, hm⟩ : ∃ ini, g0.init = some ini ∧ LeanCFrontend.Ast.DataItem.addr s off ∈ ini.flat.toList := by
    rw [hit] at hs
    cases hgi : g0.init with
    | none => rw [hgi] at hs; simp at hs
    | some ini => rw [hgi] at hs; exact ⟨ini, rfl, hs⟩
  have hused := DataImageProof.used_of_addr hg0 hst hini hm
  have hwf : ∀ s ∈ (srcL (units.map (·.2))).syms, s.unit.isSome →
      ((srcL (units.map (·.2))).objDefs s).length + ((srcL (units.map (·.2))).funDefs s).length = 1 :=
    fun _ hs hu => SrcJ.localDef_S hS.wf hs hu
  have hs0 := mem_syms hP (global_unitSyms hg0 hk)
  have hdec := mem_objDecls hP hg0
  have hdef : (i, g0) ∈ (srcJ LeanCFrontend.Target.x86_64_linux units).objDefs (C.symOf i g0.symbol g0.linkage) :=
    SrcJ.objDefs_S_J (objDefs_of hdec hst (SrcJ.common_false_init hS.wf hs0 hdec (by rw [hini]; rfl)))
      (SrcJ.common_false_init hS.wf hs0 hdec (by rw [hini]; rfl))
  have hs0J := SrcJ.syms_S_J hs0
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (hS.wf.defTypes _ hs0J _ hdef)
  obtain ⟨bs, hbs, -⟩ := hS.wf.initOK _ hs0J _ hdef n hn
  simp only [C.initBytes, hini, Option.map_eq_some_iff] at hbs
  obtain ⟨cl, hcl, -⟩ := hbs
  obtain ⟨z, hz⟩ := mapM_some_mem hcl _ hm
  simp only [C.initItemBytes] at hz
  obtain ⟨blk, hblk⟩ : ∃ blk, (srcL (units.map (·.2))).resolve i s = some blk := by
    cases hr : (srcJ LeanCFrontend.Target.x86_64_linux units).resolve i s with
    | none => rw [hr] at hz; cases hz
    | some blk => exact SrcJ.resolve_S_of_J hP hused hr
  unfold C.Linked.resolve at hblk
  have hPu : (srcL (units.map (·.2))).units[i]? = some P := hP
  rw [hPu] at hblk
  cases hdl : C.declLinkage P s with
  | none =>
    -- A string literal of the unit (`Linked.strBlock`): its object is the
    -- unit's internal global of the literal, `Lower.strGlobal`.
    simp only [hdl] at hblk
    unfold C.Linked.strBlock at hblk
    obtain ⟨j, hj, -⟩ := Option.map_eq_some_iff.1 hblk
    obtain ⟨hjlt, hjx, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hj
    simp only [Bool.and_eq_true, beq_iff_eq] at hjx
    obtain ⟨P', hP', hd⟩ := Proof.Lower.strs_mem (List.getElem_mem hjlt)
    rw [hjx.1, hPu] at hP'
    cases hP'
    refine .inl ?_
    have hri := DataImageProof.refInternal_lit (opt := rulesFor o) (cb := cmpBrFor o) (o := o) hA.low hd
    rw [hjx.2] at hri
    have hlab : refLabel o (mOf o U) s =
        symLabel o (Lower.strGlobal LeanCFrontend.Target.x86_64_linux ((srcL (units.map (·.2))).strs[j]).2).name := by
      rw [Proof.Lower.strGlobal_name, hjx.2]; simp only [refLabel, mOf, selectFor, hri]
    rw [hlab]
    obtain ⟨gs, -, hgs⟩ := unit_globals (lower_ok hA.low).2.2
    obtain ⟨items, hyi⟩ := Option.isSome_iff_exists.1
      (Proof.Lower.strGlobal_init LeanCFrontend.Target.x86_64_linux ((srcL (units.map (·.2))).strs[j]).2)
    have hy : Lower.strGlobal LeanCFrontend.Target.x86_64_linux ((srcL (units.map (·.2))).strs[j]).2 ∈ (mOf o U).globals := by
      rw [mOf_globals, hgs]; exact List.mem_append_right _ (List.mem_map.2 ⟨_, hd, rfl⟩)
    exact defIn_uLabels (.inr ⟨_, hy, items, hyi, rfl⟩)
  | some l =>
  simp only [hdl] at hblk
  obtain ⟨hl, hsl⟩ : C.declLinkage P s = some l ∧ C.symOf i s l ∈ (srcL (units.map (fun u : Opts × Ast.Program => u.2))).syms := by
    unfold C.Linked.blockOf at hblk
    split at hblk
    · exact ⟨hdl, by assumption⟩
    · cases hblk
  have hri : refInternal (mOf o U) s = (l != .external) := by
    have h := DataImageProof.refInternal_eq (opt := rulesFor o) (cb := cmpBrFor o) (o := o) (SrcJ.linkRw_S units) hP hA.low (lower_ok hA.low).2.1 hwf hused hl hsl
    exact h
  have hlab : refLabel o (mOf o U) s = symLabel o (Lower.refOf s l) := by simp only [refLabel, hri]; rfl
  by_cases hext : l = .external
  · subst hext
    refine .inr ?_
    have e : symLabel o (Lower.refOf s .external) = s := rfl
    rw [hlab, e]
    have : C.symOf i s .external = ⟨none, s⟩ := by simp [C.symOf]
    exact this ▸ hsl
  · refine .inl ?_
    rw [hlab]
    have hsl' : (⟨some i, s⟩ : C.Sym) ∈ (srcL (units.map (·.2))).syms := by simpa [C.symOf, hext] using hsl
    have h := DataImageProof.defIn_of (opt := rulesFor o) (cb := cmpBrFor o) (o := o) (SrcJ.linkRw_S units) hP hA.low hwf hext hsl'
    exact defIn_uLabels h

theorem quals_const {a b : LeanCFrontend.Ast.Quals} (h : (a.cvr == b.cvr) = true) : a.const = b.const := by
  cases a; cases b
  simp only [BEq.beq, LeanCFrontend.Ast.Quals.cvr] at h
  revert h
  simp_all [LeanCFrontend.Ast.instBEqQuals.beq]

/-- **Compatible types agree on being `const`** (`C.constObj`): qualifiers
of nested array element types are compared. -/
theorem constObj_compat {R : Nat → Nat → Bool} {E : C.EnumCmp} : ∀ (t t' : LeanCFrontend.Ast.CType),
    C.tyCompatIn R E t t' = true → ∀ (q q' : LeanCFrontend.Ast.Quals), q.const = q'.const →
      ∀ (w w' : Option String), C.constObj (.mk t q w) = C.constObj (.mk t' q' w')
  | .array (.mk a qa wa) n, .array (.mk a' qa' wa') n', h, q, q', hc, w, w' => by
    simp only [C.tyCompatIn, C.qtCompatIn, Bool.and_eq_true] at h
    have hq : qa.const = qa'.const := quals_const h.1.1
    simp only [C.constObj, hc, constObj_compat a a' h.1.2 qa qa' hq wa wa']
  | .array _ _, .void, h, _, _, _, _, _ | .array _ _, .int _, h, _, _, _, _, _ | .array _ _, .enum _, h, _, _, _, _, _
  | .array _ _, .float _, h, _, _, _, _, _ | .array _ _, .complex _, h, _, _, _, _, _ | .array _ _, .pointer _, h, _, _, _, _, _
  | .array _ _, .function _, h, _, _, _, _, _ | .array _ _, .composite _, h, _, _, _, _, _ | .array _ _, .nullptr, h, _, _, _, _, _
  | .array _ _, .atomic _ _ _, h, _, _, _, _, _ => by simp [C.tyCompatIn] at h
  | .void, .array _ _, h, _, _, _, _, _ | .int _, .array _ _, h, _, _, _, _, _ | .enum _, .array _ _, h, _, _, _, _, _
  | .float _, .array _ _, h, _, _, _, _, _ | .complex _, .array _ _, h, _, _, _, _, _ | .pointer _, .array _ _, h, _, _, _, _, _
  | .function _, .array _ _, h, _, _, _, _, _ | .composite _, .array _ _, h, _, _, _, _, _ | .nullptr, .array _ _, h, _, _, _, _, _
  | .atomic _ _ _, .array _ _, h, _, _, _, _, _ => by simp [C.tyCompatIn] at h
  | .void, .void, _, _, _, hc, _, _ | .void, .int _, _, _, _, hc, _, _ | .void, .enum _, _, _, _, hc, _, _ | .void, .float _, _, _, _, hc, _, _
  | .void, .complex _, _, _, _, hc, _, _ | .void, .pointer _, _, _, _, hc, _, _ | .void, .function _, _, _, _, hc, _, _
  | .void, .composite _, _, _, _, hc, _, _ | .void, .nullptr, _, _, _, hc, _, _ | .void, .atomic _ _ _, _, _, _, hc, _, _ => hc
  | .int _, .void, _, _, _, hc, _, _ | .int _, .int _, _, _, _, hc, _, _ | .int _, .enum _, _, _, _, hc, _, _ | .int _, .float _, _, _, _, hc, _, _
  | .int _, .complex _, _, _, _, hc, _, _ | .int _, .pointer _, _, _, _, hc, _, _ | .int _, .function _, _, _, _, hc, _, _
  | .int _, .composite _, _, _, _, hc, _, _ | .int _, .nullptr, _, _, _, hc, _, _ | .int _, .atomic _ _ _, _, _, _, hc, _, _ => hc
  | .enum _, .void, _, _, _, hc, _, _ | .enum _, .int _, _, _, _, hc, _, _ | .enum _, .enum _, _, _, _, hc, _, _ | .enum _, .float _, _, _, _, hc, _, _
  | .enum _, .complex _, _, _, _, hc, _, _ | .enum _, .pointer _, _, _, _, hc, _, _ | .enum _, .function _, _, _, _, hc, _, _
  | .enum _, .composite _, _, _, _, hc, _, _ | .enum _, .nullptr, _, _, _, hc, _, _ | .enum _, .atomic _ _ _, _, _, _, hc, _, _ => hc
  | .float _, .void, _, _, _, hc, _, _ | .float _, .int _, _, _, _, hc, _, _ | .float _, .enum _, _, _, _, hc, _, _ | .float _, .float _, _, _, _, hc, _, _
  | .float _, .complex _, _, _, _, hc, _, _ | .float _, .pointer _, _, _, _, hc, _, _ | .float _, .function _, _, _, _, hc, _, _
  | .float _, .composite _, _, _, _, hc, _, _ | .float _, .nullptr, _, _, _, hc, _, _ | .float _, .atomic _ _ _, _, _, _, hc, _, _ => hc
  | .complex _, .void, _, _, _, hc, _, _ | .complex _, .int _, _, _, _, hc, _, _ | .complex _, .enum _, _, _, _, hc, _, _
  | .complex _, .float _, _, _, _, hc, _, _ | .complex _, .complex _, _, _, _, hc, _, _ | .complex _, .pointer _, _, _, _, hc, _, _
  | .complex _, .function _, _, _, _, hc, _, _ | .complex _, .composite _, _, _, _, hc, _, _ | .complex _, .nullptr, _, _, _, hc, _, _
  | .complex _, .atomic _ _ _, _, _, _, hc, _, _ => hc
  | .pointer _, .void, _, _, _, hc, _, _ | .pointer _, .int _, _, _, _, hc, _, _ | .pointer _, .enum _, _, _, _, hc, _, _
  | .pointer _, .float _, _, _, _, hc, _, _ | .pointer _, .complex _, _, _, _, hc, _, _ | .pointer _, .pointer _, _, _, _, hc, _, _
  | .pointer _, .function _, _, _, _, hc, _, _ | .pointer _, .composite _, _, _, _, hc, _, _ | .pointer _, .nullptr, _, _, _, hc, _, _
  | .pointer _, .atomic _ _ _, _, _, _, hc, _, _ => hc
  | .function _, .void, _, _, _, hc, _, _ | .function _, .int _, _, _, _, hc, _, _ | .function _, .enum _, _, _, _, hc, _, _
  | .function _, .float _, _, _, _, hc, _, _ | .function _, .complex _, _, _, _, hc, _, _ | .function _, .pointer _, _, _, _, hc, _, _
  | .function _, .function _, _, _, _, hc, _, _ | .function _, .composite _, _, _, _, hc, _, _ | .function _, .nullptr, _, _, _, hc, _, _
  | .function _, .atomic _ _ _, _, _, _, hc, _, _ => hc
  | .composite _, .void, _, _, _, hc, _, _ | .composite _, .int _, _, _, _, hc, _, _ | .composite _, .enum _, _, _, _, hc, _, _
  | .composite _, .float _, _, _, _, hc, _, _ | .composite _, .complex _, _, _, _, hc, _, _ | .composite _, .pointer _, _, _, _, hc, _, _
  | .composite _, .function _, _, _, _, hc, _, _ | .composite _, .composite _, _, _, _, hc, _, _ | .composite _, .nullptr, _, _, _, hc, _, _
  | .composite _, .atomic _ _ _, _, _, _, hc, _, _ => hc
  | .nullptr, .void, _, _, _, hc, _, _ | .nullptr, .int _, _, _, _, hc, _, _ | .nullptr, .enum _, _, _, _, hc, _, _
  | .nullptr, .float _, _, _, _, hc, _, _ | .nullptr, .complex _, _, _, _, hc, _, _ | .nullptr, .pointer _, _, _, _, hc, _, _
  | .nullptr, .function _, _, _, _, hc, _, _ | .nullptr, .composite _, _, _, _, hc, _, _ | .nullptr, .nullptr, _, _, _, hc, _, _
  | .nullptr, .atomic _ _ _, _, _, _, hc, _, _ => hc
  | .atomic _ _ _, .void, _, _, _, hc, _, _ | .atomic _ _ _, .int _, _, _, _, hc, _, _ | .atomic _ _ _, .enum _, _, _, _, hc, _, _
  | .atomic _ _ _, .float _, _, _, _, hc, _, _ | .atomic _ _ _, .complex _, _, _, _, hc, _, _ | .atomic _ _ _, .pointer _, _, _, _, hc, _, _
  | .atomic _ _ _, .function _, _, _, _, hc, _, _ | .atomic _ _ _, .composite _, _, _, _, hc, _, _ | .atomic _ _ _, .nullptr, _, _, _, hc, _, _
  | .atomic _ _ _, .atomic _ _ _, _, _, _, hc, _, _ => hc

theorem constObj_qt {R : Nat → Nat → Bool} {E : C.EnumCmp} : ∀ (a b : LeanCFrontend.Ast.QualType),
    a.quals.cvr = b.quals.cvr → C.tyCompatIn R E a.ty b.ty = true → C.constObj a = C.constObj b
  | .mk t q w, .mk t' q' w', hq, h => by
    simp only [LeanCFrontend.Ast.QualType.quals, LeanCFrontend.Ast.QualType.ty] at hq h
    have hc : q.cvr.const = q'.cvr.const := congrArg LeanCFrontend.Ast.Quals.const hq
    exact constObj_compat t t' h q q' hc w w'

theorem constObj_of_decls {S : C.Linked} {u u' : Nat} {g g' : LeanCFrontend.Ast.GlobalVar}
    (hq : g.type.quals.cvr = g'.type.quals.cvr) (hc : S.CompatTy u u' g.type.ty g'.type.ty) :
    C.constObj g.type = C.constObj g'.type := by
  obtain ⟨R, -, -, h⟩ := hc
  exact constObj_qt _ _ hq h

theorem global_readOnly {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array LeanCFrontend.Ast.Composite} {g : LeanCFrontend.Ast.GlobalVar}
    {y : Lc.Global} (h : Lower.global T cs es g = .ok y) :
    y.readOnly = (C.constObj g.type &&
      ((g.readOnly && Compile.constCovered T cs es g.type) || g.status == .declaration || g.isCommonDef)) := by
  unfold Lower.global at h
  obtain ⟨_, -, h⟩ := Proof.Lower.bind_ok h
  obtain ⟨sz, hsz, h⟩ := Proof.Lower.bind_ok h
  obtain ⟨_, -, h⟩ := Proof.Lower.bind_ok h
  cases h; rfl

theorem globalKind_writable {y : Lc.Global} {items : Array LeanCFrontend.Ast.DataItem} (h : y.readOnly = false) :
    globalKind y items = .data ∨ globalKind y items = .bss := by
  unfold globalKind
  simp only [h, Bool.false_and, Bool.false_eq_true, ite_false]
  split
  · exact .inr rfl
  · exact .inl rfl

theorem mem_placedComps {i : Nat} {obj : Obj} {b : List Nat} (ho : objs[i]? = some obj) (hb : bases[i]? = some b) :
    obj.toObject.component b ∈ placedComps (objs.map Obj.toObject) bases :=
  List.mem_of_getElem? (placedComps_get ho hb)

theorem mem_writableNames {s : C.Sym} (hs : s ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).syms) (hu : s.unit = none)
    (ho : (srcOf LeanCFrontend.Target.x86_64_linux units).objDefs s = []) (hf : (srcOf LeanCFrontend.Target.x86_64_linux units).funDefs s = []) {d : Nat × LeanCFrontend.Ast.GlobalVar}
    (hd : d ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).objDecls s) (hc : C.constObj d.2.type = false) : s.name ∈ writableNames units := by
  unfold writableNames
  refine List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨hs, ?_⟩, rfl⟩
  simp only [hu, Option.isNone_none, ho, hf, List.isEmpty_nil, Bool.true_and, List.any_eq_true]
  exact ⟨d, hd, by simp [hc]⟩

theorem foldl_max_le' {α : Type} (f : α → Nat) (v : Nat) :
    ∀ (l : List α) (acc : Nat), acc ≤ v → (∀ x ∈ l, f x ≤ v) → l.foldl (fun m x => max m (f x)) acc ≤ v
  | [], _, h, _ => h
  | x :: l, acc, h, hl => foldl_max_le' f v l _ (Nat.max_le.mpr ⟨h, hl x List.mem_cons_self⟩)
      fun y hy => hl y (List.mem_cons_of_mem _ hy)

theorem le_foldl_max' {α : Type} (f : α → Nat) :
    ∀ (l : List α) (acc : Nat), acc ≤ l.foldl (fun m x => max m (f x)) acc ∧
      ∀ x ∈ l, f x ≤ l.foldl (fun m x => max m (f x)) acc
  | [], _ => ⟨Nat.le_refl _, fun _ h => absurd h List.not_mem_nil⟩
  | x :: l, acc => by
    obtain ⟨h1, h2⟩ := le_foldl_max' f l (max acc (f x))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 y hy

theorem foldl_max_dvd {α : Type} (f : α → Nat) (A : Nat) :
    ∀ (l : List α) (acc : Nat), (acc = 0 ∨ acc ∣ A) → (∀ x ∈ l, f x ∣ A) →
      l.foldl (fun m x => max m (f x)) acc = 0 ∨ l.foldl (fun m x => max m (f x)) acc ∣ A
  | [], _, h, _ => h
  | x :: l, acc, h, hl => by
    refine foldl_max_dvd f A l _ ?_ fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hx := hl x List.mem_cons_self
    rcases h with h | h
    · subst h; exact .inr (by show max 0 (f x) ∣ A; rw [Nat.zero_max]; exact hx)
    · rcases Nat.le_total acc (f x) with hle | hle
      · exact .inr (by show max acc (f x) ∣ A; rw [Nat.max_eq_right hle]; exact hx)
      · exact .inr (by show max acc (f x) ∣ A; rw [Nat.max_eq_left hle]; exact h)

theorem foldl_max_self (v : Nat) :
    ∀ (l : List Nat) (acc : Nat), acc ≤ v → (∀ x ∈ l, x = v) → v ∈ l → l.foldl max acc = v := by
  intro l acc ha hl hv
  have h1 := foldl_max_le' id v l acc ha fun x hx => Nat.le_of_eq (hl x hx)
  have h2 := (le_foldl_max' id l acc).2 v hv
  exact Nat.le_antisymm h1 h2

/-- **What the source asks of a declared object**: storage of the size
its sized declarations agree on, at the largest alignment of all its
declarations, modifiable when one of them is not `const`. -/
theorem Setting.need_decl (hS : Setting units lcs objs bases) {s : String} {i : Nat} {g : Ast.GlobalVar} {n : Nat}
    (hdec : (i, g) ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).objDecls ⟨none, s⟩) (hsyms : (⟨none, s⟩ : C.Sym) ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).syms)
    (hsz : C.objSize (srcOf LeanCFrontend.Target.x86_64_linux units).target ((srcOf LeanCFrontend.Target.x86_64_linux units).comps i) ((srcOf LeanCFrontend.Target.x86_64_linux units).enums i) g.type.ty = some n) :
    need units s = some (.storage n ((srcOf LeanCFrontend.Target.x86_64_linux units).objDecls ⟨none, s⟩ |>.foldl (fun m d => max m d.2.align) 0)
      ((srcOf LeanCFrontend.Target.x86_64_linux units).objDecls ⟨none, s⟩ |>.any fun d => !C.constObj d.2.type)) := by
  have hfun : (srcOf LeanCFrontend.Target.x86_64_linux units).funDecls ⟨none, s⟩ = [] := by
    rcases SrcJ.oneKind_S hS.wf hsyms with h | h
    · rw [h] at hdec; cases hdec
    · exact h
  have hin : n ∈ ((srcOf LeanCFrontend.Target.x86_64_linux units).objDecls ⟨none, s⟩).filterMap
      fun (x : Nat × Ast.GlobalVar) => C.objSize (srcOf LeanCFrontend.Target.x86_64_linux units).target ((srcOf LeanCFrontend.Target.x86_64_linux units).comps x.1) ((srcOf LeanCFrontend.Target.x86_64_linux units).enums x.1) x.2.type.ty :=
    List.mem_filterMap.mpr ⟨(i, g), hdec, hsz⟩
  have hall : ∀ x ∈ ((srcOf LeanCFrontend.Target.x86_64_linux units).objDecls ⟨none, s⟩).filterMap
      (fun (x : Nat × Ast.GlobalVar) => C.objSize (srcOf LeanCFrontend.Target.x86_64_linux units).target ((srcOf LeanCFrontend.Target.x86_64_linux units).comps x.1) ((srcOf LeanCFrontend.Target.x86_64_linux units).enums x.1) x.2.type.ty), x = n := by
    intro x hx
    obtain ⟨d, hd, hdx⟩ := List.mem_filterMap.mp hx
    exact (SrcJ.sameSize_S hS.wf hsyms (d := (i, g)) hdec hd hsz hdx).symm
  unfold need
  simp only [hfun, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false]
  split
  · next h => rw [h] at hin; cases hin
  · next sz szs h =>
    rw [foldl_max_self n (sz :: szs) 0 (Nat.zero_le _) (h ▸ hall) (h ▸ hin)]

/-- The source of a defined object of a compiled unit. -/
theorem Setting.obj_src (hS : Setting units lcs objs bases) {i o P U obj b} (hA : At units lcs objs bases i o P U obj b)
    {y : DTriple} (hy : y ∈ uDefined (mOf o U)) (hi : y.1.name.internal = false) :
    ∃ g, (i, g) ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).objDefs ⟨none, y.1.name.name⟩ ∧
      (i, g) ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).objDecls ⟨none, y.1.name.name⟩ ∧
      (⟨none, y.1.name.name⟩ : C.Sym) ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).syms ∧
      Lower.global LeanCFrontend.Target.x86_64_linux P.composites P.enums g = .ok y.1 ∧ g.common = false := by
  have hP := hS.ps_get hA.unit
  obtain ⟨hy1, hyi, -, -⟩ := uDefined_mem hy
  rcases global_of_mem hA.lowU (mOf_globals o U ▸ hy1) with ⟨g, hg, hk, hgy⟩ | ⟨d, -, hd⟩
  rotate_left
  · rw [hd] at hi; cases hi
  obtain ⟨hn, -, -, hst⟩ := global_ok hgy
  have hst' : g.status ≠ .declaration := hst.mp (by rw [hyi]; rfl)
  have hi' : (Lower.refOf g.symbol g.linkage).internal = false := by rw [← hn]; exact hi
  have hext := refOf_internal.mp hi'
  have hsym : C.symOf i g.symbol g.linkage = ⟨none, y.1.name.name⟩ := by
    rw [hn]; simp [C.symOf, hext, Lower.refOf]
  have hdec := hsym ▸ mem_objDecls hP hg
  have hs := hsym ▸ mem_syms hP (global_unitSyms hg hk)
  have hcm := SrcJ.common_false hS.wf hs hdec
    (by rw [← global_common hgy]; exact common_of_uDefined hy hi) hext
  exact ⟨g, objDefs_of hdec hst' hcm, hdec, hs, hgy, hcm⟩

/-- **What the source asks of a defined object of a compiled unit**:
storage of its size, at an alignment dividing its own, with no
requirement that it be writable when it is read-only. -/
theorem Setting.need_obj (hS : Setting units lcs objs bases) {i o P U obj b} (hA : At units lcs objs bases i o P U obj b)
    {y : DTriple} (hy : y ∈ uDefined (mOf o U)) (hi : y.1.name.internal = false) :
    ∃ al w, need units y.1.name.name = some (.storage y.1.size al w) ∧ al ∣ y.1.align ∧
      (y.1.readOnly = true → w = false) := by
  obtain ⟨g, hdef, hdec, hsyms, hgy, hgc⟩ := hS.obj_src hA hy hi
  obtain ⟨-, hsz, halg, -⟩ := global_ok hgy
  have hpos := (unitChecks_globals (emit_unitChecks hA.emit) y.1 (uDefined_mem hy).1 y.2.1 (uDefined_mem hy).2.1).1
  have hcomps : (srcOf LeanCFrontend.Target.x86_64_linux units).comps i = P.composites := by
    unfold C.Linked.comps; simp only [srcOf]; rw [hS.ps_get hA.unit]
  have henums : (srcOf LeanCFrontend.Target.x86_64_linux units).enums i = P.enums := by
    unfold C.Linked.enums; simp only [srcOf]; rw [hS.ps_get hA.unit]
  have hdvd : ((srcOf LeanCFrontend.Target.x86_64_linux units).objDecls ⟨none, y.1.name.name⟩).foldl
      (fun m d => max m d.2.align) 0 ∣ y.1.align := by
    have hle := (le_foldl_max' (fun d : Nat × Ast.GlobalVar => d.2.align) _ 0).2 (i, g) hdec
    rcases foldl_max_dvd (fun d : Nat × Ast.GlobalVar => d.2.align) y.1.align _ 0 (.inl rfl)
      (fun d hd => halg ▸ SrcJ.alignDef_S hS.wf hsyms hdef hgc hd) with h | h
    · simp only at hle; rw [h, ← halg] at hle; omega
    · exact h
  have hw : y.1.readOnly = true → ((srcOf LeanCFrontend.Target.x86_64_linux units).objDecls ⟨none, y.1.name.name⟩).any
      (fun d => !C.constObj d.2.type) = false := by
    intro hro
    rw [global_readOnly hgy, Bool.and_eq_true] at hro
    refine List.any_eq_false.mpr fun d hd => ?_
    obtain ⟨hq, hct⟩ := SrcJ.sameObjType_S hS.wf hsyms (d := (i, g)) hdec hd
    rw [← constObj_of_decls hq hct, hro.1]; decide
  exact ⟨_, _, hS.need_decl hdec hsyms (by rw [hcomps, henums]; exact hsz), hdvd, hw⟩

/-- **What the source asks of a function of a compiled unit**: code. -/
theorem Setting.need_fun (hS : Setting units lcs objs bases) {i o P U obj b} (hA : At units lcs objs bases i o P U obj b)
    {f : Mx.Func} (hf : f ∈ (mOf o U).funcs) (hi : f.name.internal = false) :
    need units f.name.name = some .code := by
  have hd := hS.ext_src_fun hA hf hi
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hd
  have hdec : _ ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).funDecls ⟨none, f.name.name⟩ := (funDefs_inv hx).1
  have hne : ((srcOf LeanCFrontend.Target.x86_64_linux units).funDecls ⟨none, f.name.name⟩).isEmpty = false := by
    cases h : (srcOf LeanCFrontend.Target.x86_64_linux units).funDecls ⟨none, f.name.name⟩ with
    | nil => rw [h] at hdec; cases hdec
    | cons _ _ => rfl
  unfold need
  simp only [hne, Bool.not_false, ite_true]

/-- **The source of a common global** (`isComm`) of a compiled unit: a
common definition (`isCommonDef`) of the unit. -/
theorem Setting.comm_src (hS : Setting units lcs objs bases) {i o P U obj b} (hA : At units lcs objs bases i o P U obj b)
    {y : Lc.Global} (hy : y ∈ (mOf o U).globals) (hc : isComm y = true) :
    ∃ g ∈ P.globals.toList, Lower.global LeanCFrontend.Target.x86_64_linux P.composites P.enums g = .ok y ∧
      g.isCommonDef = true ∧ (i, g) ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).objDecls ⟨none, y.name.name⟩ ∧
      (⟨none, y.name.name⟩ : C.Sym) ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).syms ∧ g.status ≠ .declaration := by
  have hP := hS.ps_get hA.unit
  have hi := isComm_external hc
  rcases global_of_mem hA.lowU (mOf_globals o U ▸ hy) with ⟨g, hg, hk, hgy⟩ | ⟨d, -, hd⟩
  rotate_left
  · rw [hd] at hi; cases hi
  obtain ⟨hn, -, -, hst⟩ := global_ok hgy
  have hc' := hc
  simp only [isComm, Bool.and_eq_true] at hc'
  have hst' : g.status ≠ .declaration := hst.mp hc'.2
  have hi' : (Lower.refOf g.symbol g.linkage).internal = false := by rw [← hn]; exact hi
  have hext := refOf_internal.mp hi'
  have hsym : C.symOf i g.symbol g.linkage = ⟨none, y.name.name⟩ := by
    rw [hn]; simp [C.symOf, hext, Lower.refOf]
  have hcd : g.isCommonDef = true := by rw [← global_common hgy]; exact hc'.1.1
  exact ⟨g, hg, hgy, hcd, hsym ▸ mem_objDecls hP hg, hsym ▸ mem_syms hP (global_unitSyms hg hk), hst'⟩

/-- **What the source asks of a common global** of a compiled unit:
storage of its size, modifiable when the global is. -/
theorem Setting.need_comm (hS : Setting units lcs objs bases) {i o P U obj b} (hA : At units lcs objs bases i o P U obj b)
    {y : Lc.Global} (hy : y ∈ (mOf o U).globals) (hc : isComm y = true) :
    ∃ al w, need units y.name.name = some (.storage y.size al w) ∧ (y.readOnly = false → w = true) := by
  obtain ⟨g, -, hgy, hcd, hdec, hsyms, -⟩ := hS.comm_src hA hy hc
  obtain ⟨-, hsz, -, -⟩ := global_ok hgy
  have hcomps : (srcOf LeanCFrontend.Target.x86_64_linux units).comps i = P.composites := by
    unfold C.Linked.comps; simp only [srcOf]; rw [hS.ps_get hA.unit]
  have henums : (srcOf LeanCFrontend.Target.x86_64_linux units).enums i = P.enums := by
    unfold C.Linked.enums; simp only [srcOf]; rw [hS.ps_get hA.unit]
  refine ⟨_, _, hS.need_decl hdec hsyms (by rw [hcomps, henums]; exact hsz), fun hro => ?_⟩
  rw [global_readOnly hgy, hcd, Bool.or_true, Bool.and_true] at hro
  exact List.any_eq_true.mpr ⟨(i, g), hdec, by simp [hro]⟩

theorem keepFirstCommon_ne_nil {x : Nat × Ast.GlobalVar} : ∀ {l : List (Nat × Ast.GlobalVar)}, x ∈ l →
    C.keepFirstCommon l ≠ []
  | _ :: _, _ => by simp [C.keepFirstCommon]

/-- A common global of a compiled unit names a symbol the units define. -/
theorem Setting.comm_defined (hS : Setting units lcs objs bases) {i o P U obj b} (hA : At units lcs objs bases i o P U obj b)
    {y : Lc.Global} (hy : y ∈ (mOf o U).globals) (hc : isComm y = true) : y.name.name ∈ definedNames units := by
  obtain ⟨g, -, -, -, hdec, hsyms, hst⟩ := hS.comm_src hA hy hc
  refine LinkOk.mem_definedNames.mpr ⟨_, hsyms, rfl, rfl, .inl ?_⟩
  unfold C.Linked.objDefs
  exact keepFirstCommon_ne_nil (List.mem_filter.mpr ⟨hdec, DataImageProof.status_ne hst⟩)

/-- **A writable common global of a compiled unit** is labelled in a
`.data` or `.bss` piece of a compiled unit that defines it regularly
(the declarations agree on `const`, `WF.sameObjType`), or our
components contribute a common request of it and no regular definition,
and the source needs modifiable storage of it. -/
theorem Setting.writable_comm (hS : Setting units lcs objs bases) {i o P U obj b} (hA : At units lcs objs bases i o P U obj b)
    {y : Lc.Global} (hy : y ∈ (mOf o U).globals) (hc : isComm y = true) (hro : y.readOnly = false) :
    (∃ c' ∈ placedComps (objs.map Obj.toObject) bases, ∃ p ∈ c'.pieces, (p.kind = .data ∨ p.kind = .bss) ∧ symLabel o y.name ∈ p.labels) ∨
      symLabel o y.name ∈ writableNames units ∨
      ((∃ c' ∈ placedComps (objs.map Obj.toObject) bases, ∃ d ∈ c'.defs, ∃ a, d.name = symLabel o y.name ∧ d.form = .common a) ∧
        ¬ LinkOk.OursReg (placedComps (objs.map Obj.toObject) bases) (symLabel o y.name) ∧
        ∃ sz al, need units (symLabel o y.name) = some (.storage sz al true)) := by
  have hlab : symLabel o y.name = y.name.name := by simp [symLabel, isComm_external hc]
  rw [hlab]
  obtain ⟨g, -, hgy, hcd, hdec, hsyms, -⟩ := hS.comm_src hA hy hc
  have hc0 : C.constObj g.type = false := by
    have := global_readOnly hgy
    rw [hro, hcd, Bool.or_true, Bool.and_true] at this
    exact this.symm
  by_cases hreg : LinkOk.OursReg (placedComps (objs.map Obj.toObject) bases) y.name.name
  · left
    obtain ⟨c', hc', d, hd, hn, hf⟩ := hreg
    obtain ⟨j, o1, P1, U1, obj1, b1, hA1, rfl, -⟩ := hS.at_of_mem hc'
    rcases comp_def_inv hA1.emit hd hf with ⟨f, hf1, hi1, hn1⟩ | ⟨y1, hy1, hi1, hn1⟩
    · exfalso
      have hfd := hS.ext_src_fun hA1 hf1 hi1
      rw [← hn1, hn] at hfd
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hfd
      have hx' : _ ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).funDecls ⟨none, y.name.name⟩ := (funDefs_inv hx).1
      rcases SrcJ.oneKind_S hS.wf hsyms with h | h
      · rw [h] at hdec; cases hdec
      · rw [h] at hx'; cases hx'
    · obtain ⟨g1, -, hdec1, -, hgy1, -⟩ := hS.obj_src hA1 hy1 hi1
      rw [← hn1, hn] at hdec1
      have hc1 : C.constObj g1.type = false := by
        obtain ⟨hq, hct⟩ := SrcJ.sameObjType_S hS.wf hsyms hdec hdec1
        rw [← constObj_of_decls hq hct]; exact hc0
      have hro1 : y1.1.readOnly = false := by rw [global_readOnly hgy1, hc1]; rfl
      obtain ⟨p, hp, hk, hl⟩ := comp_global_piece hA1.emit hA1.len hy1
      refine ⟨_, hc', p, hp, by rw [hk, (uDefined_mem hy1).2.2.1]; exact globalKind_writable hro1, ?_⟩
      have e : symLabel o1 y1.1.name = y.name.name := by rw [← hn, hn1]; simp [symLabel, hi1]
      exact e ▸ hl
  · right; right
    obtain ⟨al, w, hn, hw⟩ := hS.need_comm hA hy hc
    refine ⟨⟨_, mem_placedComps hA.hobj hA.base, _, comp_def_comm hA.emit hy hc, y.align, rfl, rfl⟩, hreg,
      y.size, al, ?_⟩
    rw [hn, hw hro]

/-- **A writable entry of a compiled unit** is the label of an object
defined in a `.data` or `.bss` piece of a compiled unit, one the
foreign components must define writable (`writableNames`), or a common
our components request with no regular definition of theirs, which the
source needs as modifiable storage (`writable_comm`). -/
theorem Setting.writable_ok (hS : Setting units lcs objs bases) {c : Link.Component}
    (hc : c ∈ placedComps (objs.map Obj.toObject) bases) {x : String × Nat} (hx : x ∈ c.writable) :
    (∃ c' ∈ placedComps (objs.map Obj.toObject) bases, ∃ p ∈ c'.pieces, (p.kind = .data ∨ p.kind = .bss) ∧
      x.1 ∈ p.labels) ∨ x.1 ∈ writableNames units ∨
      ((∃ c' ∈ placedComps (objs.map Obj.toObject) bases, ∃ d ∈ c'.defs, ∃ a, d.name = x.1 ∧ d.form = .common a) ∧
        ¬ LinkOk.OursReg (placedComps (objs.map Obj.toObject) bases) x.1 ∧ ∃ sz al, need units x.1 = some (.storage sz al true)) := by
  obtain ⟨i, o, P, U, obj, b, hA, rfl, -⟩ := hS.at_of_mem hc
  rw [comp_writable hA.emit] at hx
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hg, hro⟩ := List.mem_filter.mp hg
  simp only [Bool.not_eq_true'] at hro
  cases hgi : g.init with
  | some items =>
    cases hcg : isComm g with
    | true => exact hS.writable_comm hA hg hcg hro
    | false =>
      have hy := mem_uDefined (m := mOf o U) hg ((stored_of_not_comm hcg).trans hgi)
      obtain ⟨p, hp, hk, hl⟩ := comp_global_piece hA.emit hA.len hy
      exact .inl ⟨_, hc, p, hp, hk ▸ globalKind_writable hro, hl⟩
  | none =>
    have hP := hS.ps_get hA.unit
    cases hint : g.name.internal
    · rcases global_of_mem hA.lowU (mOf_globals o U ▸ hg) with ⟨g0, hg0, hk, hgy⟩ | ⟨d, -, hd⟩
      rotate_left
      · rw [hd] at hgi; cases hgi
      obtain ⟨hn, -, -, hst⟩ := global_ok hgy
      have hdecl : g0.status = .declaration := by
        rcases Decidable.em (g0.status = .declaration) with h | h
        · exact h
        · have := hst.mpr h; rw [hgi] at this; cases this
      have hc0 : C.constObj g0.type = false := by
        have := global_readOnly hgy
        rw [hro, hdecl] at this
        cases h : C.constObj g0.type
        · rfl
        · rw [h] at this
          have h2 : (LeanCFrontend.Ast.DefStatus.declaration == LeanCFrontend.Ast.DefStatus.declaration) = true := by decide
          rw [h2] at this; simp at this
      have hext := refOf_internal.mp (hn ▸ hint)
      have hsym : C.symOf i g0.symbol g0.linkage = ⟨none, g.name.name⟩ := by
        rw [hn]; simp [C.symOf, hext, Lower.refOf]
      have hs : (⟨none, g.name.name⟩ : C.Sym) ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).syms := hsym ▸ mem_syms hP (global_unitSyms hg0 hk)
      have hdec : (i, g0) ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).objDecls ⟨none, g.name.name⟩ := hsym ▸ mem_objDecls hP hg0
      have hlab : symLabel o g.name = g.name.name := by simp [symLabel, hint]
      rw [hlab]
      by_cases hdef : (srcOf LeanCFrontend.Target.x86_64_linux units).objDefs ⟨none, g.name.name⟩ = [] ∧ (srcOf LeanCFrontend.Target.x86_64_linux units).funDefs ⟨none, g.name.name⟩ = []
      · exact .inr (.inl (mem_writableNames hs rfl hdef.1 hdef.2 hdec hc0))
      · have hfd : (srcOf LeanCFrontend.Target.x86_64_linux units).funDefs ⟨none, g.name.name⟩ = [] := by
          rcases SrcJ.oneKind_S hS.wf hs with h | h
          · rw [h] at hdec; cases hdec
          · unfold C.Linked.funDefs; rw [h]; rfl
        have hod : (srcOf LeanCFrontend.Target.x86_64_linux units).objDefs ⟨none, g.name.name⟩ ≠ [] := fun h => hdef ⟨h, hfd⟩
        obtain ⟨⟨j, g1⟩, hx1⟩ := List.exists_mem_of_ne_nil _ hod
        obtain ⟨hdec1, hst1⟩ := objDefs_mem hx1
        obtain ⟨P1, hP1, hg1, hsym1⟩ := objDecls_inv hdec1
        obtain ⟨hext1, hsn1⟩ := symOf_none hsym1
        have hc1 : C.constObj g1.type = false := by
          obtain ⟨hq, hct⟩ := SrcJ.sameObjType_S hS.wf hs hdec hdec1
          rw [← constObj_of_decls hq hct]; exact hc0
        obtain ⟨o1, U1, obj1, b1, hA1⟩ := hS.at_of_ps hP1
        obtain ⟨y1, hy1, hgy1⟩ := mem_of_global hA1.lowU hg1 (kept_of_def hst1)
        obtain ⟨hn1, -, -, hi1⟩ := global_ok hgy1
        obtain ⟨items1, hitems1⟩ := Option.isSome_iff_exists.mp (hi1.mpr hst1)
        have hro1 : y1.readOnly = false := by rw [global_readOnly hgy1, hc1]; rfl
        have e : symLabel o1 y1.name = g.name.name := by
          rw [hn1, hext1]; exact hsn1
        have hy1' : y1 ∈ (mOf o1 U1).globals := by rw [mOf_globals]; exact hy1
        cases hcm1 : isComm y1 with
        | true =>
          -- The definition is a common: as for a common of ours (`writable_comm`).
          have := hS.writable_comm hA1 hy1' hcm1 hro1
          rw [e] at this
          exact this
        | false =>
          refine .inl ?_
          have hyd := mem_uDefined hy1' ((stored_of_not_comm hcm1).trans hitems1)
          obtain ⟨p, hp, hk, hl⟩ := comp_global_piece hA1.emit hA1.len hyd
          refine ⟨_, mem_placedComps hA1.hobj hA1.base, p, hp, hk ▸ globalKind_writable hro1, ?_⟩
          exact e ▸ hl
    · exfalso
      obtain ⟨y', hy', hn, hi⟩ := hS.ifaceJ.objLocalDef i (mOf o U) g hA.ms_get hg hint
      have hd := hA.names.distinct
      have hsub : List.Sublist ((mOf o U).globals.map (symLabel o ·.name))
          (((mOf o U).funcs.map (·.name) ++ (mOf o U).globals.map (·.name)).map (symLabel o)) := by
        rw [List.map_append, List.map_map (g := symLabel o) (f := fun x => x.name) (l := (mOf o U).globals)]
        exact List.sublist_append_right _ _
      have := eq_of_nodup_map (hsub.nodup hd) hy' hg (by rw [hn])
      subst this
      rw [hgi] at hi; cases hi

/-! ### Across units -/

theorem two_le_length {α : Type} {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : 2 ≤ l.length := by
  match l, ha, hb with
  | [x], ha, hb =>
    simp only [List.mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hne
  | _ :: _ :: _, _, _ => simp

theorem two_defs {s : C.Sym} (hs : s ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).syms) (hwf : (srcJ LeanCFrontend.Target.x86_64_linux units).WF) {i j : Nat} (hij : i ≠ j)
    (hx : (∃ x ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).funDefs s, x.1 = i) ∨
      (∃ x ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).objDefs s, x.1 = i ∧ x.2.common = false))
    (hy : (∃ x ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).funDefs s, x.1 = j) ∨
      (∃ x ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).objDefs s, x.1 = j ∧ x.2.common = false)) : False := by
  have h1 := hwf.oneDef s (SrcJ.syms_S_J hs)
  rw [SrcJ.funDefs_J] at h1
  rcases hx with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl, hxc⟩ <;> rcases hy with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl, hyc⟩
  · have := two_le_length hx hy (fun e => hij (congrArg (·.1) e)); omega
  · have := List.length_pos_of_mem hx; have := List.length_pos_of_mem (SrcJ.objDefs_S_J hy hyc); omega
  · have := List.length_pos_of_mem (SrcJ.objDefs_S_J hx hxc); have := List.length_pos_of_mem hy; omega
  · have := two_le_length (SrcJ.objDefs_S_J hx hxc) (SrcJ.objDefs_S_J hy hyc) (fun e => hij (congrArg (·.1) e)); omega

theorem Setting.tags_ne (hS : Setting units lcs objs bases) {i j : Nat} {o o' : Opts} {P P' : Ast.Program} (hij : i ≠ j)
    (hi : units[i]? = some (o, P)) (hj : units[j]? = some (o', P')) : o.unitTag ≠ o'.unitTag := by
  intro he
  have hi' : (units.map (·.1.unitTag))[i]? = some o.unitTag := by simp [List.getElem?_map, hi]
  have hj' : (units.map (·.1.unitTag))[j]? = some o.unitTag := by simp [List.getElem?_map, hj, he]
  have hlt : i < (units.map (·.1.unitTag)).length := (List.getElem?_eq_some_iff.mp hi').1
  exact hij ((hS.nodup.getElem?_inj hlt).mp (hi'.trans hj'.symm))

/-- **No label of two compiled units.** -/
theorem Setting.cross_absurd (hS : Setting units lcs objs bases) {i j o o' P P' U U' obj obj' b b'}
    (hA : At units lcs objs bases i o P U obj b) (hA' : At units lcs objs bases j o' P' U' obj' b') (hij : i ≠ j)
    {l : String} (hl : l ∈ uLabels o (mOf o U) place) (hl' : l ∈ uLabels o' (mOf o' U') place) : False := by
  obtain ⟨hx, hx'⟩ := uLabels_cross (hS.tags_ne hij hA.unit hA'.unit) hA.names.toNamesOk hA'.names.toNamesOk hl hl'
  obtain ⟨hs, hd⟩ := hS.ext_src hA hx
  obtain ⟨-, hd'⟩ := hS.ext_src hA' hx'
  exact two_defs hs hS.wf hij hd hd'

theorem Setting.at_of_get (hS : Setting units lcs objs bases) {i : Nat} {c : Link.Component}
    (h : (placedComps (objs.map Obj.toObject) bases)[i]? = some c) :
    ∃ o P U obj b, At units lcs objs bases i o P U obj b ∧ c = obj.toObject.component b := by
  have hi : i < objs.length := by
    have := (List.getElem?_eq_some_iff.mp h).1
    simp [placedComps] at this; omega
  obtain ⟨o, P, U, obj, b, hA⟩ := hS.at_of_lt hi
  have := (placedComps_get hA.hobj hA.base).symm.trans h
  exact ⟨o, P, U, obj, b, hA, (Option.some.inj this).symm⟩

theorem nodup_flatMap_idx {α β : Type} {L : List α} {f : α → List β} (h1 : ∀ a ∈ L, (f a).Nodup)
    (h2 : ∀ (i j : Nat) a b, i < j → L[i]? = some a → L[j]? = some b → ∀ x ∈ f a, x ∉ f b) : (L.flatMap f).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_flatMap]
  refine ⟨h1, List.pairwise_iff_getElem.mpr fun i j hi hj hij x hx y hy hxy => ?_⟩
  subst hxy
  exact h2 i j _ _ hij (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) x hx hy

theorem Setting.comp_uLabels {i o P U obj b} (hA : At units lcs objs bases i o P U obj b) {l : String}
    (hl : l ∈ (obj.toObject.component b).labels) : l ∈ uLabels o (mOf o U) place :=
  (comp_labels_perm hA.emit hA.len).mem_iff.mp hl

theorem prefix_startsWith {s p : String} {r : List Char} (h : s.toList = p.toList ++ r) : s.startsWith p = true :=
  startsWith_iff.mpr ⟨r, h.symm⟩

/-- **Every label a compiled unit emits is in the compiler's namespace
(`Reserved`) or a name the units define.** -/
theorem Setting.label_in (hS : Setting units lcs objs bases) {i o P U obj b}
    (hA : At units lcs objs bases i o P U obj b) {l : String} (hl : l ∈ uLabels o (mOf o U) place) :
    Reserved units l ∨ l ∈ definedNames units := by
  rcases uLabels_cases hA.names.toNamesOk hl with ⟨k, rfl⟩ | ⟨x, rfl⟩ | ⟨g, hgm, -, rfl⟩
  · refine .inl (.inr (.inl ⟨secTag k, by cases k <;> simp [secTag], startsWith_iff.mpr ?_⟩))
    rw [startLabel_toList, String.toList_append, String.toList_append, vcc_tl, lv_toList]
    exact ⟨(encTag o.unitTag).toList, by simp only [List.append_assoc]⟩
  · refine .inl (.inl (startsWith_iff.mpr ?_))
    rw [LocalLbl.str_toList, lv_toList]; simp only [List.append_assoc]; exact List.prefix_append _ _
  · cases hi : g.internal
    · exact .inr (hS.defined_of_ext hA (extSym_of hgm hi))
    · refine .inl (.inr (.inr ⟨(o, P), List.mem_of_getElem? hA.unit, prefix_startsWith (r := g.name.toList) ?_⟩))
      rw [symLabel_toList' o g hi]; simp [String.toList_append, dot_toList]

/-- **The functions the units define are those the compiled units define.** -/
theorem Setting.funcs_iff (hS : Setting units lcs objs bases) (n : String) :
    (∃ c ∈ placedComps (objs.map Obj.toObject) bases, ∃ d ∈ c.defs, d.func = true ∧ d.name = n) ↔
      n ∈ definedFuns units := by
  constructor
  · rintro ⟨c, hc, d, hd, hfn, rfl⟩
    obtain ⟨_, _, _, _, _, _, hA, rfl, -⟩ := hS.at_of_mem hc
    obtain ⟨f, hf, hi, hn⟩ := comp_def_inv_func hA.emit hd hfn
    obtain ⟨hs, -⟩ := hS.ext_src hA (.inl ⟨f, hf, hi, hn⟩)
    have hfd := hS.ext_src_fun hA hf hi
    rw [← hn] at hfd
    exact mem_definedFuns.mpr ⟨_, hs, rfl, rfl, hfd⟩
  · intro hn
    obtain ⟨s, hs, hu, rfl, hd⟩ := mem_definedFuns.mp hn
    obtain ⟨su, sn⟩ := s
    simp only at hu; subst hu
    obtain ⟨⟨i, f, bd⟩, hx⟩ := List.exists_mem_of_ne_nil _ hd
    obtain ⟨hdec, hb⟩ := funDefs_inv hx
    obtain ⟨P, hP, hf, hsym⟩ := funDecls_inv hdec
    obtain ⟨hext, hsn⟩ := symOf_none hsym
    obtain ⟨o, U, obj, b, hA⟩ := hS.at_of_ps hP
    obtain ⟨fn, hfn, hffn⟩ := funcsOf_mem_left (Proof.Lower.unit_funcs hA.lowU) f hf bd hb
    have hname : fn.name = Lower.refOf f.symbol f.linkage := Proof.Lower.func_name hffn
    have hm : prepareFunc (Select.selFunc (rulesFor o) (cmpBrFor o) (postFunc o U fn)) ∈ (mOf o U).funcs := by
      rw [mOf_funcs]; exact List.mem_map_of_mem hfn
    have hi : (prepareFunc (Select.selFunc (rulesFor o) (cmpBrFor o) (postFunc o U fn))).name.internal = false := by
      rw [(funcA_post (opt := rulesFor o) (cb := cmpBrFor o) o U fn).1, hname]; exact refOf_internal.mpr hext
    obtain ⟨d, hd, hdf, hdn, -⟩ := comp_def_func' (b := b) hA.emit hm hi
    refine ⟨_, mem_placedComps hA.hobj hA.base, d, hd, hdf, ?_⟩
    rw [hdn, (funcA_post (opt := rulesFor o) (cb := cmpBrFor o) o U fn).1, hname]; simp only [Lower.refOf]; exact hsn

/-! ### Contributions -/

/-- The contribution of a compiled unit's definition: strong for a
function or a stored object, a common request of its size and alignment
for a common global (`isComm`). -/
theorem comp_contribution {o : Opts} {m : Mx.Unit} {al : Mx.Func → Assignment} {obj : Obj} {b : List Nat}
    (h : emit o m al = .ok obj) {d : Link.SymDef} (hd : d ∈ (obj.toObject.component b).defs) :
    d.contribution = { name := d.name, func := d.func, form := match d.form with
      | .regular => .strong
      | .common a => .common d.size a } := by
  rw [comp_defs h] at hd
  simp only [List.mem_append, List.mem_map] at hd
  rcases hd with (⟨x, -, rfl⟩ | ⟨y, -, rfl⟩) | ⟨g, -, rfl⟩ <;> rfl

theorem comp_def_obj' {o : Opts} {m : Mx.Unit} {al : Mx.Func → Assignment} {obj : Obj} {b : List Nat}
    (h : emit o m al = .ok obj) {y : DTriple} (hy : y ∈ uDefined m) (hi : y.1.name.internal = false) :
    ({ name := y.1.name.name, func := false, size := y.1.size } : Link.SymDef) ∈ (obj.toObject.component b).defs := by
  rw [comp_defs h]
  exact List.mem_append_left _ <| List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hy, by simp [hi]⟩))

/-- A definition of a compiled unit names one of its external symbols. -/
theorem comp_def_ref {o : Opts} {m : Mx.Unit} {al : Mx.Func → Assignment} {obj : Obj} {b : List Nat}
    (h : emit o m al = .ok obj) {d : Link.SymDef} (hd : d ∈ (obj.toObject.component b).defs) :
    ∃ g ∈ unitRefs o m, g.internal = false ∧ d.name = g.name := by
  rw [comp_defs h] at hd
  simp only [List.mem_append, List.mem_map, List.mem_filter, Bool.not_eq_true'] at hd
  rcases hd with (⟨x, ⟨hx, hi⟩, rfl⟩ | ⟨y, ⟨hy, hi⟩, rfl⟩) | ⟨g, ⟨hg, hc⟩, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := hx
    exact ⟨_, func_ref (mem_zipIdx_fst hq), hi, rfl⟩
  · exact ⟨_, glob_ref (uDefined_mem hy).1, hi, rfl⟩
  · simp only [isComm, Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact ⟨_, glob_ref hg, hc.1.2, rfl⟩

/-- A name without a dot is not in the compiler's namespace: each of its
labels holds one. -/
theorem not_reserved_of_noDot {units : List (Opts × Ast.Program)} {l : String} (h : '.' ∉ l.toList) :
    ¬ Reserved units l := by
  rintro (h1 | ⟨s, -, h2⟩ | ⟨u, -, h3⟩)
  · obtain ⟨t, ht⟩ := startsWith_iff.mp h1
    exact h (ht ▸ List.mem_append_left _ (by decide))
  · obtain ⟨t, ht⟩ := startsWith_iff.mp h2
    exact h (ht ▸ List.mem_append_left _ (by rw [String.toList_append]; exact List.mem_append_right _ (by decide)))
  · obtain ⟨t, ht⟩ := startsWith_iff.mp h3
    exact h (ht ▸ List.mem_append_left _ (by rw [String.toList_append]; exact List.mem_append_right _ (by decide)))

/-- **Every label a compiled unit emits is in the compiler's namespace
(`Reserved`) or names a regular definition of its component.** -/
theorem At.label_in_reg {i o P U obj b}
    (hA : At units lcs objs bases i o P U obj b) {l : String} (hl : l ∈ uLabels o (mOf o U) place) :
    Reserved units l ∨ ∃ d ∈ (obj.toObject.component b).defs, d.name = l ∧ d.form = .regular := by
  rcases uLabels_cases hA.names.toNamesOk hl with ⟨k, rfl⟩ | ⟨x, rfl⟩ | ⟨g, hgm, hgr, rfl⟩
  · refine .inl (.inr (.inl ⟨secTag k, by cases k <;> simp [secTag], startsWith_iff.mpr ?_⟩))
    rw [startLabel_toList, String.toList_append, String.toList_append, vcc_tl, lv_toList]
    exact ⟨(encTag o.unitTag).toList, by simp only [List.append_assoc]⟩
  · refine .inl (.inl (startsWith_iff.mpr ?_))
    rw [LocalLbl.str_toList, lv_toList]; simp only [List.append_assoc]; exact List.prefix_append _ _
  · cases hi : g.internal
    · refine .inr ?_
      rw [show symLabel o g = g.name by simp [symLabel, hi]]
      rcases hgm with ⟨f, hf, rfl⟩ | ⟨y, hy, rfl⟩
      · obtain ⟨d, hd, -, hn, hr⟩ := comp_def_func' (b := b) hA.emit hf hi
        exact ⟨d, hd, hn, hr⟩
      · exact ⟨_, comp_def_obj' hA.emit hy hi, rfl, rfl⟩
    · refine .inl (.inr (.inr ⟨(o, P), List.mem_of_getElem? hA.unit, prefix_startsWith (r := g.name.toList) ?_⟩))
      rw [symLabel_toList' o g hi]; simp [String.toList_append, dot_toList]

/-- No definition of a compiled unit is of a name in the compiler's
namespace. -/
theorem At.def_not_reserved {i o P U obj b} (hA : At units lcs objs bases i o P U obj b) {d : Link.SymDef}
    (hd : d ∈ (obj.toObject.component b).defs) : ¬ Reserved units d.name := by
  obtain ⟨g, hg, hi, hn⟩ := comp_def_ref hA.emit hd
  rw [hn]
  refine not_reserved_of_noDot ?_
  rcases hA.names.toNamesOk.plain g hg with hx | ⟨hx, -⟩ | ⟨hx, -⟩
  · exact hx.2.2.2.2
  · rw [hx] at hi; cases hi
  · rw [hx] at hi; cases hi

/-- **A compiled unit's component has no label of its own common
globals** (`isComm`): a label is in the compiler's namespace or a
regular definition's, and the unit's definitions are named once.
Another unit defining the name regularly labels it in its own
component. -/
theorem At.comm_nolabel {i o P U obj b} (hA : At units lcs objs bases i o P U obj b) {y : Lc.Global}
    (hy : y ∈ (mOf o U).globals) (hc : isComm y = true) : y.name.name ∉ (obj.toObject.component b).labels := by
  intro hl
  have hdc := comp_def_comm (b := b) hA.emit hy hc
  rcases hA.label_in_reg (Setting.comp_uLabels hA hl) with hr | ⟨d, hd, hn, hreg⟩
  · exact hA.def_not_reserved hdc hr
  · have := eq_of_nodup_map' (comp_defs_nodup (b := b) hA.emit hA.names.toNamesOk) hdc hd hn.symm
    rw [← this] at hreg; cases hreg

/-- **A common global of a compiled unit is a valid common request**
(`Link.SymDef.commonValid`): strong, an object, of positive size (the
slice's objects are, `Typed`), of a power-of-two alignment (emission
checks it, `unitChecks`), and labelled nowhere in its component. -/
theorem Setting.comm_valid (hS : Setting units lcs objs bases) {i o P U obj b} (hA : At units lcs objs bases i o P U obj b)
    {y : Lc.Global} (hy : y ∈ (mOf o U).globals) (hc : isComm y = true) :
    Link.SymDef.commonValid (obj.toObject.component b)
      { name := y.name.name, func := false, size := y.size, form := .common y.align } = true := by
  obtain ⟨g, hg, hgy, -, -, -, hst⟩ := hS.comm_src hA hy hc
  obtain ⟨-, hsz, -, -⟩ := global_ok hgy
  have hpos : 0 < y.size := by
    have ht := (lower_ok hA.low).2.1
    unfold Frontend.Typed Frontend.Typed.check Frontend.Typed.checkAt at ht
    simp only [Bool.and_eq_true, List.all_eq_true] at ht
    have := ht.1.1.2 g (List.mem_filter.2 ⟨hg, by simp [DataImageProof.status_ne hst]⟩)
    rw [hsz] at this; simpa using this
  have hinit : y.init.isSome = true := by
    simp only [isComm, Bool.and_eq_true] at hc; exact hc.2
  obtain ⟨items, hitems⟩ := Option.isSome_iff_exists.mp hinit
  obtain ⟨hal, hpow⟩ := unitChecks_globals (emit_unitChecks hA.emit) y (mOf_globals o U ▸ hy) items hitems
  have hand : y.align &&& (y.align - 1) = 0 := by
    rw [← hpow, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]
  have hnl := hA.comm_nolabel hy hc
  simp only [Link.SymDef.commonValid, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, hpos⟩, hal⟩, hand⟩, ?_⟩
  all_goals first | rfl | trivial | simpa [List.contains_iff_mem] using hnl

theorem filter_name_le_one {α : Type} {f : α → String} (n : String) :
    ∀ {l : List α}, (l.map f).Nodup → (l.filter (f · == n)).length ≤ 1
  | [], _ => by simp
  | x :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.filter_cons]
    split
    · rename_i hx
      have : l.filter (f · == n) = [] := List.filter_eq_nil_iff.mpr fun y hy hyn => by
        simp only [beq_iff_eq] at hx hyn
        exact h.1 (List.mem_map.mpr ⟨y, hy, hyn.trans hx.symm⟩)
      simp [this]
    · exact filter_name_le_one n h.2

theorem filter_eq_of_perm {α : Type} {f : α → String} {l₁ l₂ : List α} (hp : l₁.Perm l₂) (hn : (l₁.map f).Nodup)
    (n : String) : l₁.filter (f · == n) = l₂.filter (f · == n) := by
  have hp' := hp.filter (f · == n)
  have hle := filter_name_le_one (f := f) n hn
  generalize l₁.filter (f · == n) = k at hp' hle
  match k, hle with
  | [], _ => exact (List.Perm.nil_eq hp')
  | [a], _ => exact (List.singleton_perm.mp hp')

theorem linkage_beq {l : Ast.Linkage} : (l == .external) = true ↔ l = .external := by cases l <;> decide
theorem status_bne {s : Ast.DefStatus} : (s != .declaration) = true ↔ s ≠ .declaration := by cases s <;> decide

theorem nodup_of_map {α β : Type} (f : α → β) {l : List α} (h : (l.map f).Nodup) : l.Nodup :=
  List.Pairwise.of_map (S := fun x y : β => x ≠ y) f (fun _ _ h e => h (congrArg f e)) h

/-- The source contributions of unit `i`: each external object
definition, strong or a common request (`GlobalVar.isCommonDef`), and
each external function definition. -/
theorem mem_sourceContributions_of {i : Nat} {o : Opts} {P : Ast.Program} (hu : units[i]? = some (o, P))
    {x : Link.Contribution} :
    x ∈ sourceContributions units i ↔
      (∃ g ∈ P.globals.toList, g.linkage = .external ∧ g.status ≠ .declaration ∧
        x = { name := g.symbol, func := false,
              form := if g.isCommonDef then .common ((C.objSize LeanCFrontend.Target.x86_64_linux P.composites P.enums g.type.ty).getD 0) g.align
                else .strong }) ∨
      (∃ f ∈ P.functions.toList, f.linkage = .external ∧ f.body.isSome ∧
        x = { name := f.symbol, form := .strong, func := true }) := by
  unfold sourceContributions
  rw [hu]
  simp only [List.mem_append, List.mem_map, List.mem_filter]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨g, ⟨hg, hb⟩, rfl⟩
    rw [Bool.and_eq_true] at hb
    exact ⟨g, hg, linkage_beq.mp hb.1, status_bne.mp hb.2, rfl⟩
  · rintro ⟨g, hg, hl, hs, rfl⟩
    exact ⟨g, ⟨hg, Bool.and_eq_true _ _ ▸ ⟨linkage_beq.mpr hl, status_bne.mpr hs⟩⟩, rfl⟩
  · rintro ⟨f, ⟨hf, hb⟩, rfl⟩
    rw [Bool.and_eq_true] at hb
    have hl : f.linkage = .external := linkage_beq.mp hb.1
    have hb' : f.body.isSome := hb.2
    exact ⟨f, hf, hl, hb', rfl⟩
  · rintro ⟨f, hf, hl, hb, rfl⟩; exact ⟨f, ⟨hf, Bool.and_eq_true _ _ ▸ ⟨linkage_beq.mpr hl, hb⟩⟩, rfl⟩

theorem mem_sourceContributions (_hS : Setting units lcs objs bases) {i o P U obj b}
    (hA : At units lcs objs bases i o P U obj b) {x : Link.Contribution} :
    x ∈ sourceContributions units i ↔
      (∃ g ∈ P.globals.toList, g.linkage = .external ∧ g.status ≠ .declaration ∧
        x = { name := g.symbol, func := false,
              form := if g.isCommonDef then .common ((C.objSize LeanCFrontend.Target.x86_64_linux P.composites P.enums g.type.ty).getD 0) g.align
                else .strong }) ∨
      (∃ f ∈ P.functions.toList, f.linkage = .external ∧ f.body.isSome ∧
        x = { name := f.symbol, form := .strong, func := true }) :=
  mem_sourceContributions_of hA.unit

theorem src_nodup_of {i : Nat} {o : Opts} {P : Ast.Program} {U : Lc.Unit} (hu : units[i]? = some (o, P))
    (hlow : lower P = .ok U) : ((sourceContributions units i).map (·.name)).Nodup := by
  have hnd : (Frontend.Names.allSyms P).Nodup := Proof.Lower.lowerAt_allSyms (fl := true) hlow
  unfold sourceContributions
  rw [hu]
  simp only [List.map_append, List.map_map]
  refine List.Nodup.sublist (List.Sublist.append ?_ ?_) hnd
  · exact (List.filter_sublist).map _
  · exact (List.filter_sublist).map _

theorem Setting.src_nodup {i o P U obj b} (hA : At units lcs objs bases i o P U obj b) :
    ((sourceContributions units i).map (·.name)).Nodup :=
  src_nodup_of hA.unit hA.low

/-- `comp_src` from unit `i`'s source, lowering and emission alone. -/
theorem comp_src_of {i : Nat} {o : Opts} {P : Ast.Program} {U : Lc.Unit} {obj : Obj} {b : List Nat}
    (hu : units[i]? = some (o, P)) (hlowU : Lower.unit LeanCFrontend.Target.x86_64_linux P true = .ok U)
    (hem : emit o (mOf o U) place = .ok obj)
    {d : Link.SymDef} (hd : d ∈ (obj.toObject.component b).defs) : d.contribution ∈ sourceContributions units i := by
  rw [comp_contribution hem hd, mem_sourceContributions_of hu]
  have hd' := hd
  rw [comp_defs hem] at hd'
  simp only [List.mem_append, List.mem_map, List.mem_filter, Bool.not_eq_true'] at hd'
  rcases hd' with (⟨x, ⟨hx, hi⟩, rfl⟩ | ⟨y, ⟨hy, hi⟩, rfl⟩) | ⟨y, ⟨hy, hc⟩, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := hx
    have hf := mem_zipIdx_fst hq
    rw [mOf_funcs] at hf
    obtain ⟨fn, hfn, hfe⟩ := List.mem_map.mp hf
    obtain ⟨fd, hfd, bd, hb, hfb⟩ := funcsOf_mem_right (Proof.Lower.unit_funcs hlowU) fn hfn
    have hname : fn.name = Lower.refOf fd.symbol fd.linkage := Proof.Lower.func_name hfb
    have hqn : q.1.name = Lower.refOf fd.symbol fd.linkage := by
      rw [← hfe, (funcA_post (opt := rulesFor o) (cb := cmpBrFor o) o U fn).1, hname]
    have hext := refOf_internal.mp (hqn ▸ hi)
    refine .inr ⟨fd, hfd, hext, by simp [hb], ?_⟩
    simp only [hqn, Lower.refOf]
  · obtain ⟨hy1, hyi, -, -⟩ := uDefined_mem hy
    have hnc := (stored_some (uDefined_stored hy)).2
    rcases global_of_mem hlowU (mOf_globals o U ▸ hy1) with ⟨g, hg, hk, hgy⟩ | ⟨s, -, hs⟩
    · obtain ⟨hn, -, -, hst⟩ := global_ok hgy
      have hst' : g.status ≠ .declaration := hst.mp (by rw [hyi]; rfl)
      have hext := refOf_internal.mp (hn ▸ hi)
      -- Not a common request: a stored external object is not common.
      have hcd : g.isCommonDef = false := by
        rw [← global_common hgy]
        simp only [isComm, hi, hyi, Option.isSome_some, Bool.not_false, Bool.and_true] at hnc
        exact hnc
      refine .inl ⟨g, hg, hext, hst', ?_⟩
      simp only [hn, Lower.refOf, hcd, Bool.false_eq_true, ite_false]
    · rw [hs] at hi; cases hi
  · -- A common global: the source's common request, of its size and alignment.
    have hy1 : y ∈ U.globals := mOf_globals o U ▸ hy
    simp only [isComm, Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨hcm, hint⟩, hin⟩ := hc
    rcases global_of_mem hlowU hy1 with ⟨g, hg, hk, hgy⟩ | ⟨s, -, hs⟩
    · obtain ⟨hn, hsz, hal, hst⟩ := global_ok hgy
      have hst' : g.status ≠ .declaration := hst.mp hin
      have hext := refOf_internal.mp (hn ▸ hint)
      have hcd : g.isCommonDef = true := by rw [← global_common hgy]; exact hcm
      refine .inl ⟨g, hg, hext, hst', ?_⟩
      simp only [hn, Lower.refOf, hcd, ite_true, hsz, Option.getD_some, hal]
    · rw [hs] at hcm; cases hcm

theorem comp_src (_hS : Setting units lcs objs bases) {i o P U obj b} (hA : At units lcs objs bases i o P U obj b)
    {d : Link.SymDef} (hd : d ∈ (obj.toObject.component b).defs) : d.contribution ∈ sourceContributions units i :=
  comp_src_of hA.unit hA.lowU hA.emit hd

/-- `src_comp` from unit `i`'s source, lowering and emission alone. -/
theorem src_comp_of {i : Nat} {o : Opts} {P : Ast.Program} {U : Lc.Unit} {obj : Obj} {b : List Nat}
    (hu : units[i]? = some (o, P)) (hlowU : Lower.unit LeanCFrontend.Target.x86_64_linux P true = .ok U)
    (hem : emit o (mOf o U) place = .ok obj)
    {x : Link.Contribution} (hx : x ∈ sourceContributions units i) :
    ∃ d ∈ (obj.toObject.component b).defs, d.contribution = x := by
  rcases (mem_sourceContributions_of hu).mp hx with ⟨g, hg, hl, hs, rfl⟩ | ⟨f, hf, hl, hb, rfl⟩
  · obtain ⟨y, hy, hgy⟩ := mem_of_global hlowU hg (kept_of_def hs)
    obtain ⟨hyn, hsz, hal, hyi⟩ := global_ok hgy
    obtain ⟨items, hitems⟩ := Option.isSome_iff_exists.mp (hyi.mpr hs)
    have hint : y.name.internal = false := by rw [hyn]; exact refOf_internal.mpr hl
    have hym : y ∈ (mOf o U).globals := by rw [mOf_globals]; exact hy
    cases hcd : g.isCommonDef with
    | true =>
      -- A common definition: the unit's common request.
      have hc : isComm y = true := by
        simp [isComm, global_common hgy, hcd, hint, hitems]
      refine ⟨_, comp_def_comm (b := b) hem hym hc, ?_⟩
      show Link.SymDef.contribution _ = _
      simp only [Link.SymDef.contribution, hyn, Lower.refOf, hcd, ite_true, hsz, Option.getD_some, hal]
    | false =>
      have hc : isComm y = false := by
        simp [isComm, global_common hgy, hcd]
      refine ⟨_, comp_def_obj' (b := b) hem
        (mem_uDefined (m := mOf o U) hym ((stored_of_not_comm hc).trans hitems)) hint, ?_⟩
      show Link.SymDef.contribution _ = _
      simp only [Link.SymDef.contribution, hyn, Lower.refOf, hcd, Bool.false_eq_true, ite_false]
  · obtain ⟨bd, hbd⟩ := Option.isSome_iff_exists.mp hb
    obtain ⟨fn, hfn, hffn⟩ := funcsOf_mem_left (Proof.Lower.unit_funcs hlowU) f hf bd hbd
    have hname : fn.name = Lower.refOf f.symbol f.linkage := Proof.Lower.func_name hffn
    have hm : prepareFunc (Select.selFunc (rulesFor o) (cmpBrFor o) (postFunc o U fn)) ∈ (mOf o U).funcs := by
      rw [mOf_funcs]; exact List.mem_map_of_mem hfn
    have hi : (prepareFunc (Select.selFunc (rulesFor o) (cmpBrFor o) (postFunc o U fn))).name.internal = false := by
      rw [(funcA_post (opt := rulesFor o) (cb := cmpBrFor o) o U fn).1, hname]; exact refOf_internal.mpr hl
    obtain ⟨d, hd, hdf, hdn, hdr⟩ := comp_def_func' (b := b) hem hm hi
    refine ⟨d, hd, ?_⟩
    rw [comp_contribution hem hd, hdr, hdn, hdf,
      (funcA_post (opt := rulesFor o) (cb := cmpBrFor o) o U fn).1, hname]
    simp only [Lower.refOf]

theorem src_comp (_hS : Setting units lcs objs bases) {i o P U obj b} (hA : At units lcs objs bases i o P U obj b)
    {x : Link.Contribution} (hx : x ∈ sourceContributions units i) :
    ∃ d ∈ (obj.toObject.component b).defs, d.contribution = x :=
  src_comp_of hA.unit hA.lowU hA.emit hx

/-- **A compiled unit contributes what its source does**, as a multiset. -/
theorem Setting.contribs_perm (hS : Setting units lcs objs bases) {i o P U obj b}
    (hA : At units lcs objs bases i o P U obj b) :
    ((obj.toObject.component b).defs.map Link.SymDef.contribution).Perm (sourceContributions units i) := by
  have hn1 : ((obj.toObject.component b).defs.map Link.SymDef.contribution).Nodup := by
    refine nodup_of_map Link.Contribution.name ?_
    rw [List.map_map]
    exact comp_defs_nodup hA.emit hA.names.toNamesOk
  have hn2 : (sourceContributions units i).Nodup :=
    nodup_of_map Link.Contribution.name (Setting.src_nodup hA)
  refine (List.perm_ext_iff_of_nodup hn1 hn2).mpr fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact comp_src hS hA hd
  · obtain ⟨d, hd, rfl⟩ := src_comp hS hA hx
    exact List.mem_map_of_mem hd

theorem Setting.unit_contribs (hS : Setting units lcs objs bases) {i : Nat} {c : Link.Component}
    (hc : (placedComps (objs.map Obj.toObject) bases)[i]? = some c) (n : String) :
    (c.defs.map Link.SymDef.contribution).filter (·.name == n) = (sourceContributions units i).filter (·.name == n) := by
  obtain ⟨o, P, U, obj, b, hA, rfl⟩ := hS.at_of_get hc
  refine filter_eq_of_perm (f := Link.Contribution.name) (hS.contribs_perm hA) ?_ n
  rw [List.map_map]
  exact comp_defs_nodup hA.emit hA.names.toNamesOk

/-- **The compiled units satisfy what the link asks of our components.** -/
theorem Setting.oursOk (hS : Setting units lcs objs bases) :
    LinkOk.OursOk units (placedComps (objs.map Obj.toObject) bases) where
  notForeign c hc := by obtain ⟨_, _, _, _, _, _, -, rfl, -⟩ := hS.at_of_mem hc; rfl
  strong c hc := by
    obtain ⟨_, _, _, _, _, _, hA, rfl, -⟩ := hS.at_of_mem hc; exact emit_defs_strong hA.emit
  defLabel c hc d hd hreg := by
    obtain ⟨_, _, _, _, _, _, hA, rfl, -⟩ := hS.at_of_mem hc; exact comp_def_label hA.emit hA.len hd hreg
  commonOk c hc d hd a ha := by
    obtain ⟨_, _, _, _, _, _, hA, rfl, -⟩ := hS.at_of_mem hc
    obtain ⟨g, hg, hcg, rfl⟩ := comp_def_comm_inv hA.emit hd ha
    exact hS.comm_valid hA hg hcg
  commonNeed c hc d hd a ha := by
    obtain ⟨_, _, _, _, _, _, hA, rfl, -⟩ := hS.at_of_mem hc
    obtain ⟨g, hg, hcg, rfl⟩ := comp_def_comm_inv hA.emit hd ha
    obtain ⟨al, w, hn, -⟩ := hS.need_comm hA hg hcg
    exact ⟨_, al, w, hn, Nat.le_refl _⟩
  defsApart c hc d hd := by
    obtain ⟨_, _, _, _, _, _, hA, rfl, -⟩ := hS.at_of_mem hc
    exact hA.def_not_reserved hd
  defDefined c hc d hd := by
    obtain ⟨_, _, _, _, _, _, hA, rfl, -⟩ := hS.at_of_mem hc
    rcases comp_def_all hA.emit hd with ⟨f, hf, hi, hn, -⟩ | ⟨y, hy, hi, hn, -⟩ | ⟨g, hg, hcg, rfl⟩
    · exact hS.defined_of_ext hA (.inl ⟨f, hf, hi, hn⟩)
    · exact hS.defined_of_ext hA (.inr ⟨y, hy, hi, hn⟩)
    · exact hS.comm_defined hA hg hcg
  definedHas n hn := by
    obtain ⟨i, o, P, U, obj, b, hA, hx⟩ := hS.ext_of_defined hn
    refine ⟨_, mem_placedComps hA.hobj hA.base, ?_⟩
    rcases hx with (⟨f, hf, hi, rfl⟩ | ⟨y, hy, hi, rfl⟩) | ⟨y, hy, hc, rfl⟩
    · exact comp_def_func hA.emit hf hi
    · exact comp_def_obj hA.emit hy hi
    · exact ⟨_, comp_def_comm hA.emit hy hc, rfl⟩
  labelsNodup := by
    refine nodup_flatMap_idx (fun c hc => ?_) (fun i j c c' hij hc hc' x hx hx' => ?_)
    · obtain ⟨_, _, _, _, _, _, hA, rfl, -⟩ := hS.at_of_mem hc
      exact (comp_labels_perm hA.emit hA.len).nodup_iff.mpr (uLabels_nodup hA.ok hA.names.toNamesOk)
    · obtain ⟨o, P, U, obj, b, hA, rfl⟩ := hS.at_of_get hc
      obtain ⟨o', P', U', obj', b', hA', rfl⟩ := hS.at_of_get hc'
      exact hS.cross_absurd hA hA' (Nat.ne_of_lt hij) (Setting.comp_uLabels hA hx) (Setting.comp_uLabels hA' hx')
  labelsIn c hc l hl := by
    obtain ⟨_, _, _, _, _, _, hA, rfl, -⟩ := hS.at_of_mem hc
    exact hA.label_in_reg (Setting.comp_uLabels hA hl)
  mentions c hc l hl := by
    obtain ⟨_, _, _, _, _, _, hA, rfl, -⟩ := hS.at_of_mem hc
    rcases comp_mention hA.emit hA.ok hA.names.toNamesOk hl with hl | ⟨g, hg, rfl⟩ | ⟨y, hy, s, off, hs, rfl⟩
    · exact .inl ((comp_labels_perm hA.emit hA.len).mem_iff.mpr hl)
    · rcases hS.ref_label hA hg with hl | ⟨hi, hs⟩
      · exact .inl ((comp_labels_perm hA.emit hA.len).mem_iff.mpr hl)
      · rw [show symLabel _ g = g.name by simp [symLabel, hi]]; exact .inr (syms_cases hs rfl)
    · rcases hS.data_ref hA hy hs with hl | hs
      · exact .inl ((comp_labels_perm hA.emit hA.len).mem_iff.mpr hl)
      · exact .inr (syms_cases hs rfl)
  content c hc p hp := by
    obtain ⟨_, _, _, _, _, _, hA, rfl, -⟩ := hS.at_of_mem hc
    exact comp_content hA.emit hA.ok hA.names.toNamesOk hp
  noMods c hc p hp d hd := by
    obtain ⟨_, _, _, _, _, _, hA, rfl, -⟩ := hS.at_of_mem hc
    exact comp_noMods hA.emit hA.ok hA.names.toNamesOk hp hd
  labelSize c hc p hp d hd l hl := by
    obtain ⟨_, _, _, _, _, _, hA, rfl, -⟩ := hS.at_of_mem hc
    exact comp_labelSize hA.emit hA.ok hA.names.toNamesOk hp hd hl
  writable c hc x hx := hS.writable_ok hc hx
  funcs := hS.funcs_iff
  len := by
    simp only [placedComps, List.length_map, List.length_zip, hS.blen, Nat.min_self]
    rw [hS.objs_len, ← hS.pipe.2.2.1]
  unitContribs i c hc n := hS.unit_contribs hc n

/-! ### Our definitions fit what the source asks of them -/

theorem labelAt_of_dirs {p : Link.Piece} {A R : List Link.SDir} {l : String}
    (h : p.dirs = A ++ ⟨.label l, 0⟩ :: R) : LabelAt p l (p.base + Proof.Emit.sizeOf A) :=
  ⟨0, by rw [withAddrs_eq, h, addrsFrom_append]; simp [addrsFrom]⟩

theorem not_two_labels {p : Link.Piece} (hnd : p.labels.Nodup) {l : String} {X M Y : List Link.SDir}
    {x y : Link.SDir} (hx : x.directive = .label l) (hy : y.directive = .label l)
    (h : p.dirs = X ++ x :: (M ++ y :: Y)) : False := by
  have hs : [x, y].Sublist p.dirs := by
    rw [h]
    exact (List.cons_sublist_cons.mpr (List.singleton_sublist.mpr (by simp))).trans (List.sublist_append_right X _)
  have h2 : List.Sublist (α := Kraken.Label) [l, l] p.labels := by
    unfold Link.Piece.labels
    refine List.Sublist.trans ?_ (hs.filterMap _)
    simp [hx, hy]
  have := hnd.sublist h2
  simp at this

theorem labelAt_unique {p : Link.Piece} {A R : List Link.SDir} {l : String} {a : Nat} (hnd : p.labels.Nodup)
    (h : p.dirs = A ++ ⟨.label l, 0⟩ :: R) (ha : LabelAt p l a) : a = p.base + Proof.Emit.sizeOf A := by
  obtain ⟨sz, hm⟩ := ha
  rw [withAddrs_eq] at hm
  obtain ⟨pre, post, hd, rfl⟩ := LinkOk.mem_addrsFrom hm
  suffices hpa : pre = A by rw [hpa]
  have hdd := h.symm.trans hd
  rcases List.append_eq_append_iff.mp hdd with ⟨a', hpre, h2⟩ | ⟨c', hA, h2⟩
  · cases a' with
    | nil => simpa using hpre
    | cons z M =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨-, hR⟩ := h2
      exact (not_two_labels hnd (x := ⟨.label l, 0⟩) (y := ⟨.label l, sz⟩) rfl rfl (by rw [h, hR])).elim
  · cases c' with
    | nil => simpa using hA.symm
    | cons z M =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨-, hR⟩ := h2
      exact (not_two_labels hnd (x := ⟨.label l, sz⟩) (y := ⟨.label l, 0⟩) rfl rfl (by rw [hd, hR])).elim

/-- Runs of distinct labels in one directive list are apart. -/
theorem runs_apart {ds A G C A' G' C' : List Link.SDir} {l l' : String} (hne : l ≠ l')
    (h : ds = A ++ ⟨.label l, 0⟩ :: (G ++ C)) (h' : ds = A' ++ ⟨.label l', 0⟩ :: (G' ++ C'))
    (hG : ∀ d ∈ G, NoLabel d) (hG' : ∀ d ∈ G', NoLabel d) :
    Proof.Emit.sizeOf A + Proof.Emit.sizeOf G ≤ Proof.Emit.sizeOf A' ∨
      Proof.Emit.sizeOf A' + Proof.Emit.sizeOf G' ≤ Proof.Emit.sizeOf A := by
  have hdd := h.symm.trans h'
  rcases List.append_eq_append_iff.mp hdd with ⟨a', hA', hrest⟩ | ⟨c', hA, hrest⟩
  · cases a' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, Kraken.Sized.mk.injEq, Kraken.Directive.label.injEq] at hrest
      exact absurd hrest.1.1 hne
    | cons x M =>
      simp only [List.cons_append, List.cons.injEq] at hrest
      obtain ⟨rfl, hR⟩ := hrest
      exact .inl (run_before hA' hR hG)
  · cases c' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, Kraken.Sized.mk.injEq, Kraken.Directive.label.injEq] at hrest
      exact absurd hrest.1.1.symm hne
    | cons x M =>
      simp only [List.cons_append, List.cons.injEq] at hrest
      obtain ⟨rfl, hR⟩ := hrest
      exact .inr (run_before hA hR hG')

theorem comp_piece_at {obj : Obj} {b : List Nat} (hb : b.length = obj.sections.length) {j : Nat} {s : ObjSection}
    (hj : obj.sections[j]? = some s) : ∃ base, b[j]? = some base ∧
      ({ foreign := false, kind := s.kind, base, dirs := s.dirs } : Link.Piece) ∈ (obj.toObject.component b).pieces := by
  have hjl : j < obj.sections.length := (List.getElem?_eq_some_iff.mp hj).1
  have hjb : j < b.length := hb ▸ hjl
  refine ⟨b[j], List.getElem?_eq_getElem hjb, ?_⟩
  simp only [Object.component, List.mem_map]
  refine ⟨(s, b[j]), ?_, rfl⟩
  rw [List.mem_iff_getElem?]
  exact ⟨j, by rw [List.getElem?_zip_eq_some]; exact ⟨hj, List.getElem?_eq_getElem hjb⟩⟩

theorem comp_def_cases {o : Opts} {m : Mx.Unit} {al : Mx.Func → Assignment} {obj : Obj} {b : List Nat}
    (h : emit o m al = .ok obj) {d : Link.SymDef}
    (hd : d ∈ (obj.toObject.component b).defs) (hreg : d.form = .regular) :
    (∃ (f : Mx.Func) (fi : Nat), m.funcs[fi]? = some f ∧ f.name.internal = false ∧ d.name = f.name.name ∧ d.func = true) ∨
      (∃ y ∈ uDefined m, y.1.name.internal = false ∧ d.name = y.1.name.name ∧ d.func = false ∧ d.size = y.1.size) := by
  rw [comp_defs h] at hd
  simp only [List.mem_append, List.mem_map, List.mem_filter, Bool.not_eq_true'] at hd
  rcases hd with (⟨x, ⟨hx, hi⟩, rfl⟩ | ⟨y, ⟨hy, hi⟩, rfl⟩) | ⟨g, -, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := hx
    have hq' : m.funcs[q.2]? = some q.1 := by
      have := List.mem_zipIdx_iff_getElem?.mp hq; simpa using this
    exact .inl ⟨q.1, q.2, hq', hi, rfl, rfl⟩
  · exact .inr ⟨y, hy, hi, rfl, rfl, rfl⟩
  · cases hreg

theorem symLabel_ext {o : Opts} {g : SymRef} (hi : g.internal = false) : symLabel o g = g.name := by
  simp [symLabel, hi]

/-- **A stored object's (`stored`) layout** in our piece of its kind. -/
theorem obj_layout {o : Opts} {m : Mx.Unit} {al : Mx.Func → Assignment} {obj : Obj} {b : List Nat}
    (h : emit o m al = .ok obj) (hb : b.length = obj.sections.length)
    (hal : ∀ (k : Nat) (s : ObjSection) (base : Nat), obj.sections[k]? = some s → b[k]? = some base → base % s.align = 0)
    {y : DTriple} (hy : y ∈ uDefined m) :
    ∃ p ∈ (obj.toObject.component b).pieces, ∃ A G C, p.dirs = A ++ ⟨.label (symLabel o y.1.name), 0⟩ :: (G ++ C) ∧
      (∀ d ∈ G, NoLabel d) ∧ y.1.size ≤ Proof.Emit.sizeOf G ∧ p.kind = y.2.2 ∧
      (p.base + Proof.Emit.sizeOf A) % y.1.align = 0 ∧ 0 < y.1.align := by
  obtain ⟨hy1, hyi, hyk, -⟩ := uDefined_mem hy
  obtain ⟨s, hs, hk, hsa, pre, post, pad, hd, hpad⟩ := section_of_global o m al hy1 (uDefined_stored hy)
  rw [← (emit_ok_eq h).2.1] at hs
  obtain ⟨j, hjl, rfl⟩ := List.getElem_of_mem hs
  obtain ⟨base, hbj, hp⟩ := comp_piece_at hb (List.getElem?_eq_getElem hjl)
  have hpow := unitChecks_globals (emit_unitChecks h) y.1 hy1 y.2.1 hyi
  have hbm := hal j _ base (List.getElem?_eq_getElem hjl) hbj
  have hdv := secAlign_dvd hy1 (uDefined_stored hy)
  rw [← hsa] at hdv
  refine ⟨_, hp, pre ++ [Link.blank pad], globalSds o m y.1 y.2.1 (globalKind y.1 y.2.1 == .bss), post, ?_,
    globalSds_noLabel _ _ _ _ _, ?_, by rw [hk, hyk], ?_, hpow.1⟩
  · show obj.sections[j].dirs = _
    rw [hd]; simp
  · rw [sizeOf_globalSds]; omega
  · show (base + Proof.Emit.sizeOf (pre ++ [Link.blank pad])) % y.1.align = 0
    rw [← hpow.2, sizeOf_append]
    have hbl : Proof.Emit.sizeOf [Link.blank pad] = pad := by simp [Proof.Emit.sizeOf, Link.blank]
    rw [hbl]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans hdv (Nat.dvd_of_mod_eq_zero hbm))
      (Nat.dvd_of_mod_eq_zero hpad))

/-- **A function's layout** in our `.text` piece: its label, followed by
at least one byte with no label. -/
theorem fun_layout {o : Opts} {m : Mx.Unit} {al : Mx.Func → Assignment} {obj : Obj} {b : List Nat}
    (h : emit o m al = .ok obj) (hb : b.length = obj.sections.length) {fi : Nat} {f : Mx.Func}
    (hf : m.funcs[fi]? = some f) :
    ∃ p ∈ (obj.toObject.component b).pieces, ∃ A G C, p.dirs = A ++ ⟨.label (symLabel o f.name), 0⟩ :: (G ++ C) ∧
      0 < Proof.Emit.sizeOf G ∧ p.kind = .text := by
  obtain ⟨s, hs, hk, -, pre, post, hd⟩ := section_of_func o m al hf
  have hplace := unitChecks_dirs (emit_unitChecks h) s hs
  rw [← (emit_ok_eq h).2.1] at hs
  obtain ⟨j, hjl, rfl⟩ := List.getElem_of_mem hs
  obtain ⟨base, hbj, hp⟩ := comp_piece_at hb (List.getElem?_eq_getElem hjl)
  let c := sctxOf o (funcNames m) fi f (al f)
  let G := sized (prologue c.toFCtx f.params f.pflt ++ jumpTo (blockLabel o fi f.entry))
  let C := sized (blocksCode c 0 f.blocks ++ trampsCode c 0 f.blocks ++ [.label (endLabel o fi)]) ++ post
  have hdirs : obj.sections[j].dirs = (⟨.label (startLabel o .text), 0⟩ :: pre ++
      sized (aliasCode o fi f)) ++ ⟨.label (symLabel o f.name), 0⟩ :: (G ++ C) := by
    rw [hd, emitFunc_eq]
    simp only [G, C, c, entryLabels, sized_append, List.append_assoc, List.cons_append, sized_cons]
    rfl
  have hjmp : (⟨jmpR .r11, dirSize (jmpR .r11)⟩ : Link.SDir) ∈ G := by
    simp only [G, sized_append, List.mem_append]
    right; rw [jumpTo_eq]; simp [sized]
  have hpos : 0 < dirSize (jmpR .r11) := by
    have := hplace ⟨jmpR .r11, dirSize (jmpR .r11)⟩ (by rw [hdirs]; simp [hjmp])
    obtain ⟨ii, hii⟩ : ∃ ii, jmpR .r11 = Kraken.Directive.instr ii := ⟨_, rfl⟩
    unfold dirPlaceable at this
    simp only [hii, decide_eq_true_eq] at this
    rw [hii]; exact this
  refine ⟨_, hp, _, G, C, hdirs, ?_, hk⟩
  have := le_sizeOf_of_mem hjmp
  simp only at this
  omega

theorem labels_sublist_flatMap {p : Link.Piece} : ∀ {l : List Link.Piece}, p ∈ l →
    p.labels.Sublist (l.flatMap Link.Piece.labels)
  | [], h => absurd h List.not_mem_nil
  | q :: l, h => by
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact List.sublist_append_left _ _
    · exact (labels_sublist_flatMap h).trans (List.sublist_append_right _ _)

theorem label_mem_of_dirs {p : Link.Piece} {A R : List Link.SDir} {l : String}
    (h : p.dirs = A ++ ⟨.label l, 0⟩ :: R) : l ∈ p.labels := by
  unfold Link.Piece.labels
  exact List.mem_filterMap.mpr ⟨⟨.label l, 0⟩, by rw [h]; simp, rfl⟩

theorem piece_hi {p : Link.Piece} {A G C : List Link.SDir} {l : String}
    (h : p.dirs = A ++ ⟨.label l, 0⟩ :: (G ++ C)) :
    p.hi = p.base + Proof.Emit.sizeOf A + Proof.Emit.sizeOf G + Proof.Emit.sizeOf C := by
  show p.base + Proof.Emit.sizeOf p.dirs = _
  rw [h, sizeOf_append, sizeOf_cons, sizeOf_append]
  simp only; omega

/-- **Our definitions fit what the source asks of them**, and the storage
of two of one piece is apart. -/
theorem Setting.oursFit (hS : Setting units lcs objs bases)
    (hal : ∀ (i : Nat) (o : Backend.X64.Object) (b : List Nat), (objs.map Obj.toObject)[i]? = some o → bases[i]? = some b →
      b.length = o.sections.length ∧
      ∀ (k : Nat) (s : Backend.X64.ObjSection) (base : Nat), o.sections[k]? = some s → b[k]? = some base →
        base % s.align = 0) :
    LinkOk.OursFit units (placedComps (objs.map Obj.toObject) bases) where
  fit c hc d hd hreg := by
    obtain ⟨i, o, P, U, obj, b, hA, rfl, -⟩ := hS.at_of_mem hc
    have hal' := (hal i obj.toObject b (by simp [List.getElem?_map, hA.hobj]) hA.base).2
    rcases comp_def_cases hA.emit hd hreg with ⟨f, fi, hf, hi, hdn, hdf⟩ | ⟨y, hy, hi, hdn, hdf, hds⟩
    · obtain ⟨p, hp, A, G, C, hdirs, hG, hk⟩ := fun_layout hA.emit hA.len hf
      rw [symLabel_ext hi, ← hdn] at hdirs
      have hhi := piece_hi hdirs
      refine ⟨p, hp, _, .code, labelAt_of_dirs hdirs, hdn ▸ hS.need_fun hA (List.mem_of_getElem? hf) hi,
        hdf, hk, Nat.le_add_right _ _, by omega⟩
    · obtain ⟨p, hp, A, G, C, hdirs, hG, hsz, hk, halign, hpos⟩ := obj_layout hA.emit hA.len hal' hy
      rw [symLabel_ext hi, ← hdn] at hdirs
      have hhi := piece_hi hdirs
      obtain ⟨al, w, hneed, hdvd, hw⟩ := hS.need_obj hA hy hi
      refine ⟨p, hp, _, .storage y.1.size al w, labelAt_of_dirs hdirs, hdn ▸ hneed, hdf,
        Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd (Nat.dvd_of_mod_eq_zero halign)), by rw [hds]; exact Nat.le_refl _,
        Nat.le_add_right _ _, by rw [hds]; omega, ?_⟩
      obtain ⟨-, hyi, hyk, hnt⟩ := uDefined_mem hy
      rw [hk]
      cases hro : y.1.readOnly
      · rcases globalKind_writable (items := y.2.1) hro with h | h
        · exact .inl (hyk.trans h)
        · exact .inr (.inl (hyk.trans h))
      · have hw' := hw hro
        cases hkk : y.2.2 with
        | text => exact absurd hkk hnt
        | rodata => exact .inr (.inr ⟨hw', rfl⟩)
        | data => exact .inl rfl
        | bss => exact .inr (.inl rfl)
  apart c hc p hp d hd d' hd' hne a a' sz al w sz' al' w' hla hla' hk hk' := by
    obtain ⟨i, o, P, U, obj, b, hA, rfl, -⟩ := hS.at_of_mem hc
    have hal' := (hal i obj.toObject b (by simp [List.getElem?_map, hA.hobj]) hA.base).2
    have hcl : ((obj.toObject.component b).pieces.flatMap Link.Piece.labels).Nodup :=
      (comp_labels_perm hA.emit hA.len).nodup_iff.mpr (uLabels_nodup hA.ok hA.names.toNamesOk)
    have hpl : p.labels.Nodup := hcl.sublist (labels_sublist_flatMap hp)
    -- each of `d`, `d'` is an object laid out in `p`
    have run : ∀ (e : Link.SymDef) (ea esz eal : Nat) (ew : Bool), e ∈ (obj.toObject.component b).defs →
        LabelAt p e.name ea → need units e.name = some (.storage esz eal ew) →
        ∃ A G C, p.dirs = A ++ ⟨.label e.name, 0⟩ :: (G ++ C) ∧ (∀ x ∈ G, NoLabel x) ∧
          esz ≤ Proof.Emit.sizeOf G ∧ ea = p.base + Proof.Emit.sizeOf A := by
      intro e ea esz eal ew he hla hk
      have hreg : e.form = .regular := by
        cases hf : e.form with
        | regular => rfl
        | common a =>
          obtain ⟨g, hg, hcg, rfl⟩ := comp_def_comm_inv hA.emit he hf
          exact absurd (List.mem_flatMap.mpr ⟨p, hp, LinkOk.labelAt_mem hla⟩) (hA.comm_nolabel hg hcg)
      rcases comp_def_cases hA.emit he hreg with ⟨f, fi, hf, hi, hdn, -⟩ | ⟨y, hy, hi, hdn, -, -⟩
      · rw [hdn, hS.need_fun hA (List.mem_of_getElem? hf) hi] at hk; cases hk
      · obtain ⟨q, hq, A, G, C, hdirs, hG, hsz, -, -, -⟩ := obj_layout hA.emit hA.len hal' hy
        rw [symLabel_ext hi, ← hdn] at hdirs
        have hpq : p = q := LinkOk.eq_of_label hcl hp hq (LinkOk.labelAt_mem hla) (label_mem_of_dirs hdirs)
        subst hpq
        obtain ⟨al0, w0, hneed, -, -⟩ := hS.need_obj hA hy hi
        rw [hdn, hneed, Option.some.injEq, Need.storage.injEq] at hk
        exact ⟨A, G, C, hdirs, hG, hk.1 ▸ hsz, labelAt_unique hpl hdirs hla⟩
    obtain ⟨A, G, C, hdirs, hG, hsz, rfl⟩ := run d a sz al w hd hla hk
    obtain ⟨A', G', C', hdirs', hG', hsz', rfl⟩ := run d' a' sz' al' w' hd' hla' hk'
    rcases runs_apart hne hdirs hdirs' hG hG' with h | h
    · exact .inl (by omega)
    · exact .inr (by omega)

end setting

/-! ## Theorem 1's link conjunct -/

section total
open LeanCFrontend VerifiedCC.Proof.Iface
open VerifiedCC.IR hiding Label

theorem mapM_ok_of {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = .ok b) → ∃ bs, l.mapM f = .ok bs
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨bs, hbs⟩ := mapM_ok_of (l := l) fun a ha => h a (List.mem_cons_of_mem _ ha)
    exact ⟨b :: bs, by simp [List.mapM_cons, hb, hbs, bind, Except.bind, pure, Except.pure]⟩

/-- **The compiled objects link**: units compiled under tags satisfying
`Opts.TagOk`, distinct, that link as C units, compile to objects that
link with any foreign components fit for the units (`ForeignFor`), at
any placement satisfying `Placed`, by `Link.linkWith`, exporting the
functions the units define, with the interface names' storage apart and
each realised as the combined resolution has it. -/
theorem link_of_compile {units : List (Opts × Ast.Program)} {lcs : List Lc.Unit} {objsO : List Obj}
    (hp : Pipeline units lcs objsO) (htag : ∀ u ∈ units, u.1.TagOk)
    (hnd : (units.map (·.1.unitTag)).Nodup) (hwf : (srcJ LeanCFrontend.Target.x86_64_linux units).WF)
    {bases : List (List Nat)} {commons : List (_root_.Label × Nat)}
    {foreign : List Link.Component} {envRet : _root_.Label} (hP : Placed (objsO.map Obj.toObject) bases commons foreign)
    (hF : ForeignFor units foreign commons envRet prof) :
    ∃ L, Link.linkWith commons (placedComps (objsO.map Obj.toObject) bases ++ foreign) envRet prof = .ok L ∧
      (∀ n, n ∈ L.exported ↔ n ∈ definedFuns units) ∧
      ObjectsApart L (need units) (interfaceNames units) ∧
      ∀ n ∈ interfaceNames units, ∃ k r a,
        need units n = some k ∧
        Link.expectedResolution (inputContributions units foreign) n = some r ∧
        L.resolution n = some r ∧ RealizesStorageOrCode L n k r a ∧ SymbolValue L n a := by
  obtain ⟨hbl, hbs, hcb, hco, hhi, hap⟩ := hP
  have hS : Setting units lcs objsO bases :=
    { pipe := hp, tags := htag, nodup := hnd, wf := hwf, blen := by rw [hbl, List.length_map]
      bs := fun i o b ho hb => (hbs i o.toObject b (by simp [List.getElem?_map, ho]) hb).1 }
  have hO := hS.oursOk
  have hfit := hS.oursFit hbs
  have hPW : LinkOk.PlacedW commons (placedComps (objsO.map Obj.toObject) bases ++ foreign) := ⟨hcb, hco, hhi, hap⟩
  refine ⟨_, LinkOk.link_ok hO hF hPW, LinkOk.exported_iff hO hF, LinkOk.objects_apart hO hfit hF hPW,
    fun n hn => ?_⟩
  obtain ⟨k, r, a, h1, h2, h3, h4, h5, -⟩ := LinkOk.realise hO hfit hF hPW hn
  exact ⟨k, r, a, h1, h2, h3, h4, h5⟩

/-- **Theorem 1 from its first conjunct**: units that each compile
(every accepted unit under options satisfying `Opts.TagOk`),
with distinct tags satisfying `Opts.TagOk`, that link as C units, compile to objects
that contribute what their units do and that link with any foreign
components fit for them (`ForeignFor`), at any placement satisfying
`Placed` (`VerifiedCCSpec/Correctness.lean`). Proved for any schedule
whose passes meet the contract, from the first conjunct as a premise
(`Main.total_intake` establishes it for the intake using x86-64's
`Opt.X64Keeps` too: docs/design/OPT.md, section 2.4). -/
theorem total_of_compiles {Accepted : Ast.Program → Prop}
    (h : ∀ (o : Opts) (p : Ast.Program), o.TagOk → Accepted p → ∃ obj, compileObj o p = .ok obj) :
    TotalStatement compileObj Accepted := by
  refine ⟨h, fun units hu hnd hwfJ => ?_⟩
  obtain ⟨objs, hobjs⟩ := mapM_ok_of (f := fun u : Opts × Ast.Program => compileObj u.1 u.2)
    fun u hu' => h u.1 u.2 (hu u hu').1 (hu u hu').2
  obtain ⟨objsO, hcO, rfl⟩ := mapM_map_ok (f := fun u : Opts × Ast.Program => compileBare u.1 u.2)
    (g := Obj.toObject) (mapM_compileObj units ▸ hobjs)
  obtain ⟨lcs, hp⟩ := pipeline_of_compile hcO
  have htag : ∀ u ∈ units, u.1.TagOk := fun u hu' => (hu u hu').1
  refine ⟨_, hobjs, fun i o ho => ?_, fun prof bases commons foreign envRet hP hF =>
    link_of_compile hp htag hnd hwfJ hP hF⟩
  let bases := objsO.map fun o : Obj => o.sections.map fun _ => (0 : Nat)
  have hS : Setting units lcs objsO bases :=
    { pipe := hp, tags := htag, nodup := hnd, wf := hwfJ, blen := by simp [bases]
      bs := fun i o b ho hb => by
        simp only [bases, List.getElem?_map, ho, Option.map_some, Option.some.injEq] at hb
        subst hb; simp }
  rw [List.getElem?_map, Option.map_eq_some_iff] at ho
  obtain ⟨obj, hobj, rfl⟩ := ho
  have hi : i < objsO.length := (List.getElem?_eq_some_iff.mp hobj).1
  obtain ⟨o', P, U, obj', b, hA⟩ := hS.at_of_lt hi
  have := hA.hobj.symm.trans hobj
  rw [Option.some.injEq] at this
  subst this
  exact hS.contribs_perm hA

/-- Totality for a premise holds for any stronger one. -/
theorem TotalStatement.mono {compile : Compiler} {A A' : Ast.Program → Prop} (hA : ∀ p, A' p → A p)
    (h : TotalStatement compile A) : TotalStatement compile A' :=
  ⟨fun o p ho hp => h.1 o p ho (hA p hp),
    fun units hu hnd hwf => h.2 units (fun u hu' => ⟨(hu u hu').1, hA _ (hu u hu').2⟩) hnd hwf⟩

end total

end VerifiedCC.Main.Links
