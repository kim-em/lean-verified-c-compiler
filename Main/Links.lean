/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.LinkOk
import Main.DataImage
import VerifiedCC.Proof.Emit.TotalUnit
import VerifiedCC.Proof.Destruct.Names

/-!
# The compiled objects link (Theorem 1's link conjunct)

Part of totality: proved for the objects emitted from the units after
the passes of each unit's level (`mOf`, over `middleAt`), so for any
schedule whose passes meet the contract (docs/design/OPT.md, section 2.4).

`total_of_compiles`: if every accepted unit compiles (`TotalStatement`'s
first conjunct), then units that compile, with distinct tags, that link
as C units (`C.Linked.WF`), compile to objects that the model's linker
links (`Link.link`) with any foreign components fit for them
(`ForeignFor`), placed apart (`Placed`): the second conjunct.

The work is `Setting.oursOk`, `LinkOk.OursOk` of the compiled objects
(`Main/LinkOk.lean` does the rest):

* one emitted unit (`comp_*`): its component's labels are `uLabels`
  (`comp_labels_perm`), its directives opaque bytes, labels of size zero,
  instructions in `.text` the checker accepted (`emitFunc_ok`, so with
  no relocation modifier, `symMods_nil`) or data elsewhere
  (`comp_dir`), its references its own labels, its symbols' labels or
  its initialisers' names (`comp_mention`), its definitions strong and
  its external symbols' (`comp_defs`);
* labels across units (`uLabels_cross`): distinct tags give distinct
  section-start and local labels (`encTag_inj`, `LocalLbl.tag_eq`,
  `startLabel_tag`) and distinct `tag.name` labels (`sym_cross`), so a
  label of two units is an external name both define, which
  `C.Linked.WF.oneDef` forbids (`Setting.cross_absurd`);
* the source (`Setting.ext_src`, `ext_of_defined`, `ref_label`,
  `data_ref`, `writable_ok`): the names the units define are the
  objects' definitions, a name they refer to is a symbol of the linked
  units (`C.Linked.syms`) or one of their own labels, and a writable
  object is defined writable (`sameObjType`, `constObj_of_decls`) or
  one the foreign components must define so (`writableNames`);
* `Setting.label_in`: every label the units emit is in the compiler's
  namespace (`Reserved`) or a name they define.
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
        · cases h; exact ⟨rfl, rfl, rfl⟩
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
      (fun x => ({ name := x.1.name.name, weak := x.1.common, func := false, size := x.1.size, common := x.1.common } :
        Link.SymDef)) := by
  show obj.defs = _
  rw [(emit_fields h).2.1]; rfl

theorem comp_writable (h : emit o m al = .ok obj) : (obj.toObject.component b).writable =
    (m.globals.filter (!·.readOnly)).map fun g => (symLabel o g.name, g.size) := by
  show obj.writable = _
  rw [(emit_fields h).2.2]; rfl

theorem comp_def_inv (h : emit o m al = .ok obj) {d : Link.SymDef} (hd : d ∈ (obj.toObject.component b).defs) :
    (∃ f ∈ m.funcs, f.name.internal = false ∧ d.name = f.name.name) ∨
      (∃ y ∈ uDefined m, y.1.name.internal = false ∧ d.name = y.1.name.name) := by
  rw [comp_defs h] at hd
  simp only [List.mem_append, List.mem_map, List.mem_filter, Bool.not_eq_true'] at hd
  rcases hd with ⟨x, ⟨hx, hi⟩, rfl⟩ | ⟨y, ⟨hy, hi⟩, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := hx
    exact .inl ⟨q.1, mem_zipIdx_fst hq, hi, rfl⟩
  · exact .inr ⟨y, hy, hi, rfl⟩

theorem comp_def_func' (h : emit o m al = .ok obj) {f : Mx.Func} (hf : f ∈ m.funcs) (hi : f.name.internal = false) :
    ∃ d ∈ (obj.toObject.component b).defs, d.func = true ∧ d.name = f.name.name := by
  rw [comp_defs h]
  obtain ⟨i, hfi⟩ := mem_zipIdx_of hf
  exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr
    ⟨List.mem_map_of_mem (f := fun q : Mx.Func × Nat => (q.1, emitFunc o (funcNames m) q.2 q.1 (al q.1))) hfi, by simp [hi]⟩)),
    rfl, rfl⟩

theorem comp_def_func (h : emit o m al = .ok obj) {f : Mx.Func} (hf : f ∈ m.funcs) (hi : f.name.internal = false) :
    ∃ d ∈ (obj.toObject.component b).defs, d.name = f.name.name := by
  obtain ⟨d, hd, -, hn⟩ := comp_def_func' (b := b) h hf hi
  exact ⟨d, hd, hn⟩

/-- A function definition of an object is one of its unit's functions. -/
theorem comp_def_inv_func (h : emit o m al = .ok obj) {d : Link.SymDef} (hd : d ∈ (obj.toObject.component b).defs)
    (hfn : d.func = true) : ∃ f ∈ m.funcs, f.name.internal = false ∧ d.name = f.name.name := by
  rw [comp_defs h] at hd
  simp only [List.mem_append, List.mem_map, List.mem_filter, Bool.not_eq_true'] at hd
  rcases hd with ⟨x, ⟨hx, hi⟩, rfl⟩ | ⟨y, ⟨hy, hi⟩, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := hx
    exact ⟨q.1, mem_zipIdx_fst hq, hi, rfl⟩
  · cases hfn

theorem comp_def_obj (h : emit o m al = .ok obj) {y : DTriple} (hy : y ∈ uDefined m) (hi : y.1.name.internal = false) :
    ∃ d ∈ (obj.toObject.component b).defs, d.name = y.1.name.name := by
  rw [comp_defs h]
  exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hy, by simp [hi]⟩)), rfl⟩

/-- A definition of a compiled unit is weak just when it is common. -/
theorem comp_def_weak (h : emit o m al = .ok obj) {d : Link.SymDef} (hd : d ∈ (obj.toObject.component b).defs) :
    d.weak = d.common := by
  rw [comp_defs h] at hd
  simp only [List.mem_append, List.mem_map] at hd
  rcases hd with ⟨x, -, rfl⟩ | ⟨y, -, rfl⟩ <;> rfl

theorem comp_def_funcStrong (h : emit o m al = .ok obj) {d : Link.SymDef} (hd : d ∈ (obj.toObject.component b).defs)
    (hfn : d.func = true) : d.common = false := by
  rw [comp_defs h] at hd
  simp only [List.mem_append, List.mem_map] at hd
  rcases hd with ⟨x, -, rfl⟩ | ⟨y, -, rfl⟩
  · rfl
  · cases hfn

/-- A definition of a compiled unit: a function's (not common), or a
defined object's (common as the object is). -/
theorem comp_def_inv' (h : emit o m al = .ok obj) {d : Link.SymDef} (hd : d ∈ (obj.toObject.component b).defs) :
    (∃ f ∈ m.funcs, f.name.internal = false ∧ d.name = f.name.name ∧ d.common = false) ∨
      (∃ y ∈ uDefined m, y.1.name.internal = false ∧ d.name = y.1.name.name ∧ d.common = y.1.common) := by
  rw [comp_defs h] at hd
  simp only [List.mem_append, List.mem_map, List.mem_filter, Bool.not_eq_true'] at hd
  rcases hd with ⟨x, ⟨hx, hi⟩, rfl⟩ | ⟨y, ⟨hy, hi⟩, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := hx
    exact .inl ⟨q.1, mem_zipIdx_fst hq, hi, rfl, rfl⟩
  · exact .inr ⟨y, hy, hi, rfl, rfl⟩

theorem comp_def_obj' (h : emit o m al = .ok obj) {y : DTriple} (hy : y ∈ uDefined m) (hi : y.1.name.internal = false) :
    ∃ d ∈ (obj.toObject.component b).defs, d.name = y.1.name.name ∧ d.common = y.1.common := by
  rw [comp_defs h]
  exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hy, by simp [hi]⟩)), rfl, rfl⟩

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
      (m.funcs.zipIdx.map (fun p => symLabel o p.1.name) ++ (uDefined m).map (fun x => symLabel o x.1.name)) := by
  rw [comp_defs h, List.map_append, List.map_map, List.map_map]
  refine List.Sublist.append ?_ ?_
  · have := filter_map_sublist (fun x : Mx.Func × Code => !x.1.name.internal) (fun x => x.1.name.name)
      (fun x => symLabel o x.1.name) (fun x hx => by simp only [Bool.not_eq_true'] at hx; simp [symLabel, hx])
      (m.funcs.zipIdx.map fun q => (q.1, emitFunc o (funcNames m) q.2 q.1 (al q.1)))
    rw [List.map_map] at this
    exact this
  · exact filter_map_sublist _ _ _ (fun x hx => by simp only [Bool.not_eq_true'] at hx; simp [symLabel, hx]) _

theorem comp_defs_nodup (h : emit o m al = .ok obj) (hn : NamesOk o m) :
    ((obj.toObject.component b).defs.map (·.name)).Nodup :=
  (comp_defs_names h).nodup (syms_nodup hn)

theorem comp_def_label (h : emit o m al = .ok obj) (hb : b.length = obj.sections.length) {d : Link.SymDef}
    (hd : d ∈ (obj.toObject.component b).defs) : d.name ∈ (obj.toObject.component b).labels := by
  rw [(comp_labels_perm h hb).mem_iff]
  have hs : d.name ∈ m.funcs.zipIdx.map (fun p => symLabel o p.1.name) ++ (uDefined m).map (fun x => symLabel o x.1.name) :=
    (comp_defs_names h).subset (List.mem_map_of_mem hd)
  unfold uLabels
  exact List.mem_append_right _ (List.mem_append_left _ hs)

theorem elabs_uData (k : Link.SecKind) :
    elabs (uData o m k) = ((uDefined m).filter (·.2.2 == k)).map (fun x => symLabel o x.1.name) := by
  simp only [uData, elabs_flatMap, elabs_emitGlobal]
  exact flatMap_single _ _

/-- A defined object's label is in a piece of its section. -/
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
the tag and a plain name (`tag ++ "." ++ name`); `tag ++ "..str"` and a
literal's number (`tag..str.N`, `LitName`); or `tag ++ "." ++ n`, `n`
without `.` and not `str`, and a block-scope static's number
(`tag.n.N`, `StaticName`). -/
theorem int_split (o : Opts) {g : SymRef} (hi : g.internal = true) (hg : RefOk g) :
    ∃ T tl, (symLabel o g).toList = T ++ '.' :: tl ∧ '.' ∉ tl ∧
      ((T = o.unitTag.toList ∧ NameOk g.name ∧ tl = g.name.toList) ∨
        (T = o.unitTag.toList ++ ['.', '.', 's', 't', 'r'] ∧ ∃ c cs, tl = c :: cs ∧ c.isDigit = true) ∨
        (∃ n, T = o.unitTag.toList ++ '.' :: n ∧ '.' ∉ n ∧ n ≠ ['s', 't', 'r'] ∧
          ∃ c cs, tl = c :: cs ∧ c.isDigit = true)) := by
  rcases hg with hg | ⟨-, c, cs, hs, hd⟩ | ⟨-, n, ds, hs, hdot, hstr, -, hne, hd⟩
  · exact ⟨_, _, symLabel_toList' o g hi, hg.2.2.2.2, .inl ⟨rfl, hg, rfl⟩⟩
  · refine ⟨o.unitTag.toList ++ ['.', '.', 's', 't', 'r'], c :: cs, ?_, fun hm => ?_,
      .inr (.inl ⟨rfl, c, cs, rfl, hd c List.mem_cons_self⟩)⟩
    · rw [symLabel_toList' o g hi, hs]; simp
    · have := hd _ hm; revert this; decide
  · cases ds with
    | nil => exact absurd rfl hne
    | cons c cs =>
      refine ⟨o.unitTag.toList ++ '.' :: n, c :: cs, ?_, fun hm => ?_,
        .inr (.inr ⟨n, rfl, hdot, hstr, c, cs, rfl, hd c List.mem_cons_self⟩)⟩
      · rw [symLabel_toList' o g hi, hs]; simp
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
    rcases hc with ⟨rfl, hn, rfl⟩ | ⟨rfl, c, cs, rfl, hcd⟩ | ⟨n, rfl, hdn, hsn, c, cs, rfl, hcd⟩ <;>
      rcases hc' with ⟨rfl, hn', rfl⟩ | ⟨rfl, c', cs', rfl, hcd'⟩ | ⟨n', rfl, hdn', hsn', c', cs', rfl, hcd'⟩
    · exact hne (String.toList_inj.mp hT)
    · exact nstart hn htl hcd'
    · exact nstart hn htl hcd'
    · exact nstart hn' htl.symm hcd
    · exact hne (String.toList_inj.mp (List.append_cancel_right hT))
    · exact litStatic hdn' hsn' hT
    · exact nstart hn' htl.symm hcd
    · exact litStatic hdn hsn hT.symm
    · exact hne (String.toList_inj.mp (split_ch_rev '.' hdn hdn' hT).1)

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
  wf : (srcOf LeanCFrontend.Target.x86_64_linux units).WF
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

theorem Setting.ps_get (hS : Setting units lcs objs bases) {i : Nat} {o : Opts} {P : Ast.Program}
    (h : units[i]? = some (o, P)) : (units.map (·.2))[i]? = some P := by
  simp [List.getElem?_map, h]

/-- Unit `i` of the allocated selected units of the link is `mOf o U`:
the link's selection uses unit `i`'s options' rules (`rulesOf`). -/
theorem At.ms_get {i o P U obj b} (hA : At units lcs objs bases i o P U obj b) :
    ((Select.selUnits (rulesOf (units.map (·.1))) (middles (units.map (·.1)) lcs)).map prepare)[i]? =
      some (mOf o U) := by
  have h : rulesOf (units.map (·.1)) i = rulesFor o := by simp [rulesOf, optsOf, List.getElem?_map, hA.unit]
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
  have hck := hS.pipe.2.2.2.2.2 _ (List.mem_of_getElem? (middles_get (os := units.map (·.1)) hU))
  rw [show optsAt (units.map (·.1)) i = o from hopt] at hck
  refine ⟨o, P, lcs[i], obj, b, hu, hU, hlow, ho, hb, hS.bs i obj b ho hb, hem, ?_, ?_, htag⟩
  · exact Proof.Destruct.prepare_ok (Select.Select.ok_of_cfgOk (middleAt_cfgOk (hS.pipe.2.2.2.2.1 _ hmem) hck.2)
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
    (mOf o U).funcs = U.funcs.map fun f => prepareFunc (Select.selFunc (rulesFor o) (postFunc o U f)) :=
  (unit_select_middleAt o U).2.2

theorem mOf_globals (o : Opts) (U : Lc.Unit) : (mOf o U).globals = U.globals := (unit_select_middleAt o U).1
theorem mOf_decls (o : Opts) (U : Lc.Unit) : (mOf o U).decls = U.decls := (unit_select_middleAt o U).2.1

theorem mem_uDefined {m : Mx.Unit} {y : Lc.Global} (hy : y ∈ m.globals) {items : Array LeanCFrontend.Ast.DataItem}
    (hi : y.init = some items) : (y, items, globalKind y items) ∈ uDefined m := by
  unfold uDefined
  exact List.mem_filterMap.mpr ⟨y, hy, by simp [hi]⟩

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
    rw [← hname, ← (funcA_post (opt := rulesFor o) o U fn).1]; exact hi
  have hext := refOf_internal.mp hi'
  have hsym : C.symOf i fd.symbol fd.linkage = ⟨none, (prepareFunc (Select.selFunc (rulesFor o) (postFunc o U fn))).name.name⟩ := by
    rw [(funcA_post (opt := rulesFor o) o U fn).1, hname]; simp [C.symOf, hext, Lower.refOf]
  rw [← hsym]
  exact List.ne_nil_of_mem (a := (i, fd, bd)) (List.mem_filterMap.mpr ⟨(i, fd), mem_funDecls hP hfd, by simp [hb]⟩)

theorem two_le_length {α : Type} {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : 2 ≤ l.length := by
  match l, ha, hb with
  | [x], ha, hb =>
    simp only [List.mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hne
  | _ :: _ :: _, _, _ => simp

/-- The source of a defined object of a compiled unit with an external
name: a definition of its symbol in the unit, common as the object is. -/
theorem Setting.obj_src (hS : Setting units lcs objs bases) {i o P U obj b} (hA : At units lcs objs bases i o P U obj b)
    {y : DTriple} (hy : y ∈ uDefined (mOf o U)) (hi : y.1.name.internal = false) :
    (⟨none, y.1.name.name⟩ : C.Sym) ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).syms ∧
      ∃ g, (i, g) ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).objDecls ⟨none, y.1.name.name⟩ ∧
        g.status ≠ .declaration ∧ y.1.common = g.common := by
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
  refine ⟨hsym ▸ mem_syms hP (global_unitSyms hg hk), g, hsym ▸ mem_objDecls hP hg, hst', ?_⟩
  rw [global_common hgy]
  have : (g.status != .declaration) = true := by revert hst'; cases g.status <;> decide
  rw [this, Bool.and_true]

/-- A definition of an object's symbol makes `objDefs` nonempty (its
first common definition stands for a common one). -/
theorem objDefs_ne {s : C.Sym} {x : Nat × LeanCFrontend.Ast.GlobalVar}
    (hx : x ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).objDecls s) (hst : x.2.status ≠ .declaration) :
    (srcOf LeanCFrontend.Target.x86_64_linux units).objDefs s ≠ [] := by
  cases hc : x.2.common
  · exact List.ne_nil_of_mem (objDefs_of hx hst hc)
  · obtain ⟨y, hy, -⟩ := C.Linked.objDefs_common hx hst hc
    exact List.ne_nil_of_mem hy

/-- The source of a function of a compiled unit with an external name: a
definition of its symbol in the unit. -/
theorem Setting.fun_src' (hS : Setting units lcs objs bases) {i o P U obj b} (hA : At units lcs objs bases i o P U obj b)
    {f : Mx.Func} (hf : f ∈ (mOf o U).funcs) (hi : f.name.internal = false) :
    (⟨none, f.name.name⟩ : C.Sym) ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).syms ∧
      ∃ x ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).funDefs ⟨none, f.name.name⟩, x.1 = i := by
  have hP := hS.ps_get hA.unit
  rw [mOf_funcs] at hf
  obtain ⟨fn, hfn, rfl⟩ := List.mem_map.mp hf
  obtain ⟨fd, hfd, bd, hb, hfb⟩ := funcsOf_mem_right (Proof.Lower.unit_funcs hA.lowU) fn hfn
  have hname : fn.name = Lower.refOf fd.symbol fd.linkage := Proof.Lower.func_name hfb
  have hi' : (Lower.refOf fd.symbol fd.linkage).internal = false := by
    rw [← hname, ← (funcA_post (opt := rulesFor o) o U fn).1]; exact hi
  have hext := refOf_internal.mp hi'
  have hsym : C.symOf i fd.symbol fd.linkage = ⟨none, (prepareFunc (Select.selFunc (rulesFor o) (postFunc o U fn))).name.name⟩ := by
    rw [(funcA_post (opt := rulesFor o) o U fn).1, hname]; simp [C.symOf, hext, Lower.refOf]
  refine ⟨hsym ▸ mem_syms hP (func_unitSyms hfd (by simp [hb])), ⟨(i, fd, bd), ?_, rfl⟩⟩
  rw [← hsym]
  exact List.mem_filterMap.mpr ⟨(i, fd), mem_funDecls hP hfd, by simp [hb]⟩

theorem Setting.ext_src (hS : Setting units lcs objs bases) {i o P U obj b} (hA : At units lcs objs bases i o P U obj b)
    {l : String} (hx : ExtSym (mOf o U) l) : (⟨none, l⟩ : C.Sym) ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).syms ∧
      ((∃ x ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).funDefs ⟨none, l⟩, x.1 = i) ∨
        (∃ g, (i, g) ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).objDecls ⟨none, l⟩ ∧ g.status ≠ .declaration)) := by
  rcases hx with ⟨f, hf, hi, rfl⟩ | ⟨y, hy, hi, rfl⟩
  · obtain ⟨hs, hx⟩ := hS.fun_src' hA hf hi
    exact ⟨hs, .inl hx⟩
  · obtain ⟨hs, g, hg, hst, -⟩ := hS.obj_src hA hy hi
    exact ⟨hs, .inr ⟨g, hg, hst⟩⟩

theorem Setting.fun_src (hS : Setting units lcs objs bases) {i o P U obj b} (hA : At units lcs objs bases i o P U obj b)
    {f : Mx.Func} (hf : f ∈ (mOf o U).funcs) (hi : f.name.internal = false) :
    ∃ x ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).funDefs ⟨none, f.name.name⟩, x.1 = i :=
  (hS.fun_src' hA hf hi).2

theorem Setting.defined_of_ext (hS : Setting units lcs objs bases) {i o P U obj b}
    (hA : At units lcs objs bases i o P U obj b) {l : String} (hx : ExtSym (mOf o U) l) : l ∈ definedNames units := by
  obtain ⟨hs, hd⟩ := hS.ext_src hA hx
  refine LinkOk.mem_definedNames.mpr ⟨_, hs, rfl, rfl, ?_⟩
  rcases hd with ⟨x, hx, -⟩ | ⟨g, hg, hst⟩
  · exact .inr (List.ne_nil_of_mem hx)
  · exact .inl (objDefs_ne hg hst)

/-- **A name two compiled units define is a common object's in each**
(`Linked.WF.oneDef`, `oneKind`; `C.Linked.common_of_common`). -/
theorem Setting.shared_common (hS : Setting units lcs objs bases) {i j o o' P P' U U' obj obj' b b'}
    (hA : At units lcs objs bases i o P U obj b) (hA' : At units lcs objs bases j o' P' U' obj' b') (hij : i ≠ j)
    {l : String} (hx : ExtSym (mOf o U) l) (hx' : ExtSym (mOf o' U') l) :
    (∀ f ∈ (mOf o U).funcs, f.name.internal = false → l ≠ f.name.name) ∧
      (∀ y ∈ uDefined (mOf o U), y.1.name.internal = false → l = y.1.name.name → y.1.common = true) := by
  have hwf := hS.wf
  obtain ⟨hs, hd⟩ := hS.ext_src hA hx
  obtain ⟨-, hd'⟩ := hS.ext_src hA' hx'
  have h1 := hwf.oneDef _ hs
  refine ⟨fun f hf hi heq => ?_, fun y hy hi heq => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hS.fun_src hA hf hi
    rw [← heq] at hx
    rcases hd' with ⟨x', hx', rfl⟩ | ⟨g', hg', hst'⟩
    · have := two_le_length hx hx' (fun e => hij (congrArg (·.1) e)); omega
    · have := List.length_pos_of_mem hx
      have := List.length_pos_iff.mpr (objDefs_ne hg' hst'); omega
  · obtain ⟨-, g, hg, hst, hcg⟩ := hS.obj_src hA hy hi
    rw [← heq] at hg
    rw [hcg]
    refine Classical.byContradiction fun hc => ?_
    have hc' : g.common = false := by simpa using hc
    have hdg : _ ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).objDefs ⟨none, l⟩ := objDefs_of hg hst hc'
    rcases hd' with ⟨x', hx', rfl⟩ | ⟨g', hg', hst'⟩
    · have := List.length_pos_of_mem hdg; have := List.length_pos_of_mem hx'; omega
    · cases hc2 : g'.common
      · have hdg' : _ ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).objDefs ⟨none, l⟩ := objDefs_of hg' hst' hc2
        have := two_le_length hdg hdg' (fun e => hij (congrArg (·.1) e)); omega
      · have := C.Linked.common_of_common hwf hs hg' hst' hc2 hg hst
        rw [hc'] at this; cases this

theorem Setting.ext_of_defined (hS : Setting units lcs objs bases) {n : String} (hn : n ∈ definedNames units) :
    ∃ i o P U obj b, At units lcs objs bases i o P U obj b ∧ ExtSym (mOf o U) n := by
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
    refine ⟨i, o, P, U, obj, b, hA, .inr ⟨_, mem_uDefined (m := mOf o U) (by rw [mOf_globals]; exact hy) hitems, ?_, ?_⟩⟩
    · show y.name.internal = false; rw [hyn]; exact refOf_internal.mpr hext
    · show sn = y.name.name; rw [hyn]; exact hsn.symm
  · obtain ⟨⟨i, f, bd⟩, hx⟩ := List.exists_mem_of_ne_nil _ hd
    obtain ⟨hdec, hb⟩ := funDefs_inv hx
    obtain ⟨P, hP, hf, hsym⟩ := funDecls_inv hdec
    obtain ⟨hext, hsn⟩ := symOf_none hsym
    obtain ⟨o, U, obj, b, hA⟩ := hS.at_of_ps hP
    obtain ⟨fn, hfn, hffn⟩ := funcsOf_mem_left (Proof.Lower.unit_funcs hA.lowU) f hf bd hb
    have hname : fn.name = Lower.refOf f.symbol f.linkage := Proof.Lower.func_name hffn
    refine ⟨i, o, P, U, obj, b, hA, .inl ⟨prepareFunc (Select.selFunc (rulesFor o) (postFunc o U fn)), ?_, ?_, ?_⟩⟩
    · rw [mOf_funcs]; exact List.mem_map_of_mem hfn
    · rw [(funcA_post (opt := rulesFor o) o U fn).1, hname]; exact refOf_internal.mpr hext
    · rw [(funcA_post (opt := rulesFor o) o U fn).1, hname]; exact hsn.symm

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
    · obtain ⟨y', hy', hn, hi⟩ := objLocalDef_of hS.lower hS.wf i (mOf o U) y hA.ms_get hy hint
      obtain ⟨items, hitems⟩ := Option.isSome_iff_exists.mp hi
      have := symLabel_obj_uLabels (o := o) (y := (y', items, globalKind y' items)) (mem_uDefined hy' hitems)
      rw [hn] at this
      exact .inl this
  · have hint := declExt_of hS.lower hS.wf i (mOf o U) d hA.ms_get hd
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
  rcases mglobal_src (opt := rulesFor o) (oa := o) hA.lowU hy1 hyi with ⟨g0, hg0, hk, hgy, hst, hit⟩ | ⟨d, -, -, hit⟩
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
  have hwf : (srcL (units.map (·.2))).WF := hS.wf
  have hs0 := mem_syms hP (global_unitSyms hg0 hk)
  -- A common definition has no initialiser (`Linked.WF.commons`).
  have hgc : g0.common = false := by
    cases hc : g0.common
    · rfl
    · have := (hwf.commons _ hs0 _ (mem_objDecls hP hg0) hc).2.1
      rw [hini] at this; cases this
  have hdef : (i, g0) ∈ (srcL (units.map (·.2))).objDefs (C.symOf i g0.symbol g0.linkage) :=
    objDefs_of (mem_objDecls hP hg0) hst hgc
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (hwf.defTypes _ hs0 _ hdef)
  obtain ⟨bs, hbs, -⟩ := hwf.initOK _ hs0 _ hdef n hn
  simp only [C.initBytes, hini, Option.map_eq_some_iff] at hbs
  obtain ⟨cl, hcl, -⟩ := hbs
  obtain ⟨z, hz⟩ := mapM_some_mem hcl _ hm
  simp only [C.initItemBytes] at hz
  obtain ⟨blk, hblk⟩ : ∃ blk, (srcL (units.map (·.2))).resolve i s = some blk := by
    cases hr : (srcL (units.map (·.2))).resolve i s with
    | none => rw [hr] at hz; cases hz
    | some blk => exact ⟨blk, rfl⟩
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
    have hri := DataImageProof.refInternal_lit (opt := rulesFor o) (o := o) hA.low hd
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
    have h := DataImageProof.refInternal_eq (opt := rulesFor o) (o := o) hP hA.low (lower_ok hA.low).2.1 hwf hused hl hsl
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
    have h := DataImageProof.defIn_of (opt := rulesFor o) (o := o) hP hA.low hwf hext hsl'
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

theorem global_readOnly {T : Target} {cs : Array LeanCFrontend.Ast.Composite} {g : LeanCFrontend.Ast.GlobalVar}
    {y : Lc.Global} (h : Lower.global T cs g = .ok y) :
    y.readOnly = (C.constObj g.type && (g.readOnly || g.status == .declaration)) := by
  unfold Lower.global at h
  obtain ⟨_, -, h⟩ := Proof.Lower.bind_ok h
  obtain ⟨sz, hsz, h⟩ := Proof.Lower.bind_ok h
  cases h; rfl

theorem globalKind_writable {y : Lc.Global} {items : Array LeanCFrontend.Ast.DataItem} (h : y.readOnly = false) :
    globalKind y items = .data ∨ globalKind y items = .bss := by
  unfold globalKind
  simp only [h, Bool.false_and, Bool.false_eq_true, ite_false]
  split
  · exact .inr rfl
  · exact .inl rfl

theorem globalKind_common {y : Lc.Global} {items : Array LeanCFrontend.Ast.DataItem} (h : y.common = true) :
    globalKind y items = .data ∨ globalKind y items = .bss := by
  unfold globalKind
  simp only [h, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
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

theorem Setting.tags_ne (hS : Setting units lcs objs bases) {i j : Nat} {o o' : Opts} {P P' : Ast.Program} (hij : i ≠ j)
    (hi : units[i]? = some (o, P)) (hj : units[j]? = some (o', P')) : o.unitTag ≠ o'.unitTag := by
  intro he
  have hi' : (units.map (·.1.unitTag))[i]? = some o.unitTag := by simp [List.getElem?_map, hi]
  have hj' : (units.map (·.1.unitTag))[j]? = some o.unitTag := by simp [List.getElem?_map, hj, he]
  have hlt : i < (units.map (·.1.unitTag)).length := (List.getElem?_eq_some_iff.mp hi').1
  exact hij ((hS.nodup.getElem?_inj hlt).mp (hi'.trans hj'.symm))

theorem Setting.at_of_get (hS : Setting units lcs objs bases) {i : Nat} {c : Link.Component}
    (h : (placedComps (objs.map Obj.toObject) bases)[i]? = some c) :
    ∃ o P U obj b, At units lcs objs bases i o P U obj b ∧ c = obj.toObject.component b := by
  have hi : i < objs.length := by
    have := (List.getElem?_eq_some_iff.mp h).1
    simp [placedComps] at this; omega
  obtain ⟨o, P, U, obj, b, hA⟩ := hS.at_of_lt hi
  have := (placedComps_get hA.hobj hA.base).symm.trans h
  exact ⟨o, P, U, obj, b, hA, (Option.some.inj this).symm⟩

/-- No compiled unit before the one of the definition `objDefs` keeps has
a common definition of its name (`C.Linked.objDefs_first`; a common
definition beside one that is not is refused, `C.Linked.common_of_common`). -/
theorem Setting.first_of_objDefs (hS : Setting units lcs objs bases) {n : String} {j : Nat}
    {g1 : LeanCFrontend.Ast.GlobalVar} (hx1 : (j, g1) ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).objDefs ⟨none, n⟩) :
    ∀ (k : Nat) (c : Link.Component) (d : Link.SymDef), k < j → (placedComps (objs.map Obj.toObject) bases)[k]? = some c →
      d ∈ c.defs → d.common = true → d.name ≠ n := by
  intro k c d hk hc hd hdc hdn
  obtain ⟨o, P, U, obj, b, hA, rfl⟩ := hS.at_of_get hc
  rcases comp_def_inv' hA.emit hd with ⟨f, -, -, -, hfc⟩ | ⟨y, hy, hi, hn, hyc⟩
  · rw [hfc] at hdc; cases hdc
  · obtain ⟨hs, g', hg', hst', hcg⟩ := hS.obj_src hA hy hi
    rw [← hn, hdn] at hg' hs
    have hgc' : g'.common = true := by rw [← hcg, ← hyc]; exact hdc
    obtain ⟨hdec1, hst1⟩ := objDefs_mem hx1
    cases hc1 : g1.common
    · have := C.Linked.common_of_common hS.wf hs hg' hst' hgc' hdec1 hst1
      rw [hc1] at this; cases this
    · have := C.Linked.objDefs_first hx1 hc1 hg' hst' hgc'
      simp only at this; omega

/-- **A writable entry of a compiled unit** is the label of an object
defined in a `.data` or `.bss` piece of a compiled unit, or one the
foreign components must define writable (`writableNames`). -/
theorem Setting.writable_ok (hS : Setting units lcs objs bases) {c : Link.Component}
    (hc : c ∈ placedComps (objs.map Obj.toObject) bases) {x : String × Nat} (hx : x ∈ c.writable) :
    (∃ (i : Nat) (c' : Link.Component), (placedComps (objs.map Obj.toObject) bases)[i]? = some c' ∧
      ∃ p ∈ c'.pieces, (p.kind = .data ∨ p.kind = .bss) ∧ x.1 ∈ p.labels ∧
        ∀ (j : Nat) (c'' : Link.Component) (d : Link.SymDef), j < i →
          (placedComps (objs.map Obj.toObject) bases)[j]? = some c'' → d ∈ c''.defs → d.common = true →
          d.name ≠ x.1) ∨ x.1 ∈ writableNames units := by
  obtain ⟨i, o, P, U, obj, b, hA, rfl, hci⟩ := hS.at_of_mem hc
  rw [comp_writable hA.emit] at hx
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hg, hro⟩ := List.mem_filter.mp hg
  simp only [Bool.not_eq_true'] at hro
  cases hgi : g.init with
  | some items =>
    have hy := mem_uDefined (m := mOf o U) hg hgi
    by_cases hcom : g.common = true ∧ g.name.internal = false
    · -- A common object: the first unit's definition, the one `objDefs` keeps.
      obtain ⟨-, g0, hg0, hst0, hcg0⟩ := hS.obj_src hA hy hcom.2
      have hc0 : g0.common = true := hcg0 ▸ hcom.1
      obtain ⟨⟨j, g1⟩, hx1, hc1⟩ := C.Linked.objDefs_common hg0 hst0 hc0
      obtain ⟨hdec1, hst1⟩ := objDefs_mem hx1
      obtain ⟨P1, hP1, hg1, hsym1⟩ := objDecls_inv hdec1
      obtain ⟨hext1, hsn1⟩ := symOf_none hsym1
      obtain ⟨o1, U1, obj1, b1, hA1⟩ := hS.at_of_ps hP1
      obtain ⟨y1, hy1, hgy1⟩ := mem_of_global hA1.lowU hg1 (kept_of_def hst1)
      obtain ⟨hn1, -, -, hi1⟩ := global_ok hgy1
      obtain ⟨items1, hitems1⟩ := Option.isSome_iff_exists.mp (hi1.mpr hst1)
      have hyc1 : y1.common = true := by
        rw [global_common hgy1]
        have : (g1.status != .declaration) = true := by revert hst1; cases g1.status <;> decide
        simp only at hc1
        rw [hc1, this]; rfl
      have hyd := mem_uDefined (m := mOf o1 U1) (by rw [mOf_globals]; exact hy1) hitems1
      obtain ⟨p, hp, hk, hl⟩ := comp_global_piece hA1.emit hA1.len hyd
      have e : symLabel o1 y1.name = symLabel o g.name := by
        rw [hn1, hext1, show symLabel o g.name = g.name.name by simp [symLabel, hcom.2]]; exact hsn1
      refine .inl ⟨j, _, placedComps_get hA1.hobj hA1.base, p, hp, hk ▸ globalKind_common hyc1, e ▸ hl, ?_⟩
      intro k c'' d hk' hc'' hd hdc hdn
      exact hS.first_of_objDefs hx1 k c'' d hk' hc'' hd hdc
        (by rw [hdn]; simp [symLabel, hcom.2])
    · -- Its own definition, which no other unit's common one shares.
      obtain ⟨p, hp, hk, hl⟩ := comp_global_piece hA.emit hA.len hy
      refine .inl ⟨i, _, hci, p, hp, hk ▸ globalKind_writable hro, hl, ?_⟩
      intro k c'' d hk' hc'' hd hdc hdn
      obtain ⟨o', P', U', obj', b', hA', rfl⟩ := hS.at_of_get hc''
      have hki : k ≠ i := Nat.ne_of_lt hk'
      rcases comp_def_inv' hA'.emit hd with ⟨f, -, -, -, hfc⟩ | ⟨y', hy', hi', hn', hyc'⟩
      · rw [hfc] at hdc; cases hdc
      · have he : symLabel o g.name = symLabel o' y'.1.name := by
          rw [← (show d.name = symLabel o g.name from hdn), hn']; simp [symLabel, hi']
        obtain ⟨hgint, -⟩ := sym_cross (hS.tags_ne (Ne.symm hki) hA.unit hA'.unit)
          (hA.names.toNamesOk.plain _ (glob_ref hg)) (hA'.names.toNamesOk.plain _ (glob_ref (uDefined_mem hy').1)) he
        have hname : g.name.name = y'.1.name.name := by
          have := he; simp only [symLabel, hgint, hi', Bool.false_eq_true, ite_false] at this; exact this
        have := (hS.shared_common hA hA' (Ne.symm hki) (.inr ⟨_, hy, hgint, rfl⟩)
          (.inr ⟨y', hy', hi', hname⟩)).2 _ hy hgint rfl
        exact hcom ⟨this, hgint⟩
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
      · exact .inr (mem_writableNames hs rfl hdef.1 hdef.2 hdec hc0)
      · refine .inl ?_
        have hfd : (srcOf LeanCFrontend.Target.x86_64_linux units).funDefs ⟨none, g.name.name⟩ = [] := by
          rcases hS.wf.oneKind _ hs with h | h
          · rw [h] at hdec; cases hdec
          · unfold C.Linked.funDefs; rw [h]; rfl
        have hod : (srcOf LeanCFrontend.Target.x86_64_linux units).objDefs ⟨none, g.name.name⟩ ≠ [] := fun h => hdef ⟨h, hfd⟩
        obtain ⟨⟨j, g1⟩, hx1⟩ := List.exists_mem_of_ne_nil _ hod
        obtain ⟨hdec1, hst1⟩ := objDefs_mem hx1
        obtain ⟨P1, hP1, hg1, hsym1⟩ := objDecls_inv hdec1
        obtain ⟨hext1, hsn1⟩ := symOf_none hsym1
        have hc1 : C.constObj g1.type = false := by
          obtain ⟨hq, hct⟩ := hS.wf.sameObjType _ hs _ hdec _ hdec1
          rw [← constObj_of_decls hq hct]; exact hc0
        obtain ⟨o1, U1, obj1, b1, hA1⟩ := hS.at_of_ps hP1
        obtain ⟨y1, hy1, hgy1⟩ := mem_of_global hA1.lowU hg1 (kept_of_def hst1)
        obtain ⟨hn1, -, -, hi1⟩ := global_ok hgy1
        obtain ⟨items1, hitems1⟩ := Option.isSome_iff_exists.mp (hi1.mpr hst1)
        have hro1 : y1.readOnly = false := by rw [global_readOnly hgy1, hc1]; rfl
        have hyd := mem_uDefined (m := mOf o1 U1) (by rw [mOf_globals]; exact hy1) hitems1
        obtain ⟨p, hp, hk, hl⟩ := comp_global_piece hA1.emit hA1.len hyd
        have e : symLabel o1 y1.name = g.name.name := by
          rw [hn1, hext1]; exact hsn1
        refine ⟨j, _, placedComps_get hA1.hobj hA1.base, p, hp, hk ▸ globalKind_writable hro1, e ▸ hl, ?_⟩
        exact hS.first_of_objDefs hx1
    · exfalso
      obtain ⟨y', hy', hn, hi⟩ := objLocalDef_of hS.lower hS.wf i (mOf o U) g hA.ms_get hg hint
      have hd := hA.names.distinct
      have hsub : List.Sublist ((mOf o U).globals.map (symLabel o ·.name))
          (((mOf o U).funcs.map (·.name) ++ (mOf o U).globals.map (·.name)).map (symLabel o)) := by
        rw [List.map_append, List.map_map (g := symLabel o) (f := fun x => x.name) (l := (mOf o U).globals)]
        exact List.sublist_append_right _ _
      have := eq_of_nodup_map (hsub.nodup hd) hy' hg (by rw [hn])
      subst this
      rw [hgi] at hi; cases hi

/-! ### Across units -/

theorem two_defs {s : C.Sym} (hs : s ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).syms) (hwf : (srcOf LeanCFrontend.Target.x86_64_linux units).WF) {i j : Nat} (hij : i ≠ j)
    (hx : (∃ x ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).funDefs s, x.1 = i) ∨ (∃ x ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).objDefs s, x.1 = i))
    (hy : (∃ x ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).funDefs s, x.1 = j) ∨ (∃ x ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).objDefs s, x.1 = j)) : False := by
  have h1 := hwf.oneDef s hs
  rcases hx with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> rcases hy with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · have := two_le_length hx hy (fun e => hij (congrArg (·.1) e)); omega
  · have := List.length_pos_of_mem hx; have := List.length_pos_of_mem hy; omega
  · have := List.length_pos_of_mem hx; have := List.length_pos_of_mem hy; omega
  · have := two_le_length hx hy (fun e => hij (congrArg (·.1) e)); omega

/-- **A label of two compiled units is a common object's of each.** -/
theorem Setting.cross_common (hS : Setting units lcs objs bases) {i j o o' P P' U U' obj obj' b b'}
    (hA : At units lcs objs bases i o P U obj b) (hA' : At units lcs objs bases j o' P' U' obj' b') (hij : i ≠ j)
    {l : String} (hl : l ∈ uLabels o (mOf o U) place) (hl' : l ∈ uLabels o' (mOf o' U') place) :
    ∃ y ∈ uDefined (mOf o U), y.1.name.internal = false ∧ l = y.1.name.name ∧ y.1.common = true := by
  obtain ⟨hx, hx'⟩ := uLabels_cross (hS.tags_ne hij hA.unit hA'.unit) hA.names.toNamesOk hA'.names.toNamesOk hl hl'
  have hsh := hS.shared_common hA hA' hij hx hx'
  rcases hx with ⟨f, hf, hi, rfl⟩ | ⟨y, hy, hi, rfl⟩
  · exact absurd rfl (hsh.1 f hf hi)
  · exact ⟨y, hy, hi, rfl, hsh.2 y hy hi rfl⟩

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
    have hm : prepareFunc (Select.selFunc (rulesFor o) (postFunc o U fn)) ∈ (mOf o U).funcs := by
      rw [mOf_funcs]; exact List.mem_map_of_mem hfn
    have hi : (prepareFunc (Select.selFunc (rulesFor o) (postFunc o U fn))).name.internal = false := by
      rw [(funcA_post (opt := rulesFor o) o U fn).1, hname]; exact refOf_internal.mpr hext
    obtain ⟨d, hd, hdf, hdn⟩ := comp_def_func' (b := b) hA.emit hm hi
    refine ⟨_, mem_placedComps hA.hobj hA.base, d, hd, hdf, ?_⟩
    rw [hdn, (funcA_post (opt := rulesFor o) o U fn).1, hname]; simp only [Lower.refOf]; exact hsn

/-- **The compiled units satisfy what the link asks of our components.** -/
theorem Setting.oursOk (hS : Setting units lcs objs bases) :
    LinkOk.OursOk units (placedComps (objs.map Obj.toObject) bases) where
  notForeign c hc := by obtain ⟨_, _, _, _, _, _, -, rfl, -⟩ := hS.at_of_mem hc; rfl
  weakCommon c hc d hd := by
    obtain ⟨_, _, _, _, _, _, hA, rfl, -⟩ := hS.at_of_mem hc; exact comp_def_weak hA.emit hd
  funcStrong c hc d hd hfn := by
    obtain ⟨_, _, _, _, _, _, hA, rfl, -⟩ := hS.at_of_mem hc; exact comp_def_funcStrong hA.emit hd hfn
  defLabel c hc d hd := by
    obtain ⟨_, _, _, _, _, _, hA, rfl, -⟩ := hS.at_of_mem hc; exact comp_def_label hA.emit hA.len hd
  defDefined c hc d hd := by
    obtain ⟨_, _, _, _, _, _, hA, rfl, -⟩ := hS.at_of_mem hc
    exact hS.defined_of_ext hA (comp_def_inv hA.emit hd)
  defsNodup c hc := by
    obtain ⟨_, _, _, _, _, _, hA, rfl, -⟩ := hS.at_of_mem hc
    exact comp_defs_nodup hA.emit hA.names.toNamesOk
  defsShared i j c c' hij hc hc' d hd d' hd' hn := by
    obtain ⟨o, P, U, obj, b, hA, rfl⟩ := hS.at_of_get hc
    obtain ⟨o', P', U', obj', b', hA', rfl⟩ := hS.at_of_get hc'
    have hsh := hS.shared_common hA hA' hij (comp_def_inv hA.emit hd) (hn ▸ comp_def_inv hA'.emit hd')
    rcases comp_def_inv' hA.emit hd with ⟨f, hf, hi, hfn, -⟩ | ⟨y, hy, hi, hyn, hyc⟩
    · exact absurd hfn (hsh.1 f hf hi)
    · rw [hyc]; exact hsh.2 y hy hi hyn
  definedHas n hn := by
    obtain ⟨i, o, P, U, obj, b, hA, hx⟩ := hS.ext_of_defined hn
    refine ⟨_, mem_placedComps hA.hobj hA.base, ?_⟩
    rcases hx with ⟨f, hf, hi, rfl⟩ | ⟨y, hy, hi, rfl⟩
    · exact comp_def_func hA.emit hf hi
    · exact comp_def_obj hA.emit hy hi
  labelsNodup c hc := by
    obtain ⟨_, _, _, _, _, _, hA, rfl, -⟩ := hS.at_of_mem hc
    exact (comp_labels_perm hA.emit hA.len).nodup_iff.mpr (uLabels_nodup hA.ok hA.names.toNamesOk)
  labelsShared i j c c' hij hc hc' l hl hl' := by
    obtain ⟨o, P, U, obj, b, hA, rfl⟩ := hS.at_of_get hc
    obtain ⟨o', P', U', obj', b', hA', rfl⟩ := hS.at_of_get hc'
    obtain ⟨y, hy, hi, rfl, hyc⟩ :=
      hS.cross_common hA hA' hij (Setting.comp_uLabels hA hl) (Setting.comp_uLabels hA' hl')
    obtain ⟨d, hd, hdn, hdc⟩ := comp_def_obj' (b := b) hA.emit hy hi
    exact ⟨d, hd, hdn, hdc.trans hyc⟩
  labelsIn c hc l hl := by
    obtain ⟨_, _, _, _, _, _, hA, rfl, -⟩ := hS.at_of_mem hc
    exact hS.label_in hA (Setting.comp_uLabels hA hl)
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

end setting

/-! ## Theorem 1's link conjunct -/

section total
open LeanCFrontend

theorem mapM_ok_of {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = .ok b) → ∃ bs, l.mapM f = .ok bs
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨bs, hbs⟩ := mapM_ok_of (l := l) fun a ha => h a (List.mem_cons_of_mem _ ha)
    exact ⟨b :: bs, by simp [List.mapM_cons, hb, hbs, bind, Except.bind, pure, Except.pure]⟩

/-- **The compiled objects link**: units compiled under tags satisfying `Opts.TagOk`, distinct, that link as C units (`C.Linked.WF`), compile
to objects that link with any foreign components fit for the
units (`ForeignFor`), at any placement satisfying `Placed` (`VerifiedCCSpec/Correctness.lean`: a base for each
section, every two pieces `Apart`, each ending at most at `2 ^ 47`). Proved for any
schedule whose passes meet the contract: the units' compiling gives the
checks after the passes (full totality, whose first conjunct must
establish that, also takes x86-64's `Opt.X64Keeps`: docs/design/OPT.md,
section 2.4). -/
theorem link_of_compile {units : List (Opts × Ast.Program)} {objs : List Object}
    (hc : units.mapM (fun u => compileObj u.1 u.2) = .ok objs) (htag : ∀ u ∈ units, u.1.TagOk)
    (hnd : (units.map (·.1.unitTag)).Nodup) (hwf : (srcOf LeanCFrontend.Target.x86_64_linux units).WF) {bases : List (List Nat)}
    {foreign : List Link.Component} {envRet : _root_.Label} (hP : Placed objs bases foreign)
    (hF : ForeignFor units foreign envRet prof) : ∃ L, Link.link (placedComps objs bases ++ foreign) envRet prof = .ok L ∧
      ∀ n, n ∈ L.exported ↔ n ∈ definedFuns units := by
  obtain ⟨objsO, hcO, rfl⟩ := mapM_map_ok (f := fun u : Opts × Ast.Program => compileBare u.1 u.2)
    (g := Obj.toObject) (mapM_compileObj units ▸ hc)
  obtain ⟨lcs, hp⟩ := pipeline_of_compile hcO
  obtain ⟨hbl, hbs, hhi, hap⟩ := hP
  have hS : Setting units lcs objsO bases :=
    { pipe := hp, tags := htag, nodup := hnd, wf := hwf, blen := by rw [hbl, List.length_map]
      bs := fun i o b ho hb => hbs i o.toObject b (by simp [List.getElem?_map, ho]) hb }
  exact LinkOk.link_ok hS.oursOk hF hhi hap

/-- **The objects define every name the units define**, strongly and
with its kind. -/
theorem defs_of_compile {units : List (Opts × Ast.Program)} {objs : List Object}
    (hc : units.mapM (fun u => compileObj u.1 u.2) = .ok objs) (htag : ∀ u ∈ units, u.1.TagOk)
    (hnd : (units.map (·.1.unitTag)).Nodup) (hwf : (srcOf LeanCFrontend.Target.x86_64_linux units).WF) :
    ∀ n ∈ definedNames units, ∃ o ∈ objs, ∃ d ∈ o.defs, d.name = n ∧ (d.weak = false ∨ d.common = true) ∧
      (d.func = true ↔ n ∈ definedFuns units) := by
  obtain ⟨objsO, hcO, rfl⟩ := mapM_map_ok (f := fun u : Opts × Ast.Program => compileBare u.1 u.2)
    (g := Obj.toObject) (mapM_compileObj units ▸ hc)
  obtain ⟨lcs, hp⟩ := pipeline_of_compile hcO
  let bases := objsO.map fun o : Obj => o.sections.map fun _ => (0 : Nat)
  have hS : Setting units lcs objsO bases :=
    { pipe := hp, tags := htag, nodup := hnd, wf := hwf, blen := by simp [bases]
      bs := fun i o b ho hb => by
        simp only [bases, List.getElem?_map, ho, Option.map_some, Option.some.injEq] at hb
        subst hb; simp }
  have hO := hS.oursOk
  intro n hn
  obtain ⟨c, hc, d, hd, hdn, hfn⟩ : ∃ c ∈ placedComps (objsO.map Obj.toObject) bases, ∃ d ∈ c.defs, d.name = n ∧
      (d.func = true ↔ n ∈ definedFuns units) := by
    by_cases hf : n ∈ definedFuns units
    · obtain ⟨c, hc, d, hd, hfn, hdn⟩ := (hO.funcs n).mpr hf
      exact ⟨c, hc, d, hd, hdn, ⟨fun _ => hf, fun _ => hfn⟩⟩
    · obtain ⟨c, hc, d, hd, hdn⟩ := hO.definedHas n hn
      refine ⟨c, hc, d, hd, hdn, ⟨fun h => (hO.funcs n).mp ⟨c, hc, d, hd, h, hdn⟩, fun h => absurd h hf⟩⟩
  have hw : d.weak = false ∨ d.common = true := by
    rw [hO.weakCommon c hc d hd]; cases d.common <;> simp
  unfold placedComps at hc
  obtain ⟨⟨o, b⟩, hm, rfl⟩ := List.mem_map.mp hc
  exact ⟨o, (List.of_mem_zip hm).1, d, hd, hdn, hw, hfn⟩

/-- **The objects define no other name.** -/
theorem defs_only_of_compile {units : List (Opts × Ast.Program)} {objs : List Object}
    (hc : units.mapM (fun u => compileObj u.1 u.2) = .ok objs) (htag : ∀ u ∈ units, u.1.TagOk)
    (hnd : (units.map (·.1.unitTag)).Nodup) (hwf : (srcOf LeanCFrontend.Target.x86_64_linux units).WF) :
    ∀ o ∈ objs, ∀ d ∈ o.defs, d.name ∈ definedNames units := by
  obtain ⟨objsO, hcO, rfl⟩ := mapM_map_ok (f := fun u : Opts × Ast.Program => compileBare u.1 u.2)
    (g := Obj.toObject) (mapM_compileObj units ▸ hc)
  obtain ⟨lcs, hp⟩ := pipeline_of_compile hcO
  let bases := objsO.map fun o : Obj => o.sections.map fun _ => (0 : Nat)
  have hS : Setting units lcs objsO bases :=
    { pipe := hp, tags := htag, nodup := hnd, wf := hwf, blen := by simp [bases]
      bs := fun i o b ho hb => by
        simp only [bases, List.getElem?_map, ho, Option.map_some, Option.some.injEq] at hb
        subst hb; simp }
  intro o ho d hd
  obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ho'
  have hb : bases[i]? = some (o'.sections.map fun _ => 0) := by simp [bases, List.getElem?_map, hi]
  exact hS.oursOk.defDefined _ (mem_placedComps hi hb) d hd

/-- **Theorem 1 from its first conjunct**: units that each compile
(every accepted unit under options satisfying `Opts.TagOk`),
with distinct tags satisfying `Opts.TagOk`, that link as C units, compile to objects
that link with any foreign components fit for them (`ForeignFor`), at
any placement satisfying `Placed` (`VerifiedCCSpec/Correctness.lean`: a base for each
section, every two pieces `Apart`, each ending at most at `2 ^ 47`).
Proved for any schedule whose passes meet the contract, from the first
conjunct as a premise (`Main.total_intake` establishes it for the
intake using x86-64's `Opt.X64Keeps` too: docs/design/OPT.md, section
2.4). -/
theorem total_of_compiles {Accepted : Ast.Program → Prop}
    (h : ∀ (o : Opts) (p : Ast.Program), o.TagOk → Accepted p → ∃ obj, compileObj o p = .ok obj) :
    TotalStatement compileObj Accepted := by
  refine ⟨h, fun units hu hnd hwf => ?_⟩
  obtain ⟨objs, hobjs⟩ := mapM_ok_of (f := fun u : Opts × Ast.Program => compileObj u.1 u.2)
    fun u hu' => h u.1 u.2 (hu u hu').1 (hu u hu').2
  exact ⟨objs, hobjs, defs_of_compile hobjs (fun u hu' => (hu u hu').1) hnd hwf,
    defs_only_of_compile hobjs (fun u hu' => (hu u hu').1) hnd hwf,
    fun _ _ _ _ hP hF => link_of_compile hobjs (fun u hu' => (hu u hu').1) hnd hwf hP hF⟩

/-- Totality for a premise holds for any stronger one. -/
theorem TotalStatement.mono {compile : Compiler} {A A' : Ast.Program → Prop} (hA : ∀ p, A' p → A p)
    (h : TotalStatement compile A) : TotalStatement compile A' :=
  ⟨fun o p ho hp => h.1 o p ho (hA p hp),
    fun units hu hnd hwf => h.2 units (fun u hu' => ⟨(hu u hu').1, hA _ (hu u hu').2⟩) hnd hwf⟩

end total

end VerifiedCC.Main.Links
