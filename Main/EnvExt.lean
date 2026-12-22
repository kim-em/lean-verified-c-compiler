/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.EmitLayout
import VerifiedCC.Proof.Lower.VolFree
import VerifiedCCSpec.Correctness

/-!
# The environment's objects' extents in the layout (issue #1207, PR 2)

An object no C unit defines has its startup block from the environment
(`C.InitBlock.objEnv`). When a declaration gives it a size, that is the
block's size. When none does (every unit declares it `T a[];`), the
block's size is the extent of the object symbol the link selects for its
label (`Open.symSize`, through `Open.effObjs`), which the layout records
(`Bridge.FlatLayout.ext`, `Emit.extOf`). This file relates the two:
* the interface's entries (`Open.objsOf`, `Open.incsOf`) to the units'
  declarations;
* the effective extents (`Open.effObjs`) to the declared sizes and the
  selected symbols' sizes;
* the layout's extents (`Emit.layout`'s `ext`) to both, and to the link's
  symbol table (`Link.Linked.symbols`, for `Correctness.ImageMem`).
-/

namespace VerifiedCC.Main.EnvExt

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Target
open VerifiedCC.Proof.Lower.VolFree (objDecls_mem mem_objDecls)

/-! ### Association lists -/

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] : ∀ {xs : List (α × β)} {a : α} {b : β}, xs.lookup a = some b → (a, b) ∈ xs
  | [], _, _, h => by simp at h
  | (k, v) :: xs, a, b, h => by
    by_cases hk : a = k
    · subst hk; simp at h; subst h; exact List.mem_cons_self
    · rw [List.lookup_cons, show (a == k) = false from beq_false_of_ne hk] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

theorem lookup_isSome {α β : Type} [BEq α] [LawfulBEq α] : ∀ {xs : List (α × β)} {a : α} {b : β}, (a, b) ∈ xs →
    (xs.lookup a).isSome
  | [], _, _, h => by simp at h
  | (k, v) :: xs, a, b, h => by
    by_cases hk : a = k
    · subst hk; simp
    · rw [List.lookup_cons, show (a == k) = false from beq_false_of_ne hk]
      rcases List.mem_cons.1 h with h | h
      · cases h; exact absurd rfl hk
      · exact lookup_isSome h

theorem lookup_append_of_isSome {α β : Type} [BEq α] [LawfulBEq α] {xs ys : List (α × β)} {a : α} (h : (xs.lookup a).isSome) :
    (xs ++ ys).lookup a = xs.lookup a := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    obtain ⟨k, v⟩ := x
    by_cases hk : a = k
    · subst hk; simp
    · simp only [List.cons_append, List.lookup_cons, show (a == k) = false from beq_false_of_ne hk] at h ⊢
      exact ih h

theorem lookup_append_of_none {α β : Type} [BEq α] [LawfulBEq α] {xs ys : List (α × β)} {a : α} (h : xs.lookup a = none) :
    (xs ++ ys).lookup a = ys.lookup a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k, v⟩ := x
    by_cases hk : a = k
    · subst hk; simp at h
    · simp only [List.cons_append, List.lookup_cons, show (a == k) = false from beq_false_of_ne hk] at h ⊢
      exact ih h

theorem lookup_none_of {α β : Type} [BEq α] [LawfulBEq α] {xs : List (α × β)} {a : α} (h : ∀ b, (a, b) ∉ xs) : xs.lookup a = none := by
  cases hx : xs.lookup a with
  | none => rfl
  | some b => exact absurd (lookup_mem hx) (h b)

/-! ### The selected symbol's size -/

theorem symSize_spec {L : Link.Linked} {l : Label} {n : Nat} (h : Open.symSize L l = some n) :
    ∃ d, L.symbols.find? (·.name == l) = some d ∧ d.func = false ∧ n = d.size := by
  unfold Open.symSize at h
  obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨d, hd, ?_⟩
  cases hf : d.func
  · rw [hf] at h; simp at h; exact ⟨rfl, h.symm⟩
  · rw [hf] at h; simp at h

/-! ### The effective extents -/

theorem effObjs_lookup_objs {L : Link.Linked} {F : Open.Iface} {l : Label} {n al : Nat} (h : (l, n, al) ∈ F.objs) :
    ∃ n' al', (l, n', al') ∈ F.objs ∧ (Open.effObjs L F).lookup l = some n' := by
  have hm : (l, n) ∈ F.objs.map (fun (l, n, _) => (l, n)) := List.mem_map.2 ⟨_, h, rfl⟩
  obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.1 (lookup_isSome hm)
  obtain ⟨⟨l', n'', al'⟩, hx, he⟩ := List.mem_map.1 (lookup_mem hn')
  cases he
  refine ⟨n', al', hx, ?_⟩
  unfold Open.effObjs
  rw [lookup_append_of_isSome (by rw [hn']; rfl), hn']

theorem objs_lookup_none {F : Open.Iface} {l : Label} (h : F.objs.any (·.1 == l) = false) :
    (F.objs.map (fun (l, n, _) => (l, n))).lookup l = none := by
  apply lookup_none_of
  intro b hb
  obtain ⟨⟨l', n', al'⟩, hx, he⟩ := List.mem_map.1 hb
  cases he
  have := List.any_eq_false.1 h _ hx
  simp at this

/-- With no entry in `F.objs`, an object's effective extent is its selected symbol's size. -/
theorem effObjs_lookup_none {L : Link.Linked} {F : Open.Iface} {l : Label} {n : Nat}
    (h : F.objs.any (·.1 == l) = false) (hl : (Open.effObjs L F).lookup l = some n) : Open.symSize L l = some n := by
  unfold Open.effObjs at hl
  rw [lookup_append_of_none (objs_lookup_none h)] at hl
  obtain ⟨⟨l', e⟩, -, he⟩ := List.mem_filterMap.1 (lookup_mem hl)
  have hl' : F.objs.any (·.1 == l') = false := by
    by_cases hll : l' = l
    · rw [hll]; exact h
    · simp only at he; split at he
      · cases he
      · rename_i hx
        cases hx' : F.objs.any (·.1 == l') with
        | false => rfl
        | true => rw [hx'] at hx; exact absurd rfl hx
  simp only [hl', Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq] at he
  obtain ⟨m, hm, rfl, rfl⟩ := he
  exact hm

/-- With no entry in `F.objs`, an object of `F.incs` whose selected symbol
has a size has that effective extent. -/
theorem effObjs_lookup_inc {L : Link.Linked} {F : Open.Iface} {l : Label} {e n : Nat}
    (h : F.objs.any (·.1 == l) = false) (hi : (l, e) ∈ F.incs) (hs : Open.symSize L l = some n) :
    (Open.effObjs L F).lookup l = some n := by
  have hm : (l, n) ∈ Open.effObjs L F := by
    unfold Open.effObjs
    exact List.mem_append_right _ (List.mem_filterMap.2 ⟨(l, e), hi, by simp [h, hs]⟩)
  obtain ⟨m, hm'⟩ := Option.isSome_iff_exists.1 (lookup_isSome hm)
  rw [hm', ← effObjs_lookup_none h hm', hs]

/-! ### The interface's entries and the units' declarations -/

theorem objDecls_symOf {S : Linked} {s : Sym} {d : Nat × GlobalVar} (h : d ∈ S.objDecls s) :
    symOf d.1 d.2.symbol d.2.linkage = s := by
  unfold Linked.objDecls at h
  obtain ⟨⟨u, P⟩, -, hd⟩ := List.mem_flatMap.1 h
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hd
  exact of_decide_eq_true (List.mem_filter.1 hg).2

theorem linkage_ext {l : Linkage} (h : (l == .external) = true) : l = .external := by
  revert h; cases l <;> decide

theorem symOf_external (u : Nat) (n : String) : symOf u n .external = ⟨none, n⟩ := by simp [symOf]

/-- An object no unit defines is of external linkage (`Linked.WF.localDef`). -/
theorem env_external {S : Linked} (hwf : S.WF) {s : Sym} (hs : s ∈ S.syms) (hdefs : S.objDefs s = [])
    {d : Nat × GlobalVar} (hd : d ∈ S.objDecls s) : d.2.linkage = .external ∧ s = ⟨none, d.2.symbol⟩ := by
  have he := objDecls_symOf hd
  by_cases hl : d.2.linkage = .external
  · refine ⟨hl, ?_⟩; rw [← he]; unfold symOf; simp [hl]
  · exfalso
    have hu : s.unit.isSome := by rw [← he]; unfold symOf; simp [hl]
    have h1 := hwf.localDef s hs hu
    rw [hdefs] at h1
    rcases hwf.oneKind s hs with h | h
    · rw [h] at hd; cases hd
    · have : S.funDefs s = [] := by unfold Linked.funDefs; rw [h]; rfl
      rw [this] at h1; simp at h1

/-- An entry of `objsOf` is a declaration of the object with that size. -/
theorem objsOf_decl {S : Linked} {l : Label} {n al : Nat} (h : (l, n, al) ∈ Open.objsOf S) :
    ∃ d ∈ S.objDecls ⟨none, l⟩, objSize S.target (S.comps d.1) d.2.type.ty = some n := by
  unfold Open.objsOf at h
  obtain ⟨P, hP, h⟩ := List.mem_flatMap.1 h
  obtain ⟨g, hg, h⟩ := List.mem_filterMap.1 h
  obtain ⟨u, hu⟩ := List.mem_iff_getElem?.1 hP
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨m, hm, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    refine ⟨(u, g), ?_, ?_⟩
    · have := mem_objDecls hu hg; rwa [linkage_ext hc.1.1, symOf_external] at this
    · rw [Proof.CStep.comps_of_unit hu]; exact hm
  · cases h

/-- A complete declaration of an object no unit defines is an entry of `objsOf`. -/
theorem objsOf_of_decl {S : Linked} (hwf : S.WF) {s : Sym} (hs : s ∈ S.syms) (hdefs : S.objDefs s = [])
    {d : Nat × GlobalVar} (hd : d ∈ S.objDecls s) {n : Nat}
    (hn : objSize S.target (S.comps d.1) d.2.type.ty = some n) : (d.2.symbol, n, d.2.align) ∈ Open.objsOf S := by
  obtain ⟨hext, rfl⟩ := env_external hwf hs hdefs hd
  obtain ⟨P, hP, hg⟩ := objDecls_mem hd
  rw [Proof.CStep.comps_of_unit hP] at hn
  unfold Open.objsOf
  refine List.mem_flatMap.2 ⟨P, List.mem_of_getElem? hP, List.mem_filterMap.2 ⟨d.2, hg, ?_⟩⟩
  have hc : (d.2.linkage == .external && (S.objDefs ⟨none, d.2.symbol⟩).isEmpty &&
      S.syms.contains ⟨none, d.2.symbol⟩) = true := by
    have h1 : (d.2.linkage == .external) = true := by rw [hext]; rfl
    simp [h1, hdefs, hs]
  rw [ite_eq_left_iff.mpr (fun h => absurd hc h), hn]; rfl

/-- A used declaration of an array of unknown length of an object no unit
defines is an entry of `incsOf`. -/
theorem incsOf_of_decl {S : Linked} (hwf : S.WF) {s : Sym} (hs : s ∈ S.syms) (hdefs : S.objDefs s = [])
    {d : Nat × GlobalVar} (hd : d ∈ S.objDecls s) (hu : S.DeclUsed d) {e : Nat}
    (he : incElemSize S.target (S.comps d.1) d.2.type.ty = some e) : (d.2.symbol, e) ∈ Open.incsOf S := by
  obtain ⟨hext, rfl⟩ := env_external hwf hs hdefs hd
  obtain ⟨P, hP, hg⟩ := objDecls_mem hd
  rw [Proof.CStep.comps_of_unit hP] at he
  unfold Open.incsOf
  refine List.mem_flatMap.2 ⟨P, List.mem_of_getElem? hP, List.mem_filterMap.2 ⟨d.2, hg, ?_⟩⟩
  have hk : (d.2.status != .declaration || (usedSyms P).contains d.2.symbol) = true := by
    rcases hu with h | ⟨P', hP', h⟩
    · have : (d.2.status != .declaration) = true := by
        revert h; cases d.2.status <;> decide
      simp [this]
    · rw [hP] at hP'; cases hP'
      simp [h]
  have hc : (d.2.linkage == .external && (S.objDefs ⟨none, d.2.symbol⟩).isEmpty &&
      S.syms.contains ⟨none, d.2.symbol⟩ && (d.2.status != .declaration || (usedSyms P).contains d.2.symbol)) = true := by
    have h1 : (d.2.linkage == .external) = true := by rw [hext]; rfl
    simp only [hk, Bool.and_true]; simp [h1, hdefs, hs]
  rw [ite_eq_left_iff.mpr (fun h => absurd hc h), he]; rfl

/-- With no complete declaration of an object, the interface has no entry
for it in `objs`. -/
theorem objs_none {S : Linked} {l : Label}
    (hn : ∀ d ∈ S.objDecls ⟨none, l⟩, objSize S.target (S.comps d.1) d.2.type.ty = none) :
    (Open.objsOf S).any (·.1 == l) = false := by
  cases hx : (Open.objsOf S).any (·.1 == l) with
  | false => rfl
  | true =>
    obtain ⟨⟨l', m, al⟩, hm, hb⟩ := List.any_eq_true.1 hx
    have : l' = l := by simpa using hb
    subst this
    obtain ⟨d, hd, hds⟩ := objsOf_decl hm
    rw [hn d hd] at hds; cases hds

/-! ### The layout's extents -/

section layout
variable {S : Linked} {tags : List String} {L : Link.Linked} {objs : List Backend.X64.Obj}
  {st : Link.Linked.Stack}

/-- The layout's extents of one symbol agree. -/
theorem ext_lookup_eq {s : Sym} {m n : Nat}
    (hm : ((Backend.X64.Emit.layout L objs st (Open.ifaceOf S tags)).ext.lookup s) = some m)
    (hn : (s, n) ∈ (Backend.X64.Emit.layout L objs st (Open.ifaceOf S tags)).ext) : m = n := by
  have hm' := lookup_mem hm
  obtain ⟨l, e, rfl, -, hl⟩ := Backend.X64.Emit.mem_layout_ext.1 hm'
  obtain ⟨l', e', he, -, hl'⟩ := Backend.X64.Emit.mem_layout_ext.1 hn
  cases he
  rw [hl] at hl'; exact Option.some.inj hl'

/-- **The extent of an object no declaration sizes**: a layout extent of
it is the size of the object symbol the link selects for its label. -/
theorem ext_symbol {s : Sym} {n : Nat}
    (hn : (S.objDecls s).findSome? (fun d => objSize S.target (S.comps d.1) d.2.type.ty) = none)
    (h : (s, n) ∈ (Backend.X64.Emit.layout L objs st (Open.ifaceOf S tags)).ext) :
    ∃ l, s = ⟨none, l⟩ ∧ ∃ d, L.symbols.find? (·.name == l) = some d ∧ d.func = false ∧ n = d.size := by
  obtain ⟨l, e, rfl, -, hl⟩ := Backend.X64.Emit.mem_layout_ext.1 h
  have ho := objs_none (S := S) (l := l) (fun d hd => List.findSome?_eq_none_iff.1 hn d hd)
  exact ⟨l, rfl, symSize_spec (effObjs_lookup_none ho hl)⟩

/-- **The extent of an object a declaration sizes**: a used declaration
of it as an array of unknown length gives it a layout extent, the
declared size. -/
theorem ext_of_sized (hwf : S.WF) {s : Sym} (hs : s ∈ S.syms) (hdefs : S.objDefs s = [])
    {d : Nat × GlobalVar} (hd : d ∈ S.objDecls s) (hu : S.DeclUsed d) {e : Nat}
    (he : incElemSize S.target (S.comps d.1) d.2.type.ty = some e)
    {d' : Nat × GlobalVar} (hd' : d' ∈ S.objDecls s) {n' : Nat}
    (hn' : objSize S.target (S.comps d'.1) d'.2.type.ty = some n') {sz : Nat}
    (hsz : ∀ d ∈ S.objDecls s, ∀ n, objSize S.target (S.comps d.1) d.2.type.ty = some n → sz = n) :
    (s, sz) ∈ (Backend.X64.Emit.layout L objs st (Open.ifaceOf S tags)).ext := by
  have hi := incsOf_of_decl hwf hs hdefs hd hu he
  have ho := objsOf_of_decl hwf hs hdefs hd' hn'
  obtain ⟨-, hsd⟩ := env_external hwf hs hdefs hd
  obtain ⟨-, hsd'⟩ := env_external hwf hs hdefs hd'
  have hl : d'.2.symbol = d.2.symbol := by rw [hsd] at hsd'; exact (congrArg Sym.name hsd').symm
  rw [hl] at ho
  obtain ⟨n'', al'', hm, hlook⟩ := effObjs_lookup_objs (L := L) (F := Open.ifaceOf S tags) ho
  obtain ⟨d'', hd'', hn''⟩ := objsOf_decl hm
  rw [← hsd] at hd''
  rw [hsz d'' hd'' n'' hn'']
  exact Backend.X64.Emit.mem_layout_ext.2 ⟨d.2.symbol, e, hsd, hi, hlook⟩

/-- **The extent of an object no declaration sizes, from `Open.declsFit`**:
the layout records the selected symbol's size for it, positive, a multiple
of the used declaration's element size, and inside a foreign piece of
data at the symbol's address. -/
theorem ext_free (hwf : S.WF) (hfit : Open.declsFit L (Open.ifaceOf S tags) = true) {s : Sym}
    (hs : s ∈ S.syms) (hdefs : S.objDefs s = [])
    (hnone : ∀ d ∈ S.objDecls s, objSize S.target (S.comps d.1) d.2.type.ty = none)
    {d : Nat × GlobalVar} (hd : d ∈ S.objDecls s) (hu : S.DeclUsed d) {e : Nat}
    (he : incElemSize S.target (S.comps d.1) d.2.type.ty = some e) :
    ∃ n a, (Backend.X64.Emit.layout L objs st (Open.ifaceOf S tags)).ext.lookup s = some n ∧ 0 < n ∧ e ∣ n ∧
      Open.addrNat L d.2.symbol = some a ∧
      ∃ p ∈ L.pieces, p.foreign = true ∧ p.kind ≠ .text ∧ p.base ≤ a ∧ a + n ≤ p.hi := by
  have hi := incsOf_of_decl hwf hs hdefs hd hu he
  obtain ⟨-, rfl⟩ := env_external hwf hs hdefs hd
  have ho := objs_none (S := S) (l := d.2.symbol) hnone
  simp only [Open.declsFit, Bool.and_eq_true, List.all_eq_true] at hfit
  obtain ⟨⟨⟨⟨⟨-, hF⟩, -⟩, -⟩, -⟩, -⟩ := hfit
  have h := hF _ hi
  simp only [show (Open.ifaceOf S tags).objs = Open.objsOf S from rfl, ho, Bool.false_or] at h
  cases hsz : Open.symSize L d.2.symbol with
  | none => rw [hsz] at h; simp at h
  | some n =>
    cases ha : Open.addrNat L d.2.symbol with
    | none => rw [hsz, ha] at h; simp at h
    | some a =>
      rw [hsz, ha] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, bne_iff_ne, ne_eq] at h
      obtain ⟨⟨hpos, hdiv⟩, p, hp, ⟨⟨⟨hf, hk⟩, hb⟩, hh⟩⟩ := h
      have hlook := effObjs_lookup_inc (L := L) (F := Open.ifaceOf S tags) ho hi hsz
      have hmem : ((⟨none, d.2.symbol⟩ : Sym), n) ∈ (Backend.X64.Emit.layout L objs st (Open.ifaceOf S tags)).ext :=
        Backend.X64.Emit.mem_layout_ext.2 ⟨d.2.symbol, e, rfl, hi, hlook⟩
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (lookup_isSome hmem)
      obtain rfl := ext_lookup_eq hm hmem
      exact ⟨m, a, hm, hpos, hdiv, rfl, p, hp, hf, hk, by simpa using hb, by simpa using hh⟩

end layout

end VerifiedCC.Main.EnvExt
