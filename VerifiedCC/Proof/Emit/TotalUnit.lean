/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.TotalSource
import VerifiedCC.Proof.Iface.Select
import VerifiedCC.Proof.Alloc.Keep
import VerifiedCCSpec.Frontend.Names
import VerifiedCC.Proof.Lower.SliceRefs
import VerifiedCC.Proof.Lower.Pre
import VerifiedCC.Proof.Opt.Middle
import VerifiedCC.Proof.Opt.X64Schedule
import VerifiedCC.Proof.Opt.Schedule

/-!
# Emission's premises, of the selected unit

The parts of `NamesOk'` and of `unitChecks` that do not depend on the
functions' bodies, for the selected unit `m = selectWith opt cb (middleAt oa q)`
of a lowered unit `q = lower p` (which carries `Slice`, `Bounds`, `Names` and `Typed`
of the source, `lower_ok`), after the passes of any level `oa`: the
passes keep the headers (`postFunc`, `select_middleAt`), so these read
the lowered unit's functions' headers, objects and declarations:

* `names_sound`: `Names` gives the checker's name conditions `NameOk`;
* the fields of `NamesOk'` other than `refs`, and `refs` for every symbol
  the source code names (`SymGood`);
* the parameter bounds and the alignments `unitChecks` asks;
* a selected call (`MCall`) passes `callResolved`, `callDeclared` and
  `callArgsOk`;
and, from the bodies after the passes:

* the bodies' facts (`post_good`: `Opt.run_refs` and
  `Opt.run_pre`, docs/design/OPT.md, section 2.1, *Emission's facts*);
* assembled with the facts above (`select_good`): `namesOk'_of`, and
  `unitChecks_of_lower` given the placeability of the model's directives
  (`Placeable.emitUnit_placeable'`, which holds of every emitted unit).

Owner: lane T (totality).
-/

-- Totality is generic in the schedule: no proof here may unfold it.
attribute [local irreducible] VerifiedCC.Compile.Opt.schedule

namespace VerifiedCC.Proof.Emit

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Backend.X64 VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend

/-! ### `Names` gives the checker's name conditions -/

section names
open VerifiedAsm.Names

theorem identChar_plain {x : Char} (h : Names.isIdentChar x = true) : isPlainChar x = true := by
  simp only [Names.isIdentChar, Names.isIdentStart, Bool.or_eq_true] at h
  simp only [isPlainChar, isAsciiAlpha, isAsciiDigit, Bool.or_eq_true]
  rcases h with ((h | h) | h) | h
  · exact .inl (.inl (.inl (.inl h)))
  · exact .inl (.inl (.inl (.inr h)))
  · exact .inl (.inr h)
  · exact .inl (.inl (.inr h))

theorem identChar_ne_dot {x : Char} (h : Names.isIdentChar x = true) : x ≠ '.' := by
  rintro rfl; revert h; decide

theorem identStart_ne_dot {x : Char} (h : Names.isIdentStart x = true) : x ≠ '.' := by
  rintro rfl; revert h; decide

/-- **A name `Names` takes passes the checker** (`NameOk`). -/
theorem nameOk_sound {s : String} (h : Names.nameOk s = true) : NameOk s := by
  simp only [Names.nameOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hi, hr⟩, hv⟩ := h
  unfold Names.isIdent at hi
  cases hs : s.toList with
  | nil => rw [hs] at hi; cases hi
  | cons c cs =>
    rw [hs] at hi
    simp only [Bool.and_eq_true, List.all_eq_true] at hi
    obtain ⟨hc, hcs⟩ := hi
    refine ⟨isPlain_of hs ?_ fun x hx => plainTail_of (identChar_plain (hcs x hx)), ?_, ?_, ?_, ?_⟩
    · simp only [Names.isIdentStart, Bool.or_eq_true] at hc
      simp only [isAsciiAlpha, Bool.or_eq_true]
      exact .inl hc
    · intro hm
      simp only [VerifiedAsm.Check.reservedNames, List.mem_singleton] at hm
      subst hm; revert hr; decide
    · intro hL
      rw [startsWith_iff, dotL_tl, hs] at hL
      obtain ⟨u, hu⟩ := hL
      simp only [List.cons_append, List.cons.injEq] at hu
      exact identStart_ne_dot hc hu.1.symm
    · intro hV
      have : s.startsWith Names.reservedPrefix = true := hV
      rw [this] at hv; cases hv
    · rw [hs, List.mem_cons]
      rintro (h | h)
      · exact identStart_ne_dot hc h.symm
      · exact identChar_ne_dot (hcs _ h) rfl

/-- **`Names` is sound for the checker**: every symbol it checks is a
symbol name of the slice or a block-scope static's (`Names.symOk`), and
the unit's symbols are distinct. -/
theorem names_sound {p : Ast.Program} (h : Names p) :
    (∀ x ∈ Names.names p, Names.symOk p x.1 = true) ∧ (Names.allSyms p).Nodup := by
  unfold Names Names.check at h
  rw [Proof.Lower.SliceCheck.isEmpty_append] at h
  refine ⟨fun x hx => ?_, ?_⟩
  · have h1 := h.1
    simp only [Array.isEmpty_iff_size_eq_zero, Array.size_map, List.size_toArray, List.length_eq_zero_iff,
      List.filter_eq_nil_iff, Bool.not_eq_true'] at h1
    have := h1 x hx
    cases hn : Names.symOk p x.1
    · rw [hn] at this; exact absurd rfl this
    · rfl
  · have h2 := h.2
    split at h2
    · assumption
    · cases h2

/-- The characters of a name `Names.nameOk` takes are identifier
characters. -/
theorem nameOk_chars {s : String} (h : Names.nameOk s = true) : ∀ x ∈ s.toList, Names.isIdentChar x = true := by
  simp only [Names.nameOk, Bool.and_eq_true] at h
  have hi := h.1.1
  unfold Names.isIdent at hi
  intro x hx
  cases hs : s.toList with
  | nil => rw [hs] at hx; cases hx
  | cons c cs =>
    rw [hs] at hi hx
    simp only [Bool.and_eq_true, List.all_eq_true] at hi
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [Names.isIdentChar, hi.1]
    · exact hi.2 x hx

/-- The tail of a generated symbol, as the intake checks it
(`Slice.ownedTail`). -/
theorem ownedTail_spec {r : List Char} (h : Slice.ownedTail r = true) : OwnedTail r := by
  unfold Slice.ownedTail at h
  split at h
  · next ds hds =>
    have hsplit : r = r.takeWhile (· != '.') ++ '.' :: ds := by
      rw [← hds, List.takeWhile_append_dropWhile]
    generalize hw : r.takeWhile (· != '.') = w at h hsplit
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true] at h
    obtain ⟨⟨hwc, hne⟩, hd⟩ := h
    have hid : ∀ x ∈ w, Names.isIdentChar x = true := by
      cases w with
      | nil => cases hwc
      | cons c0 cs0 =>
        simp only [Bool.and_eq_true, List.all_eq_true] at hwc
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · simp only [Names.isIdentChar, Names.isIdentStart, hwc.1, Bool.true_or]
        · exact hwc.2 x hx
    have hwn : w ≠ [] := by rintro rfl; cases hwc
    cases ds with
    | nil => exact absurd rfl hne
    | cons c cs =>
      exact ⟨w, c, cs, hsplit, hwn, fun hm => identChar_ne_dot (hid _ hm) rfl,
        fun x hx => identChar_plain (hid x hx), hd⟩
  · cases h

/-- **A block-scope static object** (`Names.blockStatic`) has no linkage,
is a definition, and its symbol is a `StaticName`. -/
theorem blockStatic_spec {g : GlobalVar} (h : Names.blockStatic g = true) :
    g.linkage = .none ∧ g.status = .definition ∧ StaticName g.symbol := by
  unfold Names.blockStatic at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨hl, hs⟩, -⟩, hn⟩, hne⟩, hnum⟩ := h
  have el : ∀ l : Linkage, (l == .none) = true → l = .none := by intro l; cases l <;> decide
  have es : ∀ d : DefStatus, (d == .definition) = true → d = .definition := by intro d; cases d <;> decide
  refine ⟨el _ hl, es _ hs, ?_⟩
  unfold Names.numbered at hnum
  simp only [Bool.and_eq_true, beq_iff_eq] at hnum
  obtain ⟨ht, hd⟩ := hnum
  split at hd
  · next r hr =>
    have hsplit : g.symbol.toList = g.name.toList ++ '.' :: r := by
      rw [← List.take_append_drop g.name.toList.length g.symbol.toList, ht, hr]
    have hc := nameOk_chars hn
    refine ⟨g.name.toList, r, hsplit, fun hm => ?_, fun he => hne ?_, fun x hx => identChar_plain (hc x hx),
      ownedTail_spec hd⟩
    · exact identChar_ne_dot (hc _ hm) rfl
    · exact String.toList_inj.mp (by rw [he]; rfl)
  · cases hd

/-- A symbol `Names.symOk` takes is a symbol name of the slice, or a
block-scope static object's. -/
theorem symOk_cases {p : Ast.Program} {s : String} (h : Names.symOk p s = true) :
    NameOk s ∨ ∃ g ∈ p.globals.toList, Names.blockStatic g = true ∧ g.symbol = s := by
  unfold Names.symOk at h
  cases hn : Names.nameOk s
  · rw [hn, Bool.false_or] at h
    unfold Names.staticSyms at h
    obtain ⟨g, hg, he⟩ := List.mem_map.1 (List.contains_iff_mem.1 h)
    obtain ⟨hg, hb⟩ := List.mem_filter.1 hg
    exact .inr ⟨g, hg, hb, he⟩
  · exact .inl (nameOk_sound hn)

/-- Under `Names`, an object whose symbol is a block-scope static's is
that static. -/
theorem static_unique {p : Ast.Program} (hn : Names p) {g g' : GlobalVar} (hg : g ∈ p.globals.toList)
    (hg' : g' ∈ p.globals.toList) (he : g.symbol = g'.symbol) : g = g' :=
  map_inj_of_nodup (List.nodup_append.1 (names_sound hn).2).1 g hg g' hg' he

/-- Under `Names`, no function has an object's symbol. -/
theorem fun_ne_global {p : Ast.Program} (hn : Names p) {g : GlobalVar} {f : FunctionDecl}
    (hg : g ∈ p.globals.toList) (hf : f ∈ p.functions.toList) : g.symbol ≠ f.symbol := by
  have hnd := (names_sound hn).2
  unfold Names.allSyms at hnd
  exact fun e => (List.nodup_append.1 hnd).2.2 _ (List.mem_map.2 ⟨g, hg, rfl⟩) _ (List.mem_map.2 ⟨f, hf, rfl⟩) e

/-- A function's symbol `Names` checks is a symbol name of the slice. -/
theorem fun_nameOk {p : Ast.Program} (hn : Names p) {f : FunctionDecl} (hf : f ∈ p.functions.toList)
    (h : Names.symOk p f.symbol = true) : NameOk f.symbol := by
  rcases symOk_cases h with h | ⟨g, hg, -, he⟩
  · exact h
  · exact absurd he (fun_ne_global hn hg hf)

end names

/-! ### The source facts of a lowered unit -/

section src
open Proof.Lower.SliceCheck (isEmpty_append)
variable {p : Ast.Program} {q : Lc.Unit}

/-- A lowered unit is in the slice, within its bounds and names, and
`Typed`, and is `Lower.unit`'s. -/
theorem src_of_lower (hq : lower p = .ok q) : Slice.InSlice p ∧ Bounds p ∧ Names p ∧ Typed p ∧
    Lower.unit Target.x86_64_linux p true = .ok q := by
  obtain ⟨hs, ht, hu⟩ := Proof.Lower.lower_ok hq
  unfold sourceRejections at hs
  rw [isEmpty_append, isEmpty_append] at hs
  exact ⟨hs.1.1, hs.1.2, hs.2, ht, hu⟩

theorem arr_foldl_empty {α β : Type} (r : α → Array β) :
    ∀ (l : List α) (init : Array β), (l.foldl (fun acc x => acc ++ r x) init).isEmpty = true →
      init.isEmpty = true ∧ ∀ x ∈ l, (r x).isEmpty = true
  | [], _, h => ⟨h, by simp⟩
  | x :: l, init, h => by
    obtain ⟨h1, h2⟩ := arr_foldl_empty r l (init ++ r x) h
    rw [isEmpty_append] at h1
    refine ⟨h1.1, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h1.2
    · exact h2 y hy

theorem arr_foldl_empty_st {α β : Type} (st : Array β → α → Array β) (r : α → Array β)
    (hst : ∀ acc x, st acc x = acc ++ r x) :
    ∀ (l : List α) (init : Array β), (l.foldl st init).isEmpty = true →
      init.isEmpty = true ∧ ∀ x ∈ l, (r x).isEmpty = true := by
  have : st = fun acc x => acc ++ r x := by funext acc x; exact hst acc x
  subst this; exact arr_foldl_empty r

/-- The type `Bounds` checks a function at: a definition's, the type it
is entered at (`Slice.defType`); a declaration's, its own. -/
def funTy (f : FunctionDecl) : FunType :=
  match f.body with
  | some b => Slice.defType f b
  | none => f.type

theorem funTy_some {f : FunctionDecl} {b : FunctionBody} (h : f.body = some b) : funTy f = Slice.defType f b := by
  simp [funTy, h]

theorem funTy_none {f : FunctionDecl} (h : f.body = none) : funTy f = f.type := by
  simp [funTy, h]

/-- What `Bounds` checks of a function. -/
def funRej (p : Ast.Program) (f : FunctionDecl) : Array Slice.Rejection :=
  match f.body with
  | some b => Bounds.tooMany f.loc s!"the function '{f.name}'" (Slice.defType f b)
      (if C.retInMem Target.x86_64_linux p.composites p.enums f.type.ret.ty then 1 else 0) ++ Bounds.checkStmt b.body
  | none => if (C.usedSyms p).contains f.symbol then Bounds.tooMany f.loc s!"the function '{f.name}'" f.type else #[]

theorem bounds_parts (h : Bounds p) : (∀ f ∈ p.functions.toList, (funRej p f).isEmpty = true) ∧
    ∀ g ∈ p.globals.toList, (Bounds.checkGlobal p g).isEmpty = true := by
  unfold Bounds Bounds.check at h
  rw [isEmpty_append, isEmpty_append] at h
  obtain ⟨⟨h1, h2⟩, -⟩ := h
  refine ⟨fun f hf => ?_, fun g hg => (arr_foldl_empty _ _ _ h2).2 g hg⟩
  rw [← Array.foldl_toList] at h1
  exact (arr_foldl_empty_st _ (funRej p) (fun acc f => by
    unfold funRej
    cases hb : f.body with
    | some b => simp only [hb]; rw [Array.append_assoc]
    | none => simp only [hb]; split <;> simp) _ _ h1).2 f hf

/-- **`Bounds` gives every global a positive power-of-two alignment**
(`Bounds.alignPow2`). -/
theorem bounds_aligns (h : Bounds p) : Bounds.alignPow2 p = true := by
  unfold Bounds Bounds.check at h
  rw [isEmpty_append] at h
  have h3 := (arr_foldl_empty _ _ _ h.2).2
  simp only [Bounds.alignPow2, List.all_eq_true]
  intro g hg
  have := h3 g hg
  unfold Bounds.checkAlign at this
  split at this
  · assumption
  · exact nomatch this

theorem tooMany_ok {loc : SrcPos} {w : String} {f : FunType} {hidden : Nat}
    (h : (Bounds.tooMany loc w f hidden).isEmpty = true) :
    Slice.intCount f.params + hidden ≤ Bounds.maxParams ∧ Slice.sseCount f.params ≤ 8 := by
  unfold Bounds.tooMany at h
  split at h
  · assumption
  · exact nomatch h

theorem mapM_some_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ a ∈ l, ∃ b, f a = some b
  | [], _, _, a, ha => nomatch ha
  | x :: l, r, h, a, ha => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => rw [hx] at h; cases h
    | some b =>
      cases hl : l.mapM f with
      | none => rw [hx, hl] at h; cases h
      | some r' =>
        rcases List.mem_cons.1 ha with rfl | ha
        · exact ⟨b, hx⟩
        · exact mapM_some_mem hl a ha

/-- A parameter type of the slice's signatures (`slice?`, or with the
floats slice `flt?`) that the lowering gives a scalar type is of class
SSE (`Slice.sseTy`) exactly when that scalar type is floating. -/
theorem sseTy_of_styOf? {es : Array EnumInfo} {T : Target} {vo : Bool} {q : QualType} {t : Sty}
    (hq : (Slice.QualType.sliceAt? es vo q).isSome = true ∨ (Slice.QualType.flt? q).isSome = true)
    (h : styOf? es T q.ty true = some t) : Slice.sseTy q = t.isFlt := by
  rcases hq with hq | hq
  · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hq
    have hnf := Proof.Lower.sliceAt_not_float hτ
    obtain ⟨ty, qs, w⟩ := q
    simp only [QualType.ty] at hnf h
    cases ty with
    | float k => exact absurd rfl (hnf k)
    | int k =>
      cases k <;> simp [styOf?] at h <;> (try obtain ⟨_, -, rfl⟩ := h) <;> (try subst h) <;>
        simp [Slice.sseTy, Slice.QualType.flt?, Sty.isFlt]
    | pointer _ => simp [styOf?] at h; subst h; simp [Slice.sseTy, Slice.QualType.flt?, Sty.isFlt]
    | enum e =>
      obtain ⟨info, -, -, -, h⟩ := Proof.Lower.styOf?_enum_inv h
      generalize info.compatible = k at h
      cases k <;> simp [styOf?] at h <;> (try obtain ⟨_, -, rfl⟩ := h) <;> (try subst h) <;>
        simp [Slice.sseTy, Slice.QualType.flt?, Sty.isFlt]
    | _ => simp [styOf?] at h
  · obtain ⟨ty, qs, w⟩ := q
    simp only [QualType.ty] at h
    cases ty with
    | float k =>
      simp only [styOf?, Option.map_eq_some_iff] at h
      obtain ⟨_, -, rfl⟩ := h
      simpa [Slice.sseTy, Sty.isFlt] using hq
    | _ => simp [Slice.QualType.flt?] at hq

/-- `sseTy_of_styOf?`, or a pointer. -/
theorem sseTy_of_styOf?' {es : Array EnumInfo} {T : Target} {vo : Bool} {q : QualType} {t : Sty}
    (hq : ((Slice.QualType.sliceAt? es vo q).isSome = true ∨ (Slice.QualType.flt? q).isSome = true) ∨
      ∃ r, q.ty = .pointer r)
    (h : styOf? es T q.ty true = some t) : Slice.sseTy q = t.isFlt := by
  rcases hq with hq | ⟨r, hr⟩
  · exact sseTy_of_styOf? hq h
  · obtain ⟨ty, qs, w⟩ := q
    simp only [QualType.ty] at hr h; subst hr
    simp [styOf?] at h; subst h; simp [Slice.sseTy, Slice.QualType.flt?, Sty.isFlt]

/-- `sigOf?_classes`, with pointer parameters too (`Lower.entryType`'s
address of a result returned in memory). -/
theorem sigOf?_classes' {es : Array EnumInfo} {T : Target} {vo : Bool} {f : FunType} {sig : Sig}
    (hq : ∀ q ∈ f.params, ((Slice.QualType.sliceAt? es vo q).isSome = true ∨ (Slice.QualType.flt? q).isSome = true) ∨
      ∃ r, q.ty = .pointer r)
    (h : sigOf? es T f true = some sig) : sig.params.map Sty.isFlt = f.params.map Slice.sseTy := by
  have hm := Proof.Lower.sigOf?_params h
  generalize f.params = ps at hq hm
  generalize sig.params = ts at hm
  induction ps generalizing ts with
  | nil => simp at hm; subst hm; rfl
  | cons q ps ih =>
    rw [List.mapM_cons] at hm
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hm
    obtain ⟨t, ht, ts', hts, rfl⟩ := hm
    simp only [List.map_cons, sseTy_of_styOf?' (hq q (by simp)) ht,
      ih (fun q' hq' => hq q' (by simp [hq'])) ts' hts]

/-- The classes of a signature `sigOf?` gives a function type whose
parameters are of the slice's signatures are its parameters' (`Slice.sseTy`). -/
theorem sigOf?_classes {es : Array EnumInfo} {T : Target} {vo : Bool} {f : FunType} {sig : Sig}
    (hq : ∀ q ∈ f.params, (Slice.QualType.sliceAt? es vo q).isSome = true ∨ (Slice.QualType.flt? q).isSome = true)
    (h : sigOf? es T f true = some sig) : sig.params.map Sty.isFlt = f.params.map Slice.sseTy := by
  have hm := Proof.Lower.sigOf?_params h
  generalize f.params = ps at hq hm
  generalize sig.params = ts at hm
  induction ps generalizing ts with
  | nil => simp at hm; subst hm; rfl
  | cons q ps ih =>
    rw [List.mapM_cons] at hm
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hm
    obtain ⟨t, ht, ts', hts, rfl⟩ := hm
    simp only [List.map_cons, sseTy_of_styOf? (hq q (by simp)) ht,
      ih (fun q' hq' => hq q' (by simp [hq'])) ts' hts]

theorem count_filter {α : Type} (f : α → Bool) :
    ∀ (l : List α) (b : Bool), (l.map f).count b = (l.filter (f · == b)).length
  | [], _ => rfl
  | x :: l, b => by
    simp only [List.map_cons, List.count_cons, List.filter_cons, count_filter f l b]
    split <;> simp_all

/-- Classes counted per bank are `Slice.intCount` and `Slice.sseCount`. -/
theorem count_classes (ps : List QualType) :
    (ps.map Slice.sseTy).count false = Slice.intCount ps ∧ (ps.map Slice.sseTy).count true = Slice.sseCount ps := by
  refine ⟨?_, ?_⟩
  · rw [count_filter]; unfold Slice.intCount; congr 1
  · rw [count_filter]; unfold Slice.sseCount; congr 1

/-- Classes within the bounds the source bounds them by fit the banks. -/
theorem regsFit_of_counts {l : List Bool} (h1 : l.count false ≤ Bounds.maxParams) (h2 : l.count true ≤ 8) :
    regsFit l = true := by
  simp only [regsFit, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨Nat.le_trans h1 (by decide), Nat.le_trans h2 (by decide)⟩

/-- **`Bounds` bounds the parameters of every function the unit keeps**,
per register class. -/
theorem bounds_fun_cls (h : Bounds p) {f : FunctionDecl} (hf : f ∈ p.functions.toList)
    (hk : f.body.isSome = true ∨ f.symbol ∈ C.usedSyms p) :
    Slice.intCount (funTy f).params ≤ Bounds.maxParams ∧ Slice.sseCount (funTy f).params ≤ 8 := by
  have := (bounds_parts h).1 f hf
  unfold funRej at this
  cases hb : f.body with
  | some b =>
    rw [hb] at this; simp only at this
    rw [funTy_some hb]
    have := tooMany_ok (isEmpty_append.1 this).1
    exact ⟨by omega, this.2⟩
  | none =>
    rw [hb] at this; simp only at this
    rw [funTy_none hb]
    have hu : f.symbol ∈ C.usedSyms p := by
      rcases hk with hk | hk
      · rw [hb] at hk; cases hk
      · exact hk
    rw [if_pos (List.contains_iff_mem.2 hu)] at this
    simpa using tooMany_ok (hidden := 0) this

/-- **`Bounds` counts the address of a definition's result returned in
memory** (`Lower.entryType`'s first parameter) among its INTEGER
parameters. -/
theorem bounds_mem (h : Bounds p) {f : FunctionDecl} (hf : f ∈ p.functions.toList) {b : FunctionBody}
    (hb : f.body = some b) (hm : C.retInMem Target.x86_64_linux p.composites p.enums f.type.ret.ty = true) :
    Slice.intCount (Slice.defType f b).params + 1 ≤ Bounds.maxParams ∧ Slice.sseCount (Slice.defType f b).params ≤ 8 := by
  have := (bounds_parts h).1 f hf
  unfold funRej at this
  rw [hb] at this; simp only [hm, ite_true] at this
  exact tooMany_ok (isEmpty_append.1 this).1

/-- **`Bounds` bounds the classes of every function the unit keeps**,
as `sigOf?` lowers them, given parameters of the slice's signatures. -/
theorem bounds_fun (h : Bounds p) {f : FunctionDecl} (hf : f ∈ p.functions.toList)
    (hk : f.body.isSome = true ∨ f.symbol ∈ C.usedSyms p) {vo : Bool} {sig : Sig}
    (hq : ∀ q ∈ (funTy f).params, (Slice.QualType.sliceAt? p.enums vo q).isSome = true ∨ (Slice.QualType.flt? q).isSome = true)
    (hsig : sigOf? p.enums Target.x86_64_linux (funTy f) true = some sig) : regsFit (sig.params.map Sty.isFlt) = true := by
  rw [sigOf?_classes hq hsig]
  have hc := count_classes (funTy f).params
  have hb := bounds_fun_cls h hf hk
  exact regsFit_of_counts (hc.1 ▸ hb.1) (hc.2 ▸ hb.2)

/-- **`Bounds` bounds the size of every object the unit keeps.** -/
theorem bounds_glob (h : Bounds p) {g : GlobalVar} (hg : g ∈ p.globals.toList) (hk : Proof.Iface.kept p g = true) :
    (∀ n, C.objSize Target.x86_64_linux p.composites p.enums g.type.ty = some n → n < 2 ^ 62) ∧
      ∀ i, g.init = some i → (i.flat.toList.map Bounds.itemLen).sum < 2 ^ 62 := by
  have := (bounds_parts h).2 g hg
  unfold Bounds.checkGlobal at this
  simp only [Proof.Iface.kept] at hk
  rw [if_pos hk, isEmpty_append, isEmpty_append] at this
  obtain ⟨⟨-, h1⟩, h2⟩ := this
  refine ⟨fun n hn => ?_, fun i hi => ?_⟩
  · rw [hn] at h1
    split at h1
    · next hc => simp only [Option.all, Bounds.maxObjSize] at hc; exact of_decide_eq_true hc
    · exact nomatch h1
  · rw [hi] at h2; simp only at h2
    split at h2
    · next hc => simpa [Bounds.maxObjSize] using hc
    · exact nomatch h2

end src

/-! ### The symbols of the selected unit -/

section unit
open Proof.Lower (SymGood FuncsOf FuncsOfAt Pw unit_funcs func_name)
open Proof.Iface (kept global_of_mem mem_of_global global_ok decl_of_mem funcsOf_mem_left funcsOf_mem_right
  unit_globals select_middleAt selFunc_post)
variable {p : Ast.Program} {q : Lc.Unit} {o oa : Opts} {opt : List Rules.Rule} {cb : Bool}

theorem mfunc_of {f : Mx.Func} (hf : f ∈ (selectWith opt cb (middleAt oa q)).funcs) :
    ∃ fn ∈ q.funcs, f = Select.selFunc opt cb (postFunc oa q fn) := by
  rw [(select_middleAt oa q).2.2] at hf
  obtain ⟨fn, hfn, rfl⟩ := List.mem_map.1 hf
  exact ⟨fn, hfn, rfl⟩

/-- The functions of the selected unit are the lowered definitions. -/
theorem mfunc_src (hu : Lower.unit Target.x86_64_linux p true = .ok q) {f : Mx.Func}
    (hf : f ∈ (selectWith opt cb (middleAt oa q)).funcs) :
    ∃ fd ∈ p.functions.toList, ∃ b, fd.body = some b ∧ ∃ fn ∈ q.funcs,
      Lower.func Target.x86_64_linux p.view fd b true = .ok fn ∧ f = Select.selFunc opt cb (postFunc oa q fn) ∧
      f.name = Lower.refOf fd.symbol fd.linkage := by
  obtain ⟨fn, hfn, rfl⟩ := mfunc_of hf
  obtain ⟨fd, hfd, b, hb, hfb⟩ := funcsOf_mem_right (unit_funcs hu) fn hfn
  exact ⟨fd, hfd, b, hb, fn, hfn, hfb, rfl, (selFunc_post oa q fn).1.trans (func_name hfb)⟩

theorem mem_keptFunctions {f : FunctionDecl} (hf : f ∈ p.functions.toList)
    (hk : f.body.isSome = true ∨ (C.usedSyms p).contains f.symbol = true) : f ∈ Names.keptFunctions p := by
  unfold Names.keptFunctions
  refine List.mem_filter.2 ⟨hf, ?_⟩
  rcases hk with hk | hk
  · simp [hk]
  · simp [List.contains_iff_mem.1 hk]

theorem mem_keptGlobals {g : GlobalVar} (hg : g ∈ p.globals.toList) (hk : kept p g = true) :
    g ∈ Names.keptGlobals p := List.mem_filter.2 ⟨hg, hk⟩

theorem names_fun {f : FunctionDecl} (hf : f ∈ Names.keptFunctions p) : (f.symbol, f.loc) ∈ Names.names p :=
  List.mem_append_right _ (List.mem_map.2 ⟨f, hf, rfl⟩)

theorem names_glob {g : GlobalVar} (hg : g ∈ Names.keptGlobals p) : (g.symbol, g.loc) ∈ Names.names p :=
  List.mem_append_left _ (List.mem_flatMap.2 ⟨g, hg, List.mem_cons_self⟩)

/-- A kept literal of a unit the intake accepts has the frontend's name
(`Slice.litOk`). -/
theorem litName_of_stringsOk {p : Ast.Program} (hS : Slice.stringsOk p = true) {d : StringData}
    (hd : d ∈ p.strings.toList) : Slice.litName d.symbol = true := by
  have := Slice.litOk_of_stringsOk hS hd
  simp only [Slice.litOk, Bool.and_eq_true] at this
  exact this.1

/-- A literal's name, as the intake checks it (`Slice.litName`). -/
theorem litName_spec {s : String} (h : Slice.litName s = true) : LitName s := by
  unfold Slice.litName at h
  split at h
  · next r hs => exact ⟨r, hs, ownedTail_spec h⟩
  · cases h

/-- **`NamesOk.plain`.** -/
theorem plain_of (hn : Names p) (hS : Slice.stringsOk p = true) (hu : Lower.unit Target.x86_64_linux p true = .ok q) :
    ∀ g ∈ unitRefs o (selectWith opt cb (middleAt oa q)), RefOk g := by
  intro g hg
  have hy : ∀ y ∈ q.globals, (∃ g0 ∈ p.globals.toList, kept p g0 = true ∧
      Lower.global Target.x86_64_linux p.composites p.enums g0 = .ok y) → RefOk y.name := by
    rintro y - ⟨g0, hg0, hk, hy0⟩
    rw [(global_ok hy0).1]
    rcases symOk_cases ((names_sound hn).1 _ (names_glob (mem_keptGlobals hg0 hk))) with h | ⟨g1, hg1, hb, he⟩
    · exact .inl h
    · obtain ⟨hl, -, hsn⟩ := blockStatic_spec hb
      have e := static_unique hn hg1 hg0 he
      subst e
      exact .inr (.inr ⟨by rw [hl]; rfl, hsn⟩)
  simp only [unitRefs, List.mem_append, List.mem_map] at hg
  rcases hg with (⟨f, hf, rfl⟩ | ⟨y, hy', rfl⟩) | ⟨d, hd, rfl⟩
  · obtain ⟨fd, hfd, b, hb, -, -, -, -, hn'⟩ := mfunc_src hu hf
    rw [RefOk, hn']
    exact .inl (fun_nameOk hn hfd ((names_sound hn).1 _ (names_fun (mem_keptFunctions hfd (.inl (by simp [hb]))))))
  · rw [(select_middleAt oa q).1] at hy'
    rcases global_of_mem hu hy' with h | ⟨d, hd, rfl⟩
    · exact hy y hy' h
    · exact .inr (.inl ⟨rfl, litName_spec (litName_of_stringsOk hS hd)⟩)
  · rw [(select_middleAt oa q).2.1] at hd
    obtain ⟨f, hf, -, hc, -, hn'⟩ := decl_of_mem hu hd
    rw [RefOk, hn']
    exact .inl (fun_nameOk hn hf ((names_sound hn).1 _ (names_fun (mem_keptFunctions hf (.inr hc)))))

theorem funcs_names {T : Target} {fl : Bool} : ∀ {l : List FunctionDecl} {fs : List Lc.Func}, FuncsOfAt T p fl l fs →
    fs.map (·.name.name) = (l.filter (·.body.isSome)).map (·.symbol)
  | _, _, .nil => rfl
  | _, _, .body hb hf hr => by
    simp only [List.map_cons, List.filter_cons, hb, Option.isSome_some, if_true, func_name hf, funcs_names hr]
    rfl
  | _, _, .decl hb hr => by
    simp only [List.filter_cons, hb, Option.isSome_none, Bool.false_eq_true, if_false, funcs_names hr]

theorem globals_names {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} : ∀ {l : List GlobalVar} {ys : List Lc.Global},
    Pw (fun g y => Lower.global T cs es g = .ok y) l ys → ys.map (·.name.name) = l.map (·.symbol)
  | _, _, .nil => rfl
  | _, _, .cons h hr => by
    simp only [List.map_cons, (global_ok h).1, globals_names hr]
    rfl

/-- Distinct symbols (`RefOk`) have distinct labels: an external
symbol's has no `.`, an internal one's is the tag, `.` and its name. -/
theorem symLabel_inj {a b : SymRef} (ha : RefOk a) (hb : RefOk b)
    (h : symLabel o a = symLabel o b) : a.name = b.name := by
  have ext : ∀ {x : SymRef}, RefOk x → x.internal = false → '.' ∉ x.name.toList := by
    rintro x (hx | ⟨hx, -⟩ | ⟨hx, -⟩) hxi
    · exact hx.2.2.2.2
    · rw [hx] at hxi; cases hxi
    · rw [hx] at hxi; cases hxi
  have h' := congrArg String.toList h
  rw [symLabel_toList, symLabel_toList] at h'
  apply String.toList_inj.mp
  split at h' <;> split at h'
  · have := List.append_cancel_left h'
    exact (List.cons.inj this).2
  · exact absurd (h' ▸ List.mem_append_right _ List.mem_cons_self) (ext hb (eq_false_of_ne_true ‹_›))
  · exact absurd (h'.symm ▸ List.mem_append_right _ List.mem_cons_self) (ext ha (eq_false_of_ne_true ‹_›))
  · exact h'

/-- **`NamesOk.distinct`.** -/
theorem distinct_of (hn : Names p) (hS : Slice.stringsOk p = true) (hu : Lower.unit Target.x86_64_linux p true = .ok q) :
    (((selectWith opt cb (middleAt oa q)).funcs.map (·.name) ++ (selectWith opt cb (middleAt oa q)).globals.map (·.name)).map
      (symLabel o)).Nodup := by
  have hfn : ((selectWith opt cb (middleAt oa q)).funcs.map (·.name)).map (·.name) =
      (p.functions.toList.filter (·.body.isSome)).map (·.symbol) := by
    rw [(select_middleAt oa q).2.2, List.map_map, List.map_map, ← funcs_names (unit_funcs hu)]
    exact List.map_congr_left fun fn _ => by simp only [Function.comp_apply, (selFunc_post oa q fn).1]
  obtain ⟨gs, hpw, hgs⟩ := unit_globals hu
  have hgn : ((selectWith opt cb (middleAt oa q)).globals.map (·.name)).map (·.name) =
      (p.globals.toList.filter (kept p)).map (·.symbol) ++ p.strings.toList.map (·.symbol) := by
    rw [(select_middleAt oa q).1, hgs]
    simp only [List.map_append, List.map_map, Function.comp_def]
    rw [show gs.map (fun x => x.name.name) = _ from globals_names hpw]
    rfl
  have hA : (((selectWith opt cb (middleAt oa q)).funcs.map (·.name) ++ (selectWith opt cb (middleAt oa q)).globals.map (·.name)).map
      (·.name)).Nodup := by
    rw [List.map_append, hfn, hgn]
    have hs : ((p.globals.toList.filter (kept p)).map (·.symbol) ++
        (p.functions.toList.filter (·.body.isSome)).map (·.symbol)).Sublist (Names.allSyms p) :=
      List.Sublist.append (List.filter_sublist.map _) (List.filter_sublist.map _)
    have h0 := List.perm_append_comm.nodup_iff.1 ((names_sound hn).2.sublist hs)
    have hl := Proof.Lower.strNames_nodup hS
    have hdis : ∀ x ∈ (p.functions.toList.filter (·.body.isSome)).map (·.symbol) ++
        (p.globals.toList.filter (kept p)).map (·.symbol), x ∉ p.strings.toList.map (·.symbol) := by
      intro x hx hx'
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx'
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨f, hf, he⟩ := List.mem_map.1 hx
        exact Proof.Lower.str_ne_fun hS hd (List.mem_filter.1 hf).1 he
      · obtain ⟨g, hg, he⟩ := List.mem_map.1 hx
        exact Proof.Lower.str_ne_global hS hd (List.mem_filter.1 hg).1 he
    rw [← List.append_assoc]
    exact List.nodup_append.2 ⟨h0, hl, fun x hx y hy e => hdis x hx (e ▸ hy)⟩
  have hok : ∀ g ∈ (selectWith opt cb (middleAt oa q)).funcs.map (·.name) ++ (selectWith opt cb (middleAt oa q)).globals.map (·.name),
      RefOk g := by
    intro g hg
    have : g ∈ unitRefs o (selectWith opt cb (middleAt oa q)) := by
      unfold unitRefs; exact List.mem_append_left _ hg
    exact plain_of hn hS hu g this
  rw [List.Nodup, List.pairwise_map] at hA ⊢
  exact hA.imp_of_mem fun ha hb hne heq => hne (symLabel_inj (hok _ ha) (hok _ hb) heq)

/-! #### Objects -/

theorem global_init {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {g : GlobalVar} {y : Lc.Global} (h : Lower.global T cs es g = .ok y) :
    y.init = if g.status == .declaration then none else some ((g.init.map (·.flat)).getD #[.zeros y.size]) := by
  unfold Lower.global at h
  obtain ⟨_, -, h⟩ := Proof.Lower.bind_ok h
  obtain ⟨sz, hsz, h⟩ := Proof.Lower.bind_ok h
  obtain ⟨_, -, h⟩ := Proof.Lower.bind_ok h
  cases h; rfl

open Proof.Lower.SliceCheck (rej_append isEmpty_append foldl_empty) in
/-- An object the unit defines passes `Slice.checkGlobal`. -/
theorem slice_global (h : Slice.InSlice p) {g : GlobalVar} (hg : g ∈ p.globals.toList)
    (hd : g.status ≠ .declaration) : (Slice.checkGlobal p.enums g true).rejections.isEmpty = true := by
  have hdf := (Proof.Lower.SliceRefs.check_parts h).1
  unfold Proof.Lower.SliceRefs.defsOf Proof.Lower.SliceRefs.defs₀Of at hdf
  rw [rej_append, isEmpty_append, rej_append, isEmpty_append] at hdf
  have hgs := hdf.1.1
  have := (foldl_empty _ (fun g => if g.status == .declaration then #[] else
      (Slice.checkGlobal p.enums g true).rejections ++ (Slice.checkGlobalEnumStr p.composites p.enums g).rejections)
    (fun acc g => by split <;> simp [rej_append]) _ _ hgs).2 g hg
  have hd' : (g.status == .declaration) = false := by
    revert hd; cases g.status <;> decide
  simp only [hd', Bool.false_eq_true, ↓reduceIte, isEmpty_append] at this
  exact this.1

open Proof.Lower.SliceCheck (rej_append isEmpty_append) in
/-- An object of the slice has an alignment of at most 16. -/
theorem slice_align_le {es : Array LeanCFrontend.Ast.EnumInfo} {g : GlobalVar} {fl : Bool} (h : (Slice.checkGlobal es g fl).rejections.isEmpty = true) :
    g.align ≤ 16 := by
  unfold Slice.checkGlobal at h
  simp only [rej_append, isEmpty_append] at h
  have h2 := h.1.1.1.1.1.1.2
  unfold Slice.checkAlign at h2
  simp only [] at h2
  generalize (if C.hasVolatile g.type = true then Slice.QualType.unVol g.type else g.type) = q at h2
  cases ho : Slice.QualType.object? es q with
  | none =>
    rw [ho] at h2
    simp only at h2
    split at h2
    · -- A pointer of `sliceP?` alone, at its type's alignment.
      split at h2
      · next t hsp hc =>
        rw [beq_iff_eq.1 hc]
        cases t with
        | int k =>
          cases k <;> first | decide |
            (rename_i w; show (Target.x86_64_linux.intLayout (.bits _ w)).size ≤ 16
             simp only [Target.x86_64_linux]; (repeat' split) <;> decide)
        | flt k => cases k <;> decide
        | _ => simp [Slice.Ty.size]
      · exact nomatch h2
    cases fl
    · simp only at h2
      split at h2
      · omega
      · exact nomatch h2
    · simp only at h2
      split at h2
      · split at h2
        · next k _ hc => rw [beq_iff_eq.1 hc]; cases k <;> decide
        · exact nomatch h2
      · split at h2
        · omega
        · exact nomatch h2
  | some tn =>
    obtain ⟨t, n⟩ := tn
    rw [ho] at h2
    simp only at h2
    split at h2
    · next hc =>
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with hc | ⟨-, hc⟩
      · rw [hc]
        cases t with
        | int k =>
          cases k <;> first | decide |
            (rename_i w; show (Target.x86_64_linux.intLayout (.bits _ w)).size ≤ 16
             simp only [Target.x86_64_linux]; (repeat' split) <;> decide)
        | ptr => simp [Slice.Ty.size]
        | comp => simp [Slice.Ty.size]
        | fn => simp [Slice.Ty.size]
        | void => simp [Slice.Ty.size]
        | arr => simp [Slice.Ty.size]
        | flt k => cases k <;> decide
        | vla => simp [Slice.Ty.size]
      · omega
    · exact nomatch h2

theorem itemLen_size : ∀ d : DataItem, DataItem.size d = Bounds.itemLen d
  | .zeros _ | .int _ _ | .float32 _ | .float64 _ | .float80 _ | .float128 _ | .addr _ _ | .labelAddr _ _ => rfl

/-- The objects of the selected unit that it defines: lowered from object
definitions of the source, with their initialisers, or a string literal's
(`Lower.strGlobal`), with its code units. -/
theorem mglobal_src (hu : Lower.unit Target.x86_64_linux p true = .ok q) {y : Lc.Global}
    (hy : y ∈ (selectWith opt cb (middleAt oa q)).globals) {items : Array DataItem} (hi : y.init = some items) :
    (∃ g ∈ p.globals.toList, kept p g = true ∧ Lower.global Target.x86_64_linux p.composites p.enums g = .ok y ∧
      g.status ≠ .declaration ∧ items = (g.init.map (·.flat)).getD #[.zeros y.size]) ∨
    ∃ d ∈ p.strings.toList, y = Lower.strGlobal Target.x86_64_linux d ∧
      items = d.units.map (DataItem.int (C.unitSize Target.x86_64_linux d.elem) ·) := by
  rw [(select_middleAt oa q).1] at hy
  rcases global_of_mem hu hy with ⟨g, hg, hk, hgy⟩ | ⟨d, hd, rfl⟩
  rotate_left
  · refine .inr ⟨d, hd, rfl, ?_⟩
    simp only [Lower.strGlobal, Option.some.injEq] at hi
    exact hi.symm
  refine .inl ?_
  have he := global_init hgy
  rw [hi] at he
  split at he
  · cases he
  · next hd =>
    refine ⟨g, hg, hk, hgy, fun h => by rw [h] at hd; exact absurd rfl hd, ?_⟩
    cases he; rfl

/-- The alignment of an integer type of the target is a power of two of
at most `2 ^ 16` bytes. -/
theorem intAlign_pow (k : IntKind) : ∃ e, (Target.x86_64_linux.intLayout k).align = 2 ^ e ∧ e ≤ 16 := by
  cases k <;> simp only [Target.x86_64_linux] <;> (repeat' split) <;>
    first | exact ⟨0, rfl, by decide⟩ | exact ⟨1, rfl, by decide⟩ | exact ⟨2, rfl, by decide⟩ | exact ⟨3, rfl, by decide⟩ | exact ⟨4, rfl, by decide⟩

/-- A string literal's object (`Lower.strGlobal`) is within `NamesOk.align`:
its alignment is its element type's, and it has fewer than `2 ^ 32` code
units of at most 4 bytes (`Slice.stringsOk`). -/
theorem lit_align (hS : Slice.stringsOk p = true) {d : StringData} (hd : d ∈ p.strings.toList) :
    (∃ k, (Lower.strGlobal Target.x86_64_linux d).align = 2 ^ k ∧ k ≤ 16) ∧
      (Lower.strGlobal Target.x86_64_linux d).size < 2 ^ 63 ∧
      ((d.units.map (DataItem.int (C.unitSize Target.x86_64_linux d.elem) ·)).toList.map DataItem.size).sum
        < 2 ^ 63 := by
  have hn : d.units.size < 2 ^ 32 := by
    have := Slice.litOk_of_stringsOk hS hd
    simp only [Slice.litOk, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.2
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hd
  have hk := Slice.strOk_of_stringsOk hS hi
  simp only [Slice.strOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hk
  have hw : C.unitSize Target.x86_64_linux d.elem ≤ 4 := by
    unfold C.unitSize; rcases hk.1.2 with (h | h) | h <;> omega
  have hsum : ((d.units.map (DataItem.int (C.unitSize Target.x86_64_linux d.elem) ·)).toList.map DataItem.size).sum
      = d.units.size * C.unitSize Target.x86_64_linux d.elem := by
    rw [Array.toList_map, List.map_map]
    simp only [Function.comp_def, DataItem.size]
    have key : ∀ (l : List Nat) (w : Nat), (l.map fun _ => w).sum = l.length * w := by
      intro l w; induction l with
      | nil => simp
      | cons _ _ ih => simp [ih, Nat.succ_mul, Nat.add_comm]
    rw [key, Array.length_toList]
  refine ⟨intAlign_pow d.elem, ?_, ?_⟩
  · show d.units.size * C.unitSize Target.x86_64_linux d.elem < 2 ^ 63
    have := Nat.mul_le_mul_left d.units.size hw
    omega
  · rw [hsum]
    have := Nat.mul_le_mul_left d.units.size hw
    omega

/-- **`NamesOk.align`.** -/
theorem align_of (hs : Slice.InSlice p) (hb : Bounds p) (ht : Typed p)
    (hu : Lower.unit Target.x86_64_linux p true = .ok q) :
    ∀ g ∈ (selectWith opt cb (middleAt oa q)).globals, ∀ items, g.init = some items → (∃ k, g.align = 2 ^ k ∧ k ≤ 16) ∧
      g.size < 2 ^ 63 ∧ (items.toList.map DataItem.size).sum < 2 ^ 63 := by
  intro y hy items hi
  rcases mglobal_src hu hy hi with ⟨g, hg, hk, hgy, hd, hit⟩ | ⟨d, hd, rfl, rfl⟩
  rotate_left
  · exact lit_align hs.strings hd
  obtain ⟨-, hsz, hal, -⟩ := global_ok hgy
  have hpow := bounds_aligns hb
  simp only [Bounds.alignPow2, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpow
  have hp := (hpow g hg).2
  have hle := slice_align_le (slice_global hs hg hd)
  obtain ⟨hb1, hb2⟩ := bounds_glob hb hg hk
  have hys := hb1 _ hsz
  refine ⟨⟨Nat.log2 g.align, by rw [hal, hp], ?_⟩, by omega, ?_⟩
  · have := Nat.lt_two_pow_self (n := Nat.log2 g.align)
    rw [hp] at this; omega
  · rw [hit]
    cases hgi : g.init with
    | none => simp [DataItem.size]; omega
    | some i =>
      have := hb2 i hgi
      simp only [Option.map_some, Option.getD_some]
      rw [List.map_congr_left (fun d _ => itemLen_size d)]
      omega

/-- The first of a lowered unit's objects named as one of its string
literals is internal: no object of the source has the literal's symbol,
and every literal's object is internal. -/
theorem lit_find (hS : Slice.stringsOk p = true) (hu : Lower.unit Target.x86_64_linux p true = .ok q)
    {d : StringData} (hd : d ∈ p.strings.toList) :
    ∃ y, q.globals.find? (·.name.name == d.symbol) = some y ∧ y.name.internal = true := by
  cases hf : q.globals.find? (·.name.name == d.symbol) with
  | some y =>
    refine ⟨y, rfl, ?_⟩
    have hy := List.mem_of_find?_eq_some hf
    have he := List.find?_some hf
    rcases global_of_mem hu hy with ⟨g, hg, -, hgy⟩ | ⟨d', -, rfl⟩
    · rw [(global_ok hgy).1] at he
      exact absurd (beq_iff_eq.1 (by simpa [Lower.refOf] using he))
        (Proof.Lower.str_ne_global hS hd hg)
    · rfl
  | none =>
    obtain ⟨gs, -, hgs⟩ := unit_globals hu
    have hy : Lower.strGlobal Target.x86_64_linux d ∈ q.globals := by
      rw [hgs]; exact List.mem_append_right _ (List.mem_map.2 ⟨d, hd, rfl⟩)
    exact absurd (by rw [Proof.Lower.strGlobal_name]; exact beq_self_eq_true _)
      (List.find?_eq_none.1 hf _ hy)

/-- A string literal of a unit whose literals are `stringsOk` resolves, as
an initialiser's name, to the unit's internal object of the literal
(`refInternal`). -/
theorem refInternal_lit (hS : Slice.stringsOk p = true) (hu : Lower.unit Target.x86_64_linux p true = .ok q)
    {d : StringData} (hd : d ∈ p.strings.toList) :
    refInternal (selectWith opt cb (middleAt oa q)) d.symbol = true := by
  obtain ⟨y, hf, hi⟩ := lit_find hS hu hd
  unfold refInternal
  rw [(select_middleAt oa q).1, hf]
  exact hi

/-- **A reference to a block-scope static object resolves internal**
(`refInternal`): every global of the unit with its name is its lowering,
of no linkage, since no other object and no literal has its symbol. -/
theorem refInternal_static (hn : Names p) (hS : Slice.stringsOk p = true)
    (hu : Lower.unit Target.x86_64_linux p true = .ok q) {g1 : GlobalVar} (hg1 : g1 ∈ p.globals.toList)
    (hb : Names.blockStatic g1 = true) : refInternal (selectWith opt cb (middleAt oa q)) g1.symbol = true := by
  obtain ⟨hl, hst, -⟩ := blockStatic_spec hb
  have hk : kept p g1 = true := by unfold kept; rw [hst]; rfl
  obtain ⟨y1, hy1, hgy1⟩ := mem_of_global hu hg1 hk
  have hall : ∀ y ∈ q.globals, y.name.name = g1.symbol → y.name.internal = true := by
    intro y hy he
    rcases global_of_mem hu hy with ⟨g', hg', -, hgy'⟩ | ⟨d, hd, rfl⟩
    · rw [(global_ok hgy').1] at he ⊢
      have e := static_unique hn hg' hg1 he
      subst e
      rw [hl]; rfl
    · rw [Proof.Lower.strGlobal_name] at he
      exact absurd he.symm (Proof.Lower.str_ne_global hS hd hg1)
  unfold refInternal
  rw [(select_middleAt oa q).1]
  cases hf : q.globals.find? (·.name.name == g1.symbol) with
  | some y =>
    have hp := List.find?_some hf
    exact hall y (List.mem_of_find?_eq_some hf) (beq_iff_eq.1 hp)
  | none =>
    exfalso
    have := List.find?_eq_none.1 hf y1 hy1
    rw [(global_ok hgy1).1] at this
    exact this (beq_self_eq_true _)

/-- **`NamesOk'.dataNames`.** -/
theorem dataNames_of (hn : Names p) (hS : Slice.stringsOk p = true) (hu : Lower.unit Target.x86_64_linux p true = .ok q) :
    ∀ g ∈ (selectWith opt cb (middleAt oa q)).globals, ∀ items, g.init = some items → ∀ s off,
      DataItem.addr s off ∈ items.toList → RefOk ⟨s, refInternal (selectWith opt cb (middleAt oa q)) s⟩ := by
  intro y hy items hi s off hs
  rcases mglobal_src hu hy hi with ⟨g, hg, hk, -, hd, hit⟩ | ⟨d, -, -, rfl⟩
  rotate_left
  · simp at hs
  rw [hit] at hs
  cases hgi : g.init with
  | none => rw [hgi] at hs; simp at hs
  | some i =>
    rw [hgi] at hs
    simp only [Option.map_some, Option.getD_some] at hs
    cases hl : Names.isLit p s
    · have hd' : (g.status == .declaration) = false := by revert hd; cases g.status <;> decide
      have hm : (s, g.loc) ∈ Names.names p := by
        refine List.mem_append_left _ (List.mem_flatMap.2 ⟨g, mem_keptGlobals hg hk, List.mem_cons_of_mem _ ?_⟩)
        refine List.mem_map.2 ⟨s, List.mem_filter.2 ⟨?_, by simp [hl]⟩, rfl⟩
        unfold Names.initSyms
        rw [hd', hgi]
        exact List.mem_filterMap.2 ⟨_, hs, rfl⟩
      rcases symOk_cases ((names_sound hn).1 _ hm) with h | ⟨g1, hg1, hb, rfl⟩
      · exact .inl h
      · exact .inr (.inr ⟨refInternal_static hn hS hu hg1 hb, (blockStatic_spec hb).2.2⟩)
    · obtain ⟨j, hj, he⟩ : ∃ (j : Nat) (hj : j < p.strings.size), p.strings[j].symbol = s := by
        simpa [Names.isLit] using hl
      have hd := Array.getElem_mem_toList (xs := p.strings) hj
      subst he
      exact .inr (.inl ⟨refInternal_lit hS hu hd, litName_spec (litName_of_stringsOk hS hd)⟩)

/-- A literal's name (`LitName`, `.str.owner.N`) is not the reserved name. -/
theorem litName_not_reserved {s : String} (h : LitName s) : s ∉ VerifiedAsm.Check.reservedNames := by
  obtain ⟨r, hcs, -⟩ := h
  intro hm
  simp only [VerifiedAsm.Check.reservedNames, List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have h2 : "_GLOBAL_OFFSET_TABLE_".toList.head? = some '_' := by decide
  rw [hcs] at h2
  cases h2

/-- A block-scope static's name (`StaticName`) has a `.`, so it is not
reserved. -/
theorem staticName_not_reserved {s : String} (h : StaticName s) : s ∉ VerifiedAsm.Check.reservedNames := by
  obtain ⟨n, r, hs, -⟩ := h
  intro hm
  simp only [VerifiedAsm.Check.reservedNames, List.mem_singleton] at hm
  subst hm
  have : '.' ∈ "_GLOBAL_OFFSET_TABLE_".toList := by rw [hs]; simp
  revert this; decide

/-- **`NamesOk.dataRefs`.** -/
theorem dataRefs_of (hn : Names p) (hS : Slice.stringsOk p = true) (hu : Lower.unit Target.x86_64_linux p true = .ok q) :
    ∀ g ∈ (selectWith opt cb (middleAt oa q)).globals, ∀ items, g.init = some items → ∀ s off,
      DataItem.addr s off ∈ items.toList → s ∉ VerifiedAsm.Check.reservedNames :=
  fun g hg items hi s off hs => by
    rcases dataNames_of hn hS hu g hg items hi s off hs with h | ⟨-, h⟩ | ⟨-, h⟩
    · exact h.2.1
    · exact litName_not_reserved h
    · exact staticName_not_reserved h

/-! #### References -/

/-- A type of the slice's signatures (`Typed.sliceSig`) has a signature. -/
theorem sliceSig_sig {es : Array LeanCFrontend.Ast.EnumInfo} {f : FunType} {vo : Bool} (h : Typed.sliceSig es f true vo = true) :
    ∃ sig, Lower.sigOf? es Target.x86_64_linux f true = some sig := by
  obtain ⟨r, ps, v, pr⟩ := f
  obtain ⟨sig, hs⟩ := Proof.Lower.sigOf?_okAt (f := .mk r ps false true) (fl := true) (vo := vo) (by
    simpa [Typed.funTypeOk, Typed.sliceSig, FunType.prototyped, FunType.params, FunType.ret, FunType.variadic] using h)
  exact ⟨sig, hs⟩

theorem find_mem {α : Type} {l : List α} {P : α → Bool} {a : α} (h : l.find? P = some a) : a ∈ l ∧ P a = true :=
  ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

/-- **Every symbol the source's definitions name is one of the selected
unit's**, by its linkage (`SymGood`): the first object of that symbol, or
else its function, defined or a used declaration (of a signature, by
`Typed.usedDeclsOk`); and the internal object of each of the unit's
string literals (`P.strings`) is one of its globals. -/
theorem refs_of (ht : Typed p) (hu : Lower.unit Target.x86_64_linux p true = .ok q) :
    ∀ g, SymGood p (C.usedSyms p) g → g ∈ unitRefs o (selectWith opt cb (middleAt oa q)) := by
  rintro _ (⟨s, ln, rfl, hl, hs⟩ | ⟨d, hd, rfl⟩)
  rotate_left
  · obtain ⟨gs, -, hgs⟩ := unit_globals hu
    unfold unitRefs
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨Lower.strGlobal Target.x86_64_linux d, ?_, rfl⟩))
    rw [(select_middleAt oa q).1, hgs]
    exact List.mem_append_right _ (List.mem_map.2 ⟨d, hd, rfl⟩)
  unfold C.declLinkage at hl
  unfold unitRefs
  cases hfg : p.globals.toList.find? (·.symbol == s) with
  | some g0 =>
    rw [hfg] at hl; cases hl
    obtain ⟨hg0, he⟩ := find_mem hfg
    have he : g0.symbol = s := beq_iff_eq.1 he
    subst he
    have hk : kept p g0 = true := by simp [kept, hs]
    obtain ⟨y, hy, hgy⟩ := mem_of_global hu hg0 hk
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨y, ?_, (global_ok hgy).1⟩))
    rw [(select_middleAt oa q).1]; exact hy
  | none =>
    rw [hfg] at hl
    obtain ⟨fd, hfind, he'⟩ := Option.map_eq_some_iff.1 hl
    subst he'
    obtain ⟨hfd, he⟩ := find_mem hfind
    have he : fd.symbol = s := beq_iff_eq.1 he
    subst he
    cases hb : fd.body with
    | some b =>
      obtain ⟨fn, hfn, hfb⟩ := funcsOf_mem_left (unit_funcs hu) fd hfd b hb
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨Select.selFunc opt cb (postFunc oa q fn), ?_, ?_⟩))
      · rw [(select_middleAt oa q).2.2]; exact List.mem_map.2 ⟨fn, hfn, rfl⟩
      · exact (selFunc_post oa q fn).1.trans (func_name hfb)
    | none =>
      have hud := ht.usedDecls
      simp only [Typed.usedDeclsOk, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hud
      have hsl : Typed.sliceSig p.enums fd.type true true = true := by
        rcases hud fd hfd with (h | h) | h
        · rw [hb] at h; cases h
        · rw [List.contains_iff_mem.2 hs] at h; cases h
        · exact h
      obtain ⟨sig, hsig⟩ := sliceSig_sig hsl
      refine List.mem_append_right _ (List.mem_map.2 ⟨{ name := Lower.refOf fd.symbol fd.linkage, sig, variadic := Lower.declVariadic fd.type }, ?_, rfl⟩)
      rw [(select_middleAt oa q).2.1, Proof.Lower.unit_decls hu]
      refine List.mem_filterMap.2 ⟨fd, hfd, ?_⟩
      simp [hb, hs, hsig]

/-! #### `unitChecks` -/

theorem sig_params_length {es : Array LeanCFrontend.Ast.EnumInfo} {f : FunType} {fl : Bool} {sig : Sig} (h : Lower.sigOf? es Target.x86_64_linux f fl = some sig) :
    sig.params.length = f.params.length :=
  mapM_some_length (Proof.Lower.sigOf?_params h)

/-- The parameters of a function the unit keeps are of the slice's
signatures (`Typed.funTypeOk` or `Typed.defRetMemOk` of a definition,
`Typed.sliceSig` of a used declaration, with the floats slice). -/
theorem params_ok (ht : Typed p) {f : FunctionDecl} (hf : f ∈ p.functions.toList)
    (hk : f.body.isSome = true ∨ f.symbol ∈ C.usedSyms p) :
    ∀ q ∈ (funTy f).params, (Slice.QualType.sliceAt? p.enums true q).isSome = true ∨ (Slice.QualType.flt? q).isSome = true := by
  cases hb : f.body with
  | some b =>
    rw [funTy_some hb]
    have htf := Proof.Lower.typed_func' ht hf hb
    simp only [Typed.func, Bool.and_eq_true] at htf
    rcases Bool.or_eq_true_iff.1 htf.1.1.1.1.1.2.1 with hfo | hfo
    · simp only [Typed.funTypeOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hfo
      exact fun q hq => (hfo.1.2 q hq).imp_left Proof.Lower.sigTyOk_sliceAt
    · simp only [Typed.defRetMemOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hfo
      exact fun q hq => (hfo.2 q hq).imp_left Proof.Lower.sigTyOk_sliceAt
  | none =>
    rw [funTy_none hb]
    have hu : f.symbol ∈ C.usedSyms p := by
      rcases hk with hk | hk
      · rw [hb] at hk; cases hk
      · exact hk
    have hud := ht.usedDecls
    simp only [Typed.usedDeclsOk, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hud
    have hsl : Typed.sliceSig p.enums f.type true true = true := by
      rcases hud f hf with (h | h) | h
      · rw [hb] at h; cases h
      · rw [List.contains_iff_mem.2 hu] at h; cases h
      · exact h
    simp only [Typed.sliceSig, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hsl
    exact fun q hq => (hsl.1 q hq).imp_left Proof.Lower.sigTyOk_sliceAt

/-- The result of a function the unit defines or uses is of the slice
(`Typed.funTypeOk`, `Typed.defRetMemOk`: returned in memory, so of
structure type; `Typed.sliceSig`), so it holds an enumerated type only of
the slice. -/
theorem ret_ok (ht : Typed p) {f : FunctionDecl} (hf : f ∈ p.functions.toList)
    (hk : f.body.isSome = true ∨ f.symbol ∈ C.usedSyms p) :
    Proof.Common.TopComplete (Frontend.Slice.enumSliceKind? p.enums) (funTy f).ret.ty := by
  cases hb : f.body with
  | some b =>
    rw [funTy_some hb, Frontend.Slice.defType_ret]
    have htf := Proof.Lower.typed_func' ht hf hb
    simp only [Typed.func, Bool.and_eq_true] at htf
    rcases Bool.or_eq_true_iff.1 htf.1.1.1.1.1.2.1 with hfo | hfo
    · simp only [Typed.funTypeOk, Bool.and_eq_true] at hfo
      simpa only [Frontend.Slice.namedType_ret, Frontend.Slice.defType_ret] using
        Proof.Common.topSlice_of_sig hfo.2
    · simp only [Typed.defRetMemOk, Bool.and_eq_true] at hfo
      have hm := hfo.1.1.1
      intro e he
      rw [he] at hm
      simp [C.retInMem] at hm
  | none =>
    rw [funTy_none hb]
    have hu : f.symbol ∈ C.usedSyms p := by
      rcases hk with hk | hk
      · rw [hb] at hk; cases hk
      · exact hk
    have hud := ht.usedDecls
    simp only [Typed.usedDeclsOk, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hud
    have hsl : Typed.sliceSig p.enums f.type true true = true := by
      rcases hud f hf with (h | h) | h
      · rw [hb] at h; cases h
      · rw [List.contains_iff_mem.2 hu] at h; cases h
      · exact h
    simp only [Typed.sliceSig, Bool.and_eq_true] at hsl
    exact Proof.Common.topSlice_of_sig hsl.2

/-- A function the unit defines or uses has a signature whose enumerated
parameters and result are of the slice (`params_ok`, `ret_ok`). -/
theorem sigComplete_of (ht : Typed p) {f : FunctionDecl} (hf : f ∈ p.functions.toList)
    (hk : f.body.isSome = true ∨ f.symbol ∈ C.usedSyms p) :
    Proof.Common.SigComplete (Frontend.Slice.enumSliceKind? p.enums) (funTy f) :=
  ⟨ret_ok ht hf hk, fun q hq => Proof.Common.topSlice_of_sliceAt (params_ok ht hf hk q hq)⟩

/-- **`unitChecks`: every function's parameters fit the banks**
(`regsFit`): at most 22 of class INTEGER and eight of class SSE, counted
apart, as `Bounds` bounds them. -/
theorem funcsFit_of (hq : lower p = .ok q) :
    ∀ f ∈ (selectWith opt cb (middleAt oa q)).funcs, regsFit f.pflt = true := by
  obtain ⟨-, hb, -, ht, hu⟩ := src_of_lower hq
  intro f hf
  obtain ⟨fd, hfd, b, hbd, fn, hfn, hfb, rfl, -⟩ := mfunc_src hu hf
  have hk : fd.body.isSome = true ∨ fd.symbol ∈ C.usedSyms p := .inl (by simp [hbd])
  cases hm : C.retInMem Target.x86_64_linux p.composites p.enums fd.type.ret.ty
  · have hsig := (Proof.Lower.func_inv hfb hm).2.1
    rw [← funTy_some hbd] at hsig
    simpa [Mx.Func.pflt, Select.selFunc] using bounds_fun hb hfd hk (params_ok ht hfd hk) hsig
  · -- A result returned in memory (`Lower.funcMem`): its address is a
    -- first INTEGER parameter (`Lower.entryType`), which `Bounds` counts.
    rw [Proof.Lower.func_eq_mem hm] at hfb
    obtain ⟨-, -, sig, -, -, -, hsig, -, -, hfs, -⟩ := Proof.Lower.funcMem_inv hfb
    have hbm := bounds_mem hb hfd hbd hm
    have hq := params_ok ht hfd hk
    rw [funTy_some hbd] at hq
    simp only [Lower.entryType] at hsig
    rw [ite_eq_left (by exact hm)] at hsig
    generalize Slice.defType fd b = dt at hsig hbm hq
    obtain ⟨r, ps, v, pp⟩ := dt
    simp only [FunType.params] at hsig hbm hq
    have hc := sigOf?_classes' (f := .mk _ (.mk (.pointer fd.type.ret) {} none :: ps) v pp) (vo := true)
      (fun q hq' => by
        rcases List.mem_cons.1 hq' with rfl | hq'
        · exact .inr ⟨_, rfl⟩
        · exact .inl (hq q hq')) hsig
    have hcc := count_classes (.mk (.pointer fd.type.ret) {} none :: ps)
    have hp0 : Slice.sseTy (.mk (.pointer fd.type.ret) {} none) = false := by
      simp [Slice.sseTy, Slice.QualType.flt?]
    have hi : Slice.intCount (.mk (.pointer fd.type.ret) {} none :: ps) = Slice.intCount ps + 1 := by
      simp [Slice.intCount, hp0]
    have hs : Slice.sseCount (.mk (.pointer fd.type.ret) {} none :: ps) = Slice.sseCount ps := by
      simp [Slice.sseCount, hp0]
    have hr : regsFit (fn.sig.params.map Sty.isFlt) = true := by
      rw [hfs, hc]
      exact regsFit_of_counts (by simp only [FunType.params]; rw [hcc.1, hi]; omega)
        (by simp only [FunType.params]; rw [hcc.2, hs]; omega)
    simpa [Mx.Func.pflt, Select.selFunc] using hr

/-- **`unitChecks`: every declaration's parameters fit the banks.** -/
theorem declsFit_of (hq : lower p = .ok q) :
    ∀ d ∈ (selectWith opt cb (middleAt oa q)).decls, regsFit (d.sig.params.map Sty.isFlt) = true := by
  obtain ⟨-, hb, -, ht, hu⟩ := src_of_lower hq
  intro d hd
  rw [(select_middleAt oa q).2.1] at hd
  obtain ⟨f, hf, hfb, hc, hsig, -⟩ := decl_of_mem hu hd
  rw [← funTy_none hfb] at hsig
  have hk : f.body.isSome = true ∨ f.symbol ∈ C.usedSyms p := .inr (List.contains_iff_mem.1 hc)
  exact bounds_fun hb hf hk (params_ok ht hf hk) hsig

/-- **`unitChecks`: every object's alignment is a power of two.** -/
theorem globalAlignOk_of (hq : lower p = .ok q) : ∀ g ∈ (selectWith opt cb (middleAt oa q)).globals, globalAlignOk g = true := by
  obtain ⟨-, hb, -, -, hu⟩ := src_of_lower hq
  intro y hy
  rw [(select_middleAt oa q).1] at hy
  rcases global_of_mem hu hy with ⟨g, hg, -, hgy⟩ | ⟨d, -, rfl⟩
  rotate_left
  · obtain ⟨e, he, -⟩ := intAlign_pow d.elem
    simp only [globalAlignOk, Lower.strGlobal, he, Nat.log2_two_pow, beq_self_eq_true, Bool.and_true,
      Bool.or_eq_true, decide_eq_true_eq]
    exact .inr (Nat.two_pow_pos e)
  have hpow := bounds_aligns hb
  simp only [Bounds.alignPow2, List.all_eq_true, Bool.and_eq_true] at hpow
  have := hpow g hg
  unfold globalAlignOk
  rw [(global_ok hgy).2.2.1]
  simp [this.1, this.2]

/-- A function `d` is the first of its symbol, and no object has it
(`Names`'s distinctness): its symbol's linkage is `d`'s. -/
theorem declLinkage_fun (hn : Names p) {s : String} {d : FunctionDecl}
    (hd : p.functions.toList.find? (·.symbol == s) = some d) : C.declLinkage p s = some d.linkage := by
  unfold C.declLinkage
  obtain ⟨hdm, hds⟩ := find_mem hd
  have hds : d.symbol = s := beq_iff_eq.1 hds
  cases hfg : p.globals.toList.find? (·.symbol == s) with
  | none => simp [hd]
  | some g =>
    exfalso
    obtain ⟨hgm, hgs⟩ := find_mem hfg
    have hgs : g.symbol = s := beq_iff_eq.1 hgs
    have hnd := (names_sound hn).2
    unfold Names.allSyms at hnd
    exact (List.nodup_append.1 hnd).2.2 _ (List.mem_map.2 ⟨g, hgm, hgs⟩) _ (List.mem_map.2 ⟨d, hdm, hds⟩) rfl

/-- What a selected call (`MCall`) calls: a function `d` of the unit,
used by it, by its reference, whose signature (at `funTy`: a
definition's at the type it is entered at) is the call's or, for a
variadic type, a prefix of it with the same result; the call's
classes fit the banks (`regsFit`: `Bounds` for a non-variadic type,
`Typed.callArity` for a variadic one), and its widths and classes are
its signature's. -/
theorem call_facts (hq : lower p = .ok q) {f : SymRef} {rs : List Mx.Arg} {ret : Option (Bits × Bool × Option Mx.VReg)}
    (h : MCall p (C.usedSyms p) (.call f rs ret)) :
    ∃ d ∈ p.functions.toList, ∃ dsig sig, f = Lower.refOf d.symbol d.linkage ∧ d.symbol ∈ C.usedSyms p ∧
      Lower.sigOf? p.enums Target.x86_64_linux (funTy d) true = some dsig ∧ dsig.params <+: sig.params ∧ dsig.ret = sig.ret ∧
      (d.type.variadic = false → dsig = sig) ∧ regsFit (sig.params.map Sty.isFlt) = true ∧
      rs.map (·.w) = sig.params.map Mx.width ∧ ret.map (·.1) = sig.ret.map Mx.width ∧
      rs.map (·.flt) = sig.params.map Sty.isFlt ∧ ret.map (·.2.1) = sig.ret.map Sty.isFlt := by
  obtain ⟨hs, hb, hn, ht, -⟩ := src_of_lower hq
  obtain ⟨s, ln, d, fty, args, sig, rfl, hl, hu, hd, hc, hpr, hsig, har, hw, hr, hfl, hrfl, hft⟩ := h
  obtain ⟨hdm, hds⟩ := find_mem hd
  have hds : d.symbol = s := beq_iff_eq.1 hds
  subst hds
  rw [declLinkage_fun hn hd] at hl
  cases hl
  have hk : d.body.isSome = true ∨ d.symbol ∈ C.usedSyms p := .inr hu
  rcases hpr with ⟨hdp, hpr⟩ | ⟨b, hb', hcomp⟩ | ⟨hbn, hdp, hfp, hfn, hca⟩
  rotate_left 2
  · -- With no argument through a declaration without a prototype
    -- (`T f();`, which `Typed` asks to have no parameter list): both
    -- types are their results alone, so the call's signature is the
    -- declaration's.
    have hdn : d.type.params = [] := by
      have := ht.funcs d hdm
      rw [hbn] at this
      simp only [Bool.or_eq_true, Bool.not_eq_true', hdp, Bool.false_eq_true, or_false, Bool.and_eq_true,
        List.isEmpty_iff] at this
      rcases this with h | h
      · rw [List.contains_iff_mem.2 hu] at h; cases h
      · exact h.1
    have hft' : funTy d = d.type := funTy_none hbn
    rw [Frontend.Slice.callType_noArg hfp hfn hca] at hsig
    have hd₀ : Lower.sigOf? p.enums Target.x86_64_linux (funTy d) true = some sig := by
      have hsc := sigComplete_of ht hdm hk
      rw [hft'] at hsc ⊢
      rw [Proof.Common.sigOf?_retOnly_of_nil _ hdn]
      exact Proof.Common.sigOf?_compatWithin_left _ (Proof.Common.funCompatIn_retOnly hc) rfl rfl
        (Proof.Common.sigComplete_retOnly hsc) hsig
    refine ⟨d, hdm, sig, sig, rfl, hu, hd₀, List.prefix_refl _, rfl, fun _ => rfl, ?_, hw, hr, hfl, hrfl⟩
    exact bounds_fun hb hdm hk (params_ok ht hdm hk) hd₀
  · have hft' : funTy d = d.type := by
      cases hbd : d.body with
      | none => exact funTy_none hbd
      | some b => rw [funTy_some hbd, Frontend.Slice.defType_of_prototyped hdp]
    obtain ⟨s₀, hs₀, hpre, hret, -⟩ := Proof.Common.sigOf?_callType hsig
    have hvar : d.type.variadic = fty.variadic := Proof.Common.funCompatIn_variadic hc hdp hpr
    have hd₀ : Lower.sigOf? p.enums Target.x86_64_linux (funTy d) true = some s₀ := by
      have hsc := sigComplete_of ht hdm hk
      rw [hft'] at hsc ⊢
      exact Proof.Common.sigOf?_compatWithin_left _ hc hpr hdp hsc hs₀
    have hnv : d.type.variadic = false → s₀ = sig := fun hv => by
      rw [Frontend.Slice.callType_of_not_variadic (hvar ▸ hv) hpr, hs₀] at hsig
      exact Option.some.inj hsig
    refine ⟨d, hdm, s₀, sig, rfl, hu, hd₀, hpre, hret, hnv, ?_, hw, hr, hfl, hrfl⟩
    cases hv : d.type.variadic with
    | false =>
      rw [← hnv hv]
      exact bounds_fun hb hdm hk (params_ok ht hdm hk) hd₀
    | true =>
      simp only [Frontend.Typed.callArity, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at har
      have hca := har.1.2.resolve_left (by rw [← hvar, hv]; decide)
      simp only [Frontend.Typed.funTypeOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hft
      rw [sigOf?_classes (fun q hq => (hft.1.2 q hq).imp_left Proof.Lower.sigTyOk_sliceAt) hsig]
      have hcc := count_classes (Frontend.Slice.callType fty args).params
      exact regsFit_of_counts (hcc.1 ▸ hca.1) (hcc.2 ▸ hca.2)
  · have hs' : sigOf? p.enums Target.x86_64_linux (Frontend.Slice.defType d b) true = some sig := by
      rw [Proof.Common.sigOf?_compat _ hcomp (by simp) (by simp)]; exact hsig
    have hd₀ : Lower.sigOf? p.enums Target.x86_64_linux (funTy d) true = some sig := by rw [funTy_some hb']; exact hs'
    refine ⟨d, hdm, sig, sig, rfl, hu, hd₀, List.prefix_refl _, rfl, fun _ => rfl, ?_, hw, hr, hfl, hrfl⟩
    exact bounds_fun hb hdm hk (params_ok ht hdm hk) hd₀

theorem mfunc_named (hu : Lower.unit Target.x86_64_linux p true = .ok q) {d : FunctionDecl} (hd : d ∈ p.functions.toList)
    {b : FunctionBody} (hb : d.body = some b) :
    ((selectWith opt cb (middleAt oa q)).funcs.any (·.name == Lower.refOf d.symbol d.linkage)) = true := by
  obtain ⟨fn, hfn, hfb⟩ := funcsOf_mem_left (unit_funcs hu) d hd b hb
  refine List.any_eq_true.2 ⟨Select.selFunc opt cb (postFunc oa q fn), ?_, ?_⟩
  · rw [(select_middleAt oa q).2.2]; exact List.mem_map.2 ⟨fn, hfn, rfl⟩
  · rw [(selFunc_post oa q fn).1, func_name hfb]; exact beq_self_eq_true _

/-- **`unitChecks`: a selected call of a function without external
linkage calls one the unit defines** (`Slice.checkStaticDecl`). -/
theorem callResolved_of (hq : lower p = .ok q) {i : Mx.Instr} (h : MCall p (C.usedSyms p) i) :
    callResolved (selectWith opt cb (middleAt oa q)) i = true := by
  obtain ⟨hs, -, -, -, hu⟩ := src_of_lower hq
  cases i with
  | call f rs ret =>
    obtain ⟨d, hd, -, sig, rfl, hdu, -⟩ := call_facts hq h
    simp only [callResolved]
    by_cases hl : d.linkage = .external
    · have : (Linkage.external != Linkage.external) = false := by decide
      simp only [Lower.refOf, hl, this, Bool.not_false, Bool.true_or]
    · have hb := Proof.Lower.SliceRefs.linkage_defined hs hd hl hdu
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hb
      rw [mfunc_named hu hd hb, Bool.or_true]
  | _ => rfl

/-- Every scalar type's width is one of its class's (`sseWidthOk`). -/
theorem sseWidthOk_sty (t : Sty) : sseWidthOk t.isFlt (Mx.width t) = true := by
  cases t with
  | flt f => cases f <;> rfl
  | _ => rfl

theorem args_widthOk : ∀ {rs : List Mx.Arg} {ts : List Sty}, rs.map (·.w) = ts.map Mx.width →
    rs.map (·.flt) = ts.map Sty.isFlt → rs.all (fun x => sseWidthOk x.flt x.w) = true
  | [], [], _, _ => rfl
  | r :: rs, t :: ts, h1, h2 => by
    simp only [List.map_cons, List.cons.injEq] at h1 h2
    simp only [List.all_cons, h1.1, h2.1, sseWidthOk_sty, args_widthOk h1.2 h2.2, Bool.and_self]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

theorem args_keys : ∀ {rs : List Mx.Arg} {ts : List Sty}, rs.map (·.w) = ts.map Mx.width →
    rs.map (·.flt) = ts.map Sty.isFlt → rs.map Mx.argKey = ts.map Mx.styKey
  | [], [], _, _ => rfl
  | r :: rs, t :: ts, h1, h2 => by
    simp only [List.map_cons, List.cons.injEq] at h1 h2
    simp only [List.map_cons, Mx.argKey, Mx.styKey, h1.1, h2.1, args_keys h1.2 h2.2]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

/-- **`unitChecks`: a selected call passes at most `maxArgs` (22)
INTEGER and `maxSse` (8) SSE arguments**, counted apart (`Bounds`, for a
call of a non-variadic function; `Typed.callArity` for a variadic one),
of their classes' widths. -/
theorem callArgsOk_of (hq : lower p = .ok q) {i : Mx.Instr} (h : MCall p (C.usedSyms p) i) :
    callArgsOk i = true := by
  cases i with
  | call f rs ret =>
    obtain ⟨d, -, dsig, sig, -, -, -, -, -, -, hfit, hw, hr, hfl, hrfl⟩ := call_facts hq h
    simp only [callArgsOk, intArgs_length, sseArgs_length, hfl, args_widthOk hw hfl]
    have hret : ret.all (fun p => sseWidthOk p.2.1 p.1) = true := by
      cases ret with
      | none => rfl
      | some r =>
        cases hs : sig.ret with
        | none => rw [hs] at hr; cases hr
        | some t =>
          rw [hs] at hr hrfl
          simp only [Option.map_some, Option.some.injEq] at hr hrfl
          simp only [Option.all_some, hr, hrfl, sseWidthOk_sty]
    simpa [regsFit, hret] using hfit
  | callInd _ rs ret =>
    -- A call through a pointer to a function (fn-ptr F2, F3c, F3d): its
    -- arguments and result have the widths and classes of the signature
    -- of its call type, of at most `maxCallArgs` parameters of class
    -- INTEGER and `maxSseArgs` of class SSE (`IndKey`).
    obtain ⟨sig, ⟨fty, args, hsig, hlen, hsse, hft⟩, hw, hr, hfl, hrfl⟩ := h
    simp only [callArgsOk, intArgs_length, sseArgs_length, hfl, args_widthOk hw hfl]
    have hret : ret.all (fun p => sseWidthOk p.2.1 p.1) = true := by
      cases ret with
      | none => rfl
      | some r =>
        cases hs : sig.ret with
        | none => rw [hs] at hr; cases hr
        | some t =>
          rw [hs] at hr hrfl
          simp only [Option.map_some, Option.some.injEq] at hr hrfl
          simp only [Option.all_some, hr, hrfl, sseWidthOk_sty]
    have hfit : regsFit (sig.params.map Sty.isFlt) = true := by
      simp only [Frontend.Typed.funTypeOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hft
      have hc := sigOf?_classes (fun q hq => (hft.1.2 q hq).imp_left Proof.Lower.sigTyOk_sliceAt) hsig
      simp only at hc
      rw [hc]
      have hcc := count_classes (Frontend.Slice.callType fty args).params
      exact regsFit_of_counts (hcc.1 ▸ hlen) (hcc.2 ▸ hsse)
    simpa [regsFit, hret] using hfit
  | _ => rfl

/-- **`unitChecks`: a selected call of a function the unit does not
define calls a declaration of the unit with its widths and classes**
(for a variadic declaration, the call's start with its parameters' and
its result's are the declaration's). -/
theorem callDeclared_of (hq : lower p = .ok q) {i : Mx.Instr} (h : MCall p (C.usedSyms p) i) :
    callDeclared (selectWith opt cb (middleAt oa q)) i = true := by
  obtain ⟨-, -, -, -, hu⟩ := src_of_lower hq
  cases i with
  | call f rs ret =>
    obtain ⟨d, hd, dsig, sig, rfl, hus, hsig, hpre, hret, hnv, -, hw, hr, hfl, hrfl⟩ := call_facts hq h
    simp only [callDeclared]
    cases hb : d.body with
    | some b => rw [mfunc_named hu hd hb]; simp
    | none =>
      have hm : ({ name := Lower.refOf d.symbol d.linkage, sig := dsig, variadic := Lower.declVariadic d.type } : Lc.FuncDecl) ∈
          (selectWith opt cb (middleAt oa q)).decls := by
        rw [(select_middleAt oa q).2.1, Proof.Lower.unit_decls hu]
        refine List.mem_filterMap.2 ⟨d, hd, ?_⟩
        rw [funTy_none hb] at hsig
        simp [hb, hus, hsig]
      have hany : (selectWith opt cb (middleAt oa q)).decls.any (fun d' => d'.name == Lower.refOf d.symbol d.linkage &&
          (if d'.variadic then (d'.sig.params.map Mx.styKey).isPrefixOf (rs.map Mx.argKey)
           else d'.sig.params.map Mx.styKey == rs.map Mx.argKey) &&
          d'.sig.ret.map Mx.styKey == ret.map Mx.retKey) = true := by
        refine List.any_eq_true.2 ⟨_, hm, ?_⟩
        have hkt : ret.map Mx.retKey = sig.ret.map Mx.styKey := by
          cases ret with
          | none => cases hs : sig.ret <;> simp_all
          | some r => cases hs : sig.ret <;> simp_all [Mx.retKey, Mx.styKey]
        rw [args_keys hw hfl, hkt, hret]
        simp only
        cases hvd : Lower.declVariadic d.type with
        | false =>
          have hv : d.type.variadic = false := by
            simp only [Lower.declVariadic, Bool.or_eq_false_iff] at hvd; exact hvd.1
          cases hnv hv; simp
        | true =>
          simp only [beq_self_eq_true, ite_true, Bool.true_and, Bool.and_eq_true]
          exact ⟨List.isPrefixOf_iff_prefix.2 (hpre.map _), trivial⟩
      rw [hany]; simp
  | _ => rfl

end unit

/-! ### Emission's premises -/

section assemble
variable {p : Ast.Program} {q : Lc.Unit} {o oa : Opts} {opt : List Rules.Rule} {cb : Bool}

/-- **`Pre` of the middle end's output of a lowered unit**
(`Opt.pre_middle`, with positive slot sizes from the lowering's
`progExtra`). -/
theorem pre_of_lower (hq : lower p = .ok q) : Proof.Opt.Pre (middle q) := by
  have hl := Proof.Lower.lin_checks_of_lower (src_of_lower hq).1 hq
  have hx := Proof.Ssa.ssa_progExtra (Proof.Opt.progExtra_prune hl.1 hl.2)
  refine Proof.Opt.pre_middle (Proof.Lower.lower_lcOk hq) fun fn hfn d hd => ?_
  simp only [progExtra, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx
  exact ((hx fn hfn).1 d hd).1

/-- **The blocks of a lowered unit's middle-end output after the passes
of any level are `BlockGood`** (docs/design/OPT.md, section 2.1,
*Emission's facts*): every reference of the middle end's output is good
(`refs_middle`), the passes add none (`Opt.refs_middleAt`, from
`Opt.run_refs`) and keep `ProgCommon` (`Opt.pre_middleAt`, from
`Opt.run_pre`), and those give `BlockGood` (`blocksGood_of_refs`). -/
theorem post_good (hq : lower p = .ok q) :
    ∀ fn ∈ (middleAt oa q).funcs, ∀ lb ∈ fn.blocks, BlockGood p fn.sig.ret lb.2 :=
  blocksGood_of_refs (fun k hk => refs_middle hq (Proof.Lower.lower_lcOk hq) k (Proof.Opt.refs_middleAt oa hk))
    (Proof.Opt.pre_middleAt oa (pre_of_lower hq)).prog

/-- **`ShapeExtra` of a lowered unit's middle-end output after the
passes of any level**: its strict form from the lowering
(`Proof.Lower.lin_checks_of_lower`), kept by SSA construction and the
passes (`Opt.middleAt_x64`), as `Main.lin_checks_of_slice`. -/
theorem shapeExtra_post {oa : Opts} (hq : lower p = .ok q) : Backend.X64.Select.ShapeExtra (middleAt oa q) :=
  let h := Proof.Lower.lin_checks_of_lower (src_of_lower hq).1 hq
  (Proof.Opt.middleAt_x64 oa (Proof.Ssa.ssa_shapeExtra (Proof.Opt.shapeExtra_prune h.1))
    (Proof.Ssa.ssa_progExtra (Proof.Opt.progExtra_prune h.1 h.2))).1.toShapeExtra

/-- **`NamesOk'` of the selected unit of a lowered unit**, after the
passes of any level, under a unit tag `TagOk` takes. -/
theorem namesOk'_of (hq : lower p = .ok q) (ht : TagOk o.unitTag) : NamesOk' o (selectWith opt cb (middleAt oa q)) := by
  obtain ⟨hs, hb, hn, hty, hu⟩ := src_of_lower hq
  exact {
    tag := ht
    plain := fun g hg => plain_of hn hs.strings hu g hg
    distinct := distinct_of hn hs.strings hu
    align := align_of hs hb hty hu
    refs := fun f hf lb hlb =>
      have h := select_good (post_good hq) (shapeExtra_post hq) hf lb hlb
      ⟨fun i hi g hg => refs_of hty hu g ((h.1 i hi).1 g hg), fun g hg => refs_of hty hu g (h.2.1 g hg)⟩
    dataRefs := dataRefs_of hn hs.strings hu
    dataNames := dataNames_of hn hs.strings hu }

/-- **`unitChecks`: every variadic function's initial offsets are its
named parameters'** (`vaFixedOk`), from the lowered functions' (`hvf`,
`Main.vaFix_of_lower`): the passes and selection keep the offsets and
the parameters (`postFunc_va`, `postFunc_params`, `Select.selFunc_va`),
whose types are the signature's (`Cfg.FuncOk.sig`). -/
theorem vaFixed_of (hq : lower p = .ok q) (hvf : ∀ fn ∈ q.funcs, ∀ v, fn.va = some v → v = fvaFixed fn.params) :
    ∀ f ∈ (selectWith opt cb (middleAt oa q)).funcs, vaFixedOk f = true := by
  intro f hf
  obtain ⟨fn, hfn, rfl⟩ := mfunc_of hf
  have hok := (Proof.Opt.pre_middleAt oa (pre_of_lower hq)).ok _ (mem_middleAt_of hfn)
  unfold vaFixedOk
  cases hv : (Select.selFunc opt cb (postFunc oa q fn)).va with
  | none => rfl
  | some v =>
    rw [show (Select.selFunc opt cb (postFunc oa q fn)).va = (postFunc oa q fn).va from rfl, postFunc_va] at hv
    simp only [Option.all_some, beq_iff_eq]
    have hrn : (postFunc oa q fn).resParam = none :=
      hok.resVa.resolve_right (by rw [postFunc_va, hv]; exact Option.some_ne_none v)
    have hpt : (postFunc oa q fn).params.map (·.2) = (postFunc oa q fn).paramTys := by
      rw [Cfg.Func.paramTys, hrn, resTys_none, List.nil_append]
    rw [hvf fn hfn v hv, fvaFixed, ← postFunc_params oa q, hpt, hok.sig]
    rfl

/-- **The selected unit of a lowered unit has no dynamic-stack
instruction and no `aloop`** (`Emit.NoDynForms`, the interim condition
of `emit`): selection makes no dynamic-stack instruction (`MCall.not_dyn`),
and an `aloop` only for a bitwise read-modify-write whose destination
is not write-only, which `ShapeExtra` refuses (`shapeExtra_post`,
`MCall.not_loop`). -/
theorem noDynForms_of_lower (hq : lower p = .ok q) : Emit.NoDynForms (selectWith opt cb (middleAt oa q)) :=
  fun _ hf lb hlb i hi => ⟨MCall.not_dyn ((select_good (post_good hq) (shapeExtra_post hq) hf lb hlb).1 i hi).2,
    MCall.not_loop ((select_good (post_good hq) (shapeExtra_post hq) hf lb hlb).1 i hi).2⟩

/-- A function with no dynamic-stack instruction passes `releaseOk`. -/
theorem releaseOk_of_noDyn {f : Mx.Func} (h : ∀ lb ∈ f.blocks, ∀ i ∈ lb.2.body, i.isDyn = false) :
    releaseOk f = true := by
  have : f.releases = false := by
    rw [Mx.Func.releases, List.any_eq_false]
    intro lb hlb
    rw [Bool.not_eq_true, List.any_eq_false]
    intro i hi hr
    have := h lb hlb i hi
    cases i <;> simp_all [Mx.Instr.isRelease, Mx.Instr.isDyn]
  simp [releaseOk, this]

/-- **`unitChecks` of the selected unit of a lowered unit**, after the
passes of any level, given that every directive of its model is
placeable (`Placeable.emitUnit_placeable'`). -/
theorem unitChecks_of_lower (hq : lower p = .ok q) (hvf : ∀ fn ∈ q.funcs, ∀ v, fn.va = some v → v = fvaFixed fn.params)
    {secs : List ObjSection}
    (hd : secs.all (fun s => s.dirs.all dirPlaceable) = true) : unitChecks (selectWith opt cb (middleAt oa q)) secs = true :=
  unitChecks_intro
    (funcsFit_of hq) (vaFixed_of hq hvf)
    (fun f hf lb hlb => ⟨fun i hi => callResolved_of hq ((select_good (post_good hq) (shapeExtra_post hq) hf lb hlb).1 i hi).2,
      (select_good (post_good hq) (shapeExtra_post hq) hf lb hlb).2.2⟩)
    hd
    (fun f hf lb hlb i hi => callArgsOk_of hq ((select_good (post_good hq) (shapeExtra_post hq) hf lb hlb).1 i hi).2)
    (declsFit_of hq)
    (globalAlignOk_of hq)
    (fun f hf lb hlb i hi => callDeclared_of hq ((select_good (post_good hq) (shapeExtra_post hq) hf lb hlb).1 i hi).2)
    (fun f hf => releaseOk_of_noDyn fun lb hlb i hi => (noDynForms_of_lower hq f hf lb hlb i hi).1)

end assemble

/-! ### The allocated unit

Register allocation (`Regalloc.unit`) renames registers only: the
symbols an instruction or terminator names, the unit's references and
its globals are the original's, so `NamesOk'` and `unitChecks` carry
over (`namesOk'_unit`, `Alloc.unitChecks_unit`). -/

theorem addrSyms_rename (σ : Mx.VReg → Mx.VReg) (a : Mx.Addr) : addrSyms (a.rename σ) = addrSyms a := by
  obtain ⟨b, _, _⟩ := a
  cases b <;> rfl

theorem opndSyms_rename (σ : Mx.VReg → Mx.VReg) (x : Mx.Opnd) : opndSyms (x.rename σ) = opndSyms x := by
  cases x <;> simp only [Mx.Opnd.rename, opndSyms, addrSyms_rename]

theorem instrSyms_rename (σ : Mx.VReg → Mx.VReg) (i : Mx.Instr) : instrSyms (i.rename σ) = instrSyms i := by
  cases i <;> simp only [Mx.Instr.rename, instrSyms, opndSyms_rename, addrSyms_rename]

theorem termSyms_rename (σ : Mx.VReg → Mx.VReg) (t : Mx.Term) : termSyms (t.rename σ) = termSyms t := by
  cases t <;> simp only [Mx.Term.rename, termSyms, opndSyms_rename]

theorem unitRefs_unit (o : Opts) (m : Mx.Unit) : unitRefs o (Regalloc.unit m) = unitRefs o m := by
  simp [unitRefs, List.map_map, Function.comp_def]

/-- `refInternal` reads a unit's objects and declarations, and its
functions' names only. -/
theorem refInternal_congr {m m' : Mx.Unit} (hg : m'.globals = m.globals) (hd : m'.decls = m.decls)
    (hf : m'.funcs.map (·.name) = m.funcs.map (·.name)) (n : String) : refInternal m' n = refInternal m n := by
  have e := congrArg (List.find? (fun r : SymRef => r.name == n)) hf
  simp only [List.find?_map] at e
  unfold refInternal
  rw [hg, hd]
  cases m.globals.find? (·.name.name == n) with
  | some g => rfl
  | none =>
    dsimp only
    cases h1 : m'.funcs.find? (fun f => f.name.name == n) <;>
      cases h2 : m.funcs.find? (fun f => f.name.name == n) <;>
      simp only [Function.comp_def, h1, h2, Option.map_some, Option.map_none, Option.some.injEq,
        reduceCtorEq] at e ⊢
    rw [e]

/-- **`NamesOk'` of the allocated unit.** -/
theorem namesOk'_unit {o : Opts} {m : Mx.Unit} (h : NamesOk' o m) : NamesOk' o (Regalloc.unit m) where
  tag := h.tag
  plain := by rw [unitRefs_unit]; exact h.plain
  distinct := by simpa [List.map_map, Function.comp_def] using h.distinct
  align := h.align
  refs := by
    intro f hf lb hlb
    simp only [Alloc.unit_funcs, List.mem_map] at hf
    obtain ⟨f, hf, rfl⟩ := hf
    rw [Regalloc.func_eq] at hlb
    simp only [Mx.Func.rename, List.mem_map] at hlb
    obtain ⟨lb, hlb, rfl⟩ := hlb
    rw [unitRefs_unit]
    refine ⟨fun i hi g hg => ?_, fun g hg => ?_⟩
    · simp only [Mx.Block.rename, List.mem_map] at hi
      obtain ⟨i, hi, rfl⟩ := hi
      rw [instrSyms_rename] at hg
      exact (h.refs f hf lb hlb).1 i hi g hg
    · simp only [Mx.Block.rename] at hg
      rw [termSyms_rename] at hg
      exact (h.refs f hf lb hlb).2 g hg
  dataRefs := h.dataRefs
  dataNames := by
    intro g hg items hi s off hs
    rw [refInternal_congr (m := m) (m' := Regalloc.unit m) (by simp) (by simp)
      (by simp [List.map_map, Function.comp_def])]
    exact h.dataNames g hg items hi s off hs

end VerifiedCC.Proof.Emit
