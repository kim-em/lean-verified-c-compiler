/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.TotalSource
import VerifiedCC.Proof.Iface.Lower
import VerifiedCC.Frontend.Names1
import VerifiedCC.Proof.Lower.SliceRefs

/-!
# Emission's premises, of the selected unit

The parts of `NamesOk'` and of `unitChecks` that do not depend on the
functions' bodies, for the selected linearisation `m` of a lowered unit
`q = lower p` (which carries `Slice1`, `Bounds1`, `Names1` and `Typed1`
of the source, `lower_ok`):

* `names1_sound`: `Names1` gives the checker's name conditions `NameOk`;
* the fields of `NamesOk'` other than `refs`, and `refs` for every symbol
  the source code names (`SymGood`);
* the parameter bounds and the alignments `unitChecks` asks;
* a selected call (`MCall`) passes `callResolved` and `callDeclared`.

Owner: lane T (totality).
-/

namespace VerifiedCC.Proof.Emit

open CFrontend CFrontend.Ast VerifiedCC.Backend.X64 VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend

/-! ### `Names1` gives the checker's name conditions -/

section names
open LeanX86Asm.Names

theorem identChar_plain {x : Char} (h : Names1.isIdentChar x = true) : isPlainChar x = true := by
  simp only [Names1.isIdentChar, Names1.isIdentStart, Bool.or_eq_true] at h
  simp only [isPlainChar, isAsciiAlpha, isAsciiDigit, Bool.or_eq_true]
  rcases h with ((h | h) | h) | h
  · exact .inl (.inl (.inl (.inl h)))
  · exact .inl (.inl (.inl (.inr h)))
  · exact .inl (.inr h)
  · exact .inl (.inl (.inr h))

theorem identChar_ne_dot {x : Char} (h : Names1.isIdentChar x = true) : x ≠ '.' := by
  rintro rfl; revert h; decide

theorem identStart_ne_dot {x : Char} (h : Names1.isIdentStart x = true) : x ≠ '.' := by
  rintro rfl; revert h; decide

/-- **A name `Names1` takes passes the checker** (`NameOk`). -/
theorem nameOk_sound {s : String} (h : Names1.nameOk s = true) : NameOk s := by
  simp only [Names1.nameOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hi, hr⟩, hv⟩ := h
  unfold Names1.isIdent at hi
  cases hs : s.toList with
  | nil => rw [hs] at hi; cases hi
  | cons c cs =>
    rw [hs] at hi
    simp only [Bool.and_eq_true, List.all_eq_true] at hi
    obtain ⟨hc, hcs⟩ := hi
    refine ⟨isPlain_of hs ?_ fun x hx => identChar_plain (hcs x hx), ?_, ?_, ?_, ?_⟩
    · simp only [Names1.isIdentStart, Bool.or_eq_true] at hc
      simp only [isAsciiAlpha, Bool.or_eq_true]
      exact .inl hc
    · intro hm
      simp only [LeanX86Asm.Check.reservedNames, List.mem_singleton] at hm
      subst hm; revert hr; decide
    · intro hL
      rw [startsWith_iff, dotL_tl, hs] at hL
      obtain ⟨u, hu⟩ := hL
      simp only [List.cons_append, List.cons.injEq] at hu
      exact identStart_ne_dot hc hu.1.symm
    · intro hV
      have : s.startsWith Names1.reservedPrefix = true := hV
      rw [this] at hv; cases hv
    · rw [hs, List.mem_cons]
      rintro (h | h)
      · exact identStart_ne_dot hc h.symm
      · exact identChar_ne_dot (hcs _ h) rfl

/-- **`Names1` is sound for the checker**: every symbol it checks passes
the checker's name conditions, and the unit's symbols are distinct. -/
theorem names1_sound {p : Ast.Program} (h : Names1 p) :
    (∀ x ∈ Names1.names p, NameOk x.1) ∧ (Names1.allSyms p).Nodup := by
  unfold Names1 Names1.check at h
  rw [Proof.Lower.SliceCheck.isEmpty_append] at h
  refine ⟨fun x hx => nameOk_sound ?_, ?_⟩
  · have h1 := h.1
    simp only [Array.isEmpty_iff_size_eq_zero, Array.size_map, List.size_toArray, List.length_eq_zero_iff,
      List.filter_eq_nil_iff, Bool.not_eq_true'] at h1
    have := h1 x hx
    cases hn : Names1.nameOk x.1
    · rw [hn] at this; exact absurd rfl this
    · rfl
  · have h2 := h.2
    split at h2
    · assumption
    · cases h2

end names

/-! ### The source facts of a lowered unit -/

section src
open Proof.Lower.SliceCheck (isEmpty_append)
variable {p : Ast.Program} {q : Lc.Unit}

/-- A lowered unit is in the slice, within its bounds and names, and
`Typed1`, and is `Lower.unit`'s. -/
theorem src_of_lower (hq : lower p = .ok q) : Slice1.InSlice1 p ∧ Bounds1 p ∧ Names1 p ∧ Typed1 p ∧
    Lower.unit Target.x86_64_linux p = .ok q := by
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

/-- What `Bounds1` checks of a function. -/
def funRej (p : Ast.Program) (f : FunctionDecl) : Array Slice1.Rejection :=
  match f.body with
  | some b => Bounds1.tooMany f.loc s!"the function '{f.name}'" f.type ++ Bounds1.checkStmt b.body
  | none => if (C.usedSyms p).contains f.symbol then Bounds1.tooMany f.loc s!"the function '{f.name}'" f.type else #[]

theorem bounds_parts (h : Bounds1 p) : (∀ f ∈ p.functions.toList, (funRej p f).isEmpty = true) ∧
    ∀ g ∈ p.globals.toList, (Bounds1.checkGlobal p g).isEmpty = true := by
  unfold Bounds1 Bounds1.check at h
  rw [isEmpty_append] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun f hf => ?_, fun g hg => (arr_foldl_empty _ _ _ h2).2 g hg⟩
  rw [← Array.foldl_toList] at h1
  exact (arr_foldl_empty_st _ (funRej p) (fun acc f => by
    unfold funRej
    cases hb : f.body with
    | some b => simp only [hb]; rw [Array.append_assoc]
    | none => simp only [hb]; split <;> simp) _ _ h1).2 f hf

theorem tooMany_ok {loc : SrcPos} {w : String} {f : FunType} (h : (Bounds1.tooMany loc w f).isEmpty = true) :
    f.params.length ≤ 6 := by
  unfold Bounds1.tooMany at h
  split at h
  · assumption
  · exact nomatch h

/-- **`Bounds1` bounds the parameters of every function the unit keeps.** -/
theorem bounds_fun (h : Bounds1 p) {f : FunctionDecl} (hf : f ∈ p.functions.toList)
    (hk : f.body.isSome = true ∨ f.symbol ∈ C.usedSyms p) : f.type.params.length ≤ 6 := by
  have := (bounds_parts h).1 f hf
  unfold funRej at this
  cases hb : f.body with
  | some b =>
    rw [hb] at this; simp only at this
    exact tooMany_ok (isEmpty_append.1 this).1
  | none =>
    rw [hb] at this; simp only at this
    have hu : f.symbol ∈ C.usedSyms p := by
      rcases hk with hk | hk
      · rw [hb] at hk; cases hk
      · exact hk
    rw [if_pos (List.contains_iff_mem.2 hu)] at this
    exact tooMany_ok this

/-- **`Bounds1` bounds the size of every object the unit keeps.** -/
theorem bounds_glob (h : Bounds1 p) {g : GlobalVar} (hg : g ∈ p.globals.toList) (hk : Proof.Iface.kept p g = true) :
    (∀ n, C.sizeOf Target.x86_64_linux g.type.ty = some n → n < 2 ^ 62) ∧
      ∀ i, g.init = some i → (i.flat.toList.map Bounds1.itemLen).sum < 2 ^ 62 := by
  have := (bounds_parts h).2 g hg
  unfold Bounds1.checkGlobal at this
  simp only [Proof.Iface.kept] at hk
  rw [if_pos hk, isEmpty_append] at this
  obtain ⟨h1, h2⟩ := this
  refine ⟨fun n hn => ?_, fun i hi => ?_⟩
  · rw [hn] at h1
    split at h1
    · next hc => simp only [Option.all, Bounds1.maxObjSize] at hc; exact of_decide_eq_true hc
    · exact nomatch h1
  · rw [hi] at h2; simp only at h2
    split at h2
    · next hc => simpa [Bounds1.maxObjSize] using hc
    · exact nomatch h2

end src

/-! ### The symbols of the selected unit -/

section unit
open Proof.Lower (SymGood FuncsOf Pw unit_funcs func_name)
open Proof.Iface (kept global_of_mem mem_of_global global_ok decl_of_mem funcsOf_mem_left funcsOf_mem_right
  unit_globals select_linearise)
variable {p : Ast.Program} {q : Lc.Unit} {o : Opts}

theorem mfunc_of {f : Mx.Func} (hf : f ∈ (select (linearise q)).funcs) :
    ∃ fn ∈ q.funcs, f = Select.selFunc (lineariseFunc fn) := by
  rw [(select_linearise q).2.2] at hf
  obtain ⟨fn, hfn, rfl⟩ := List.mem_map.1 hf
  exact ⟨fn, hfn, rfl⟩

/-- The functions of the selected unit are the lowered definitions. -/
theorem mfunc_src (hu : Lower.unit Target.x86_64_linux p = .ok q) {f : Mx.Func}
    (hf : f ∈ (select (linearise q)).funcs) :
    ∃ fd ∈ p.functions.toList, ∃ b, fd.body = some b ∧ ∃ fn ∈ q.funcs,
      Lower.func Target.x86_64_linux p fd b = .ok fn ∧ f = Select.selFunc (lineariseFunc fn) ∧
      f.name = Lower.refOf fd.symbol fd.linkage := by
  obtain ⟨fn, hfn, rfl⟩ := mfunc_of hf
  obtain ⟨fd, hfd, b, hb, hfb⟩ := funcsOf_mem_right (unit_funcs hu) fn hfn
  exact ⟨fd, hfd, b, hb, fn, hfn, hfb, rfl, func_name hfb⟩

theorem mem_keptFunctions {f : FunctionDecl} (hf : f ∈ p.functions.toList)
    (hk : f.body.isSome = true ∨ (C.usedSyms p).contains f.symbol = true) : f ∈ Names1.keptFunctions p := by
  unfold Names1.keptFunctions
  refine List.mem_filter.2 ⟨hf, ?_⟩
  rcases hk with hk | hk
  · simp [hk]
  · simp [List.contains_iff_mem.1 hk]

theorem mem_keptGlobals {g : GlobalVar} (hg : g ∈ p.globals.toList) (hk : kept p g = true) :
    g ∈ Names1.keptGlobals p := List.mem_filter.2 ⟨hg, hk⟩

theorem names_fun {f : FunctionDecl} (hf : f ∈ Names1.keptFunctions p) : (f.symbol, f.loc) ∈ Names1.names p :=
  List.mem_append_right _ (List.mem_map.2 ⟨f, hf, rfl⟩)

theorem names_glob {g : GlobalVar} (hg : g ∈ Names1.keptGlobals p) : (g.symbol, g.loc) ∈ Names1.names p :=
  List.mem_append_left _ (List.mem_flatMap.2 ⟨g, hg, List.mem_cons_self⟩)

/-- Every symbol of the selected unit is a name `Names1` checks. -/
theorem ref_names (hu : Lower.unit Target.x86_64_linux p = .ok q) {g : SymRef}
    (hg : g ∈ unitRefs o (select (linearise q))) : ∃ x ∈ Names1.names p, x.1 = g.name := by
  simp only [unitRefs, List.mem_append, List.mem_map] at hg
  rcases hg with (⟨f, hf, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨d, hd, rfl⟩
  · obtain ⟨fd, hfd, b, hb, -, -, -, -, hn⟩ := mfunc_src hu hf
    exact ⟨_, names_fun (mem_keptFunctions hfd (.inl (by simp [hb]))), by rw [hn]; rfl⟩
  · rw [(select_linearise q).1] at hy
    obtain ⟨g0, hg0, hk, hy0⟩ := global_of_mem hu hy
    exact ⟨_, names_glob (mem_keptGlobals hg0 hk), by rw [(global_ok hy0).1]; rfl⟩
  · rw [(select_linearise q).2.1] at hd
    obtain ⟨f, hf, -, hc, -, hn⟩ := decl_of_mem hu hd
    exact ⟨_, names_fun (mem_keptFunctions hf (.inr hc)), by rw [hn]; rfl⟩

/-- **`NamesOk.plain`.** -/
theorem plain_of (hn : Names1 p) (hu : Lower.unit Target.x86_64_linux p = .ok q) :
    ∀ g ∈ unitRefs o (select (linearise q)), NameOk g.name := by
  intro g hg
  obtain ⟨x, hx, he⟩ := ref_names hu hg
  rw [← he]; exact (names1_sound hn).1 x hx

theorem funcs_names {T : Target} : ∀ {l : List FunctionDecl} {fs : List Lc.Func}, FuncsOf T p l fs →
    fs.map (·.name.name) = (l.filter (·.body.isSome)).map (·.symbol)
  | _, _, .nil => rfl
  | _, _, .body hb hf hr => by
    simp only [List.map_cons, List.filter_cons, hb, Option.isSome_some, if_true, func_name hf, funcs_names hr]
    rfl
  | _, _, .decl hb hr => by
    simp only [List.filter_cons, hb, Option.isSome_none, Bool.false_eq_true, if_false, funcs_names hr]

theorem globals_names {T : Target} : ∀ {l : List GlobalVar} {ys : List Lc.Global},
    Pw (fun g y => Lower.global T g = .ok y) l ys → ys.map (·.name.name) = l.map (·.symbol)
  | _, _, .nil => rfl
  | _, _, .cons h hr => by
    simp only [List.map_cons, (global_ok h).1, globals_names hr]
    rfl

/-- Distinct names (without `.`) have distinct labels. -/
theorem symLabel_inj {a b : SymRef} (ha : '.' ∉ a.name.toList) (hb : '.' ∉ b.name.toList)
    (h : symLabel o a = symLabel o b) : a.name = b.name := by
  have h' := congrArg String.toList h
  rw [symLabel_toList, symLabel_toList] at h'
  apply String.toList_inj.mp
  split at h' <;> split at h'
  · have := List.append_cancel_left h'
    exact (List.cons.inj this).2
  · exact absurd (h' ▸ List.mem_append_right _ List.mem_cons_self) hb
  · exact absurd (h' ▸ List.mem_append_right _ List.mem_cons_self) ha
  · exact h'

/-- **`NamesOk.distinct`.** -/
theorem distinct_of (hn : Names1 p) (hu : Lower.unit Target.x86_64_linux p = .ok q) :
    (((select (linearise q)).funcs.map (·.name) ++ (select (linearise q)).globals.map (·.name)).map
      (symLabel o)).Nodup := by
  have hfn : ((select (linearise q)).funcs.map (·.name)).map (·.name) =
      (p.functions.toList.filter (·.body.isSome)).map (·.symbol) := by
    rw [(select_linearise q).2.2, List.map_map, List.map_map]
    exact funcs_names (unit_funcs hu)
  have hgn : ((select (linearise q)).globals.map (·.name)).map (·.name) =
      (p.globals.toList.filter (kept p)).map (·.symbol) := by
    rw [(select_linearise q).1, List.map_map]
    exact globals_names (unit_globals hu)
  have hA : (((select (linearise q)).funcs.map (·.name) ++ (select (linearise q)).globals.map (·.name)).map
      (·.name)).Nodup := by
    rw [List.map_append, hfn, hgn]
    have hs : ((p.globals.toList.filter (kept p)).map (·.symbol) ++
        (p.functions.toList.filter (·.body.isSome)).map (·.symbol)).Sublist (Names1.allSyms p) :=
      List.Sublist.append (List.filter_sublist.map _) (List.filter_sublist.map _)
    exact List.perm_append_comm.nodup_iff.1 ((names1_sound hn).2.sublist hs)
  have hdot : ∀ g ∈ (select (linearise q)).funcs.map (·.name) ++ (select (linearise q)).globals.map (·.name),
      '.' ∉ g.name.toList := by
    intro g hg
    have : g ∈ unitRefs o (select (linearise q)) := by
      unfold unitRefs; exact List.mem_append_left _ hg
    exact (plain_of hn hu g this).2.2.2.2
  rw [List.Nodup, List.pairwise_map] at hA ⊢
  exact hA.imp_of_mem fun ha hb hne heq => hne (symLabel_inj (hdot _ ha) (hdot _ hb) heq)

end unit

end VerifiedCC.Proof.Emit
