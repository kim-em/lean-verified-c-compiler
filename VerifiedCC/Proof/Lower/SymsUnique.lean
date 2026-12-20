/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Syms
import VerifiedCC.Proof.Progress.Unit
import VerifiedCC.Bridge.State
import VerifiedCC.Compile.Ssa

/-!
# The functions' symbols of the middle end's units are distinct

`Bridge.FuncSymsUnique` (a premise of `Bridge.correct`) of the
middle end's output (`Compile.middle`) for the lowerings of linked C units: the function symbols are those
of the C definitions (`funcSyms_lower`), and a symbol with two of them
would have two definitions, against `C.Linked.WF.oneDef`
(`defSyms_nodup`, by counting each symbol's occurrences).

Owner: lane A (with lane C's `Bridge.FuncSymsUnique`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile

/-- The symbols of the function definitions of linked C units, unit by
unit, in order. -/
def defSyms (us : List Program) (n : Nat) : List C.Sym :=
  (us.zipIdx n).flatMap fun (P, u) =>
    (P.functions.toList.filter (·.body.isSome)).map fun f => C.symOf u f.symbol f.linkage

/-- The definitions of `s` in unit `u`. -/
def defCount (s : C.Sym) (u : Nat) (P : Program) : Nat :=
  (P.functions.toList.filter fun f => f.body.isSome && decide (C.symOf u f.symbol f.linkage = s)).length

theorem count_defSyms (s : C.Sym) :
    ∀ (us : List Program) (n : Nat), (defSyms us n).count s = ((us.zipIdx n).map fun (P, u) => defCount s u P).sum
  | [], _ => rfl
  | P :: us, n => by
    have ih := count_defSyms s us (n + 1)
    unfold defSyms at ih ⊢
    rw [List.zipIdx_cons, List.flatMap_cons, List.count_append, ih, List.map_cons, List.sum_cons]
    congr 1
    show _ = defCount s n P
    unfold defCount
    rw [List.count_eq_countP, List.countP_map, List.countP_filter, ← List.countP_eq_length_filter]
    congr 1
    funext f
    simp only [Function.comp_def]
    by_cases h : C.symOf n f.symbol f.linkage = s <;> cases f.body.isSome <;> simp [h]

theorem defCount_other {s : String} {u i : Nat} (P : Program) (h : i ≠ u) : defCount ⟨some u, s⟩ i P = 0 := by
  unfold defCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro f _
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
  intro _ hs
  unfold C.symOf at hs
  split at hs
  · cases hs
  · cases hs; exact h rfl

theorem sum_single {s : String} {u : Nat} :
    ∀ (us : List Program) (n : Nat), ((us.zipIdx n).map fun (P, i) => defCount ⟨some u, s⟩ i P).sum =
      if n ≤ u then ((us[u - n]?).map (defCount ⟨some u, s⟩ u)).getD 0 else 0
  | [], n => by split <;> simp
  | P :: us, n => by
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, sum_single us (n + 1)]
    by_cases hnu : n = u
    · subst hnu; simp [show ¬ n + 1 ≤ n by omega]
    · show defCount _ n P + _ = _
      rw [defCount_other P hnu]
      by_cases hle : n ≤ u
      · have : n + 1 ≤ u := by omega
        have hk : u - n = (u - (n + 1)) + 1 := by omega
        simp [hle, this, hk]
      · have : ¬ n + 1 ≤ u := by omega
        simp [hle, this]

/-- The definitions of `s` in the linked program number its occurrences
in `defSyms`. -/
theorem funDefs_length (L : C.Linked) (s : C.Sym) :
    (L.funDefs s).length = (defSyms L.units 0).count s := by
  have hu : ∀ u P, (((P.functions.toList.filter fun f => decide (C.symOf u f.symbol f.linkage = s)).map (u, ·)).filterMap
      (fun (x : Nat × FunctionDecl) => x.2.body.map fun b => (x.1, x.2, b))).length = defCount s u P := by
    intro u P
    rw [List.length_filterMap_eq_countP, List.countP_map, List.countP_filter, List.countP_eq_length_filter]
    unfold defCount
    congr 1
    apply List.filter_congr
    intro f _
    simp only [Function.comp_def, Option.isSome_map]
  unfold C.Linked.funDefs C.Linked.funDecls
  rw [List.filterMap_flatMap, List.length_flatMap, count_defSyms]
  simp only [hu]
  unfold C.Linked.unitsOf
  rcases s with ⟨_ | u, s⟩
  · simp only [List.map_map]; rfl
  · rw [sum_single]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    cases L.units[u]? <;> simp

theorem mem_syms_of_def {L : C.Linked} {s : C.Sym} (h : s ∈ defSyms L.units 0) : s ∈ L.syms := by
  unfold C.Linked.syms
  rw [Progress.mem_dedup]
  unfold defSyms at h
  obtain ⟨⟨P, u⟩, hm, hs⟩ := List.mem_flatMap.1 h
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hs
  refine List.mem_flatMap.2 ⟨(P, u), hm, ?_⟩
  unfold C.unitSyms
  refine List.mem_append_right _ (List.mem_map.2 ⟨f, ?_, rfl⟩)
  obtain ⟨hf, hb⟩ := List.mem_filter.1 hf
  exact List.mem_filter.2 ⟨hf, by simp [hb]⟩

/-- **The function definitions of well-formed linked units have distinct
symbols** (`C.Linked.WF.oneDef`). -/
theorem defSyms_nodup {L : C.Linked} (hwf : L.WF) : (defSyms L.units 0).Nodup := by
  rw [List.nodup_iff_count]
  intro s
  by_cases hs : s ∈ defSyms L.units 0
  · rw [← funDefs_length]
    have := hwf.oneDef s (mem_syms_of_def hs)
    omega
  · rw [List.count_eq_zero_of_not_mem hs]; omega

/-! ### The lowered units' function symbols -/

theorem cfg_symOfRef (u : Nat) (r : SymRef) : Cfg.symOfRef u r = Lc.symOfRef u r := rfl

theorem funcsOf_syms {T : Target} {P : Program} {fl : Bool} (u : Nat) :
    ∀ {l : List FunctionDecl} {fs : List Lc.Func}, FuncsOfAt T P fl l fs →
      fs.map (fun fn => Lc.symOfRef u fn.name) = (l.filter (·.body.isSome)).map fun f => C.symOf u f.symbol f.linkage
  | _, _, .nil => rfl
  | f :: l, fn :: fs, .body hb hf hr => by
    rw [List.map_cons, funcsOf_syms u hr, func_name hf, symOfRef_refOf]
    simp [hb]
  | f :: l, fs, .decl hb hr => by
    rw [funcsOf_syms u hr]
    simp [hb]

theorem funcSyms_lower :
    ∀ {ps : List Program} {us : List Lc.Unit}, Pw (fun p U => lower p = .ok U) ps us → ∀ n,
      ((us.map middle).zipIdx n).flatMap (fun (g, u) => g.funcs.map fun f => Cfg.symOfRef u f.name) =
        defSyms ps n
  | [], [], .nil, _ => rfl
  | p :: ps, U :: us, .cons h hs, n => by
    have ih := funcSyms_lower hs (n + 1)
    unfold defSyms at ih ⊢
    rw [List.map_cons, List.zipIdx_cons, List.flatMap_cons, ih, List.zipIdx_cons, List.flatMap_cons]
    congr 1
    simp only [middle_eq, List.map_map, Function.comp_def, middleFunc_name, cfg_symOfRef]
    exact funcsOf_syms n (unit_funcs (lower_ok h).2.2)

theorem flatMap_funcsOf_map (gs : List Cfg.Unit) :
    (Bridge.funcsOf gs).map (fun p => Cfg.symOfRef p.1 p.2.name) =
      (gs.zipIdx 0).flatMap (fun (g, u) => g.funcs.map fun f => Cfg.symOfRef u f.name) := by
  unfold Bridge.funcsOf
  rw [List.map_flatMap]
  simp [List.map_map, Function.comp_def]

/-- **`Bridge.FuncSymsUnique` of the middle end's outputs for the lowerings of well-formed
linked units.** -/
theorem funcSymsUnique {ps : List Program} [Profiles ps] {us : List Lc.Unit} (h : ps.mapM lower = .ok us)
    (hwf : (srcL ps).WF) : Bridge.FuncSymsUnique (us.map middle) := by
  unfold Bridge.FuncSymsUnique
  have := flatMap_funcsOf_map (us.map middle)
  rw [this, funcSyms_lower (forall₂_of_mapM h) 0]
  exact defSyms_nodup hwf

end VerifiedCC.Proof.Lower
