/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Link

/-!
# One symbol-table row per name (issue #1207)

`Link.link` builds its symbol table (`Linked.symbols`) from the defined
names with duplicates removed (`eraseDups`), one row per name, the
winning definition's (`winner`). So the names of the rows are distinct
(`symbols_nodup`), and the row `List.find?` selects for a name
(`Open.symSize`, `Correctness.ImageMem`) is the only one with it
(`symbols_unique`). Nothing here is trusted.
-/

namespace VerifiedCC.Target.Link

theorem nodup_eraseDups' {α : Type} [BEq α] [LawfulBEq α] : ∀ (l : List α), l.eraseDups.Nodup
  | [] => List.nodup_nil
  | a :: l => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_eraseDups' _⟩
    rw [List.mem_eraseDups, List.mem_filter] at hm
    simp at hm
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem filterMap_self_sublist {α : Type} {f : α → Option α} (hf : ∀ a b, f a = some b → b = a) :
    ∀ (l : List α), List.Sublist (l.filterMap f) l
  | [] => List.Sublist.slnil
  | a :: l => by
    rw [List.filterMap_cons]
    cases h : f a with
    | none => exact (filterMap_self_sublist hf l).cons a
    | some b => rw [hf a b h]; exact (filterMap_self_sublist hf l).cons_cons a

theorem winner_name {cs : List Component} {l : Label} {i : Nat} {d : SymDef} (h : winner cs l = some (i, d)) :
    d.name = l := by
  have hm : (i, d) ∈ defsOf cs l := by
    simp only [winner] at h
    revert h
    cases hx : (defsOf cs l).find? (fun d => !d.2.weak) with
    | some x => intro h; cases h; exact List.mem_of_find?_eq_some hx
    | none => intro h; exact List.mem_of_mem_head? h
  simp only [defsOf, List.mem_flatMap, List.mem_map, List.mem_filter] at hm
  obtain ⟨_, _, _, ⟨_, hn⟩, he⟩ := hm
  cases he
  simpa using hn

/-- **The rows of a link's symbol table have distinct names.** -/
theorem symbols_nodup {cs : List Component} {envRet : Label} {prof : Profile} {L : Linked}
    (h : link cs envRet prof = .ok L) : (L.symbols.map (·.name)).Nodup := by
  unfold link at h
  simp only at h
  have key : ∀ L' : Linked, L'.symbols = (List.filterMap
      (fun l => (winner cs l).map fun (i, d) => ((cs[i]?.map Component.foreign).getD true, d))
      ((cs.flatMap (·.defs)).map (·.name)).eraseDups).map (·.2) →
      (L'.symbols.map (·.name)).Nodup := by
    intro L' hL
    rw [hL]
    simp only [List.map_map]
    rw [List.map_filterMap]
    apply List.Nodup.sublist _ (nodup_eraseDups' ((cs.flatMap (·.defs)).map (·.name)))
    apply filterMap_self_sublist
    intro a b hb
    simp only [Option.map_map, Option.map_eq_some_iff, Function.comp] at hb
    obtain ⟨⟨i, d⟩, hw, rfl⟩ := hb
    exact winner_name hw
  repeat' split at h
  all_goals cases h
  all_goals exact key _ rfl

/-- In a list of rows with distinct names, the row `find?` selects for a
name is every row with that name. -/
theorem find?_name_of_nodup : ∀ {ds : List SymDef}, (ds.map (·.name)).Nodup → ∀ {d : SymDef}, d ∈ ds →
    ds.find? (·.name == d.name) = some d
  | [], _, _, hd => nomatch hd
  | e :: ds, hn, d, hd => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hd with rfl | hd
    · simp
    · have hne : (e.name == d.name) = false := by
        apply beq_false_of_ne
        intro he; exact hn.1 (he ▸ List.mem_map_of_mem hd)
      rw [List.find?_cons, hne]
      exact find?_name_of_nodup hn.2 hd

/-- **The selected row is the only one**: a row of a link's symbol table
is the one `find?` selects for its name (`Open.symSize`,
`Correctness.ImageMem`). -/
theorem symbols_unique {cs : List Component} {envRet : Label} {prof : Profile} {L : Linked}
    (h : link cs envRet prof = .ok L) {d : SymDef} (hd : d ∈ L.symbols) :
    L.symbols.find? (·.name == d.name) = some d :=
  find?_name_of_nodup (symbols_nodup h) hd

end VerifiedCC.Target.Link
