/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Top.StartMem
import TrackerTheorems.Statements
import Main.PinConsistent

/-!
# Room for the exposures, by counting

`Common.Headroom` (`TrackerTheorems/Statements.lean`, section 3.5 of
docs/design/TRACKER-THEOREMS.md) asks of a startup memory a bounded
consistent placement that leaves a free window of `startStride` bytes,
aligned to `startStride`. A memory whose blocks all have ids below
some `N < 2 ^ 26` and at most `startStride` bytes each, placed
consistently below the bound, has one (`headroom_of_count`): each block meets at most two of the aligned
windows, so at most `2 ^ 27 - 2` of the `2 ^ 27 - 1` windows above 0
meet a block. `StartupClass` (a conjunct of `WorldFits`) bounds the
sizes of the startup blocks of the symbols and string literals
(`initMem_size_le`) and their number; a startup memory (`C.InitMem`) may
have more blocks, of the environment's unnamed static storage
(`C.EnvStatic`), but one that matches the image (`Main.ImageMem`) has
none. So:

* every initial state of the machine-code corollary (`Main.ImageStart`)
  satisfies `StartHeadroom`, under the corollary's compile and load
  premises and `StartupClass`: a `.wrong` start vacuously, and a waiting one with the
  image's own placement (`Main.pin_placed`): `imageStart_headroom`. The
  corollary's statement needs no premise for it;
* the witness startup of `Realizable` (`startMem`, its blocks on the
  `gridAddr` grid) has it: `startMem_headroom`.
-/

namespace TrackerTheorems.Top

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Main LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Common

/-- **Some number up to a list's length is not in it.** -/
theorem exists_not_mem_le : ∀ (n : Nat) (l : List Nat), l.length < n → ∃ k, k < n ∧ k ∉ l
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, l, h => by
    by_cases hn : n ∈ l
    · have hpos := List.length_pos_of_mem hn
      obtain ⟨k, hk, hkl⟩ := exists_not_mem_le n (l.erase n) (by rw [List.length_erase_of_mem hn]; omega)
      exact ⟨k, by omega, fun hk' => hkl ((List.mem_erase_of_ne (by omega)).2 hk')⟩
    · exact ⟨n, by omega, hn⟩

/-- The candidate windows a block at `x` of `n ≤ startStride` bytes may
meet: `x / startStride` and `(x + n - 1) / startStride` (for `n > 0`,
the windows of its first and last bytes). A window `k` that is neither
is disjoint from it. -/
theorem window_disjoint {x n k : Nat} (hn : n ≤ startStride) (h₁ : x / startStride ≠ k)
    (h₂ : (x + n - 1) / startStride ≠ k) : x + n ≤ k * startStride ∨ k * startStride + startStride ≤ x := by
  simp only [startStride] at *
  omega

/-- **A memory whose blocks have ids below `N < 2 ^ 26` and at most
`startStride` bytes, with a bounded consistent placement, has
`Headroom`.** -/
theorem headroom_of_count {m : Mem} {pl : BlockId → Nat} {N : Nat} (hc : Mem.Consistent m pl)
    (hb : Mem.Bounded m pl) (hN : N < 2 ^ 26) (hnone : ∀ b, N ≤ b → m.blocks b = none)
    (hsz : ∀ b blk, m.blocks b = some blk → blk.size ≤ startStride) : Headroom m := by
  let sz : Nat → Nat := fun b => ((m.blocks b).map (·.size)).getD 0
  let hits : List Nat := (List.range N).map (fun b => pl b / startStride) ++
    (List.range N).map (fun b => (pl b + sz b - 1) / startStride)
  have hlen : hits.length = 2 * N := by simp only [hits, List.length_append, List.length_map, List.length_range]; omega
  obtain ⟨k, hk, hkl⟩ := exists_not_mem_le (2 * N + 2) (0 :: hits) (by simp [hlen])
  have hk0 : k ≠ 0 := fun h => hkl (by simp [h])
  have hkh : k ∉ hits := fun h => hkl (List.mem_cons_of_mem _ h)
  refine ⟨pl, k * startStride, hc, hb, ?_, ?_, ?_, fun b blk hblk => ?_⟩
  · simp only [startStride]; omega
  · exact Nat.mul_mod_left _ _
  · show k * startStride + startStride ≤ Mem.addrBound
    have : k + 1 ≤ 2 ^ 27 := by omega
    unfold startStride Mem.addrBound
    omega
  · have hbN : b < N := by
      refine Classical.byContradiction fun (h : ¬ b < N) => ?_
      rw [hnone b (Nat.le_of_not_lt h)] at hblk; cases hblk
    have hszb : sz b = blk.size := by simp [sz, hblk]
    have hm : ∀ j, j = pl b / startStride ∨ j = (pl b + sz b - 1) / startStride → j ∈ hits := by
      intro j hj
      rcases hj with rfl | rfl
      · exact List.mem_append_left _ (List.mem_map.2 ⟨b, List.mem_range.2 hbN, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.2 ⟨b, List.mem_range.2 hbN, rfl⟩)
    rw [← hszb]
    exact window_disjoint (hszb ▸ hsz b blk hblk) (fun h => hkh (hm _ (.inl h.symm)))
      (fun h => hkh (hm _ (.inr h.symm)))

/-- **Each startup block of a symbol or string literal (an id below
`L.syms.length + L.strs.length`) of a link of the startup class has at
most `startStride` bytes**: a function's one byte, an object's size (its
definition's, or for the environment's object its declarations'), or a
string literal's. -/
theorem initMem_size_le {L : Linked} {m : Mem} (hm : InitMem L m) (hc : StartupClass L) {b : Nat} {blk : Block}
    (hb : m.blocks b = some blk) (hlt : b < L.syms.length + L.strs.length) : blk.size ≤ startStride := by
  by_cases hs : b < L.syms.length
  · obtain ⟨s, hs'⟩ : ∃ s, L.syms[b]? = some s := ⟨_, List.getElem?_eq_getElem hs⟩
    have hmem : s ∈ L.syms := List.mem_of_getElem? hs'
    obtain ⟨blk', hb', hib, -⟩ := hm.blocks b s hs'
    rw [hb] at hb'; cases hb'
    cases hib with
    | fnUnit _ _ _ hsz => rw [hsz]; decide
    | fnEnv _ _ _ _ hsz => rw [hsz]; decide
    | objUnit hd hn _ hsz =>
      rw [hsz]; exact (hc.2.2.1 s hmem _ (by rw [hd]; exact List.mem_singleton_self _) _ hn).1
    | objEnv hd hdefs hsz =>
      obtain ⟨-, d, hdh, n, hn, -, hle, -⟩ := hc.1 s hmem (List.ne_nil_of_mem hd) hdefs
      rw [hsz d (List.mem_of_mem_head? hdh) n hn]; exact hle
  · obtain ⟨x, hx⟩ : ∃ x, L.strs[b - L.syms.length]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨blk', hb', hsb, -⟩ := hm.strs _ x hx
    rw [Nat.add_sub_cancel' (by omega)] at hb'
    rw [hb] at hb'; cases hb'
    rw [hsb.size]
    exact (hc.2.2.2.1 x (List.mem_of_getElem? hx)).1

open VerifiedCC.Target in
/-- **Every initial state of the machine-code corollary leaves room for
the exposures** (section 3.5), for a link of the startup class: the
image's placement of the startup blocks (`Main.pin_placed`) is bounded,
there are fewer than `2 ^ 26` of them (those of the symbols, the
environment's named objects such as `stdout` included, and of the string
literals: `ImageMem` admits no further block of the environment's
unnamed static storage) and each has at most `startStride` bytes
(`initMem_size_le`). So the corollary's statement takes no premise for
the reservation. -/
theorem imageStart_headroom {units : List (Compile.Opts × Ast.Program)} {bases : List (List Nat)}
    {commons : List (Label × Nat)} {foreign : List Link.Component} {envRet : Label} {L : Link.Linked}
    {st : Link.Linked.Stack} {s₀ : MachineState} {prof : Link.Profile} {c₀ : C.State × List C.Event}
    (hL : LinkedFrom Compile.compileObj units bases commons foreign envRet L prof)
    (hld : Open.LinkLoaded L st (ifaceAt Target.x86_64_linux units foreign) s₀ prof)
    (hc : StartupClass (srcAt Target.x86_64_linux units foreign))
    (hs : ImageStart units (srcAt Target.x86_64_linux units foreign) L s₀ c₀) : StartHeadroom c₀ := by
  obtain ⟨hwf, -, m, hm, hi, hst⟩ := hs
  intro m' hm'
  have hc' : c₀.1 = .wait [] (pin units (srcAt Target.x86_64_linux units foreign) L m) := by
    rcases hst with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · rw [h] at hm'; cases hm'
  rw [hc'] at hm'; cases hm'
  obtain ⟨pl, hcon, hbd⟩ := pin_placed hL hwf hld hm hi
  have hnext : m.next = (srcAt Target.x86_64_linux units foreign).syms.length + (srcAt Target.x86_64_linux units foreign).strs.length := by
    rw [hi.1, Linked.statics_length]
  refine headroom_of_count hcon hbd (N := m.next) (by rw [hnext]; exact hc.2.2.2.2) (fun b h => hm.noOther b h)
    fun b blk hb => initMem_size_le hm hc hb ?_
  rw [← hnext]
  refine Classical.byContradiction fun (h : ¬ b < m.next) => ?_
  · have := hm.noOther b (Nat.le_of_not_lt h)
    simp only [pin] at hb
    rw [this] at hb; cases hb

/-- **The witness startup of `Realizable` leaves room for the
exposures**: `startMem L`'s blocks are on the `gridAddr` grid, below
`startStride * (2 ^ 26 + 1)`, and the window above them is free. -/
theorem startMem_headroom {L : Linked} (hwf : L.WF) (hc : StartupClass L) : Headroom (startMem L) := by
  have hg := startMem_grid hwf hc
  refine ⟨gridAddr, startStride * (2 ^ 26 + 1), consistent_stride _ hg rfl, fun (b : Nat) blk hb => ?_, by decide, ?_, by decide,
    fun (b : Nat) blk hb => .inl ?_⟩
  · obtain ⟨h1, h2, -⟩ := hg b blk hb
    have h1' : b < 67108864 := h1
    show startStride * (b + 1) + blk.size ≤ Mem.addrBound
    unfold startStride at *; unfold Mem.addrBound; omega
  · exact Nat.mul_mod_right _ _
  · obtain ⟨h1, h2, -⟩ := hg b blk hb
    have h1' : b < 67108864 := h1
    show startStride * (b + 1) + blk.size ≤ startStride * (2 ^ 26 + 1)
    unfold startStride at *; omega

end TrackerTheorems.Top
