/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.DataLink
import VerifiedCCSpec.Target.X64.Open

/-!
# Where the link puts the foreign definitions of the units' declarations

From the open loader assumption's `declsFit` (`Target/X64/Open.lean`): a
foreign object the units declare lies, aligned, inside one foreign data
piece (`declObj_placed`), the declared foreign objects are disjoint
(`declObjs_disjoint`), a foreign function lies inside a foreign `.text`
piece that labels it, with a function symbol (`declFun_placed`), and a
label our pieces mention has an address (`mention_addr`). With `Link.LinkLoaded.pieces` and the
order of the pieces (`wf_sorted`), ranges inside distinct pieces are
disjoint (`pieces_disjoint`) and lie off the stack, above address 0 and
in the canonical half (`inPiece_bounds`).
-/

namespace VerifiedCC.Proof.Emit

variable {prof : VerifiedCC.Target.Link.Profile}

open VerifiedCC.Target VerifiedCC.Target.X64

/-- An object of `F.objs` is one the interface declares, so its
symbol's extent is in `Image.visible`. -/
theorem declares_of_mem {F : Open.Iface} {l : _root_.Label} {n al : Nat} (hm : (l, n, al) ∈ F.objs) :
    F.declares l = true := by
  simp only [Open.Iface.declares, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
  exact .inl ⟨_, hm, rfl⟩

/-- A declared foreign object's placement. -/
theorem declObj_placed {L : Link.Linked} {F : Open.Iface} (h : Open.declsFit L F = true)
    {l : _root_.Label} {n al : Nat} (hm : (l, n, al) ∈ F.objs) :
    0 < al ∧ ∃ a, Open.addrNat L l = some a ∧ a % al = 0 ∧
      (∃ p ∈ L.pieces, p.foreign = true ∧ p.kind ≠ .text ∧ p.base ≤ a ∧ a + n ≤ p.hi) ∧
      ∃ d ∈ L.symbols, d.name = l ∧ d.func = false := by
  unfold Open.declsFit at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1.1.1.1.1 _ hm
  cases ha : Open.addrNat L l with
  | none => rw [ha] at h1; simp at h1
  | some a =>
    rw [ha] at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h1
    obtain ⟨h0, ⟨hal, p, hp, ⟨⟨hf, hk⟩, hb⟩, hh⟩, d, hd, hn, hfn⟩ := h1
    exact ⟨h0, a, rfl, hal, ⟨p, hp, hf, by simpa using hk, hb, hh⟩, d, hd, by simpa using hn,
      by simpa using hfn⟩

/-- The declared foreign objects of distinct labels are disjoint. -/
theorem declObjs_disjoint {L : Link.Linked} {F : Open.Iface} (h : Open.declsFit L F = true)
    {l l' : _root_.Label} {n n' al al' a a' : Nat} (hm : (l, n, al) ∈ F.objs) (hm' : (l', n', al') ∈ F.objs)
    (hne : l ≠ l') (ha : Open.addrNat L l = some a) (ha' : Open.addrNat L l' = some a') :
    a + n ≤ a' ∨ a' + n' ≤ a := by
  unfold Open.declsFit at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h2 := h.1.1.1.1.2 _ hm _ hm'
  simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or, ha, ha', decide_eq_true_eq] at h2
  exact h2

/-- A declared foreign function's placement (of the interface's foreign
functions, or the link's externals). -/
theorem declFun_placed {L : Link.Linked} {F : Open.Iface} (h : Open.declsFit L F = true)
    {g : _root_.Label} (hg : g ∈ F.extNames ++ L.externs.map (·.1)) {a : Nat}
    (ha : Open.addrNat L g = some a) :
    (∃ p ∈ L.pieces, p.foreign = true ∧ p.kind = .text ∧ g ∈ p.labels ∧ p.base ≤ a ∧ a < p.hi) ∧
      ∃ d ∈ L.symbols, d.name = g ∧ d.func = true := by
  unfold Open.declsFit at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h3 := h.1.1.1.2 g hg
  rw [ha] at h3
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.contains_iff_mem] at h3
  obtain ⟨⟨p, hp, ⟨⟨⟨hf, hk⟩, hl⟩, hb⟩, hh⟩, d, hd, hdn, hdf⟩ := h3
  exact ⟨⟨p, hp, hf, hk, hl, hb, hh⟩, d, hd, hdn, hdf⟩

/-- **A declared foreign function has an address** (`declsFit` (c)). -/
theorem declFun_addr {L : Link.Linked} {F : Open.Iface} (h : Open.declsFit L F = true)
    {g : _root_.Label} (hg : g ∈ F.extNames) : ∃ a, Open.addrNat L g = some a := by
  unfold Open.declsFit at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h3 := h.1.1.1.2 g (List.mem_append_left _ hg)
  cases ha : Open.addrNat L g with
  | none => rw [ha] at h3; cases h3
  | some a => exact ⟨a, rfl⟩

/-- **A label our pieces mention has an address** (`declsFit` (e)). -/
theorem mention_addr {L : Link.Linked} {F : Open.Iface} (h : Open.declsFit L F = true)
    {p : Link.Piece} (hp : p ∈ L.pieces) (hpf : p.foreign = false) {l : _root_.Label} (hl : l ∈ p.mentions) :
    ∃ a, Open.addrNat L l = some a := by
  unfold Open.declsFit at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have := h.1.2 l (List.mem_flatMap.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [hpf]⟩, hl⟩)
  exact Option.isSome_iff_exists.mp this

/-- Ranges inside two distinct pieces of a well-formed link are disjoint. -/
theorem pieces_disjoint {L : Link.Linked} (hwf : L.wfErrors = []) {p q : Link.Piece} (hp : p ∈ L.pieces)
    (hq : q ∈ L.pieces) (hne : p ≠ q) {a n a' n' : Nat} (h1 : p.base ≤ a) (h2 : a + n ≤ p.hi)
    (h3 : q.base ≤ a') (h4 : a' + n' ≤ q.hi) : ¬ Bridge.Meets a n a' n' := by
  unfold Bridge.Meets
  rcases pairwise_total (wf_sorted hwf) hp hq with h | h | h
  · exact absurd h hne
  · have : (_ : Nat) ≤ _ := h; omega
  · have : (_ : Nat) ≤ _ := h; omega

/-- A range inside a piece of a loaded link is positive, canonical, and
off the stack and the 16 bytes below it. -/
theorem inPiece_bounds {L : Link.Linked} {st : Link.Linked.Stack} {F : Open.Iface} {s₀ : MachineState}
    (hld : Open.LinkLoaded L st F s₀ prof) {p : Link.Piece} (hp : p ∈ L.pieces) {a n : Nat}
    (h1 : p.base ≤ a) (h2 : a + n ≤ p.hi) :
    0 < a ∧ a + n ≤ C.Mem.addrBound ∧ (a + n + 16 ≤ st.stackLo ∨ st.top ≤ a) := by
  have hpc := hld.link.pieces p hp
  have hg := hld.boundary.guard
  simp only [Open.image, Open.guardMin, Link.Linked.toImage] at hg
  have hhi : p.hi ≤ 2 ^ 47 := by
    have h := hld.link.wf
    unfold Link.Linked.wfErrors at h
    simp only [List.append_eq_nil_iff] at h
    have hh := h.1.1.1.1.1.2
    split at hh
    · next hall => exact (List.all_eq_true.mp hall p hp |> decide_eq_true_eq.mp)
    · cases hh
  refine ⟨by omega, by unfold C.Mem.addrBound; omega, ?_⟩
  rcases hpc.2 with h | h
  · exact .inl (by omega)
  · exact .inr (by omega)

end VerifiedCC.Proof.Emit
