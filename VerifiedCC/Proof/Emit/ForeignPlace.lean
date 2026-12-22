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

/-- The selected object symbol (`Open.symSize`) is a row of the symbol
table, of the label, an object's, of that size. -/
theorem symSize_row {L : Link.Linked} {l : _root_.Label} {n : Nat} (h : Open.symSize L l = some n) :
    ∃ d ∈ L.symbols, d.name = l ∧ d.func = false ∧ d.size = n := by
  unfold Open.symSize at h
  cases hf : L.symbols.find? (·.name == l) with
  | none => rw [hf] at h; cases h
  | some d =>
    rw [hf] at h
    simp only [Option.bind_some] at h
    split at h
    · cases h
    · rename_i hd
      cases h
      exact ⟨d, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, by simpa using hd, rfl⟩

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
    obtain ⟨h0, ⟨hal, p, hp, ⟨⟨hf, hk⟩, hb⟩, hh⟩, hs⟩ := h1
    obtain ⟨m, hm'⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨d, hd, hn, hfn, -⟩ := symSize_row hm'
    exact ⟨h0, a, rfl, hal, ⟨p, hp, hf, by simpa using hk, hb, hh⟩, d, hd, hn, hfn⟩

/-- A declared object's selected symbol exists (`declsFit` (a)) and is at
least the declared size (`objsFit`). -/
theorem objs_le_symSize {L : Link.Linked} {F : Open.Iface} (h : Open.declsFit L F = true)
    (hf : Open.objsFit L F = true) {l : _root_.Label} {n al : Nat} (hm : (l, n, al) ∈ F.objs) :
    ∃ m, Open.symSize L l = some m ∧ n ≤ m := by
  unfold Open.declsFit at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1.1.1.1.1 _ hm
  unfold Open.objsFit at hf
  simp only [List.all_eq_true] at hf
  have h2 := hf _ hm
  cases hs : Open.symSize L l with
  | none =>
    exfalso
    cases ha : Open.addrNat L l with
    | none => rw [ha] at h1; simp at h1
    | some a => rw [ha, hs] at h1; simp at h1
  | some m =>
    rw [hs] at h2
    exact ⟨m, rfl, by simpa using h2⟩

/-- **An object only the image sizes is placed** (`declsFit` (f)): a
label of `F.incs` with no entry in `F.objs` has an address and a
selected object symbol of positive size whose extent lies in a foreign
piece that is not `.text`. -/
theorem incObj_placed {L : Link.Linked} {F : Open.Iface} (h : Open.declsFit L F = true)
    {l : _root_.Label} {e : Nat} (hm : (l, e) ∈ F.incs) (ho : F.objs.any (·.1 == l) = false) :
    ∃ n a, Open.symSize L l = some n ∧ Open.addrNat L l = some a ∧ 0 < n ∧ e ∣ n ∧
      ∃ p ∈ L.pieces, p.foreign = true ∧ p.kind ≠ .text ∧ p.base ≤ a ∧ a + n ≤ p.hi := by
  unfold Open.declsFit at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1.1.1.1.2 _ hm
  simp only [ho, Bool.false_or] at h1
  cases hs : Open.symSize L l with
  | none => rw [hs] at h1; simp at h1
  | some n =>
    cases ha : Open.addrNat L l with
    | none => rw [hs, ha] at h1; simp at h1
    | some a =>
      rw [hs, ha] at h1
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h1
      obtain ⟨⟨h0, hd⟩, p, hp, ⟨⟨hf, hk⟩, hb⟩, hh⟩ := h1
      exact ⟨n, a, rfl, rfl, h0, hd, p, hp, hf, by simpa using hk, hb, hh⟩

/-- The effective extents (`Open.effObjs`) of distinct labels are
disjoint (`declsFit` (b)). -/
theorem effObjs_disjoint {L : Link.Linked} {F : Open.Iface} (h : Open.declsFit L F = true)
    {l l' : _root_.Label} {n n' a a' : Nat} (hm : (l, n) ∈ Open.effObjs L F) (hm' : (l', n') ∈ Open.effObjs L F)
    (hne : l ≠ l') (ha : Open.addrNat L l = some a) (ha' : Open.addrNat L l' = some a') :
    a + n ≤ a' ∨ a' + n' ≤ a := by
  unfold Open.declsFit at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h2 := h.1.1.1.2 _ hm _ hm'
  simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or, ha, ha', decide_eq_true_eq] at h2
  exact h2

/-- A declared object's declared extent is one of the effective extents. -/
theorem mem_effObjs_of_objs {L : Link.Linked} {F : Open.Iface} {l : _root_.Label} {n al : Nat}
    (hm : (l, n, al) ∈ F.objs) : (l, n) ∈ Open.effObjs L F :=
  List.mem_append_left _ (List.mem_map.mpr ⟨_, hm, rfl⟩)

/-- The declared foreign objects of distinct labels are disjoint. -/
theorem declObjs_disjoint {L : Link.Linked} {F : Open.Iface} (h : Open.declsFit L F = true)
    {l l' : _root_.Label} {n n' al al' a a' : Nat} (hm : (l, n, al) ∈ F.objs) (hm' : (l', n', al') ∈ F.objs)
    (hne : l ≠ l') (ha : Open.addrNat L l = some a) (ha' : Open.addrNat L l' = some a') :
    a + n ≤ a' ∨ a' + n' ≤ a :=
  effObjs_disjoint h (mem_effObjs_of_objs hm) (mem_effObjs_of_objs hm') hne ha ha'

/-- An effective extent is a declared object's, or that of an object
only the image sizes, by its selected symbol. -/
theorem mem_effObjs {L : Link.Linked} {F : Open.Iface} {l : _root_.Label} {n : Nat}
    (h : (l, n) ∈ Open.effObjs L F) :
    (∃ al, (l, n, al) ∈ F.objs) ∨
      ∃ e, (l, e) ∈ F.incs ∧ F.objs.any (·.1 == l) = false ∧ Open.symSize L l = some n := by
  unfold Open.effObjs at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨⟨l', n', al⟩, hm, he⟩ := List.mem_map.mp h
    cases he
    exact .inl ⟨al, hm⟩
  · obtain ⟨⟨l', e⟩, hm, he⟩ := List.mem_filterMap.mp h
    by_cases ho : F.objs.any (·.1 == l') = true
    · simp [ho] at he
    · simp only [ho, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq] at he
      obtain ⟨m, hm', rfl, rfl⟩ := he
      exact .inr ⟨e, hm, Bool.eq_false_iff.2 ho, hm'⟩

/-- An effective extent is placed: at an address, inside a foreign piece
that is not `.text` (`declsFit` (a) and (f)). -/
theorem effObj_placed {L : Link.Linked} {F : Open.Iface} (h : Open.declsFit L F = true)
    {l : _root_.Label} {n : Nat} (hm : (l, n) ∈ Open.effObjs L F) :
    ∃ a, Open.addrNat L l = some a ∧
      ∃ p ∈ L.pieces, p.foreign = true ∧ p.kind ≠ .text ∧ p.base ≤ a ∧ a + n ≤ p.hi := by
  rcases mem_effObjs hm with ⟨al, hm⟩ | ⟨e, hi, ho, hs⟩
  · obtain ⟨-, a, ha, -, hp, -⟩ := declObj_placed h hm
    exact ⟨a, ha, hp⟩
  · obtain ⟨n', a, hs', ha, -, -, hp⟩ := incObj_placed h hi ho
    rw [hs] at hs'; cases hs'
    exact ⟨a, ha, hp⟩

/-- An alignment the interface lists is positive and its label's address
a multiple of it (`declsFit` (d)). -/
theorem objAlign_placed {L : Link.Linked} {F : Open.Iface} (h : Open.declsFit L F = true)
    {l : _root_.Label} {al : Nat} (hm : (l, al) ∈ F.objAligns) :
    0 < al ∧ ∃ a, Open.addrNat L l = some a ∧ a % al = 0 := by
  unfold Open.declsFit at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h4 := h.1.2 _ hm
  simp only [decide_eq_true_eq] at h4
  obtain ⟨h0, h4⟩ := h4
  cases ha : Open.addrNat L l with
  | none => rw [ha] at h4; cases h4
  | some a => rw [ha] at h4; exact ⟨h0, a, rfl, by simpa using h4⟩

theorem mem_of_lookup_eq {α β : Type} [BEq α] [LawfulBEq α] {x : α} {y : β} :
    ∀ {l : List (α × β)}, l.lookup x = some y → (x, y) ∈ l
  | [], h => by simp at h
  | (a, b) :: t, h => by
    simp only [List.lookup_cons] at h
    by_cases hx : x = a
    · subst hx; simp at h; subst h; exact List.mem_cons_self
    · have : (x == a) = false := by simpa using hx
      rw [this] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq h)

/-- A declared foreign function's placement (of the interface's foreign
functions, or the link's externals). -/
theorem declFun_placed {L : Link.Linked} {F : Open.Iface} (h : Open.declsFit L F = true)
    {g : _root_.Label} (hg : g ∈ F.extNames ++ L.externs.map (·.1)) {a : Nat}
    (ha : Open.addrNat L g = some a) :
    (∃ p ∈ L.pieces, p.foreign = true ∧ p.kind = .text ∧ g ∈ p.labels ∧ p.base ≤ a ∧ a < p.hi) ∧
      ∃ d ∈ L.symbols, d.name = g ∧ d.func = true := by
  unfold Open.declsFit at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h3 := h.1.1.2 g hg
  rw [ha] at h3
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.contains_iff_mem] at h3
  obtain ⟨⟨p, hp, ⟨⟨⟨hf, hk⟩, hl⟩, hb⟩, hh⟩, d, hd, hdn, hdf⟩ := h3
  exact ⟨⟨p, hp, hf, hk, hl, hb, hh⟩, d, hd, hdn, hdf⟩

/-- **A declared foreign function has an address** (`declsFit` (c)). -/
theorem declFun_addr {L : Link.Linked} {F : Open.Iface} (h : Open.declsFit L F = true)
    {g : _root_.Label} (hg : g ∈ F.extNames) : ∃ a, Open.addrNat L g = some a := by
  unfold Open.declsFit at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h3 := h.1.1.2 g (List.mem_append_left _ hg)
  cases ha : Open.addrNat L g with
  | none => rw [ha] at h3; cases h3
  | some a => exact ⟨a, rfl⟩

/-- **A label our pieces mention has an address** (`declsFit` (e)). -/
theorem mention_addr {L : Link.Linked} {F : Open.Iface} (h : Open.declsFit L F = true)
    {p : Link.Piece} (hp : p ∈ L.pieces) (hpf : p.foreign = false) {l : _root_.Label} (hl : l ∈ p.mentions) :
    ∃ a, Open.addrNat L l = some a := by
  unfold Open.declsFit at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 l (List.mem_flatMap.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [hpf]⟩, hl⟩)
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
