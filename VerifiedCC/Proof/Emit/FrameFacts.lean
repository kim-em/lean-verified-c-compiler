/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Frame

/-!
# Emission proof toolkit: facts about frames

The shape of `Frame.ofFunc f a p` (`Backend/X64/Frame.lean`; `p = true`
for a protected frame), as offsets
below the frame base `B`. An object at offset `o` of `n` bytes occupies
`[B - o, B - o + n)`, so it is described by the offset interval
`[o - n, o)`:

```
[0, 8)                                    the return address
[8, 16)                                   the canary, in a protected frame (p = true)
[o - s.size, o), slotStart p ≤ o - s.size, o ≤ saveBase   slot s (at offset o)
[saveBase + 8 i, saveBase + 8 (i + 1))     save i, i < (usedSaved f a).length
[spillBase + 8 k, spillBase + 8 (k + 1))   spill k, k < spills
[edgeBase + 8 j, edgeBase + 8 (j + 1))     edge entry j, j < edgeCount f
[size - outAreaOf f, size)                 the outgoing argument area
edgeBase + 8 edgeCount f + outAreaOf f ≤ size, size % 16 = 0
```

with `saveBase = Frame.saveBase f p`, `slotStart p` 8, or 16 when
`p = true`, `spillBase = saveBase + 8 · #saves`
and `edgeBase = spillBase + 8 · spills` (`ofFunc_layout`). Disjointness
of any two kinds of object follows by arithmetic from these; the common
ones are stated (`slot_disjoint`, `spill_disjoint_*`, …).

Each layout fact about the backend's frame holds of `Frame.ofFunc f a p`
for either `p`, and the canary facts (*The canary*, below) of `p = true`
(milestone 11, P2a; the two about the flat semantics'
projection, `slotOff_at` and `frameOf_size`, are of the unprotected
frame, which `frameOf` projects; most state the weaker bound `8 ≤ o - s.size`,
which holds of both): with `p = true` the slots start at offset 16
(`slotStart`), after the canary's `[8, 16)`, and the slots, saves,
spills, edge buffer and outgoing area all lie below the canary (*The
canary*, below); the return address is above it.
-/

namespace VerifiedCC.Proof.Emit

open VerifiedCC.IR VerifiedCC.Backend.X64

/-! ### Arithmetic -/

theorem roundUp_ge (n a : Nat) (ha : 0 < a) : n ≤ roundUp n a := by
  unfold roundUp
  have := Nat.lt_mul_div_succ (n + a - 1) ha
  have h2 := Nat.div_add_mod (n + a - 1) a
  have h3 := Nat.mod_lt (n + a - 1) ha
  rw [Nat.mul_comm] at h2
  omega

theorem roundUp_mod (n a : Nat) : roundUp n a % a = 0 := Nat.mul_mod_left _ _

theorem slotAlign_pos (al : Nat) : 0 < slotAlign al := by
  unfold slotAlign; split <;> omega

theorem slotAlign_dvd16 (al : Nat) : 16 % slotAlign al = 0 := by
  unfold slotAlign; split <;> simp_all

/-! ### Slots -/

/-- The laid-out slots, each with its declaration. -/
theorem layoutSlots_spec : ∀ (cur : Nat) (ss : List SlotDecl),
    ∃ Z : List (SlotDecl × Nat), (layoutSlots cur ss).1 = Z.map (fun p => (p.1.id, p.2)) ∧
      Z.map Prod.fst = ss ∧ cur ≤ (layoutSlots cur ss).2 ∧
      (∀ p ∈ Z, cur + p.1.size ≤ p.2 ∧ p.2 ≤ (layoutSlots cur ss).2 ∧ p.2 % slotAlign p.1.align = 0) ∧
      Z.Pairwise (fun p q => p.2 + q.1.size ≤ q.2)
  | cur, [] => ⟨[], rfl, rfl, Nat.le_refl _, by simp, .nil⟩
  | cur, s :: ss => by
    obtain ⟨Z, h1, h2, h3, h4, h5⟩ := layoutSlots_spec (roundUp (cur + s.size) (slotAlign s.align)) ss
    have hge := roundUp_ge (cur + s.size) _ (slotAlign_pos s.align)
    refine ⟨(s, roundUp (cur + s.size) (slotAlign s.align)) :: Z, ?_, ?_, ?_, ?_, ?_⟩
    · simp [layoutSlots, h1]
    · simp [h2]
    · simp only [layoutSlots]; omega
    · intro p hp
      simp only [layoutSlots]
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hge, h3, roundUp_mod _ _⟩
      · have := h4 p hp; exact ⟨by omega, this.2.1, this.2.2⟩
    · exact .cons (fun q hq => (h4 q hq).1) h5

theorem lookup_map_pair {x : SlotId} {o : Nat} :
    ∀ {Z : List (SlotDecl × Nat)}, (Z.map (fun p => (p.1.id, p.2))).lookup x = some o →
      ∃ p ∈ Z, p.1.id = x ∧ p.2 = o ∧ (Z.map Prod.fst).find? (·.id == x) = some p.1
  | [], h => by simp at h
  | q :: Z, h => by
    simp only [List.map_cons, List.lookup_cons] at h
    by_cases hx : q.1.id = x
    · subst hx; simp at h; exact ⟨q, List.mem_cons_self .., rfl, h, by simp⟩
    · have hne : (x == q.1.id) = false := by simpa using Ne.symm hx
      rw [hne] at h
      obtain ⟨p, hp, h1, h2, h3⟩ := lookup_map_pair h
      exact ⟨p, List.mem_cons_of_mem _ hp, h1, h2, by simp [hx, h3]⟩

theorem pairwise_of_ne {α : Type _} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b}, a ∈ l → b ∈ l → a ≠ b → R a b ∨ R b a
  | [], _, _, _, ha, _, _ => by simp at ha
  | c :: l, h, a, b, ha, hb, hab => by
    obtain ⟨hc, hl⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with h1 | ha' <;> rcases List.mem_cons.mp hb with h2 | hb'
    · exact absurd (h1.trans h2.symm) hab
    · subst h1; exact .inl (hc b hb')
    · subst h2; exact .inr (hc a ha')
    · exact pairwise_of_ne hl ha' hb' hab

/-- The slots start at offset 8 or more: past the return address (and
past the canary, at 16, in a protected frame). -/
theorem slotStart_ge (p : Bool) : 8 ≤ slotStart p := by cases p <;> decide

/-- The end of the slot area, rounded to 8: the save area starts here. -/
def Frame.saveBase (f : Mx.Func) (p : Bool := false) : Nat := roundUp (vaEnd f (layoutSlots (slotStart p) f.slots).2) 8

/-- The register save area ends at or past the slots. -/
theorem le_vaEnd (f : Mx.Func) (cur : Nat) : cur ≤ vaEnd f cur := by
  unfold vaEnd; split
  · have := roundUp_ge (cur + C.vaRegSaveSize) 16 (by decide); omega
  · exact Nat.le_refl _

variable {f : Mx.Func} {a : Assignment} {p : Bool}

/-- **A slot's place**: its declaration (the first with its id) lies in
`[o - size, o)` with `8 ≤ o - size` and `o ≤ saveBase`, and `o` is a
multiple of its effective alignment (`slotAlign s.align`). -/
theorem slot_at {x : SlotId} {o : Nat} (h : (Frame.ofFunc f a p).slots.lookup x = some o) :
    ∃ s, f.slots.find? (·.id == x) = some s ∧ 8 + s.size ≤ o ∧ o ≤ Frame.saveBase f p ∧
      o % slotAlign s.align = 0 := by
  obtain ⟨Z, h1, h2, h3, h4, -⟩ := layoutSlots_spec (slotStart p) f.slots
  have hs : (Frame.ofFunc f a p).slots = (layoutSlots (slotStart p) f.slots).1 := rfl
  rw [hs, h1] at h
  obtain ⟨q, hq, hid, ho, hf⟩ := lookup_map_pair h
  rw [h2] at hf
  have hp4 := h4 q hq
  have h8 := slotStart_ge p
  have hr := roundUp_ge (vaEnd f (layoutSlots (slotStart p) f.slots).2) 8 (by decide)
  have hv := le_vaEnd f (layoutSlots (slotStart p) f.slots).2
  exact ⟨q.1, hf, by omega, by unfold Frame.saveBase; omega, by rw [← ho]; exact hp4.2.2⟩

/-- A slot's offset is at most the end of the slot area. -/
theorem slot_le_end {x : SlotId} {o : Nat} (h : (Frame.ofFunc f a p).slots.lookup x = some o) :
    o ≤ (layoutSlots (slotStart p) f.slots).2 := by
  obtain ⟨Z, h1, -, -, h4, -⟩ := layoutSlots_spec (slotStart p) f.slots
  have hs : (Frame.ofFunc f a p).slots = (layoutSlots (slotStart p) f.slots).1 := rfl
  rw [hs, h1] at h
  obtain ⟨q, hq, -, ho, -⟩ := lookup_map_pair h
  have := (h4 q hq).2.1
  omega

/-- A variadic function's register save area is at `vaEnd` of the slots'
end (varargs-defs 1a-ii); none for any other function. -/
theorem ofFunc_va : (Frame.ofFunc f a p).va =
    if f.va.isSome then some (vaEnd f (layoutSlots (slotStart p) f.slots).2) else none := rfl

theorem slotOff_at {x : SlotId} {o : Nat} (h : (frameOf f a).slotOff x = some o) :
    ∃ s, f.slots.find? (·.id == x) = some s ∧ 8 + s.size ≤ o ∧ o ≤ Frame.saveBase f ∧
      o % slotAlign s.align = 0 := slot_at h

/-- **Distinct slots are disjoint**: their offset intervals `[o - size,
o)` do not overlap. -/
theorem slot_disjoint {x y : SlotId} {o o' : Nat} {sx sy : SlotDecl} (hxy : x ≠ y)
    (hx : (Frame.ofFunc f a p).slots.lookup x = some o) (hy : (Frame.ofFunc f a p).slots.lookup y = some o')
    (hsx : f.slots.find? (·.id == x) = some sx) (hsy : f.slots.find? (·.id == y) = some sy) :
    o + sy.size ≤ o' ∨ o' + sx.size ≤ o := by
  obtain ⟨Z, h1, h2, -, -, h5⟩ := layoutSlots_spec (slotStart p) f.slots
  have hs : (Frame.ofFunc f a p).slots = (layoutSlots (slotStart p) f.slots).1 := rfl
  rw [hs, h1] at hx hy
  obtain ⟨p, hp, hpid, hpo, hpf⟩ := lookup_map_pair hx
  obtain ⟨q, hq, hqid, hqo, hqf⟩ := lookup_map_pair hy
  rw [h2, hsx] at hpf; rw [h2, hsy] at hqf
  cases hpf; cases hqf
  have hne : p ≠ q := fun h => hxy (hpid.symm.trans (h ▸ hqid))
  rcases pairwise_of_ne h5 hp hq hne with h | h
  · exact .inl (by rw [← hpo, ← hqo]; exact h)
  · exact .inr (by rw [← hpo, ← hqo]; exact h)

/-! ### The areas -/

theorem spillCount_ge : ∀ (vs : List Mx.VReg) (n : Nat),
    n ≤ vs.foldl (fun n v => match a.loc v with | .spill k => max n (k + 1) | .reg _ => n) n ∧
    ∀ v ∈ vs, ∀ k, a.loc v = .spill k →
      k < vs.foldl (fun n v => match a.loc v with | .spill k => max n (k + 1) | .reg _ => n) n
  | [], n => ⟨Nat.le_refl _, by simp⟩
  | v :: vs, n => by
    simp only [List.foldl_cons]
    cases hv : a.loc v with
    | reg r =>
      obtain ⟨ih1, ih2⟩ := spillCount_ge vs n
      refine ⟨ih1, fun w hw k hk => ?_⟩
      rcases List.mem_cons.mp hw with h | hw
      · subst h; rw [hv] at hk; cases hk
      · exact ih2 w hw k hk
    | spill k₀ =>
      obtain ⟨ih1, ih2⟩ := spillCount_ge vs (max n (k₀ + 1))
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) ih1, fun w hw k hk => ?_⟩
      rcases List.mem_cons.mp hw with h | hw
      · subst h; rw [hv] at hk; cases hk
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_max_right _ _) ih1)
      · exact ih2 w hw k hk

/-- Every spill home of a virtual register of `f` is a spill slot of the
frame (validity of the assignment is not needed). -/
theorem spill_lt {v : Mx.VReg} {k : Nat} (hv : v ∈ f.vregs) (hk : a.loc v = .spill k) (p : Bool := false) :
    k < (Frame.ofFunc f a p).spills :=
  (spillCount_ge (a := a) f.vregs 0).2 v hv k hk

theorem spill_lt_of_valid {v : Mx.VReg} {k : Nat} (_ : a.Valid f) (hv : v ∈ f.vregs) (hk : a.loc v = .spill k)
    (p : Bool := false) : k < (Frame.ofFunc f a p).spills := spill_lt hv hk p

/-- **The layout of the frame**, as offset arithmetic. -/
structure Layout (f : Mx.Func) (a : Assignment) (p : Bool := false) : Prop where
  slotEnd : 8 ≤ Frame.saveBase f p
  saveBase8 : Frame.saveBase f p % 8 = 0
  spillBase : (Frame.ofFunc f a p).spillBase = Frame.saveBase f p + 8 * (usedSaved f a).length
  edgeBase : (Frame.ofFunc f a p).edgeBase = (Frame.ofFunc f a p).spillBase + 8 * (Frame.ofFunc f a p).spills
  spills : (Frame.ofFunc f a p).spills = spillCount f a
  edgeEnd : (Frame.ofFunc f a p).edgeBase + 8 * edgeCount f ≤ (Frame.ofFunc f a p).size
  /-- The outgoing argument area lies below the edge buffer, at the
  frame's bottom. -/
  outEnd : (Frame.ofFunc f a p).edgeBase + 8 * edgeCount f + outAreaOf f ≤ (Frame.ofFunc f a p).size
  size16 : (Frame.ofFunc f a p).size % 16 = 0
  size8 : 8 ≤ (Frame.ofFunc f a p).size
  saves : ∀ r o, (r, o) ∈ (Frame.ofFunc f a p).saves →
    ∃ i, (usedSaved f a)[i]? = some r ∧ o = Frame.saveBase f p + 8 * (i + 1)

theorem ofFunc_layout (f : Mx.Func) (a : Assignment) (p : Bool := false) : Layout f a p := by
  obtain ⟨Z, -, -, h3, -, -⟩ := layoutSlots_spec (slotStart p) f.slots
  have h8 := slotStart_ge p
  have hsb := roundUp_ge (vaEnd f (layoutSlots (slotStart p) f.slots).2) 8 (by decide)
  have hv := le_vaEnd f (layoutSlots (slotStart p) f.slots).2
  have hsz : (Frame.ofFunc f a p).edgeBase + 8 * edgeCount f + outAreaOf f ≤ (Frame.ofFunc f a p).size :=
    roundUp_ge ((Frame.ofFunc f a p).edgeBase + 8 * edgeCount f + outAreaOf f) 16 (by decide)
  refine ⟨by unfold Frame.saveBase; omega, roundUp_mod _ _, rfl, rfl, rfl, by omega, hsz, roundUp_mod _ _,
    ?_, ?_⟩
  · have : 8 ≤ (Frame.ofFunc f a p).edgeBase := by
      show 8 ≤ roundUp (vaEnd f (layoutSlots (slotStart p) f.slots).2) 8 + 8 * (usedSaved f a).length + 8 * spillCount f a
      omega
    omega
  · intro r o h
    simp only [Frame.ofFunc, List.mem_map] at h
    obtain ⟨⟨r', i⟩, hm, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨i, List.mem_zipIdx_iff_getElem?.mp hm, rfl⟩

/-- **The register save area's place** (varargs-defs 1a-ii): a variadic
function's frame has it at offset `r` below the base, past the slots,
at or before the save area, `r` a multiple of 16 (`vaEnd`), so that the
prologue's `movaps` spills, at a 16-byte aligned base, are aligned. -/
theorem va_at {r : Nat} (h : (Frame.ofFunc f a p).va = some r) :
    f.va.isSome = true ∧ (layoutSlots (slotStart p) f.slots).2 + C.vaRegSaveSize ≤ r ∧ r ≤ Frame.saveBase f p ∧
      r % 16 = 0 := by
  have hr : (Frame.ofFunc f a p).va =
      if f.va.isSome then some (vaEnd f (layoutSlots (slotStart p) f.slots).2) else none := rfl
  rw [hr] at h
  split at h
  · rename_i hv
    cases h
    refine ⟨hv, ?_, roundUp_ge _ 8 (by decide), ?_⟩
    · unfold vaEnd; simp only [hv, ↓reduceIte]; exact roundUp_ge _ 16 (by decide)
    · unfold vaEnd; simp only [hv, ↓reduceIte]; exact roundUp_mod _ _
  · cases h

/-- The register save area lies below the return address and canary. -/
theorem va_ge {r : Nat} (h : (Frame.ofFunc f a p).va = some r) : 8 + C.vaRegSaveSize ≤ r := by
  have := (va_at h).2.1
  obtain ⟨-, -, -, h3, -, -⟩ := layoutSlots_spec (slotStart p) f.slots
  have := slotStart_ge p
  omega

theorem va_none {f : Mx.Func} {a : Assignment} {p : Bool} (h : f.va = none) : (Frame.ofFunc f a p).va = none := by
  show (if f.va.isSome then _ else none) = none
  simp [h]

theorem size_mod16 (f : Mx.Func) (a : Assignment) (p : Bool := false) : (Frame.ofFunc f a p).size % 16 = 0 := (ofFunc_layout f a p).size16
theorem size_ge8 (f : Mx.Func) (a : Assignment) (p : Bool := false) : 8 ≤ (Frame.ofFunc f a p).size := (ofFunc_layout f a p).size8
theorem frameOf_size (f : Mx.Func) (a : Assignment) : (frameOf f a).size = (Frame.ofFunc f a).size := rfl

/-- A save lies in the save area: after the slots, before the spills. -/
theorem save_at {r : Reg64} {o : Nat} (h : (r, o) ∈ (Frame.ofFunc f a p).saves) :
    Frame.saveBase f p + 8 ≤ o ∧ o ≤ (Frame.ofFunc f a p).spillBase := by
  obtain ⟨i, hi, rfl⟩ := (ofFunc_layout f a p).saves r o h
  have : i < (usedSaved f a).length := by
    rcases Nat.lt_or_ge i (usedSaved f a).length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hi; cases hi
  rw [(ofFunc_layout f a p).spillBase]; omega

/-- Distinct saves are at least 8 bytes apart, so they do not overlap. -/
theorem save_disjoint {r r' : Reg64} {o o' : Nat} (h : (r, o) ∈ (Frame.ofFunc f a p).saves)
    (h' : (r', o') ∈ (Frame.ofFunc f a p).saves) (hne : (r, o) ≠ (r', o')) : o + 8 ≤ o' ∨ o' + 8 ≤ o := by
  obtain ⟨i, hi, rfl⟩ := (ofFunc_layout f a p).saves r o h
  obtain ⟨i', hi', rfl⟩ := (ofFunc_layout f a p).saves r' o' h'
  have : i ≠ i' := fun e => by subst e; rw [hi] at hi'; cases hi'; exact hne rfl
  omega

/-- A spill slot's offset (its end below the frame base). -/
theorem spill_in {k : Nat} (hk : k < (Frame.ofFunc f a p).spills) :
    (Frame.ofFunc f a p).spillBase + 8 * (k + 1) + 8 * edgeCount f ≤ (Frame.ofFunc f a p).size := by
  have L := ofFunc_layout f a p; have := L.edgeEnd; rw [L.edgeBase] at this; omega

/-- **A spill slot is inside the frame**: `rsp + spillOff k` and the 8
bytes from it lie below `rsp + size` (the frame base). -/
theorem spillOff_add8 {k : Nat} (hk : k < (Frame.ofFunc f a p).spills) :
    (Frame.ofFunc f a p).spillOff k + 8 ≤ (Frame.ofFunc f a p).size := by
  have := spill_in (a := a) hk
  have L := ofFunc_layout f a p
  unfold Frame.spillOff Frame.rspOff; rw [L.spillBase] at this ⊢
  have := L.slotEnd; omega

theorem spillOff_eq (k : Nat) (p : Bool := false) :
    (Frame.ofFunc f a p).spillOff k = (Frame.ofFunc f a p).size - ((Frame.ofFunc f a p).spillBase + 8 * (k + 1)) := rfl

/-- An edge-buffer entry is inside the frame. -/
theorem edgeOff_add8 {j : Nat} (hj : j < edgeCount f) (p : Bool := false) :
    (Frame.ofFunc f a p).edgeOff j + 8 ≤ (Frame.ofFunc f a p).size := by
  have L := ofFunc_layout f a p
  have := L.edgeEnd; have := L.slotEnd
  unfold Frame.edgeOff Frame.rspOff; rw [L.edgeBase, L.spillBase] at *; omega

/-- Spill slots are disjoint from the slots. -/
theorem spill_disjoint_slot {k : Nat} {x : SlotId} {o : Nat} (h : (Frame.ofFunc f a p).slots.lookup x = some o) :
    o ≤ (Frame.ofFunc f a p).spillBase + 8 * k := by
  obtain ⟨s, -, -, ho, -⟩ := slot_at h
  rw [(ofFunc_layout f a p).spillBase]; omega

/-- Spill slots are disjoint from the saves. -/
theorem spill_disjoint_save {k : Nat} {r : Reg64} {o : Nat} (h : (r, o) ∈ (Frame.ofFunc f a p).saves) :
    o ≤ (Frame.ofFunc f a p).spillBase + 8 * k := by
  have := (save_at h).2; omega

/-- Spill slots are disjoint from each other. -/
theorem spill_disjoint_spill {k k' : Nat} (hne : k ≠ k') (p : Bool := false) :
    (Frame.ofFunc f a p).spillBase + 8 * (k + 1) ≤ (Frame.ofFunc f a p).spillBase + 8 * k' ∨
    (Frame.ofFunc f a p).spillBase + 8 * (k' + 1) ≤ (Frame.ofFunc f a p).spillBase + 8 * k := by omega

/-- Spill slots are disjoint from the edge buffer. -/
theorem spill_disjoint_edge {k j : Nat} (hk : k < (Frame.ofFunc f a p).spills) :
    (Frame.ofFunc f a p).spillBase + 8 * (k + 1) ≤ (Frame.ofFunc f a p).edgeBase + 8 * j := by
  rw [(ofFunc_layout f a p).edgeBase]; omega

/-- Edge-buffer entries are disjoint from the slots and the saves. -/
theorem edge_disjoint_slot {j : Nat} {x : SlotId} {o : Nat} (h : (Frame.ofFunc f a p).slots.lookup x = some o) :
    o ≤ (Frame.ofFunc f a p).edgeBase + 8 * j := by
  have := spill_disjoint_slot (k := 0) h; rw [(ofFunc_layout f a p).edgeBase]; omega

theorem edge_disjoint_save {j : Nat} {r : Reg64} {o : Nat} (h : (r, o) ∈ (Frame.ofFunc f a p).saves) :
    o ≤ (Frame.ofFunc f a p).edgeBase + 8 * j := by
  have := (save_at h).2; rw [(ofFunc_layout f a p).edgeBase]; omega

/-- Everything but the return address is below it: the slots, saves,
spills and edge entries start at offset 8 or more. -/
theorem slot_below_ret {x : SlotId} {o : Nat} {s : SlotDecl} (h : (Frame.ofFunc f a p).slots.lookup x = some o)
    (hs : f.slots.find? (·.id == x) = some s) : 8 ≤ o - s.size := by
  obtain ⟨s', hs', h1, -⟩ := slot_at h; rw [hs] at hs'; cases hs'; omega

theorem save_below_ret {r : Reg64} {o : Nat} (h : (r, o) ∈ (Frame.ofFunc f a p).saves) : 8 ≤ o - 8 := by
  have := (save_at h).1; have := (ofFunc_layout f a p).slotEnd; omega

theorem spill_below_ret (k : Nat) (p : Bool := false) : 8 ≤ (Frame.ofFunc f a p).spillBase + 8 * k := by
  have L := ofFunc_layout f a p; rw [L.spillBase]; have := L.slotEnd; omega

theorem edge_below_ret (j : Nat) (p : Bool := false) : 8 ≤ (Frame.ofFunc f a p).edgeBase + 8 * j := by
  have L := ofFunc_layout f a p; rw [L.edgeBase]; have := spill_below_ret (f := f) (a := a) 0 p; omega

/-! ### The canary (milestone 11, P2a)

A protected frame (`Frame.ofFunc f a true`) has the canary at offset
16, `[B - 16, B - 8)`, directly below the return address: every slot
lies below it (`slot_below_canary`), and so do the saves, spills, edge
entries and the outgoing area below them (all past `saveBase`,
`saveBase_ge_slotStart`). So a write that proceeds upward from inside a
slot past its end reaches the canary before the return address; nothing
more is claimed (an out-of-bounds write may skip it, C17 6.5.6p8). An
unprotected frame has no canary (`canary_off`). -/

theorem slotStart_true : slotStart true = 16 := rfl

theorem canary_on : (Frame.ofFunc f a true).canary = some 16 := rfl
theorem canary_off : (Frame.ofFunc f a).canary = none := rfl

/-- The save area starts past the slots' start: at 8 or more, and at 16
or more in a protected frame. -/
theorem saveBase_ge_slotStart : slotStart p ≤ Frame.saveBase f p := by
  obtain ⟨Z, -, -, h3, -, -⟩ := layoutSlots_spec (slotStart p) f.slots
  have := roundUp_ge (vaEnd f (layoutSlots (slotStart p) f.slots).2) 8 (by decide)
  have := le_vaEnd f (layoutSlots (slotStart p) f.slots).2
  unfold Frame.saveBase; omega

/-- **Every slot lies below the canary**: in a protected frame a slot
at offset `o` of `s.size` bytes occupies `[o - s.size, o)` with
`16 ≤ o - s.size`, so its bytes are below `B - 16`, where the canary
starts. -/
theorem slot_below_canary {x : SlotId} {o : Nat} {s : SlotDecl}
    (h : (Frame.ofFunc f a true).slots.lookup x = some o)
    (hs : f.slots.find? (·.id == x) = some s) : 16 + s.size ≤ o := by
  obtain ⟨Z, h1, h2, -, h4, -⟩ := layoutSlots_spec (slotStart true) f.slots
  have hl : (Frame.ofFunc f a true).slots = (layoutSlots (slotStart true) f.slots).1 := rfl
  rw [hl, h1] at h
  obtain ⟨q, hq, -, ho, hf⟩ := lookup_map_pair h
  rw [h2, hs] at hf; cases hf
  have := (h4 q hq).1
  rw [← ho]; exact this

/-- The saves, spills and edge entries lie below the canary as well. -/
theorem save_below_canary {r : Reg64} {o : Nat} (h : (r, o) ∈ (Frame.ofFunc f a true).saves) : 16 ≤ o - 8 := by
  have := (save_at h).1; have := saveBase_ge_slotStart (f := f) (p := true)
  rw [slotStart_true] at this; omega

theorem spill_below_canary (k : Nat) : 16 ≤ (Frame.ofFunc f a true).spillBase + 8 * k := by
  have L := ofFunc_layout f a true; rw [L.spillBase]
  have := saveBase_ge_slotStart (f := f) (p := true); rw [slotStart_true] at this; omega

theorem edge_below_canary (j : Nat) : 16 ≤ (Frame.ofFunc f a true).edgeBase + 8 * j := by
  have L := ofFunc_layout f a true; rw [L.edgeBase]
  have := spill_below_canary (f := f) (a := a) 0; omega

/-- A protected frame holds the canary: at least 16 bytes below the
frame base. -/
theorem size_ge16_of_prot : 16 ≤ (Frame.ofFunc f a true).size := by
  have L := ofFunc_layout f a true
  have := L.edgeEnd; have := edge_below_canary (f := f) (a := a) 0; omega

/-! ### Offsets fit 32 bits -/

theorem rspOff_le (fr : Frame) (o : Nat) : fr.rspOff o ≤ fr.size := Nat.sub_le _ _

theorem fits32_of_lt {n : Nat} (h : n < 2 ^ 31) : fits32 (n : Int) = true := by
  unfold fits32; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

/-- In a frame below `2 ^ 31` bytes, every `rsp`-relative offset (spill
slots and edge entries included) fits a 32-bit displacement. -/
theorem fits32_rspOff {fr : Frame} (h : fr.size < 2 ^ 31) (o : Nat) : fits32 (fr.rspOff o : Int) = true :=
  fits32_of_lt (Nat.lt_of_le_of_lt (rspOff_le fr o) h)

theorem fits32_spillOff {fr : Frame} (h : fr.size < 2 ^ 31) (k : Nat) : fits32 (fr.spillOff k : Int) = true :=
  fits32_rspOff h _

theorem fits32_edgeOff {fr : Frame} (h : fr.size < 2 ^ 31) (j : Nat) : fits32 (fr.edgeOff j : Int) = true :=
  fits32_rspOff h _

theorem fits32_size {fr : Frame} (h : fr.size < 2 ^ 31) : fits32 (fr.size : Int) = true := fits32_of_lt h

end VerifiedCC.Proof.Emit
