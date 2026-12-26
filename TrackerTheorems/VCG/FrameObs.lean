/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Frame

/-!
# The frame after a condition's observations

A pointer comparison `==` or `!=` records its outcome as a placement
constraint (`Red.ptrEq`, `Mem.observe`), so a condition ends in an
`Observed` memory `M'`: `M`'s blocks, with constraints `cs` added. The
frame `Fr L m₀ A S M` holds of `M'` with the entry memory `m₀` given the
same constraints (`Fr.observed`): `addCons m₀ cs`.

The entry memory gains the constraints, as the memory does: the chain of
scopes (`Chain`) asks the memory and the entry memory to record the same
constraints (`Keeps.rest`, `Pushed.rest`), and the transitions between
them keep them. It is not `Observed` from `m₀`: a constraint names the
blocks compared, often a slot of the frame (`tcp != NULL` with `tcp`
pointing into a block the call allocated), which is no block of `m₀`, so
it need not hold in every placement of `m₀` (`ObsCon`). `addCons m₀ cs`
has `m₀`'s blocks and `next` (`addCons_blocks`, `addCons_next`); only
its constraints differ (`addCons_constraints`). The caller's view of the
entry memory is so the same blocks with more constraints, not the same
memory.

* `addCons`, its simp lemmas, `addCons_addCons` (nested observations,
  as a loop makes them, stay one `addCons`) and `setMem_addCons` (a byte
  write commutes with it, so `Fr.setMem_lt` and `Fr.observed` compose in
  either order).
* `Keeps.addCons`, `Pushed.addCons`, `Chain.addCons`: the same
  constraints added at both ends keep them.
* `Fr.observed`.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC.C VerifiedCC.Logic

/-- `m` with the constraints `cs` recorded before its own. -/
def addCons (m : Mem) (cs : List PlaceCon) : Mem := { m with constraints := cs ++ m.constraints }

@[simp] theorem addCons_blocks (m : Mem) (cs : List PlaceCon) : (addCons m cs).blocks = m.blocks := rfl
@[simp] theorem addCons_next (m : Mem) (cs : List PlaceCon) : (addCons m cs).next = m.next := rfl
@[simp] theorem addCons_clock (m : Mem) (cs : List PlaceCon) : (addCons m cs).clock = m.clock := rfl
@[simp] theorem addCons_extCalls (m : Mem) (cs : List PlaceCon) : (addCons m cs).extCalls = m.extCalls := rfl
@[simp] theorem addCons_constraints (m : Mem) (cs : List PlaceCon) :
    (addCons m cs).constraints = cs ++ m.constraints := rfl
@[simp] theorem addCons_nil (m : Mem) : addCons m [] = m := rfl

/-- **Observations after observations** are one `addCons`. -/
@[simp] theorem addCons_addCons (m : Mem) (cs cs' : List PlaceCon) :
    addCons (addCons m cs) cs' = addCons m (cs' ++ cs) := by
  simp [addCons]

/-- An observed memory is its origin with constraints added. -/
theorem Observed.eq_addCons {m m' : Mem} (h : Observed m m') : ∃ cs, m' = addCons m cs ∧ ∀ c ∈ cs, ObsCon m c := by
  obtain ⟨cs, rfl, hc⟩ := h; exact ⟨cs, rfl, hc⟩

/-- **A byte write commutes with added constraints.** -/
theorem setMem_addCons (m : Mem) (cs : List PlaceCon) (b : BlockId) (off : Nat) (bs : List AByte) :
    VerifiedCC.Logic.setMem (addCons m cs) b off bs = addCons (VerifiedCC.Logic.setMem m b off bs) cs := by
  unfold VerifiedCC.Logic.setMem addCons
  cases m.blocks b <;> simp [Mem.update]

theorem Keeps.addCons {m M : Mem} (h : Keeps m M) (cs : List PlaceCon) :
    Keeps (VCG.addCons m cs) (VCG.addCons M cs) where
  next_le := h.next_le
  old := h.old
  dead := h.dead
  priv := h.priv
  fresh := h.fresh
  clock_le := h.clock_le
  rest := by
    have e := h.rest
    simp only [VCG.addCons]
    conv => rhs; rw [← e]
  ext := h.ext

theorem Pushed.addCons {m M : Mem} {k : Nat} (h : Pushed m M k) (cs : List PlaceCon) :
    Pushed (VCG.addCons m cs) (VCG.addCons M cs) k where
  next := h.next
  clock := h.clock
  old := h.old
  new := h.new
  rest := by
    have e := h.rest
    simp only [VCG.addCons]
    conv => rhs; rw [← e]
  ext := h.ext

theorem KeepsB.addCons : ∀ {heap : Bool} {m M : Mem}, KeepsB heap m M → ∀ (cs : List PlaceCon),
    KeepsB heap (VCG.addCons m cs) (VCG.addCons M cs)
  | false, _, _, h, cs => Keeps.addCons h cs
  | true, _, _, h, cs => KeepsH.addConsWith h cs

/-- **The same constraints at both ends keep a chain of scopes.** -/
theorem ChainB.addCons {heap : Bool} {m M : Mem} {sc : List (BlockId × Nat)} (h : ChainB heap m sc M)
    (cs : List PlaceCon) : ChainB heap (VCG.addCons m cs) sc (VCG.addCons M cs) := by
  induction h with
  | top hk => exact .top (KeepsB.addCons hk cs)
  | @push _ P _ _ _ _ hk hp ha _ ih =>
    exact ChainB.push (P := VCG.addCons P cs) (KeepsB.addCons hk cs) (Pushed.addCons hp cs) ha ih

section
variable {heap : Bool} {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- **The frame after observations** (module documentation): the entry
memory with the same constraints added, same blocks and `next`. -/
theorem FrB.observed (hF : FrB heap L m₀ A S M) {M' : Mem} (ho : Observed M M') :
    ∃ cs, FrB heap L (addCons m₀ cs) A S M' := by
  obtain ⟨cs, rfl, hcs⟩ := ho
  refine ⟨cs, ⟨⟨hF.base.ok.observed ⟨cs, rfl, hcs⟩, hF.base.chain.addCons cs, fun s hs => ?_, hF.base.live,
    hF.base.nodup⟩, hF.within⟩⟩
  have h := hF.base.slots s hs
  exact ⟨h.loc, h.vol, h.val.of_blocks rfl⟩

end

end VerifiedCC.Logic.VCG
