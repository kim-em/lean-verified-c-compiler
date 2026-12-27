import TrackerTheorems.VCG.CallFrame
import TrackerTheorems.VCG.Changes

/-!
# A body's ghost memory, written in one row of one block (untrusted)

`GhostW m b o len m₀`: the ghost memory `m₀` of a body's frame (`FrB`) is
the caller's memory `m` with byte writes into block `b` inside
`[o, o + len)` (`setMem`) and constraints added (`addCons`), in any
order. This is how a body that writes one row of a caller's block, as
nautil.c's `permset` writes `set2`, changes its ghost memory.

At the return, the frame gives `KeepsH m₀ M` (`FrB.ret`). With `GhostW`
this becomes:

* `GhostW.keepsOn`: the return's frame in `KeepsOn` form,
  `∃ cs, KeepsOn m M [b] cs`, from `KeepsOn m₀ M [] []`
  (`KeepsOn.of_keepsH`), by `KeepsOn.setMem_left` and
  `KeepsOn.addCons_left`;
* `GhostW.keptOutside`: `b`'s bytes outside `[o, o + len)` as they were
  (`KeptOutside`, lvcc-nauty-proofs spec v16's text);
* `GhostW.changes`: the block-level `ChangesOnly m m₀ [b]`.
-/

namespace VerifiedCC.Logic
open VerifiedCC.C

/-- A block's shape is its own. -/
theorem BlkShape.refl (x : Option Block) : BlkShape x x := by
  cases x with
  | none => rfl
  | some o => exact ⟨o, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩

/-- **The written blocks matter as a set.** -/
theorem KeepsOn.congr {m M : Mem} {bs bs' : List BlockId} {cs : List PlaceCon} (h : KeepsOn m M bs cs)
    (he : ∀ x, x ∈ bs' ↔ x ∈ bs) : KeepsOn m M bs' cs :=
  { h with
    old := fun b hb hn => h.old b hb fun hm => hn ((he b).2 hm)
    shape := fun b hm hb => h.shape b ((he b).1 hm) hb }

/-- **One more block allowed to change.** -/
theorem KeepsOn.cons_of {m M : Mem} {xs : List BlockId} {cs : List PlaceCon} (h : KeepsOn m M xs cs)
    (b : BlockId) : KeepsOn m M (b :: xs) cs :=
  { h with
    old := fun b' hb hn => h.old b' hb fun hm => hn (List.mem_cons_of_mem _ hm)
    shape := fun b' hm hb => by
      by_cases hx : b' ∈ xs
      · exact h.shape b' hx hb
      · rw [h.old b' hb hx]; exact BlkShape.refl _ }

/-- **Constraints added before a call join the call's** (`KeepsOn.setMem_left`
for `addCons`). -/
theorem KeepsOn.addCons_left {m M : Mem} {c : List PlaceCon} {xs : List BlockId} {cs : List PlaceCon}
    (h : KeepsOn (VCG.addCons m c) M xs cs) : KeepsOn m M xs (cs ++ c) :=
  { next_le := h.next_le
    old := h.old
    shape := h.shape
    dead := h.dead
    priv := h.priv
    fresh := h.fresh
    clock_le := h.clock_le
    ambNext_le := h.ambNext_le
    choice := h.choice
    rep := h.rep
    choiceKept := h.choiceKept
    cons := by rw [h.cons]; simp [VCG.addCons]
    rest := by have e := h.rest; cases m; cases M; simp_all [callRest, VCG.addCons] }

end VerifiedCC.Logic

namespace VerifiedCC.Logic.VCG
open VerifiedCC VerifiedCC.C VerifiedCC.Logic

/-- **Block `b`'s bytes outside `[off, off + len)` are as they were.**
The text of lvcc-nauty-proofs spec v16's `KeptOutside`, kept identical so
that the bridge between the two is `Iff.rfl`. -/
def KeptOutside (m M : Mem) (b : BlockId) (off len : Nat) : Prop :=
  ∀ blk blk', m.blocks b = some blk → M.blocks b = some blk' →
    ∀ i, (i < off ∨ off + len ≤ i) → blk'.contents i = blk.contents i

/-- **The ghost memory written in one row** (module documentation). -/
inductive GhostW (m : Mem) (b : BlockId) (o len : Nat) : Mem → Prop
  | refl : GhostW m b o len m
  | set {m₀ : Mem} {off : Nat} {v : List AByte} : GhostW m b o len m₀ → o ≤ off → off + v.length ≤ o + len →
      GhostW m b o len (setMem m₀ b off v)
  | cons {m₀ : Mem} (c : List PlaceCon) : GhostW m b o len m₀ → GhostW m b o len (addCons m₀ c)

namespace GhostW

variable {m m₀ : Mem} {b : BlockId} {o len : Nat}

theorem changes (h : GhostW m b o len m₀) : ChangesOnly m m₀ [b] := by
  induction h with
  | refl => exact ChangesOnly.refl _ _
  | set _ _ _ ih => exact ih.setMem (by simp) _ _
  | cons c _ ih => exact ⟨ih.next_le, fun b' hb hn => ih.blocks hb hn⟩

theorem setMem (h : GhostW m b o len m₀) {off : Nat} {v : List AByte} (hlo : o ≤ off)
    (hhi : off + v.length ≤ o + len) : GhostW m b o len (VerifiedCC.Logic.setMem m₀ b off v) := .set h hlo hhi

theorem addCons (h : GhostW m b o len m₀) (c : List PlaceCon) : GhostW m b o len (VCG.addCons m₀ c) := .cons c h

theorem next_le (h : GhostW m b o len m₀) : m.next ≤ m₀.next := h.changes.next_le

theorem keptOutside (h : GhostW m b o len m₀) : KeptOutside m m₀ b o len := by
  induction h with
  | refl => intro blk blk' h1 h2 i _; rw [h1] at h2; cases h2; rfl
  | @set m₁ off v _ hlo hhi ih =>
    intro blk blk' h1 h2 i hi
    unfold VerifiedCC.Logic.setMem at h2
    split at h2
    · rename_i x hx
      simp only [Mem.update, if_pos rfl] at h2
      cases h2
      simp only [Mem.setBytes]
      rw [if_neg (by omega)]
      exact ih blk x h1 hx i hi
    · exact ih blk blk' h1 h2 i hi
  | cons c _ ih => exact ih

/-- **The return's frame in `KeepsOn` form** (module documentation). -/
theorem keepsOn (h : GhostW m b o len m₀) {M : Mem} {xs : List BlockId} {cs : List PlaceCon}
    (hk : KeepsOn m₀ M xs cs) : ∃ cs', KeepsOn m M (b :: xs) cs' := by
  induction h generalizing xs cs with
  | refl => exact ⟨cs, hk.cons_of b⟩
  | set _ _ _ ih =>
    obtain ⟨cs', h'⟩ := ih hk.setMem_left
    exact ⟨cs', h'.congr fun x => by simp⟩
  | cons c _ ih => exact ih hk.addCons_left

/-- **The return's frame**, from `FrB.ret`'s `KeepsH`. -/
theorem keepsOn_ret (h : GhostW m b o len m₀) {M : Mem} (hk : KeepsH m₀ M) : ∃ cs, KeepsOn m M [b] cs :=
  h.keepsOn (KeepsOn.of_keepsH hk)

/-- **`KeptOutside` at the return**: the frame keeps `b`'s block. -/
theorem keptOutside_ret (h : GhostW m b o len m₀) {M : Mem} (hk : KeepsH m₀ M) (hb : b < m₀.next) :
    KeptOutside m M b o len := by
  intro blk blk' h1 h2
  rw [hk.old b hb] at h2
  exact h.keptOutside blk blk' h1 h2

end GhostW

end VerifiedCC.Logic.VCG
