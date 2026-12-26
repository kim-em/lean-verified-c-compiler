/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachVCG

/-!
# Stores outside the frame's slots

A write into a block below the frame's entry memory's `next` (a static,
a caller's object, an object a pointer parameter designates) is not into
a slot (`Fr.slot_ge`). The frame holds after it with the entry memory
written too (`Chain.setMem_lt`): what the caller later sees includes the
store (`Fr.ret` gives `Keeps (setMem m₀ ..) ..`). The block must not be
shared with the environment (`MemOK.setMem`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend

/-! ### Values that name only ambiguities memory holds

A store's ambiguities must join the memory (`AmbJoin`, `MemOK.setMem`).
A pointer a pure expression evaluates to (`ptrVal`, `locVal`) is a block
pointer, null, or one read whole from a live object's bytes in range,
so an ambiguity it names memory already holds (`ptrVal_held`), and joins
it (`MemOK.ambJoin_ptr`). -/

/-- An ambiguous `q` names an ambiguity memory holds. -/
def PtrHeld (m : Mem) (q : Ptr) : Prop := ∀ b₁ b₂ j s, q = .amb b₁ b₂ j s → m.AmbAt b₁ b₂ j

theorem PtrHeld.blk {m : Mem} {b o s} : PtrHeld m (.blk b o s) := fun _ _ _ _ h => by cases h

theorem ptrCellAt_held {m : Mem} {b : BlockId} {off al : Nat} {q : Ptr} (h : ptrCellAt m b off al = some q) :
    PtrHeld m q := by
  rintro b₁ b₂ j s rfl
  unfold ptrCellAt at h
  split at h
  · next blk hb =>
    split at h
    · next hok =>
      obtain ⟨-, hal, hobj, hsz, -⟩ := hok
      unfold Mem.wholePtr at h
      split at h
      · next p tl hbs =>
        split at h
        · cases h
          have h0 : blk.contents off = .frag (.amb b₁ b₂ j s) 0 := by
            have := congrArg List.head? hbs
            simpa [Mem.getBytes, List.range_succ_eq_map] using this
          exact .inl ⟨b, blk, off, s, 0, hb, hal, hobj, by omega, h0⟩
        · cases h
      · cases h
    · cases h
  · cases h

theorem addPtr_blk {m : Mem} {p : Ptr} {k : Int} {q : Ptr} (h : addPtr m p k = some q) : ∃ b o s, q = .blk b o s := by
  unfold addPtr at h; split at h
  · split at h
    · split at h
      · cases h; exact ⟨_, _, _, rfl⟩
      · cases h
    · cases h
  · cases h

mutual
theorem ptrVal_held {X : Ctx} {m : Mem} (e : Ast.Expr) {q : Ptr} (h : ptrVal X m e = some q) : PtrHeld m q := by
  unfold ptrVal at h
  split at h
  · unfold readPtr at h
    split at h
    · split at h
      · exact ptrCellAt_held h
      · exact ptrCellAt_held h
      · cases h
    · cases h
  · split at h
    · split at h
      · exact ptrCellAt_held h
      · exact ptrCellAt_held h
      · cases h
    · cases h
  · rename_i a _ _ _ _ _ _
    unfold decayPtr at h
    split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
      first | (cases h; exact PtrHeld.blk) | cases h
  · split at h
    · rename_i p hp
      unfold castPtr at h
      split at h
      · split at h
        · cases h; exact ptrVal_held _ hp
        · split at h
          · split at h
            · split at h
              · cases h; exact ptrVal_held _ hp
              · cases h
            · cases h
          · cases h
      · cases h
    · cases h
  · split at h
    · obtain ⟨_, _, _, rfl⟩ := addPtr_blk h; exact PtrHeld.blk
    · cases h
  · exact locVal_held _ h
  · split at h
    · rename_i p hp
      split at h
      · cases h; exact ptrVal_held _ hp
      · cases h
    · cases h
  · split at h
    · rename_i p hp
      split at h
      · cases h; exact ptrVal_held _ hp
      · cases h
    · split at h
      · cases h; intro _ _ _ _ h; cases h
      · cases h
  · cases h

theorem locVal_held {X : Ctx} {m : Mem} (e : Ast.Expr) {q : Ptr} (h : locVal X m e = some q) : PtrHeld m q := by
  unfold locVal at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨_, -, rfl⟩ := h; exact PtrHeld.blk
  · exact ptrVal_held _ h
  · split at h
    · unfold memberPtr at h
      split at h
      · split at h
        · split at h
          · cases h; exact PtrHeld.blk
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h
end

/-- **A held pointer's bytes may join the memory.** -/
theorem _root_.VerifiedCC.Logic.MemOK.ambJoin_ptr {m : Mem} (h : MemOK m) {q : Ptr} (hq : PtrHeld m q) :
    AmbJoin m (BytesAmb (ptrFrags q)) :=
  h.ambJoin_held fun b₁ b₂ j hb => by
    obtain ⟨s, rfl⟩ := BytesAmb.ptrFrags hb
    exact hq _ _ _ _ rfl

/-- **An assignment's bytes may join the memory**: integers, or a pointer
a pure expression evaluates to (`ptrVal_held`). -/
theorem _root_.VerifiedCC.Logic.AsgL.ambJoin {X : Ctx} {m : Mem} {lhs rhs : Ast.Expr} {b off : Nat} {c : Chunk} {al : Nat} {w : Val}
    {bs : List AByte} (hok : MemOK m) (ha : AsgL X m lhs rhs b off c al w bs) : AmbJoin m (BytesAmb bs) := by
  have he := ha.enc
  rcases ha.val with ⟨n, s, v, rfl, rfl, -, -⟩ | ⟨q, rfl, rfl, -, hq⟩
  · simp only [Mem.encode, Option.some.injEq] at he; subst he
    exact AmbJoin.noFrag (by simp)
  · simp only [Mem.encode, Option.some.injEq] at he; subst he
    exact hok.ambJoin_ptr (ptrVal_held _ hq)

section
variable {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- **A write into a block below the entry memory's `next`**: the frame
holds, its entry memory written too. -/
theorem Fr.setMem_lt (hF : Fr L m₀ A S M) {b : BlockId} (hb : b < m₀.next)
    (hsh : ∀ blk, M.blocks b = some blk → blk.shared = false) (off : Nat) (bs : List AByte)
    (hbs : AmbJoin M (BytesAmb bs) := by amb_none) :
    Fr L (VerifiedCC.Logic.setMem m₀ b off bs) A S (VerifiedCC.Logic.setMem M b off bs) := by
  refine ⟨⟨hF.base.ok.setMem hsh off bs hbs, ?_, ?_, ?_, hF.base.nodup⟩, hF.within⟩
  · have h := hF.base.chain.setMem_lt hb off bs
    simpa using h
  · intro s hs
    have hOK := hF.base.slots s hs
    have hne : s.b ≠ b := by have := hF.slot_ge hs; bomega
    exact ⟨hOK.loc, hOK.vol, hOK.val.of_blocks (setMem_blocks_ne hne)⟩
  · intro s hs
    obtain ⟨c, k, hck, h1, h2⟩ := hF.base.live s hs
    exact ⟨c, k, hck, h1, h2⟩

end

end VerifiedCC.Logic.VCG
