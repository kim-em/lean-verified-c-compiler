/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbRun
import TrackerTheorems.VCG.LeafFrag
import VerifiedCC.Proof.CStep.ShapeKeepStep

/-!
# The pointer fragments of the caller's objects, kept by a leaf

`reach_of_view` (AmbRun.lean) reads a leaf's postcondition in its view,
where the ambiguities of the selected classes are committed to their
upper candidates; a real byte is related to the view's (`MRel`), which,
for a pointer fragment, leaves the real pointer open (`PRel`: an
ambiguity of a selected class against the view's upper-start literal or
the same ambiguity, and any other pointer against itself). This module
keeps the real fragments of the objects that exist before the call
(blocks below `M₀.next`, `M₀` the caller's memory): every fragment such a
block holds is one it held in `M₀`, at the same place (`FragKeep`); a
store may overwrite one, so a fragment of `M₀` need not survive. A byte
that is not a fragment is the view's own (`ByteRel`); a byte that is a
fragment is the caller's byte there (`FragKeep`), which the view alone
does not determine (distinct ambiguities can have the same literal in the
view).

The invariant (`RK`): the memory keeps `M₀`'s fragments below `M₀.next`;
`next` has not gone below `M₀.next`; every local of the activation, and
every object an initialisation of the continuation writes, is at or
above `M₀.next` (the leaf's own frame); and in the expression, each
store that may write fragments (`fragLhs`) designates such an object
(its designator is a local variable not yet evaluated, or an object at
or above `M₀.next`), and each pending store either is to such an object
or holds no fragment (`ENew`).

It is kept by every statement or expression step of the fragment
(`rk_step`, AmbKeepRun.lean, which states `RK`; this module has its
memory and expression parts), given the state invariant (`StInv`), the
held bytes' lengths (`HeldLenAt`), no `mixed` value with fragments in the
expression (`MixAt`), and stores that pass the store check (`SStoreS`,
the state form of `StmtStoreOK`, LeafFrag.lean, kept by every step,
`sStoreS_step`); along a run of the simulation these all hold (`SimRK`). A store at a type of
`FragFree` writes no fragment (`encode_nofrag`), given that its value is
no `mixed` value with fragments, as every real value related to its view
is (`AVRel`, `MixFree`); a store that may write fragments writes them to
an object of the leaf's frame.

`reach_of_view'` (AmbKeepRun.lean) is `reach_of_view` with `RK`,
`SStoreS`, `AMK`, `StkK` and `SzK` carried along.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
open TrackerTheorems.Run

/-! ### Fragments kept -/

/-- No byte of `bs` is a pointer's fragment. -/
def NoFrags (bs : List AByte) : Prop := ∀ o ∈ bs, ∀ p k, o ≠ .frag p k

/-- **Every pointer fragment of a block below `B` in `m'` is one `m`
holds at the same place.** -/
def FragKeep (B : Nat) (m m' : Mem) : Prop :=
  ∀ x blk', x < B → m'.blocks x = some blk' → ∀ j p k, blk'.contents j = .frag p k →
    ∃ blk, m.blocks x = some blk ∧ blk.contents j = .frag p k

/-- `FragKeep` but for the bytes `[off, off + n)` of block `b`: there, `m'`
holds no fragment at all (below `B`). -/
def WriteKeep (B : Nat) (m m' : Mem) (b off n : Nat) : Prop :=
  ∀ x blk', x < B → m'.blocks x = some blk' → ∀ j p k, blk'.contents j = .frag p k →
    ¬ (x = b ∧ off ≤ j ∧ j < off + n) ∧ ∃ blk, m.blocks x = some blk ∧ blk.contents j = .frag p k

/-- `FragKeep` outside the bytes `[off, off + n)` of block `b`, which may
hold anything. -/
def OutFrag (B : Nat) (m m' : Mem) (b off n : Nat) : Prop :=
  ∀ x blk', x < B → m'.blocks x = some blk' → ∀ j p k, blk'.contents j = .frag p k →
    ¬ (x = b ∧ off ≤ j ∧ j < off + n) → ∃ blk, m.blocks x = some blk ∧ blk.contents j = .frag p k

/-- Every block of `m'` is one of `m`, with the same contents. -/
def CBack (m m' : Mem) : Prop :=
  ∀ x blk', m'.blocks x = some blk' → ∃ blk, m.blocks x = some blk ∧ blk'.contents = blk.contents

section
variable {B : Nat}

theorem FragKeep.refl (m : Mem) : FragKeep B m m := fun _ blk' _ h _ _ _ hj => ⟨blk', h, hj⟩

theorem FragKeep.trans {m₁ m₂ m₃ : Mem} (h₁ : FragKeep B m₁ m₂) (h₂ : FragKeep B m₂ m₃) : FragKeep B m₁ m₃ := by
  intro x blk₃ hx hb j p k hj
  obtain ⟨blk₂, hb₂, hj₂⟩ := h₂ x blk₃ hx hb j p k hj
  exact h₁ x blk₂ hx hb₂ j p k hj₂

theorem FragKeep.of_eq {m m' : Mem} (e : m' = m) : FragKeep B m m' := by subst e; exact FragKeep.refl _

theorem CBack.refl (m : Mem) : CBack m m := fun _ blk' h => ⟨blk', h, rfl⟩

theorem CBack.trans {m₁ m₂ m₃ : Mem} (h₁ : CBack m₁ m₂) (h₂ : CBack m₂ m₃) : CBack m₁ m₃ := by
  intro x blk₃ hb
  obtain ⟨blk₂, hb₂, e₂⟩ := h₂ x blk₃ hb
  obtain ⟨blk₁, hb₁, e₁⟩ := h₁ x blk₂ hb₂
  exact ⟨blk₁, hb₁, e₂.trans e₁⟩

theorem CBack.fragKeep {m m' : Mem} (h : CBack m m') : FragKeep B m m' := by
  intro x blk' _ hb j p k hj
  obtain ⟨blk, hb', e⟩ := h x blk' hb
  exact ⟨blk, hb', by rw [← e]; exact hj⟩

theorem FragKeep.writeKeep_trans {m₁ m₂ m₃ : Mem} {b off n : Nat} (h₁ : FragKeep B m₁ m₂)
    (h₂ : WriteKeep B m₂ m₃ b off n) : WriteKeep B m₁ m₃ b off n := by
  intro x blk₃ hx hb j p k hj
  obtain ⟨hn, blk₂, hb₂, hj₂⟩ := h₂ x blk₃ hx hb j p k hj
  exact ⟨hn, h₁ x blk₂ hx hb₂ j p k hj₂⟩

theorem WriteKeep.fragKeep {m m' : Mem} {b off n : Nat} (h : WriteKeep B m m' b off n) : FragKeep B m m' :=
  fun x blk' hx hb j p k hj => (h x blk' hx hb j p k hj).2

theorem FragKeep.outFrag {m m' : Mem} (h : FragKeep B m m') (b off n : Nat) : OutFrag B m m' b off n :=
  fun x blk' hx hb j p k hj _ => h x blk' hx hb j p k hj

theorem OutFrag.trans {m₁ m₂ m₃ : Mem} {b off n : Nat} (h₁ : OutFrag B m₁ m₂ b off n)
    (h₂ : OutFrag B m₂ m₃ b off n) : OutFrag B m₁ m₃ b off n := by
  intro x blk₃ hx hb j p k hj hr
  obtain ⟨blk₂, hb₂, hj₂⟩ := h₂ x blk₃ hx hb j p k hj hr
  exact h₁ x blk₂ hx hb₂ j p k hj₂ hr

/-- Bytes written over all of a range that `OutFrag` leaves open. -/
theorem OutFrag.writeKeep_trans {m₁ m₂ m₃ : Mem} {b off n : Nat} (h₁ : OutFrag B m₁ m₂ b off n)
    (h₂ : WriteKeep B m₂ m₃ b off n) : WriteKeep B m₁ m₃ b off n := by
  intro x blk₃ hx hb j p k hj
  obtain ⟨hn, blk₂, hb₂, hj₂⟩ := h₂ x blk₃ hx hb j p k hj
  exact ⟨hn, h₁ x blk₂ hx hb₂ j p k hj₂ hn⟩

theorem cback_of_blocks {m m' : Mem} (h : m'.blocks = m.blocks) : CBack m m' :=
  fun _ blk' hb => ⟨blk', by rw [← h]; exact hb, rfl⟩

theorem cback_update {m : Mem} {x : BlockId} {blk blk' : Block} (hx : m.blocks x = some blk)
    (hc : blk'.contents = blk.contents) : CBack m (m.update x blk') := by
  intro y B' hy
  by_cases e : y = x
  · subst e; simp only [Mem.update, ite_true, Option.some.injEq] at hy; subst hy; exact ⟨blk, hx, hc⟩
  · simp only [Mem.update, e, ite_false] at hy; exact ⟨B', hy, rfl⟩

theorem cback_reveal {m m' : Mem} {b : BlockId} {a : Nat} (h : Reveal m b m' a) : CBack m m' := by
  cases h with
  | known => exact CBack.refl m
  | fresh hb _ _ _ => exact cback_update hb rfl

theorem cback_revealDead {m m' : Mem} {q : Ptr} (h : RevealDead m q m') : CBack m m' := by
  cases h with
  | known => exact CBack.refl m
  | fresh hb _ _ _ => exact cback_update hb rfl
  | none => exact CBack.refl m
  | other => exact CBack.refl m

theorem cback_expose {m m' : Mem} {b : BlockId} {a : Nat} (h : Expose m b m' a) : CBack m m' := by
  cases h with
  | mk hr hb => exact (cback_reveal hr).trans (cback_update hb rfl)

theorem cback_ptrToInt {m m' : Mem} {q : Ptr} {v : BitVec 64} (h : PtrToInt m q m' v) : CBack m m' := by
  cases h with
  | blk _ _ he => exact cback_expose he
  | addr => exact CBack.refl m
  | amb he => exact cback_expose he

theorem cback_revealPtr {m m' : Mem} {q : Ptr} (h : RevealPtr m q m') : CBack m m' := by
  cases h with
  | blk hr => exact cback_reveal hr
  | addr => exact CBack.refl m
  | amb hr => exact cback_reveal hr

theorem cback_exposeFrags {m m' : Mem} {bs : List AByte} (h : ExposeFrags m bs m') : CBack m m' := by
  induction h with
  | nil => exact CBack.refl _
  | fragLive _ hp _ ih => exact (cback_ptrToInt hp).trans ih
  | fragDead _ hd _ ih => exact (cback_revealDead hd).trans ih
  | other _ _ ih => exact ih

theorem cback_revealFrags {m m' : Mem} {bs : List AByte} (h : RevealFrags m bs m') : CBack m m' := by
  induction h with
  | nil => exact CBack.refl _
  | fragLive _ hp _ ih => exact (cback_revealPtr hp).trans ih
  | fragDead _ hd _ ih => exact (cback_revealDead hd).trans ih
  | other _ _ ih => exact ih

theorem cback_decode {m m' : Mem} {c : Chunk} {bs : List AByte} {v : Val} (h : Decode m c bs m' v) : CBack m m' := by
  cases h with
  | ptrWhole => exact CBack.refl m
  | ptrInts _ hr => exact (cback_revealFrags hr).trans (cback_of_blocks rfl)
  | int he => exact cback_exposeFrags he
  | bool he => exact cback_exposeFrags he
  | flt he => exact cback_exposeFrags he
  | cplx he => exact cback_exposeFrags he
  | indet _ _ he => exact cback_exposeFrags he
  | ptrIndet _ hr => exact cback_revealFrags hr
  | fnWhole => exact CBack.refl m
  | fnInts _ hr => exact cback_revealFrags hr
  | fnIndet _ hr => exact cback_revealFrags hr

theorem cback_load {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (h : Load m c al p b off m' v) : CBack m m' := by
  cases h with
  | mk _ _ hd => exact (cback_of_blocks (PtrTo.commit_blocks m p true)).trans (cback_decode hd)

theorem cback_commitAdd (m : Mem) (q : Ptr) (k : Int) : CBack m (m.commitAdd q k) :=
  cback_of_blocks (commitAdd_blocks m q k)

theorem cback_sameObj {m m' : Mem} {p q : Ptr} {bk : BlockId} {o₁ o₂ : Nat} (h : SameObj m p q m' bk o₁ o₂) :
    CBack m m' := by
  cases h with
  | blk | ambSame => exact CBack.refl m
  | ambFirst | ambSecond | firstAmb | secondAmb => exact cback_of_blocks (PtrTo.commit_blocks _ _ _)
  | ambLink => exact cback_of_blocks rfl
  | ambUpLow | ambLowUp =>
    exact cback_of_blocks ((PtrTo.commit_blocks _ _ _).trans (PtrTo.commit_blocks _ _ _))

theorem cback_freeAll : ∀ (m : Mem) (bs : List BlockId), CBack m (m.freeAll bs)
  | _, [] => CBack.refl _
  | m, b :: bs => by
    simp only [Mem.freeAll]
    split
    · rename_i blk hb
      exact (show CBack m (m.free b blk) from cback_update hb rfl).trans (cback_freeAll _ bs)
    · exact cback_freeAll m bs

/-- A block changed so that each fragment it holds is one it held. -/
theorem fragKeep_update {m : Mem} {x : BlockId} {blk blk' : Block} (hx : m.blocks x = some blk)
    (hc : ∀ j p k, blk'.contents j = .frag p k → blk.contents j = .frag p k) : FragKeep B m (m.update x blk') := by
  intro y B' _ hy j p k hj
  by_cases e : y = x
  · subst e; simp only [Mem.update, ite_true, Option.some.injEq] at hy; subst hy
    exact ⟨blk, hx, hc j p k hj⟩
  · simp only [Mem.update, e, ite_false] at hy; exact ⟨B', hy, hj⟩

/-- `fragKeep_update`, after a step `m₁` of `m`. -/
theorem fragKeep_update_of {m m₁ : Mem} (h : FragKeep B m m₁) {x : BlockId} {blk blk' : Block}
    (hx : m.blocks x = some blk) (hc : ∀ j p k, blk'.contents j = .frag p k → blk.contents j = .frag p k) :
    FragKeep B m (m₁.update x blk') := by
  intro y B' hy hb j p k hj
  by_cases e : y = x
  · subst e; simp only [Mem.update, ite_true, Option.some.injEq] at hb; subst hb
    exact ⟨blk, hx, hc j p k hj⟩
  · simp only [Mem.update, e, ite_false] at hb; exact h y B' hy hb j p k hj

/-- **Bytes written into a range**: none a fragment, or into a block at
or above `B`. -/
theorem writeKeep_setBytes {m : Mem} {x : BlockId} {blk : Block} (hx : m.blocks x = some blk) {off : Nat}
    {bs : List AByte} (hw : B ≤ x ∨ NoFrags bs) {n : Nat} (hn : bs.length = n) :
    WriteKeep B m (m.update x (setBytes blk off bs)) x off n := by
  subst hn
  intro y B' hy hb j p k hj
  by_cases e : y = x
  · subst e; simp only [Mem.update, ite_true, Option.some.injEq] at hb; subst hb
    by_cases hr : off ≤ j ∧ j < off + bs.length
    · exfalso
      rcases hw with hw | hw
      · omega
      · rw [setBytes_contents_in hr.1 hr.2] at hj
        exact hw _ (List.getElem_mem _) p k hj
    · refine ⟨fun h => hr ⟨h.2.1, h.2.2⟩, blk, hx, ?_⟩
      rw [setBytes_out (by omega)] at hj; exact hj
  · simp only [Mem.update, e, ite_false] at hb
    exact ⟨fun h => e h.1, B', hb, hj⟩

/-- Any bytes written into a range. -/
theorem outFrag_setBytes {m : Mem} {x : BlockId} {blk : Block} (hx : m.blocks x = some blk) {off : Nat}
    {bs : List AByte} {n : Nat} (hn : bs.length ≤ n) : OutFrag B m (m.update x (setBytes blk off bs)) x off n := by
  intro y B' _ hb j p k hj hr
  by_cases e : y = x
  · subst e; simp only [Mem.update, ite_true, Option.some.injEq] at hb; subst hb
    refine ⟨blk, hx, ?_⟩
    rw [setBytes_out (by omega)] at hj; exact hj
  · simp only [Mem.update, e, ite_false] at hb
    exact ⟨B', hb, hj⟩

/-- The bytes of a range put back as `m` had them (`Red.defer`). -/
theorem fragKeep_restore {m m₂ : Mem} (h : FragKeep B m m₂) {x : BlockId} {blk blk₂ : Block}
    (hb : m.blocks x = some blk) (hb₂ : m₂.blocks x = some blk₂) (off n : Nat) :
    FragKeep B m (m₂.update x (setBytes blk₂ off (getBytes blk off n))) := by
  intro y B' hy hb' j p k hj
  by_cases e : y = x
  · subst e; simp only [Mem.update, ite_true, Option.some.injEq] at hb'; subst hb'
    have hl : (getBytes blk off n).length = n := by simp [getBytes]
    by_cases hr : off ≤ j ∧ j < off + n
    · refine ⟨blk, hb, ?_⟩
      rw [setBytes_contents_in hr.1 (by omega)] at hj
      simp only [getBytes, List.getElem_map, List.getElem_range] at hj
      rwa [show off + (j - off) = j by omega] at hj
    · rw [setBytes_out (by omega)] at hj
      exact h y blk₂ hy hb₂ j p k hj
  · simp only [Mem.update, e, ite_false] at hb'
    exact h y B' hy hb' j p k hj

theorem fillUndef_frag {bs : List AByte} {xs : List (BitVec 8)} (hl : xs.length = bs.length) {i : Nat}
    (hi : i < bs.length) {p : Ptr} {k : Nat} (h : (fillUndef bs xs).getD i .undef = .frag p k) :
    bs.getD i .undef = .frag p k := by
  rw [fillUndef_getD bs xs hl i hi] at h
  split at h
  · cases h
  · exact h

theorem fragKeep_pickAt {m m' : Mem} {b off : Nat} {xs : List (BitVec 8)} (h : PickAt m b off xs m') :
    FragKeep B m m' := by
  cases h with
  | @mk blk hb _ _ _ =>
    refine fragKeep_update hb fun j p k hj => ?_
    have hl : (getBytes blk off xs.length).length = xs.length := by simp [getBytes]
    have hfl := fillUndef_length (getBytes blk off xs.length) xs hl.symm
    simp only [setBytes, hfl, hl] at hj
    split at hj
    · rename_i hr
      have := fillUndef_frag hl.symm (by omega) hj
      simp only [getBytes, List.getD_eq_getElem?_getD] at this
      rw [List.getElem?_map, List.getElem?_range (by omega)] at this
      simp only [Option.map_some, Option.getD_some] at this
      rwa [show off + (j - off) = j by omega] at this
    · exact hj

theorem fragKeep_loadV {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (h : m.LoadV c al p b off m' v) : FragKeep B m m' := by
  cases h with
  | char hc =>
    cases hc with
    | load hL => exact (cback_load hL).fragKeep
    | regLike hL => exact (cback_load hL).fragKeep
    | undef hL => exact (cback_load hL).fragKeep
    | pick hL hb _ _ =>
      refine fragKeep_update_of (cback_load hL).fragKeep hb fun j p k hj => ?_
      by_cases hr : j = off
      · subst hr; rw [setBytes_contents_in (Nat.le_refl _) (by simp)] at hj; simp at hj
      · rw [setBytes_out (by simp; omega)] at hj; exact hj
  | wide _ _ _ hpk hL => exact (fragKeep_pickAt hpk).trans (cback_load hL).fragKeep
  | other _ hL => exact (cback_load hL).fragKeep

end

/-! ### What a store writes -/

section
variable {B : Nat}

/-- **A store at a chunk not a pointer's writes no fragment**, of a value
that is no `mixed` value with fragments (`Mem.encode`, Mem.lean:1114-1124). -/
theorem encode_nofrag {c : Chunk} {v : Val} {bs : List AByte} (h : encode c v = some bs)
    (hc : c ≠ .ptr ∧ c ≠ .fnPtr) (hm : ∀ bs', v = .mixed bs' → NoFrags bs') : NoFrags bs := by
  unfold encode at h
  split at h
  all_goals first
    | (cases h; intro o ho p k e; subst e; simp at ho; done)
    | (exact absurd rfl hc.1)
    | (exact absurd rfl hc.2)
    | (split at h
       · cases h; exact hm _ rfl
       · cases h)
    | cases h

theorem chunkOf_fragFree {T : Target} {es : Array EnumInfo} {t : CType} {c : Chunk}
    (h : chunkOf T es t = some c) (hf : FragFree t = true) : c ≠ .ptr ∧ c ≠ .fnPtr := by
  cases t <;> simp [FragFree] at hf
  · rename_i k
    cases k <;> simp [chunkOf] at h <;> subst h <;> simp
  · simp only [chunkOf] at h
    split at h
    · split at h
      · cases h; simp
      · cases h
    · cases h

/-- The chunk of an access at a type of `FragFree` is not a pointer's. -/
theorem chunk_fragFree {T : Target} {es : Array EnumInfo} {ty : QualType} {c : Chunk} {al : Nat}
    (h : accessOf T es ty = some (c, al)) (hf : FragFree ty.ty = true) : c ≠ .ptr ∧ c ≠ .fnPtr := by
  unfold accessOf at h
  cases hc : chunkOf T es ty.ty <;> cases ha : alignOf T es ty.ty <;> simp [hc, ha] at h
  obtain ⟨rfl, -⟩ := h
  exact chunkOf_fragFree hc hf

/-- A conversion of an integer to an integer type gives no `mixed` value. -/
theorem conv_int_nomix {T : Target} {P : Program} {m m' : Mem} {k : ConvKind} {s d : CType} {z : Int} {v' : Val}
    (h : Conv T P m k s d (.int z) m' v') (hd : FragFree d = true) : ∀ bs, v' ≠ .mixed bs := by
  intro bs e; subst e
  cases h <;> simp_all [FragFree]

/-- Where a store through a block pointer resolves: its block. -/
theorem resolve_blk_eq {m : Mem} {b₀ o : Nat} {s : PtrSub} {n al b off : Nat}
    (h : m.Resolve (m.norm (.blk b₀ o s)) n al b off) : b = b₀ := by
  simp only [Mem.norm] at h
  cases h; rfl

/-- **A store, in a memory `OutFrag` keeps but for its range.** -/
theorem writeKeep_store {m m₃ m₄ : Mem} {c : Chunk} {al : Nat} {p : Ptr} {z : Val} {b off : Nat}
    (ho : OutFrag B m m₃ b off c.size) (hs : m₃.Store c al p z b off m₄)
    (hz : B ≤ b ∨ ∀ bs, encode c z = some bs → NoFrags bs) : WriteKeep B m m₄ b off c.size := by
  cases hs with
  | @mk blk bs _ hb _ he =>
    have hb' : (m₃.commit p true).blocks b = some blk := by rw [PtrTo.commit_blocks]; exact hb
    have hw := writeKeep_setBytes (B := B) hb' (off := off) (bs := bs)
      (hz.imp_right fun h => h bs he) (encode_length he)
    exact (ho.trans ((cback_of_blocks (PtrTo.commit_blocks m₃ p true)).fragKeep.outFrag _ _ _)).writeKeep_trans hw

/-- `writeKeep_store` from the store's operands: a store at a type of
`FragFree` of a value with no fragments, or through a pointer to a block
at or above `B`. -/
theorem writeKeep_store' {T : Target} {es : Array EnumInfo} {l : Ast.Expr} {m m₃ m₄ : Mem} {c : Chunk} {al : Nat}
    {p : Ptr} {z : Val} {b off : Nat} (hacc : accessOf T es l.ty = some (c, al))
    (ho : OutFrag B m m₃ b off c.size) (hs : m₃.Store c al p z b off m₄)
    (hw : (∃ b₀ o s, p = .blk b₀ o s ∧ B ≤ b₀) ∨ (FragFree l.ty.ty = true ∧ ∀ bs, z = .mixed bs → NoFrags bs)) :
    WriteKeep B m m₄ b off c.size := by
  refine writeKeep_store ho hs ?_
  rcases hw with ⟨b₀, o, s, rfl, hb⟩ | ⟨hf, hm⟩
  · cases hs with
    | mk hr => exact .inl (resolve_blk_eq hr ▸ hb)
  · exact .inr fun bs he => encode_nofrag he (chunk_fragFree hacc hf) hm

theorem fragLhs_of_not_fragFree {n : ExprNode} {l : Ast.Expr} (hs : storeLhs n = some l)
    (hv : fragLhs n = none) (hn : NodeOK n = true) : FragFree l.ty.ty = true := by
  cases n <;> simp [storeLhs] at hs <;> simp [NodeOK] at hn <;> subst hs <;>
    simp only [fragLhs] at hv <;> (try split at hv) <;> simp_all

/-- The designator condition of a store: through a pointer to a block at
or above `B` (`fragLhs`), or at a type of `FragFree`. -/
def LhsOK (B : Nat) (n : ExprNode) (p : Ptr) : Prop :=
  fragLhs n ≠ none → ∃ b₀ o s, p = .blk b₀ o s ∧ B ≤ b₀

theorem lhsOK_cases {B : Nat} {n : ExprNode} {p : Ptr} {l : Ast.Expr} (h : LhsOK B n p) (hs : storeLhs n = some l)
    (hn : NodeOK n = true) : (∃ b₀ o s, p = .blk b₀ o s ∧ B ≤ b₀) ∨ FragFree l.ty.ty = true := by
  by_cases hv : fragLhs n = none
  · exact .inr (fragLhs_of_not_fragFree hs hv hn)
  · exact .inl (h hv)

set_option maxHeartbeats 1000000 in
/-- **A store of the fragment, its operands evaluated, writes no
fragment below `B`**, but through a pointer to its own block (`LhsOK`):
`WriteKeep` at its write (the last access of its footprint). -/
theorem writeKeep_red2 {X : Ctx} {n ty p f y f₂ m v fp m₂ l t}
    (hsl : storeLhs n = some l) (hf : rfragOK (.op n ty [.loc p f, .val y f₂]) = true)
    (hs : Red X (.op n ty [.loc p f, .val y f₂]) m (.val v fp) m₂) (ht : fp.getLast? = some t)
    (hlhs : LhsOK B n p) (hmix : ∀ bs, y = .mixed bs → NoFrags bs) :
    WriteKeep B m m₂ t.blk t.off t.size := by
  have hn := nodeOK_of_frag hf
  have hw := lhsOK_cases hlhs hsl hn
  cases n <;> simp [storeLhs] at hsl <;> simp [NodeOK] at hn <;> subst hsl
  case incDec | ptrIncDec => cases hs
  case assign =>
    cases hs with
    | assign _ h₂ _ h₄ =>
      obtain rfl := getLast_one ht
      exact writeKeep_store' h₂ ((FragKeep.refl _).outFrag _ _ _) h₄ (hw.imp_right fun h => ⟨h, hmix⟩)
    | assignNullptr _ h₂ _ _ h₅ =>
      obtain rfl := getLast_one ht
      refine writeKeep_store ((FragKeep.refl _).outFrag _ _ _) h₅ ?_
      rcases hw with ⟨b₀, o, s, rfl, hb⟩ | hf'
      · cases h₅ with
        | mk hr => exact .inl (resolve_blk_eq hr ▸ hb)
      · rw [h₂] at hf'; cases hf'
    | assignAgg _ _ h₃ => exact absurd h₃ (by simp_all [NotComposite])
  case compoundAssign =>
    cases hs with
    | compound _ h₂ _ h₄ h₅ _ _ h₈ h₉ =>
      obtain ⟨htc, hfc⟩ := compound_convOK hf
      obtain rfl := getLast_two ht
      obtain rfl := conv_mem htc h₅
      obtain rfl := conv_mem hfc h₈
      exact writeKeep_store' h₂ ((fragKeep_loadV h₄).outFrag _ _ _) h₉
        (hw.imp_right fun h => ⟨h, fun bs e => absurd e (conv_int_nomix h₈ h bs)⟩)
    | fcompound _ _ _ _ _ h₆ => rw [arithFltOf_int (by simp_all)] at h₆; cases h₆
  case ptrCompoundAssign =>
    cases hs with
    | ptrCompound _ h₂ _ h₄ _ h₆ =>
      obtain rfl := getLast_two ht
      refine writeKeep_store (((fragKeep_loadV h₄).trans (cback_commitAdd _ _ _).fragKeep).outFrag _ _ _) h₆ ?_
      rcases hw with ⟨b₀, o, s, rfl, hb⟩ | hf'
      · cases h₆ with
        | mk hr => exact .inl (resolve_blk_eq hr ▸ hb)
      · exfalso
        have := chunk_fragFree h₂ hf'
        exact this.1 rfl

set_option maxHeartbeats 1000000 in
/-- `writeKeep_red2` of a store with one operand (`++`, `--`). -/
theorem writeKeep_red1 {X : Ctx} {n ty p f m v fp m₂ l t}
    (hsl : storeLhs n = some l) (hf : rfragOK (.op n ty [.loc p f]) = true)
    (hs : Red X (.op n ty [.loc p f]) m (.val v fp) m₂) (ht : fp.getLast? = some t)
    (hlhs : LhsOK B n p) : WriteKeep B m m₂ t.blk t.off t.size := by
  have hn := nodeOK_of_frag hf
  have hw := lhsOK_cases hlhs hsl hn
  cases n <;> simp [storeLhs] at hsl <;> simp [NodeOK] at hn <;> subst hsl
  case assign | compoundAssign | ptrCompoundAssign => cases hs
  case incDec =>
    cases hs with
    | incDec _ h₂ _ _ _ h₆ _ h₈ =>
      obtain rfl := getLast_two ht
      exact writeKeep_store' h₂ ((fragKeep_loadV h₆).outFrag _ _ _) h₈ (hw.imp_right fun h => ⟨h, fun bs e => by cases e⟩)
    | fincDec _ _ h₃ => rw [arithFltOf_int (by simp_all)] at h₃; cases h₃
  case ptrIncDec =>
    cases hs with
    | ptrIncDec _ h₂ h₃ _ h₅ =>
      obtain rfl := getLast_two ht
      refine writeKeep_store (((fragKeep_loadV h₃).trans (cback_commitAdd _ _ _).fragKeep).outFrag _ _ _) h₅ ?_
      rcases hw with ⟨b₀, o, s, rfl, hb⟩ | hf'
      · cases h₅ with
        | mk hr => exact .inl (resolve_blk_eq hr ▸ hb)
      · exfalso
        have := chunk_fragFree h₂ hf'
        exact this.1 rfl

set_option maxHeartbeats 1000000 in
/-- **A store of the fragment writes no fragment below `B`**, but through
a pointer to its own block (`LhsOK`), its value no `mixed` value with
fragments: `WriteKeep` at its write. `hheld`: a held read is as long as
the write (`HeldLen.defer`). -/
theorem writeKeep_node {X : Ctx} {n ty p f ks m v fp m₂ l t}
    (hsl : storeLhs n = some l) (hf : rfragOK (.op n ty (.loc p f :: ks)) = true)
    (hs : Red X (.op n ty (.loc p f :: ks)) m (.val v fp) m₂) (ht : fp.getLast? = some t)
    (hlhs : LhsOK B n p) (hmix : ∀ y f₂, RExpr.val y f₂ ∈ ks → ∀ bs, y = .mixed bs → NoFrags bs)
    (hheld : ∀ y f₂ bs, ks = [.val y f₂, .val (.agg bs) []] → bs.length = t.size) :
    WriteKeep B m m₂ t.blk t.off t.size := by
  rcases ks with _ | ⟨k, _ | ⟨k₂, _ | ⟨k₃, ks⟩⟩⟩
  · exact writeKeep_red1 hsl hf hs ht hlhs
  · cases k with
    | val y f₂ => exact writeKeep_red2 hsl hf hs ht hlhs (hmix y f₂ (by simp))
    | _ => cases hs
  · cases hs
    all_goals first
      | (simp [storeLhs] at hsl; done)
      | (have := nodeOK_of_frag hf; simp [NodeOK] at this; done)
      | skip
    case compoundHeld y f₂ bs l' c al b off blk _ _ _ _ _ =>
      have h₁ : compoundLhs n = some l' := ‹_›
      have h₂ : accessOf X.L.target (X.L.enums X.act.unit) l'.ty = some (c, al) := ‹_›
      have h₃ : m.Resolve (m.norm p) c.size al b off := ‹_›
      have h₄ : m.blocks b = some blk := ‹_›
      have h₅ : Red X (.op n ty [.loc p f, .val y f₂]) (m.update b (Mem.setBytes blk off bs)) (.val v fp) m₂ := ‹_›
      have hf₂ : rfragOK (.op n ty [.loc p f, .val y f₂]) = true := by simpa [rfragOK, rfragList] using hf
      have hw := writeKeep_red2 hsl hf₂ h₅ ht hlhs (hmix y f₂ (by simp))
      obtain ⟨-, c₀, al₀, ha, hts, hr⟩ := defer_compound2 h₁ hf₂ h₅ ht
      rw [h₂] at ha; cases ha
      rw [norm_update (B' := Mem.setBytes _ _ _) h₄ rfl rfl] at hr
      obtain ⟨rfl, rfl⟩ := resolve_out_det h₃ hr
      exact (outFrag_setBytes h₄ (Nat.le_of_eq (hheld _ _ _ rfl))).writeKeep_trans hw
  · cases hs
    all_goals first
      | (simp [storeLhs] at hsl; done)
      | (have := nodeOK_of_frag hf; simp [NodeOK] at this; done)

/-- No fragment in the range a `WriteKeep` covers, below `B`. -/
theorem pendNew_of_writeKeep {m m₂ : Mem} {x off n : Nat} {blk₂ : Block} (h : WriteKeep B m m₂ x off n)
    (hb : m₂.blocks x = some blk₂) : B ≤ x ∨ NoFrags (getBytes blk₂ off n) := by
  by_cases hx : B ≤ x
  · exact .inl hx
  · refine .inr fun o ho p k e => ?_
    simp only [getBytes, List.mem_map, List.mem_range] at ho
    obtain ⟨i, hi, rfl⟩ := ho
    exact (h x blk₂ (by omega) hb (off + i) p k e).1 ⟨rfl, by omega, by omega⟩

end

/-! ### The expression's invariants -/

/-- The designator operand of a store that may write fragments: a local
variable not yet evaluated, or a pointer to a block at or above `B`. -/
def LhsNew (B : Nat) : RExpr → Prop
  | .src e => isLocalVar e = true
  | .loc (.blk b _ _) _ => B ≤ b
  | _ => False

/-- A pending store to a block at or above `B`, or holding no fragment. -/
def PendNew (B : Nat) (st : PendStore) : Prop := B ≤ st.blk ∨ NoFrags st.bytes

mutual
/-- **Every store that may write fragments designates an object at or
above `B`, and every pending store is to one or holds no fragment.** A
store's designator is either not yet evaluated, a local variable
(`.src`, whose evaluation looks up the block the activation binds it
to, at or above `B` by `LocNew`), or an
evaluated location in a block at or above `B` (`LhsNew`). -/
def ENew (B : Nat) : RExpr → Prop
  | .op n _ kids => (fragLhs n ≠ none → ∃ k ks, kids = k :: ks ∧ LhsNew B k) ∧ ENews B kids
  | .seqd _ _ _ e => ENew B e
  | .pend st e => PendNew B st ∧ ENew B e
  | _ => True

/-- `ENew` of every element. -/
def ENews (B : Nat) : List RExpr → Prop
  | [] => True
  | k :: ks => ENew B k ∧ ENews B ks
end

mutual
/-- No value of the expression is a `mixed` value with fragments. -/
def MixFree : RExpr → Prop
  | .val v _ => ∀ bs, v = .mixed bs → NoFrags bs
  | .op _ _ kids => MixFrees kids
  | .seqd _ _ _ e => MixFree e
  | .pend _ e => MixFree e
  | _ => True

/-- `MixFree` of every element. -/
def MixFrees : List RExpr → Prop
  | [] => True
  | k :: ks => MixFree k ∧ MixFrees ks
end

/-- A node of the store check, with its operands. -/
def NodeStoreOK' (n : ExprNode) : Bool :=
  !BadStore n && !VerifiedCC.Frontend.Slice.ExprNode.anyKid BadStore n

mutual
/-- **The store check of an expression as far as it has been evaluated.** -/
def rstoreOK : RExpr → Bool
  | .src e => ExprStoreOK e
  | .val _ _ | .loc _ _ | .hole _ => true
  | .op n _ kids => NodeStoreOK' n && rstoreList kids
  | .seqd n _ _ rest => NodeStoreOK' n && rstoreOK rest
  | .pend _ e => rstoreOK e

def rstoreList : List RExpr → Bool
  | [] => true
  | k :: ks => rstoreOK k && rstoreList ks
end

section
variable {B : Nat}

theorem eNews_iff : ∀ {ks : List RExpr}, ENews B ks ↔ ∀ k ∈ ks, ENew B k
  | [] => by simp [ENews]
  | k :: ks => by simp [ENews, eNews_iff (ks := ks)]

theorem mixFrees_iff : ∀ {ks : List RExpr}, MixFrees ks ↔ ∀ k ∈ ks, MixFree k
  | [] => by simp [MixFrees]
  | k :: ks => by simp [MixFrees, mixFrees_iff (ks := ks)]

theorem rstoreList_iff : ∀ {ks : List RExpr}, rstoreList ks = true ↔ ∀ k ∈ ks, rstoreOK k = true
  | [] => by simp [rstoreList]
  | k :: ks => by simp [rstoreList, rstoreList_iff (ks := ks)]

theorem ENews.get {ks : List RExpr} (h : ENews B ks) {i : Nat} {k : RExpr} (hk : ks[i]? = some k) : ENew B k :=
  eNews_iff.mp h k (List.mem_of_getElem? hk)

theorem ENews.set {ks : List RExpr} (h : ENews B ks) (i : Nat) {k : RExpr} (hk : ENew B k) : ENews B (ks.set i k) := by
  rw [eNews_iff] at h ⊢
  intro k' hk'
  rcases List.mem_or_eq_of_mem_set hk' with h' | rfl
  · exact h k' h'
  · exact hk

theorem MixFrees.get {ks : List RExpr} (h : MixFrees ks) {i : Nat} {k : RExpr} (hk : ks[i]? = some k) : MixFree k :=
  mixFrees_iff.mp h k (List.mem_of_getElem? hk)

theorem rstoreList_get {ks : List RExpr} (h : rstoreList ks = true) {i : Nat} {k : RExpr} (hk : ks[i]? = some k) :
    rstoreOK k = true :=
  rstoreList_iff.mp h k (List.mem_of_getElem? hk)

theorem rstoreList_set {ks : List RExpr} (h : rstoreList ks = true) (i : Nat) {k : RExpr} (hk : rstoreOK k = true) :
    rstoreList (ks.set i k) = true := by
  rw [rstoreList_iff] at h ⊢
  intro k' hk'
  rcases List.mem_or_eq_of_mem_set hk' with h' | rfl
  · exact h k' h'
  · exact hk

/-- The head operand of a node, unchanged by a change of another. -/
theorem head_set {ks : List RExpr} {i : Nat} (hi : i ≠ 0) (k : RExpr) {k₀ : RExpr} {ks₀ : List RExpr}
    (h : ks = k₀ :: ks₀) : ∃ ks₁, ks.set i k = k₀ :: ks₁ := by
  subst h
  cases i with
  | zero => exact absurd rfl hi
  | succ i => exact ⟨_, rfl⟩

theorem lhsOK_of_eNew {n : ExprNode} {ty : QualType} {p : Ptr} {f : Footprint} {ks : List RExpr}
    (h : ENew B (.op n ty (.loc p f :: ks))) : LhsOK B n p := by
  intro hn
  obtain ⟨k, ks', e, hk⟩ := h.1 hn
  simp only [List.cons.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  cases p with
  | blk b o s => exact ⟨b, o, s, rfl, hk⟩
  | _ => cases hk

theorem mixFree_kids {n : ExprNode} {ty : QualType} {k₀ : RExpr} {ks : List RExpr}
    (h : MixFree (.op n ty (k₀ :: ks))) : ∀ y f₂, RExpr.val y f₂ ∈ ks → ∀ bs, y = .mixed bs → NoFrags bs := by
  intro y f₂ hy
  exact mixFrees_iff.mp h.2 _ hy

/-- The node of an unevaluated expression of the store check. -/
theorem exprStoreOK_mk (n ty cat loc) : ExprStoreOK (.mk n ty cat loc) = NodeStoreOK' n := by
  simp only [ExprStoreOK, VerifiedCC.Frontend.Slice.Expr.anyNode, NodeStoreOK', Bool.not_or]

/-- The operands of a node, unevaluated, of the store check. -/
theorem kidsOf_storeOK {n : ExprNode} {es : List Ast.Expr} (hk : kidsOf n = some es) (hn : NodeStoreOK' n = true)
    (hfr : NodeOK n = true) : rstoreList (es.map .src) = true := by
  simp only [NodeStoreOK', Bool.and_eq_true, Bool.not_eq_true'] at hn
  have ha := hn.2
  cases n <;> (try simp [NodeOK] at hfr) <;> (simp only [kidsOf, Option.some.injEq, reduceCtorEq] at hk) <;> (try subst hk) <;>
    simp_all [VerifiedCC.Frontend.Slice.ExprNode.anyKid, rstoreList, rstoreOK, ExprStoreOK]

end

/-! ### A redex step -/

section
variable {B : Nat} {X : Ctx}

theorem getLast_snoc {α : Type} (l : List α) (a : α) : (l ++ [a]).getLast? = some a := by simp

theorem getLast_snoc2 {α : Type} (l : List α) (a b : α) : (l ++ [a, b]).getLast? = some b := by simp

theorem storeLhs_of_compound {n : ExprNode} {l : Ast.Expr} (h : compoundLhs n = some l) : storeLhs n = some l := by
  cases n <;> simp_all [compoundLhs, storeLhs]

theorem convOK_any {k : ConvKind} {e : Ast.Expr} {cst fe : Bool} {rp} {ty : QualType} {ks : List RExpr}
    (hf : rfragOK (.op (.conv k e cst fe rp) ty ks) = true) : ConvOK k = true := by
  by_cases hk : k = .lvalue
  · subst hk; rfl
  · exact convOK_of_frag hf hk

/-- The designator of a store that may write fragments is its node's
first operand. -/
theorem fragLhs_kids {n : ExprNode} {l : Ast.Expr} {es : List Ast.Expr} (h : fragLhs n = some l)
    (hk : kidsOf n = some es) : ∃ es', es = l :: es' := by
  cases n <;> simp only [fragLhs] at h <;> (try split at h) <;> simp_all [kidsOf] <;> subst_vars <;> simp

theorem isLocal_of_storeOK {n : ExprNode} {l : Ast.Expr} (hn : NodeStoreOK' n = true) (h : fragLhs n = some l) :
    isLocalVar l = true := by
  simp only [NodeStoreOK', BadStore, h, Bool.and_eq_true, Bool.not_eq_true'] at hn
  simpa using hn.1

/-- The footprint of a store with its operands evaluated is not empty:
it has a last access. -/
theorem store_fp_last {n ty p f y f₂ m v fp m₂ l} (hsl : storeLhs n = some l)
    (hf : rfragOK (.op n ty [.loc p f, .val y f₂]) = true)
    (hs : Red X (.op n ty [.loc p f, .val y f₂]) m (.val v fp) m₂) : ∃ t, fp.getLast? = some t := by
  have hn := nodeOK_of_frag hf
  cases hs <;> first
    | (simp [storeLhs] at hsl; done)
    | exact ⟨_, getLast_snoc _ _⟩
    | exact ⟨_, getLast_snoc2 _ _ _⟩
    | (exfalso; simp_all [NodeOK, NotComposite]; done)

theorem red_keep_defer {n ty p f ks m v fp m₂ l t blk blk₂} (h₁ : storeLhs n = some l)
    (h₃ : Red X (.op n ty (.loc p f :: ks)) m (.val v fp) m₂) (h₄ : fp.getLast? = some t)
    (h₆ : m.blocks t.blk = some blk) (h₇ : m₂.blocks t.blk = some blk₂)
    (hf : rfragOK (.op n ty (.loc p f :: ks)) = true) (hn : ENew B (.op n ty (.loc p f :: ks)))
    (hmix : MixFree (.op n ty (.loc p f :: ks))) (hhl : HeldLen X (.op n ty (.loc p f :: ks))) :
    FragKeep B m (m₂.update t.blk (Mem.setBytes blk₂ t.off (Mem.getBytes blk t.off t.size))) ∧
      ENew B (.pend ⟨t.blk, t.off, Mem.getBytes blk₂ t.off t.size, rmwNode n⟩ (.val v fp)) := by
  have hw := writeKeep_node h₁ hf h₃ h₄ (lhsOK_of_eNew hn) (mixFree_kids hmix) (HeldLen.defer hhl hf h₃ h₄)
  exact ⟨fragKeep_restore hw.fragKeep h₆ h₇ _ _, pendNew_of_writeKeep hw h₇, trivial⟩

theorem red_keep_held {n ty p f₁ y f₂ bs m l c al b off blk v fp m'} (h₁ : compoundLhs n = some l)
    (h₂ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al)) (h₃ : m.Resolve (m.norm p) c.size al b off)
    (h₄ : m.blocks b = some blk)
    (h₅ : Red X (.op n ty [.loc p f₁, .val y f₂]) (m.update b (Mem.setBytes blk off bs)) (.val v fp) m')
    (hf : rfragOK (.op n ty [.loc p f₁, .val y f₂, .val (.agg bs) []]) = true)
    (hn : ENew B (.op n ty [.loc p f₁, .val y f₂, .val (.agg bs) []]))
    (hmix : MixFree (.op n ty [.loc p f₁, .val y f₂, .val (.agg bs) []]))
    (hhl : HeldLen X (.op n ty [.loc p f₁, .val y f₂, .val (.agg bs) []])) : FragKeep B m m' := by
  have hf₂ : rfragOK (.op n ty [.loc p f₁, .val y f₂]) = true := by simpa [rfragOK, rfragList] using hf
  obtain ⟨t, ht⟩ := store_fp_last (storeLhs_of_compound h₁) hf₂ h₅
  have hw := writeKeep_node (storeLhs_of_compound h₁) hf (Red.compoundHeld h₁ h₂ h₃ h₄ h₅) ht
    (lhsOK_of_eNew hn) (mixFree_kids hmix) (fun y' f₂' bs' e => by
      simp only [List.cons.injEq, RExpr.val.injEq, Val.agg.injEq, and_true] at e
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
      exact (hhl.compoundHeld hf h₁ h₂).trans (held_size h₁ h₂ hf h₅ ht).symm)
  exact hw.fragKeep

theorem eNew_pendLift {n ty kids i st k} (hk : kids[i]? = some (.pend st k)) (hn : ENew B (.op n ty kids)) :
    ENew B (.pend st (.op n ty (kids.set i k))) := by
  have hk' := hn.2.get hk
  refine ⟨hk'.1, fun hnl => ?_, hn.2.set i hk'.2⟩
  obtain ⟨k₀, ks, e, hk₀⟩ := hn.1 hnl
  by_cases hi : i = 0
  · subst hi; subst e; simp at hk; subst hk; cases hk₀
  · obtain ⟨ks₁, e'⟩ := head_set hi k e
    exact ⟨k₀, ks₁, e', hk₀⟩

theorem eNew_unfold {n ty cat loc es} (hk : kidsOf n = some es) (hst : rstoreOK (.src (.mk n ty cat loc)) = true) :
    ENew B (.op n ty (es.map .src)) := by
  have hns : NodeStoreOK' n = true := by rw [rstoreOK, exprStoreOK_mk] at hst; exact hst
  refine ⟨fun hnl => ?_, eNews_iff.mpr fun k hk' => ?_⟩
  · obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hnl
    obtain ⟨es', rfl⟩ := fragLhs_kids hl hk
    exact ⟨_, _, rfl, isLocal_of_storeOK hns hl⟩
  · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hk'; trivial

set_option maxHeartbeats 4000000 in
/-- **A redex step of the fragment keeps the fragments below `B`, and
`ENew`**, for a redex whose stores pass the store check (`rstoreOK`),
that holds `ENew`, no `mixed` value with fragments (`MixFree`) and held
bytes of their lengths (`HeldLen`): a pointer store through a designator
of the caller's would write fragments there, and is what these rule
out. -/
theorem red_keep {r m r' m'} (hs : Red X r m r' m') (hf : rfragOK r = true) (hst : rstoreOK r = true)
    (hn : ENew B r) (hmix : MixFree r) (hhl : HeldLen X r) : FragKeep B m m' ∧ ENew B r' := by
  cases hs
  case defer => exact red_keep_defer ‹_› ‹_› ‹_› ‹_› ‹_› hf hn hmix hhl
  case compoundHeld => exact ⟨red_keep_held ‹_› ‹_› ‹_› ‹_› ‹_› hf hn hmix hhl, trivial⟩
  case assign =>
    exact ⟨(writeKeep_node rfl hf (Red.assign ‹_› ‹_› ‹_› ‹_› ‹_›) (getLast_snoc _ _) (lhsOK_of_eNew hn)
      (mixFree_kids hmix) (fun _ _ _ e => by cases e)).fragKeep, trivial⟩
  case assignNullptr =>
    exact ⟨(writeKeep_node rfl hf (Red.assignNullptr ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›) (getLast_snoc _ _)
      (lhsOK_of_eNew hn) (mixFree_kids hmix) (fun _ _ _ e => by cases e)).fragKeep, trivial⟩
  case compound =>
    exact ⟨(writeKeep_node rfl hf (Red.compound ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›) (getLast_snoc2 _ _ _)
      (lhsOK_of_eNew hn) (mixFree_kids hmix) (fun _ _ _ e => by cases e)).fragKeep, trivial⟩
  case ptrCompound =>
    exact ⟨(writeKeep_node rfl hf (Red.ptrCompound ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›) (getLast_snoc2 _ _ _)
      (lhsOK_of_eNew hn) (mixFree_kids hmix) (fun _ _ _ e => by cases e)).fragKeep, trivial⟩
  case incDec =>
    exact ⟨(writeKeep_node rfl hf (Red.incDec ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›) (getLast_snoc2 _ _ _)
      (lhsOK_of_eNew hn) (mixFree_kids hmix) (fun _ _ _ e => by cases e)).fragKeep, trivial⟩
  case ptrIncDec =>
    exact ⟨(writeKeep_node rfl hf (Red.ptrIncDec ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›) (getLast_snoc2 _ _ _)
      (lhsOK_of_eNew hn) (mixFree_kids hmix) (fun _ _ _ e => by cases e)).fragKeep, trivial⟩
  case pendFire =>
    exact ⟨(writeKeep_setBytes ‹_› hn.1 rfl).fragKeep, hn.2⟩
  case pendLift => exact ⟨.refl _, eNew_pendLift ‹_› hn⟩
  case pendLiftSeqd => exact ⟨.refl _, hn.1, hn.2⟩
  case compoundRead =>
    refine ⟨.refl _, fun hnl => ?_, hn.2.1, hn.2.2.1, trivial, trivial⟩
    obtain ⟨k₀, ks, e, hk₀⟩ := hn.1 hnl
    simp only [List.cons.injEq] at e; obtain ⟨rfl, rfl⟩ := e
    exact ⟨_, _, rfl, hk₀⟩
  case compoundDrop =>
    refine ⟨.refl _, fun hnl => ?_, hn.2.1, hn.2.2.1, trivial⟩
    obtain ⟨k₁, ks, e, hk₁⟩ := hn.1 hnl
    simp only [List.cons.injEq] at e; obtain ⟨rfl, rfl⟩ := e
    exact ⟨_, _, rfl, hk₁⟩
  case unfold => exact ⟨.refl _, eNew_unfold ‹_› hst⟩
  case load => exact ⟨fragKeep_loadV ‹_›, trivial⟩
  case loadNullptr => exact ⟨(cback_load ‹_›).fragKeep, trivial⟩
  case conv => exact ⟨.of_eq (conv_mem (convOK_any hf) ‹_›), trivial⟩
  case ptrEq => exact ⟨(cback_of_blocks rfl).fragKeep, trivial⟩
  case ptrRel => exact ⟨(cback_sameObj ‹_›).fragKeep, trivial⟩
  case ptrDiff => exact ⟨(cback_sameObj ‹_›).fragKeep, trivial⟩
  case ptrAdd => exact ⟨(cback_commitAdd _ _ _).fragKeep, trivial⟩
  case logAndL => exact ⟨.refl _, by split <;> trivial⟩
  case logOrL => exact ⟨.refl _, by split <;> trivial⟩
  all_goals first
    | exact ⟨.refl _, trivial⟩
    | (exfalso; first | red_vac | kind_vac)

end

/-! ### Evaluation positions -/

section
variable {B : Nat} {X : Ctx}

/-- The designator operand of a store has no operand to evaluate inside it. -/
theorem LhsNew.plug {k r r' k' : RExpr} (hp : Plug k r r' k') (h : LhsNew B k) : r = k ∧ k' = r' := by
  cases hp with
  | here => exact ⟨rfl, rfl⟩
  | kid => simp [LhsNew] at h
  | seqd => simp [LhsNew] at h
  | pend => simp [LhsNew] at h

/-- **`ENew` at an evaluation position**: of the redex. -/
theorem ENew.of_plug {e r r' e' : RExpr} (hp : Plug e r r' e') (he : ENew B e) : ENew B r := by
  induction hp with
  | here => exact he
  | kid hk _ ih => exact ih (he.2.get hk)
  | seqd _ ih => exact ih he
  | pend _ ih => exact ih he.2

/-- **`ENew` put back at an evaluation position.** -/
theorem ENew.plug {e r r' e' : RExpr} (hp : Plug e r r' e') (he : ENew B e) (hr : ENew B r → ENew B r')
    (hl : LhsNew B r → LhsNew B r') : ENew B e' := by
  induction hp with
  | here => exact hr he
  | @kid n ty kids i k r r' k' hk hp ih =>
    refine ⟨fun hnl => ?_, he.2.set i (ih (he.2.get hk) hr hl)⟩
    obtain ⟨k₀, ks, e, hk₀⟩ := he.1 hnl
    by_cases hi : i = 0
    · subst hi; subst e
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
      obtain ⟨rfl, rfl⟩ := LhsNew.plug hp hk₀
      exact ⟨k', ks, rfl, hl hk₀⟩
    · obtain ⟨ks₁, e'⟩ := head_set hi k' e
      exact ⟨k₀, ks₁, e', hk₀⟩
  | seqd _ ih => exact ih he hr hl
  | pend _ ih => exact ⟨he.1, ih he.2 hr hl⟩

theorem MixFree.of_plug {e r r' e' : RExpr} (hp : Plug e r r' e') (he : MixFree e) : MixFree r := by
  induction hp with
  | here => exact he
  | kid hk _ ih => exact ih (he.get hk)
  | seqd _ ih => exact ih he
  | pend _ ih => exact ih he

theorem rstoreOK.of_plug {e r r' e' : RExpr} (hp : Plug e r r' e') (he : rstoreOK e = true) : rstoreOK r = true := by
  induction hp with
  | here => exact he
  | kid hk _ ih =>
    simp only [rstoreOK, Bool.and_eq_true] at he
    exact ih (rstoreList_get he.2 hk)
  | seqd _ ih =>
    simp only [rstoreOK, Bool.and_eq_true] at he
    exact ih he.2
  | pend _ ih =>
    simp only [rstoreOK] at he
    exact ih he

theorem rstoreOK.plug {e r r' e' : RExpr} (hp : Plug e r r' e') (he : rstoreOK e = true)
    (hr : rstoreOK r' = true) : rstoreOK e' = true := by
  induction hp with
  | here => exact hr
  | kid hk _ ih =>
    simp only [rstoreOK, Bool.and_eq_true] at he ⊢
    exact ⟨he.1, rstoreList_set he.2 _ (ih (rstoreList_get he.2 hk) hr)⟩
  | seqd _ ih =>
    simp only [rstoreOK, Bool.and_eq_true] at he ⊢
    exact ⟨he.1, ih he.2 hr⟩
  | pend _ ih =>
    simp only [rstoreOK] at he ⊢
    exact ih he hr

theorem nodeStoreOK'_of_op {n : ExprNode} {ty : QualType} {ks : List RExpr} (h : rstoreOK (.op n ty ks) = true) :
    NodeStoreOK' n = true := by
  simp only [rstoreOK, Bool.and_eq_true] at h; exact h.1

theorem nodeStoreOK'_kids {n : ExprNode} (hn : NodeStoreOK' n = true) :
    VerifiedCC.Frontend.Slice.ExprNode.anyKid BadStore n = false := by
  simp only [NodeStoreOK', Bool.and_eq_true, Bool.not_eq_true'] at hn; exact hn.2

set_option maxHeartbeats 4000000 in
/-- **A redex step keeps the store check.** -/
theorem Red.storeOK {r m r' m'} (h : Red X r m r' m') (hf : rfragOK r = true) (hs : rstoreOK r = true) :
    rstoreOK r' = true := by
  cases h
  all_goals (try (simp_all [rstoreOK, rstoreList]; done))
  case unfold =>
    rw [rfragOK, exprOK_mk] at hf
    rw [rstoreOK, exprStoreOK_mk] at hs
    simp only [rstoreOK, hs, Bool.true_and]
    exact kidsOf_storeOK ‹_› hs (by simp only [NodeOK', Bool.and_eq_true] at hf; exact hf.1)
  case pendLift =>
    simp only [rstoreOK, Bool.and_eq_true] at hs ⊢
    have hk := rstoreList_get hs.2 ‹_›
    simp only [rstoreOK] at hk
    exact ⟨hs.1, rstoreList_set hs.2 _ hk⟩
  all_goals (try (frag_vac hf; done))
  all_goals (try (exfalso; first | red_vac | kind_vac))
  all_goals
    have hn := nodeStoreOK'_of_op hs
    have hk := nodeStoreOK'_kids hn
    simp only [VerifiedCC.Frontend.Slice.ExprNode.anyKid, Bool.or_eq_false_iff] at hk
    (try split) <;> simp [rstoreOK, hn, ExprStoreOK, hk]

/-- The activation's locals are at or above `B`. -/
def LocNew (B : Nat) (a : Act) : Prop := ∀ x b, a.locals x = some b → B ≤ b

/-- **The designator operand of a store steps to an object at or above `B`.** -/
theorem LhsNew.red {r m r' m'} (h : Red X r m r' m') (hl : LhsNew B r) (hloc : LocNew B X.act) : LhsNew B r' := by
  cases r with
  | src e =>
    obtain ⟨n, ty, cat, loc⟩ := e
    cases n <;> simp [LhsNew, isLocalVar] at hl
    rename_i v; cases v <;> simp at hl
    cases h
    all_goals first | (simp_all [kidsOf, vmKids]; done) | skip
    rename_i b hb
    exact hloc _ _ hb
  | loc p fp => cases h
  | _ => simp [LhsNew] at hl

mutual
/-- **A real value related to its view is no `mixed` value with fragments**
(`AVRel`: the same value, `NoFragVal`, or a pointer). -/
theorem ERel.mixFree {K : KG} {M : Mem} : ∀ {e ev : RExpr}, ERel K M e ev → MixFree e
  | _, _, .src _ => trivial
  | _, _, .val _ hv => by
    rcases hv with ⟨-, hn⟩ | ⟨p, pv, rfl, -, -⟩
    · exact hn.2.1
    · intro bs e; cases e
  | _, _, .loc _ _ => trivial
  | _, _, .held _ _ => fun _ e => by cases e
  | _, _, .hole _ => trivial
  | _, _, .op _ _ hs => ERels.mixFree hs
  | _, _, .seqd _ _ _ h => by have := ERel.mixFree h; exact this
  | _, _, .pend _ h => by have := ERel.mixFree h; exact this

theorem ERels.mixFree {K : KG} {M : Mem} : ∀ {es esv : List RExpr}, ERels K M es esv → MixFrees es
  | _, _, .nil => trivial
  | _, _, .cons h hs => ⟨ERel.mixFree h, ERels.mixFree hs⟩
end

end

end VerifiedCC.Logic.VCG
