/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbInv
import VerifiedCC.Proof.CStep.LoadV
import VerifiedCC.Proof.CStep.Alloc

/-!
# The candidates of the ambiguities a comparison meets

`AmbPair` (AmbRedB.lean), the side condition of `RedProg.ptrRel` and
`RedProg.ptrDiff`, from three facts of memory:

* every ambiguity's candidates are adjacent (`AdjP`), as `PairOK` (and so
  `PRel`) records them;
* live blocks are not empty (`NoEmptyLive`), so two candidates ending at
  the same address overlap, and two candidates each ending where the
  other starts cannot both be live;
* live blocks with addresses do not overlap (`LiveDisjoint`, from
  `MInv`).

`NoEmptyLive` and `LiveDisjoint` read only the blocks' sizes, liveness
and addresses, which a memory and its view share
(`NoEmptyLive.of_view`, `LiveDisjoint.of_view` and back). A reduction
step keeps `NoEmptyLive` (`red_lback`): no block it ends with is a live
block it did not have live, at the same size (`LBack`). An allocation of
an activation's locals keeps it where the locals are not empty
(`allocLocals_noEmpty`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.Proof.CStep

/-- **No live block is empty.** -/
def NoEmptyLive (M : Mem) : Prop := ∀ b blk, M.blocks b = some blk → blk.alive = true → 0 < blk.size

/-- **Live blocks with addresses do not overlap.** -/
def LiveDisjoint (M : Mem) : Prop :=
  ∀ b b' blk blk' x x', b ≠ b' → M.blocks b = some blk → M.blocks b' = some blk' → blk.alive = true →
    blk'.alive = true → blk.addr = some x → blk'.addr = some x' → x + blk.size ≤ x' ∨ x' + blk'.size ≤ x

/-- `MInv` places live blocks apart. -/
theorem _root_.VerifiedCC.C.MInv.liveDisjoint {M : Mem} (h : MInv M) : LiveDisjoint M := by
  obtain ⟨pl, h₁, h₂, -⟩ := h.consistent
  intro b b' blk blk' x x' hne hb hb' ha ha' hx hx'
  have e := (h₁ b blk hb).2.2.2 x hx
  have e' := (h₁ b' blk' hb').2.2.2 x' hx'
  have := h₂ b b' blk blk' hne hb hb' (by simp [lifetimesOverlap, h.died b' blk' hb' ha'])
    (by simp [lifetimesOverlap, h.died b blk hb ha])
  rwa [e, e'] at this

/-! ### A memory and its view -/

section
variable {K : KG} {M V : Mem}

theorem NoEmptyLive.of_view (hM : MRel K M V) (h : NoEmptyLive V) : NoEmptyLive M := by
  intro b blk hb ha
  obtain ⟨cs, hv, -⟩ := hM.blocks_some hb
  have := h b _ hv; exact this ha

theorem NoEmptyLive.to_view (hM : MRel K M V) (h : NoEmptyLive M) : NoEmptyLive V := by
  intro b blkv hb ha
  obtain ⟨blk, cs, hb', rfl, -⟩ := hM.blocks_some' hb
  exact h b blk hb' ha

theorem LiveDisjoint.of_view (hM : MRel K M V) (h : LiveDisjoint V) : LiveDisjoint M := by
  intro b b' blk blk' x x' hne hb hb' ha ha' hx hx'
  obtain ⟨cs, hv, -⟩ := hM.blocks_some hb
  obtain ⟨cs', hv', -⟩ := hM.blocks_some hb'
  have := h b b' _ _ x x' hne hv hv'; exact this ha ha' hx hx'

theorem LiveDisjoint.to_view (hM : MRel K M V) (h : LiveDisjoint M) : LiveDisjoint V := by
  intro b b' blkv blkv' x x' hne hb hb' ha ha' hx hx'
  obtain ⟨blk, cs, h₁, rfl, -⟩ := hM.blocks_some' hb
  obtain ⟨blk', cs', h₁', rfl, -⟩ := hM.blocks_some' hb'
  exact h b b' blk blk' x x' hne h₁ h₁' ha ha' hx hx'

end

/-! ### The derivation of `AmbPair` -/

theorem aliveB_some {m : Mem} {b : BlockId} (h : m.aliveB b = true) : ∃ blk, m.blocks b = some blk ∧ blk.alive = true := by
  unfold Mem.aliveB at h
  split at h
  · exact ⟨_, ‹_›, h⟩
  · cases h

/-- An ambiguity memory still reads as one is that ambiguity, with both
candidates live. -/
theorem norm_amb_inv {m : Mem} {x : Ptr} {b₁ b₂ i : Nat} {s : PtrSub} (h : m.norm x = .amb b₁ b₂ i s) :
    x = .amb b₁ b₂ i s ∧ m.aliveB b₁ = true ∧ m.aliveB b₂ = true := by
  cases x with
  | blk => cases h
  | addr => cases h
  | amb c₁ c₂ j t =>
    simp only [Mem.norm] at h
    split at h
    · cases h
    · cases h
    · split at h
      · split at h
        · cases h; exact ⟨rfl, ‹_›, ‹_›⟩
        · cases h
      · cases h

theorem PRel.pairOK {K : KG} {M : Mem} {p pv : Ptr} (h : PRel K M p pv) : PairOK K M p := by
  rcases h with ⟨-, -, h⟩ | ⟨_, _, _, _, -, h, -⟩ <;> exact h

/-- **Two pairs of adjacent candidates, both lower ones live**: the same
upper block has the same lower block, and no pair is the other swapped. -/
theorem adjP_pair {M : Mem} (hne : NoEmptyLive M) (hd : LiveDisjoint M) {a b c d : BlockId}
    (h₁ : AdjP M a b) (h₂ : AdjP M c d) (ha : M.aliveB a = true) (hc : M.aliveB c = true) :
    (b = d → a = c) ∧ ¬ (b = c ∧ a = d) := by
  obtain ⟨-, blka, blkb, x, hba, hbb, hxa, hxb⟩ := h₁
  obtain ⟨-, blkc, blkd, y, hbc, hbd, hyc, hyd⟩ := h₂
  obtain ⟨blka', hba', haa⟩ := aliveB_some ha
  obtain rfl := Option.some.inj (hba'.symm.trans hba)
  obtain ⟨blkc', hbc', hac⟩ := aliveB_some hc
  obtain rfl := Option.some.inj (hbc'.symm.trans hbc)
  have pa := hne a blka' hba haa
  have pc := hne c blkc' hbc hac
  refine ⟨fun e => ?_, fun ⟨e₁, e₂⟩ => ?_⟩
  · subst e
    obtain rfl := Option.some.inj (hbb.symm.trans hbd)
    have e := Option.some.inj (hxb.symm.trans hyd)
    refine Classical.byContradiction fun hne' => ?_
    rcases hd a c blka' blkc' x y hne' hba hbc haa hac hxa hyc with h | h <;> omega
  · subst e₁; subst e₂
    obtain rfl := Option.some.inj (hbb.symm.trans hbc)
    obtain rfl := Option.some.inj (hba.symm.trans hbd)
    have e₃ := Option.some.inj (hxb.symm.trans hyc)
    have e₄ := Option.some.inj (hxa.symm.trans hyd)
    omega

/-- **The real pointers' side of `AmbPair`**, in one real memory: from its
pointers related (`PRel`, whose `PairOK` gives adjacent candidates), no
empty live block and live blocks apart. -/
theorem ambPair_real {K : KG} {M : Mem} (hne : NoEmptyLive M) (hd : LiveDisjoint M) {p' q' p q : Ptr}
    (hp : PRel K M p' p) (hq : PRel K M q' q) :
    ∀ a b i s c d j t, M.norm p' = .amb a b i s → M.norm q' = .amb c d j t → (b = d → a = c) ∧ ¬ (b = c ∧ a = d) := by
  intro a b i s c d j t e₁ e₂
  obtain ⟨rfl, ha, -⟩ := norm_amb_inv e₁
  obtain ⟨rfl, hc, -⟩ := norm_amb_inv e₂
  exact adjP_pair hne hd (hp.pairOK _ _ _ _ rfl).2.2 (hq.pairOK _ _ _ _ rfl).2.2 ha hc

/-- **`AmbPair` from the view**: no empty live block and live blocks
apart in the view, which every memory related to it shares. -/
theorem ambPair_of {K : KG} {V : Mem} (hne : NoEmptyLive V) (hd : LiveDisjoint V) (p q : Ptr) : AmbPair K V p q :=
  fun _ _ _ hM hp hq => ambPair_real (hne.of_view hM) (hd.of_view hM) hp hq

/-- **`AmbPair` from a real memory** related to the view, with `MInv` and
no empty live block. -/
theorem ambPair_of_real {K : KG} {M₀ V : Mem} (hM : MRel K M₀ V) (hw : MInv M₀) (hne : NoEmptyLive M₀) (p q : Ptr) :
    AmbPair K V p q :=
  ambPair_of (hne.to_view hM) (hw.liveDisjoint.to_view hM) p q

/-! ### No live block of a step is new: `LBack` -/

/-- Every live block of `m'` is a live block of `m`, of the same size. -/
def LBack (m m' : Mem) : Prop :=
  ∀ b blk', m'.blocks b = some blk' → blk'.alive = true →
    ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.size = blk'.size

theorem LBack.refl (m : Mem) : LBack m m := fun _ blk h ha => ⟨blk, h, ha, rfl⟩

theorem LBack.trans {m₁ m₂ m₃ : Mem} (h₁ : LBack m₁ m₂) (h₂ : LBack m₂ m₃) : LBack m₁ m₃ := by
  intro b blk₃ hb ha
  obtain ⟨blk₂, hb₂, ha₂, hs₂⟩ := h₂ b blk₃ hb ha
  obtain ⟨blk₁, hb₁, ha₁, hs₁⟩ := h₁ b blk₂ hb₂ ha₂
  exact ⟨blk₁, hb₁, ha₁, hs₁.trans hs₂⟩

theorem NoEmptyLive.back {m m' : Mem} (h : NoEmptyLive m) (hk : LBack m m') : NoEmptyLive m' := by
  intro b blk' hb ha
  obtain ⟨blk, hb₀, ha₀, hs⟩ := hk b blk' hb ha
  rw [← hs]; exact h b blk hb₀ ha₀

theorem _root_.VerifiedCC.Proof.CStep.Shape.lback {m m' : Mem} (h : VerifiedCC.Proof.CStep.Shape m m') : LBack m m' := by
  intro b blk' hb ha
  obtain ⟨blk, hb₀, hs, -, hal, -⟩ := h.back b blk' hb
  exact ⟨blk, hb₀, by rw [← hal]; exact ha, hs.symm⟩

theorem lb_update {m : Mem} {b : BlockId} {blk blk' : Block} (hb : m.blocks b = some blk) (h : SameSkel blk blk') :
    LBack m (m.update b blk') :=
  (VerifiedCC.Proof.CStep.Shape.update hb h).lback

theorem lb_of_blocks {m m' : Mem} (hb : m'.blocks = m.blocks) : LBack m m' :=
  fun _ blk' h ha => ⟨blk', by rw [← hb]; exact h, ha, rfl⟩

theorem lb_commit (m : Mem) (p : Ptr) (s : Bool) : LBack m (m.commit p s) := lb_of_blocks (commit_blocks m p s)

theorem lb_commitAdd (m : Mem) (p : Ptr) (k : Int) : LBack m (m.commitAdd p k) := by
  unfold Mem.commitAdd
  split
  · exact LBack.refl m
  · exact lb_commit m p _

theorem lb_bumpAmb (m : Mem) : LBack m m.bumpAmb := lb_of_blocks rfl

theorem lb_zeroPick {m m' : Mem} {ok p b} (h : Mem.ZeroPick m ok p b m') : LBack m m' := by
  cases h <;> first | exact LBack.refl _ | exact lb_commit _ _ _

theorem lb_reveal {m m' : Mem} {b : BlockId} {a : Nat} (h : Reveal m b m' a) : LBack m m' := by
  cases h with
  | known => exact LBack.refl m
  | fresh hb => exact lb_update hb ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem lb_vaOvfNext {m m' : Mem} {b : BlockId} {o : Nat} {np : Ptr} (h : VaOvfNext m b o m' np) : LBack m m' := by
  cases h with
  | inBlock => exact LBack.refl _
  | past _ _ hr => exact lb_reveal hr

theorem lb_expose {m m' : Mem} {b : BlockId} {a : Nat} (h : Expose m b m' a) : LBack m m' := by
  cases h with
  | mk hr hb => exact (lb_reveal hr).trans (lb_update hb ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem lb_ptrToInt {m m' : Mem} {p : Ptr} {v : BitVec 64} (h : PtrToInt m p m' v) : LBack m m' := by
  cases h with
  | blk _ _ he => exact lb_expose he
  | addr => exact LBack.refl m
  | amb he => exact lb_expose he

theorem lb_revealDead {m m' : Mem} {p : Ptr} (h : RevealDead m p m') : LBack m m' := by
  cases h with
  | known => exact LBack.refl m
  | none => exact LBack.refl m
  | other => exact LBack.refl m
  | fresh hb => exact lb_update hb ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem lb_exposeFrags {m m' : Mem} {bs : List AByte} (h : ExposeFrags m bs m') : LBack m m' := by
  induction h with
  | nil => exact LBack.refl _
  | fragLive _ hp _ ih => exact (lb_ptrToInt hp).trans ih
  | fragDead _ hd _ ih => exact (lb_revealDead hd).trans ih
  | other _ _ ih => exact ih

theorem lb_revealPtr {m m' : Mem} {p : Ptr} (h : RevealPtr m p m') : LBack m m' := by
  cases h with
  | blk hr => exact lb_reveal hr
  | addr => exact LBack.refl m
  | amb hr => exact lb_reveal hr

theorem lb_revealFrags {m m' : Mem} {bs : List AByte} (h : RevealFrags m bs m') : LBack m m' := by
  induction h with
  | nil => exact LBack.refl _
  | fragLive _ hp _ ih => exact (lb_revealPtr hp).trans ih
  | fragDead _ hd _ ih => exact (lb_revealDead hd).trans ih
  | other _ _ ih => exact ih

theorem lb_decode {m m' : Mem} {c : Chunk} {bs : List AByte} {v : Val} (h : Decode m c bs m' v) : LBack m m' := by
  cases h with
  | ptrWhole => exact LBack.refl m
  | ptrInts _ he _ _ => exact (lb_revealFrags he).trans (lb_bumpAmb _)
  | int he _ => exact lb_exposeFrags he
  | bool he _ _ => exact lb_exposeFrags he
  | flt he _ => exact lb_exposeFrags he
  | cplx he _ => exact lb_exposeFrags he
  | indet _ _ he _ => exact lb_exposeFrags he
  | ptrIndet _ he _ => exact lb_revealFrags he
  | fnWhole _ => exact LBack.refl m
  | fnInts _ he _ _ => exact lb_revealFrags he
  | fnIndet _ he _ => exact lb_revealFrags he

theorem lb_load {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b : BlockId} {off : Nat} {v : Val}
    (h : Load m c al p b off m' v) : LBack m m' := by
  cases h with
  | mk _ _ hd => exact (lb_commit m p true).trans (lb_decode hd)

theorem lb_loadV {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (h : LoadV m c al p b off m' v) : LBack m m' := by
  rcases Mem.loadV_frame h with h | ⟨m₀, v₀, blk, bs, hl, hb₀, rfl, -⟩ | ⟨_, _, blk, bs, _, -, hbw, -, hlw⟩
  · exact lb_load h
  · exact (lb_load hl).trans (lb_update (blk := blk) (blk' := setBytes blk off bs) hb₀ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · exact (lb_update (blk := blk) (blk' := setBytes blk off bs) hbw ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩).trans (lb_load hlw)

theorem lb_store {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {v : Val} {b : BlockId} {off : Nat}
    (h : Store m c al p v b off m') : LBack m m' := by
  cases h with
  | @mk blk bs _ hb _ _ =>
    exact (lb_commit m p true).trans
      (lb_update (blk := blk) (blk' := setBytes blk off bs) (by rw [commit_blocks]; exact hb) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem lb_initialise {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {v : Val} {b : BlockId} {off : Nat}
    (h : Initialise m c al p v b off m') : LBack m m' := by
  cases h with
  | @mk blk bs _ hb _ =>
    exact (lb_commit m p true).trans
      (lb_update (blk := blk) (blk' := setBytes blk off bs) (by rw [commit_blocks]; exact hb) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem lb_copy (m : Mem) (d s : Ptr) {bd : BlockId} {blkd : Block} (hb : m.blocks bd = some blkd) (od : Nat)
    (bs : List AByte) : LBack m (((m.commit d true).commit s true).update bd (setBytes blkd od bs)) :=
  ((lb_commit m d true).trans (lb_commit _ s true)).trans
    (lb_update (blk := blkd) (blk' := setBytes blkd od bs) (by rw [commit_blocks, commit_blocks]; exact hb)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem lb_setAt (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) : LBack m (m.setAt b off bs) := by
  unfold Mem.setAt
  split
  · next blk hb => exact lb_update (blk := blk) (blk' := setBytes blk off bs) hb ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact LBack.refl m

theorem lb_setLive (m : Mem) (b : BlockId) (off : Nat) (x : Bool) : LBack m (m.setLive b off x) := lb_of_blocks rfl

theorem lb_vaPtrField {m m' : Mem} {bs : List AByte} {q : Ptr} (h : VaPtrField m bs m' q) : LBack m m' := by
  cases h with
  | dec h => exact lb_decode h
  | none _ => exact LBack.refl m

theorem lb_vaListGet {m m' : Mem} {p : Ptr} {b : BlockId} {off gp : Nat} {ovf reg : Ptr}
    (h : VaListGet m p b off m' gp ovf reg) : LBack m m' := by
  cases h with
  | mk _ _ h₁ h₂ h₃ =>
    exact (lb_commit m p true).trans ((lb_decode h₁).trans ((lb_vaPtrField h₂).trans (lb_vaPtrField h₃)))

theorem lb_vaListGetFp {m m' : Mem} {p : Ptr} {b : BlockId} {off fo : Nat} {ovf reg : Ptr}
    (h : VaListGetFp m p b off m' fo ovf reg) : LBack m m' := by
  cases h with
  | mk _ _ h₁ h₂ h₃ =>
    exact (lb_commit m p true).trans ((lb_decode h₁).trans ((lb_vaPtrField h₂).trans (lb_vaPtrField h₃)))

theorem lb_bfRead {m m' : Mem} {bf : BitFieldLayout} {b : BlockId} {o : Nat} {v : Val}
    (h : BFRead m bf b o m' v) : LBack m m' := by
  cases h with
  | mk _ he => exact lb_exposeFrags he

theorem lb_bfWrite {m m' : Mem} {bf : BitFieldLayout} {b : BlockId} {o : Nat} {x : Int}
    (h : BFWrite m bf b o x m') : LBack m m' := by
  cases h with
  | mk _ he hb₁ _ => exact (lb_exposeFrags he).trans (lb_update hb₁ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem lb_loadAgg {m m' : Mem} {n al : Nat} {p : Ptr} {b : BlockId} {off : Nat} {bs : List AByte}
    (h : LoadAgg m n al p b off m' bs) : LBack m m' := by
  cases h with
  | mk _ _ => exact lb_commit m p true

theorem lb_storeAgg {m m' : Mem} {n al : Nat} {p : Ptr} {bs : List AByte} {b : BlockId} {off : Nat}
    (h : StoreAgg m n al p bs b off m') : LBack m m' := by
  cases h with
  | @mk blk _ hb _ _ =>
    exact (lb_commit m p true).trans
      (lb_update (blk := blk) (blk' := setBytes blk off bs) (by rw [commit_blocks]; exact hb) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem lb_observe (m : Mem) (p q : Ptr) (r : Bool) : LBack m (m.observe p q r) := lb_of_blocks rfl

theorem lb_sameObj {m m' : Mem} {p q : Ptr} {b : BlockId} {o₁ o₂ : Nat} (h : SameObj m p q m' b o₁ o₂) :
    LBack m m' := by
  cases h with
  | blk => exact LBack.refl m
  | ambFirst => exact lb_commit _ _ _
  | ambSecond => exact lb_commit _ _ _
  | firstAmb => exact lb_commit _ _ _
  | secondAmb => exact lb_commit _ _ _
  | ambSame => exact LBack.refl m
  | ambLink => exact lb_of_blocks rfl
  | ambUpLow => exact (lb_commit _ _ _).trans (lb_commit _ _ _)
  | ambLowUp => exact (lb_commit _ _ _).trans (lb_commit _ _ _)

theorem lb_conv {T : Target} {P : LeanCFrontend.Ast.Program} {m m' : Mem} {k : LeanCFrontend.Ast.ConvKind}
    {s d : LeanCFrontend.Ast.CType} {v v' : Val} (h : Conv T P m k s d v m' v') : LBack m m' := by
  cases h with
  | ptrToInt _ _ _ hp => exact lb_ptrToInt hp
  | intToPtr => exact lb_bumpAmb m
  | _ => exact LBack.refl m

/-- **A reduction step makes no live block** (`red_pres`'s cases). -/
theorem red_lback {X : Ctx} {r r' : RExpr} {m m' : Mem} (h : Red X r m r' m') : LBack m m' := by
  induction h with
  | load _ _ hl => exact lb_loadV hl
  | conv hc => exact lb_conv hc
  | ptrEq _ _ _ => exact lb_observe _ _ _ _
  | ptrRel _ _ hs => exact lb_sameObj hs
  | ptrAdd => exact lb_commitAdd _ _ _
  | member => exact lb_commitAdd _ _ _
  | complexPartLoc => exact lb_commitAdd _ _ _
  | ptrDiff _ hs => exact lb_sameObj hs
  | assign _ _ _ hs => exact lb_store hs
  | vmPtrAdd => exact lb_commitAdd _ _ _
  | vmPtrDiff _ hs => exact lb_sameObj hs
  | overflow _ _ _ _ hs => exact lb_store hs
  | memcpy _ _ _ _ hb => exact lb_copy _ _ _ hb _ _
  | compound _ _ _ hl hc₁ _ _ hc₂ hs =>
    exact (lb_loadV hl).trans ((lb_conv hc₁).trans ((lb_conv hc₂).trans (lb_store hs)))
  | ptrCompound _ _ _ hl _ hs => exact (lb_loadV hl).trans ((lb_commitAdd _ _ _).trans (lb_store hs))
  | incDec _ _ _ _ _ hl _ hs => exact (lb_loadV hl).trans (lb_store hs)
  | ptrIncDec _ _ hl _ hs => exact (lb_loadV hl).trans ((lb_commitAdd _ _ _).trans (lb_store hs))
  | vmPtrCompound _ _ _ hl _ hs => exact (lb_loadV hl).trans ((lb_commitAdd _ _ _).trans (lb_store hs))
  | vmPtrIncDec _ _ hl _ hs => exact (lb_loadV hl).trans ((lb_commitAdd _ _ _).trans (lb_store hs))
  | vlaBoundL _ _ _ _ _ _ hi => exact lb_initialise hi
  | litStartAgg _ _ _ _ _ _ hblk => exact lb_update hblk ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | litZero _ _ _ _ _ _ _ hblk => exact lb_update hblk ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | litZeroAgg _ _ _ _ _ _ _ hblk => exact lb_update hblk ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | litString _ _ _ _ _ _ _ _ _ hblk => exact lb_update hblk ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | litStore _ _ _ _ _ _ _ hst => exact lb_initialise hst
  | litStoreBF _ _ _ _ _ _ hw => exact lb_bfWrite hw
  | litBFIndet _ _ _ _ _ _ _ hw => exact lb_bfWrite hw
  | litZeroBF _ _ _ _ _ hw => exact lb_bfWrite hw
  | vaStart => exact ((lb_commit _ _ _).trans (lb_setAt _ _ _ _)).trans (lb_setLive _ _ _ _)
  | vaEnd => exact (lb_commit _ _ _).trans (lb_setLive _ _ _ _)
  | vaCopy =>
    exact (lb_commit _ _ _).trans (((lb_commit _ _ _).trans (lb_setAt _ _ _ _)).trans (lb_setLive _ _ _ _))
  | vaArgReg _ _ hg _ _ hl =>
    exact (lb_vaListGet hg).trans ((lb_commitAdd _ _ _).trans ((lb_load hl).trans (lb_setAt _ _ _ _)))
  | vaArgOvf _ _ hg _ _ _ _ _ hl _ _ _ _ _ hn =>
    exact (lb_vaListGet hg).trans ((lb_commit _ _ _).trans ((lb_load hl).trans
      ((lb_vaOvfNext hn).trans (lb_setAt _ _ _ _))))
  | vaArgSse _ _ hg _ _ hl =>
    exact (lb_vaListGetFp hg).trans ((lb_commitAdd _ _ _).trans ((lb_load hl).trans (lb_setAt _ _ _ _)))
  | vaArgSseOvf _ _ hg _ _ hl _ _ _ _ hn =>
    exact (lb_vaListGetFp hg).trans ((lb_commit _ _ _).trans ((lb_load hl).trans
      ((lb_vaOvfNext hn).trans (lb_setAt _ _ _ _))))
  | fcompound _ _ _ hl hc₁ _ _ hc₂ hs =>
    exact (lb_loadV hl).trans ((lb_conv hc₁).trans ((lb_conv hc₂).trans (lb_store hs)))
  | fincDec _ _ _ hl _ hs => exact (lb_loadV hl).trans (lb_store hs)
  | intPtrAdd _ _ _ hl _ hc hs =>
    exact (lb_loadV hl).trans ((lb_commitAdd _ _ _).trans ((lb_conv hc).trans (lb_store hs)))
  | loadNullptr _ _ hl => exact lb_load hl
  | assignNullptr _ _ _ _ hs => exact lb_store hs
  | bfLoad _ _ _ hr => exact (lb_commit _ _ _).trans (lb_bfRead hr)
  | bfAssign _ _ _ _ _ _ hw => exact (lb_commit _ _ _).trans (lb_bfWrite hw)
  | bfAssignIndet _ _ _ _ _ _ _ hw => exact (lb_commit _ _ _).trans (lb_bfWrite hw)
  | bfCompound _ _ _ _ _ hr hc₁ _ _ hc₂ hw =>
    exact (lb_commit _ _ _).trans ((lb_bfRead hr).trans ((lb_conv hc₁).trans ((lb_conv hc₂).trans (lb_bfWrite hw))))
  | bfIncDec _ _ _ _ _ _ _ hr _ hw => exact (lb_commit _ _ _).trans ((lb_bfRead hr).trans (lb_bfWrite hw))
  | bfFCompound _ _ _ _ _ hr hc₁ _ _ hc₂ _ hw =>
    exact (lb_commit _ _ _).trans ((lb_bfRead hr).trans ((lb_conv hc₁).trans ((lb_conv hc₂).trans (lb_bfWrite hw))))
  | loadAgg _ _ _ _ _ hl => exact lb_loadAgg hl
  | assignAgg _ _ _ _ _ _ _ hs _ _ => exact lb_storeAgg hs
  | memberVal _ _ _ _ hd => exact lb_decode hd
  | defer _ _ _ _ _ hb hb₂ _ ih => exact ih.trans (lb_update hb₂ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  | pendFire hb => exact lb_update hb ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | @compoundHeld _ _ _ _ _ _ bs _ _ _ _ _ off blk _ _ _ _ _ _ hb _ ih =>
    exact (lb_update (blk' := Mem.setBytes blk off bs) hb ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩).trans ih
  | @vmCompoundHeld _ _ _ _ _ _ _ _ _ bs _ _ _ _ _ _ off blk _ _ _ _ _ hb _ ih =>
    exact (lb_update (blk' := Mem.setBytes blk off bs) hb ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩).trans ih
  | memcpyZero _ _ hZd hZs => exact (lb_zeroPick hZd).trans (lb_zeroPick hZs)
  | _ => exact LBack.refl _

/-- **A reduction step keeps no live block empty.** -/
theorem NoEmptyLive.red {X : Ctx} {r r' : RExpr} {m m' : Mem} (h : NoEmptyLive m) (hs : Red X r m r' m') :
    NoEmptyLive m' :=
  h.back (red_lback hs)

/-! ### Allocations -/

/-- An allocation of a non-empty block keeps no live block empty. -/
theorem NoEmptyLive.alloc {m : Mem} (h : NoEmptyLive m) {n : Nat} (hn : 0 < n) (al : Nat) (ty : DeclTy) (k : BlockKind)
    (o : Owner) (rl : Bool) : NoEmptyLive (m.alloc n al ty k o rl).1 := by
  intro b blk hb ha
  simp only [Mem.alloc, Mem.update] at hb
  by_cases e : b = m.next
  · simp only [e, ↓reduceIte, Option.some.injEq] at hb; subst hb; exact hn
  · simp only [e, ↓reduceIte] at hb; exact h b blk hb ha

/-- **An allocation of an activation's locals keeps no live block
empty**, its locals not empty (`ActTy`). -/
theorem allocLocals_noEmpty {L : Linked} {a : Act} {m : Mem} {xs : List String} {a' : Act} {m' : Mem}
    {bs : List BlockId} (h : AllocLocals L a m xs a' m' bs) : ActTy L a → NoEmptyLive m → NoEmptyLive m' := by
  induction h with
  | nil => exact fun _ hne => hne
  | cons hx hn _ _ ih =>
    exact fun hty hne => ih (hty.bind rfl rfl) (hne.alloc ((hty _ _ hx).2 _ hn) _ _ _ _ _)

end VerifiedCC.Logic.VCG
