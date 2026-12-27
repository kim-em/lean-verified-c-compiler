/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbKeep

/-!
# The ambiguity state only grows along a leaf's run

`AmbMono m m'`: the choices `m` made stay made, its ambiguity classes
only merge, a choice of an identifier's class stays made through the
merges, and the constraints grow by a prefix. These are `KeepsOn`'s
ambiguity clauses (TrackerTheorems/Logic/KeepsOn.lean: `choice`, `rep`,
`choiceKept`, `cons`), which the view's postcondition does not give of
the real memory: the real run commits (`Mem.commit`) where the view's
pointers are literal.

Every redex step of the fragment keeps it (`red_mono`): a commit records
a choice only for a class with none (`ambMono_commit`), a link
(`SameObj.ambLink`) merges two classes with no choice, a pointer
equality prepends a constraint (`Mem.observe`), and every other memory
operation leaves the three parts as they are (`AmbSame`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
open TrackerTheorems.Run

/-- **The ambiguity state only grows** (module documentation). -/
structure AmbMono (m m' : Mem) : Prop where
  choice : ∀ i v, m.ambChoice i = some v → m'.ambChoice i = some v
  rep : ∀ i j, m.ambRep i = m.ambRep j → m'.ambRep i = m'.ambRep j
  choiceKept : ∀ i c, m.choiceOf i = some c → m'.choiceOf i = some c
  cons : ∃ cs, m'.constraints = cs ++ m.constraints

/-- The choices, classes and constraints as they were. -/
def AmbSame (m m' : Mem) : Prop :=
  m'.ambChoice = m.ambChoice ∧ m'.ambRep = m.ambRep ∧ m'.constraints = m.constraints

namespace AmbMono

theorem refl (m : Mem) : AmbMono m m :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, ⟨[], rfl⟩⟩

theorem trans {m₁ m₂ m₃ : Mem} (h₁ : AmbMono m₁ m₂) (h₂ : AmbMono m₂ m₃) : AmbMono m₁ m₃ := by
  refine ⟨fun i v h => h₂.choice i v (h₁.choice i v h), fun i j h => h₂.rep i j (h₁.rep i j h),
    fun i c h => h₂.choiceKept i c (h₁.choiceKept i c h), ?_⟩
  obtain ⟨cs₁, e₁⟩ := h₁.cons
  obtain ⟨cs₂, e₂⟩ := h₂.cons
  exact ⟨cs₂ ++ cs₁, by rw [e₂, e₁, List.append_assoc]⟩

theorem of_same {m m' : Mem} (h : AmbSame m m') : AmbMono m m' := by
  obtain ⟨hc, hr, hk⟩ := h
  refine ⟨fun i v e => by rw [hc]; exact e, fun i j e => by rw [hr]; exact e,
    fun i c e => by simp only [Mem.choiceOf, hc, hr]; exact e, ⟨[], by rw [hk]; rfl⟩⟩

theorem of_eq {m m' : Mem} (e : m' = m) : AmbMono m m' := by subst e; exact refl _

end AmbMono

namespace AmbSame

theorem refl (m : Mem) : AmbSame m m := ⟨rfl, rfl, rfl⟩

theorem trans {m₁ m₂ m₃ : Mem} (h₁ : AmbSame m₁ m₂) (h₂ : AmbSame m₂ m₃) : AmbSame m₁ m₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.trans h₁.2.2⟩

end AmbSame

theorem ambSame_update (m : Mem) (b : BlockId) (blk : Block) : AmbSame m (m.update b blk) := ⟨rfl, rfl, rfl⟩

theorem ambSame_freeAll : ∀ (m : Mem) (bs : List BlockId), AmbSame m (m.freeAll bs)
  | _, [] => .refl _
  | m, b :: bs => by
    simp only [Mem.freeAll]
    split
    · exact (show AmbSame m (m.free _ _) from ⟨rfl, rfl, rfl⟩).trans (ambSame_freeAll _ bs)
    · exact ambSame_freeAll m bs

theorem ambSame_alloc (m : Mem) (n al : Nat) (ty : DeclTy) (kd : BlockKind) (ow : Owner) (rl : Bool) :
    AmbSame m (m.alloc n al ty kd ow rl).1 := ⟨rfl, rfl, rfl⟩

theorem ambSame_reveal {m m' : Mem} {b : BlockId} {a : Nat} (h : Reveal m b m' a) : AmbSame m m' := by
  cases h <;> first | exact .refl _ | exact ambSame_update _ _ _

theorem ambSame_revealDead {m m' : Mem} {q : Ptr} (h : RevealDead m q m') : AmbSame m m' := by
  cases h <;> first | exact .refl _ | exact ambSame_update _ _ _

theorem ambSame_expose {m m' : Mem} {b : BlockId} {a : Nat} (h : Expose m b m' a) : AmbSame m m' := by
  cases h with
  | mk hr _ => exact (ambSame_reveal hr).trans (ambSame_update _ _ _)

theorem ambSame_ptrToInt {m m' : Mem} {q : Ptr} {v : BitVec 64} (h : PtrToInt m q m' v) : AmbSame m m' := by
  cases h with
  | blk _ _ he => exact ambSame_expose he
  | addr => exact .refl _
  | amb he => exact ambSame_expose he

theorem ambSame_revealPtr {m m' : Mem} {q : Ptr} (h : RevealPtr m q m') : AmbSame m m' := by
  cases h with
  | blk hr => exact ambSame_reveal hr
  | addr => exact .refl _
  | amb hr => exact ambSame_reveal hr

theorem ambSame_exposeFrags {m m' : Mem} {bs : List AByte} (h : ExposeFrags m bs m') : AmbSame m m' := by
  induction h with
  | nil => exact .refl _
  | fragLive _ hp _ ih => exact (ambSame_ptrToInt hp).trans ih
  | fragDead _ hd _ ih => exact (ambSame_revealDead hd).trans ih
  | other _ _ ih => exact ih

theorem ambSame_revealFrags {m m' : Mem} {bs : List AByte} (h : RevealFrags m bs m') : AmbSame m m' := by
  induction h with
  | nil => exact .refl _
  | fragLive _ hp _ ih => exact (ambSame_revealPtr hp).trans ih
  | fragDead _ hd _ ih => exact (ambSame_revealDead hd).trans ih
  | other _ _ ih => exact ih

theorem ambSame_decode {m m' : Mem} {c : Chunk} {bs : List AByte} {v : Val} (h : Decode m c bs m' v) :
    AmbSame m m' := by
  cases h with
  | ptrWhole => exact .refl _
  | ptrInts _ hr => exact (ambSame_revealFrags hr).trans ⟨rfl, rfl, rfl⟩
  | int he => exact ambSame_exposeFrags he
  | bool he => exact ambSame_exposeFrags he
  | flt he => exact ambSame_exposeFrags he
  | cplx he => exact ambSame_exposeFrags he
  | indet _ _ he => exact ambSame_exposeFrags he
  | ptrIndet _ hr => exact ambSame_revealFrags hr
  | fnWhole => exact .refl _
  | fnInts _ hr => exact ambSame_revealFrags hr
  | fnIndet _ hr => exact ambSame_revealFrags hr

/-- **A commit records a choice only for a class with none.** -/
theorem ambMono_commit (m : Mem) (p : Ptr) (second : Bool) : AmbMono m (m.commit p second) := by
  unfold Mem.commit
  split
  · rename_i i _
    split
    · rename_i hn
      simp only [Mem.choiceOf] at hn
      refine ⟨fun r v e => ?_, fun _ _ h => h, fun k c e => ?_, ⟨[], rfl⟩⟩
      · show (if r = m.ambRep i then some second else m.ambChoice r) = some v
        by_cases hr : r = m.ambRep i
        · subst hr; rw [hn] at e; cases e
        · simp only [hr, ite_false]; exact e
      · show (if m.ambRep k = m.ambRep i then some second else m.ambChoice (m.ambRep k)) = some c
        simp only [Mem.choiceOf] at e
        by_cases hr : m.ambRep k = m.ambRep i
        · rw [hr, hn] at e; cases e
        · simp only [hr, ite_false]; exact e
    · exact .refl _
  · exact .refl _

theorem ambMono_commitAdd (m : Mem) (q : Ptr) (k : Int) : AmbMono m (m.commitAdd q k) := by
  unfold Mem.commitAdd; split
  · exact .refl _
  · exact ambMono_commit _ _ _

theorem ambMono_load {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (h : Load m c al p b off m' v) : AmbMono m m' := by
  cases h with
  | mk _ _ hd => exact (ambMono_commit m p true).trans (.of_same (ambSame_decode hd))

theorem ambMono_pickAt {m m' : Mem} {b off : Nat} {xs : List (BitVec 8)} (h : PickAt m b off xs m') :
    AmbMono m m' := by
  cases h with
  | mk _ _ _ => exact .of_same (ambSame_update _ _ _)

theorem ambMono_loadV {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (h : m.LoadV c al p b off m' v) : AmbMono m m' := by
  cases h with
  | char hc =>
    cases hc with
    | load hL => exact ambMono_load hL
    | regLike hL => exact ambMono_load hL
    | undef hL => exact ambMono_load hL
    | pick hL _ _ _ => exact (ambMono_load hL).trans (.of_same (ambSame_update _ _ _))
  | wide _ _ _ hpk hL => exact (ambMono_pickAt hpk).trans (ambMono_load hL)
  | other _ hL => exact ambMono_load hL

theorem ambMono_store {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {v : Val} {b off : Nat}
    (h : m.Store c al p v b off m') : AmbMono m m' := by
  cases h with
  | mk => exact (ambMono_commit m p true).trans (.of_same (ambSame_update _ _ _))

theorem ambMono_initialise {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {v : Val} {b off : Nat}
    (h : m.Initialise c al p v b off m') : AmbMono m m' := by
  cases h with
  | mk => exact (ambMono_commit m p true).trans (.of_same (ambSame_update _ _ _))

/-- **A link merges two classes with no choice.** -/
theorem ambMono_link {m : Mem} {i j : Nat} (_hi : m.choiceOf i = none) (hj : m.choiceOf j = none) :
    AmbMono m (m.link i j) := by
  refine ⟨fun _ _ e => e, fun x y e => ?_, fun k c e => ?_, ⟨[], rfl⟩⟩
  · show (if m.ambRep x = m.ambRep j then m.ambRep i else m.ambRep x) =
      (if m.ambRep y = m.ambRep j then m.ambRep i else m.ambRep y)
    rw [e]
  · show m.ambChoice (if m.ambRep k = m.ambRep j then m.ambRep i else m.ambRep k) = some c
    by_cases hk : m.ambRep k = m.ambRep j
    · simp only [Mem.choiceOf] at e hj; rw [hk, hj] at e; cases e
    · simp only [hk, ite_false]; exact e

theorem ambMono_sameObj {m m' : Mem} {p q : Ptr} {bk : BlockId} {o₁ o₂ : Nat} (h : SameObj m p q m' bk o₁ o₂) :
    AmbMono m m' := by
  cases h with
  | blk | ambSame => exact .refl _
  | ambFirst | ambSecond | firstAmb | secondAmb => exact ambMono_commit _ _ _
  | ambLink _ hi hj => exact ambMono_link hi hj
  | ambUpLow | ambLowUp => exact (ambMono_commit _ _ _).trans (ambMono_commit _ _ _)

theorem ambMono_observe (m : Mem) (p q : Ptr) (r : Bool) : AmbMono m (m.observe p q r) :=
  ⟨fun _ _ e => e, fun _ _ e => e, fun _ _ e => e, ⟨[_], rfl⟩⟩

end VerifiedCC.Logic.VCG

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

set_option maxHeartbeats 4000000 in
/-- **A redex step of the fragment only grows the ambiguity state.** -/
theorem red_mono {X : Ctx} {r m r' m'} (hs : Red X r m r' m') (hf : rfragOK r = true) : AmbMono m m' := by
  induction hs
  case defer ih => exact (ih hf).trans (.of_same (ambSame_update _ _ _))
  case compoundHeld ih =>
    exact (AmbMono.of_same (ambSame_update _ _ _)).trans (ih (by
      simp only [rfragOK, rfragList, Bool.and_eq_true] at hf ⊢; exact ⟨hf.1, hf.2.1, hf.2.2.1, trivial⟩))
  case assign => exact ambMono_store ‹_›
  case assignNullptr => exact ambMono_store ‹_›
  case compound =>
    have hc := compound_convOK hf
    have e₁ := conv_mem hc.1 ‹Conv _ _ _ _ _ _ _ _ (Val.int _)›
    have e₂ := conv_mem hc.2 ‹Conv _ _ _ _ _ _ (Val.int _) _ _›
    exact (ambMono_loadV ‹_›).trans ((AmbMono.of_eq e₁).trans ((AmbMono.of_eq e₂).trans (ambMono_store ‹_›)))
  case ptrCompound => exact ((ambMono_loadV ‹_›).trans (ambMono_commitAdd _ _ _)).trans (ambMono_store ‹_›)
  case incDec => exact (ambMono_loadV ‹_›).trans (ambMono_store ‹_›)
  case ptrIncDec => exact ((ambMono_loadV ‹_›).trans (ambMono_commitAdd _ _ _)).trans (ambMono_store ‹_›)
  case pendFire => exact .of_same (ambSame_update _ _ _)
  case load => exact ambMono_loadV ‹_›
  case loadNullptr => exact ambMono_load ‹_›
  case conv => exact .of_eq (conv_mem (convOK_any hf) ‹_›)
  case ptrEq => exact ambMono_observe _ _ _ _
  case ptrRel => exact ambMono_sameObj ‹_›
  case ptrDiff => exact ambMono_sameObj ‹_›
  case ptrAdd => exact ambMono_commitAdd _ _ _
  all_goals first
    | exact .refl _
    | (exfalso; first | red_vac | kind_vac)
    | skip

end VerifiedCC.Logic.VCG
