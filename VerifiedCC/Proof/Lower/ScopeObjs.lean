/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Frames
import VerifiedCC.Proof.CStep.Jump

/-!
# The blocks of the scopes are objects

`StateObjs s`: every block of a scope of `s` not yet left (the current
continuation's and the suspended frames', as `Progress.MemOK` lists
them) is an object, not a function's block. The lowered code accesses an
automatic object through `Mem.Resolve` and `Mem.PtrAdd`, which need an
object, also where C's step does not (`C.Step.initZero`); this invariant
(a field of the overall relation's `Inv`) supplies it.

It holds along every C step (`stateObjs_step`): every memory operation
makes no new non-object block (`FunBack`: a block that is not an object
was one before, at the same identifier: every allocation is of an
object, every update keeps the kind), and the scopes a step enters are
freshly allocated objects (`allocLocals_objs`, `bindParams_objs`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress

/-- The blocks `bs` are objects (where they exist). -/
def ScopeObjs (m : Mem) (bs : List BlockId) : Prop := ∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.isObject = true

/-- **The blocks of the scopes of a state are objects.** -/
def StateObjs : State → Prop
  | .stmt _ k _ stk m | .expr _ _ k _ stk m | .ret _ k _ stk m => ScopeObjs m (k.scopes ++ stkScopes stk)
  | .wait stk m => ScopeObjs m (stkScopes stk)
  | .emit _ s => StateObjs s
  | _ => True

/-- Every block of `m'` that is not an object is one of `m`. -/
def FunBack (m m' : Mem) : Prop :=
  ∀ b blk', m'.blocks b = some blk' → blk'.isObject = false → ∃ blk, m.blocks b = some blk ∧ blk.isObject = false

theorem FunBack.refl (m : Mem) : FunBack m m := fun _ blk h hf => ⟨blk, h, hf⟩

theorem funBack_endEnvWrite (m : Mem) (p : Option C.Ptr) : FunBack m (m.endEnvWrite p) := by
  intro b blk' h hf
  obtain ⟨blk, hb, rfl | rfl⟩ := C.Mem.endEnvWrite_blocks_some h
  · exact ⟨_, hb, hf⟩
  · exact ⟨_, hb, by simpa [Block.isObject] using hf⟩

theorem FunBack.trans {m₁ m₂ m₃ : Mem} (h₁ : FunBack m₁ m₂) (h₂ : FunBack m₂ m₃) : FunBack m₁ m₃ := by
  intro b blk h hf
  obtain ⟨blk₂, h₂', hf₂⟩ := h₂ b blk h hf
  exact h₁ b blk₂ h₂' hf₂

theorem FunBack.of_blocks {m m' : Mem} (h : m'.blocks = m.blocks) : FunBack m m' := by
  intro b blk hb hf; rw [h] at hb; exact ⟨blk, hb, hf⟩

theorem ScopeObjs.back {m m' : Mem} {bs : List BlockId} (h : ScopeObjs m bs) (hk : FunBack m m') : ScopeObjs m' bs := by
  intro b hb blk' hblk'
  cases hob : blk'.isObject
  · obtain ⟨blk, h1, h2⟩ := hk b blk' hblk' hob
    rw [h b hb blk h1] at h2; cases h2
  · rfl

theorem ScopeObjs.sub {m : Mem} {bs bs' : List BlockId} (h : ScopeObjs m bs) (hs : ∀ b ∈ bs', b ∈ bs) :
    ScopeObjs m bs' := fun b hb => h b (hs b hb)

theorem ScopeObjs.append {m : Mem} {bs bs' : List BlockId} (h : ScopeObjs m bs) (h' : ScopeObjs m bs') :
    ScopeObjs m (bs ++ bs') := by
  intro b hb; rcases List.mem_append.1 hb with hb | hb
  · exact h b hb
  · exact h' b hb

/-! ### Memory operations -/

section
open VerifiedCC.C.Mem

/-- An update with a block of the same kind (an object, if it was). -/
theorem funBack_update {m : Mem} {b : BlockId} {blk : Block}
    (h : blk.isObject = false → ∃ blk₀, m.blocks b = some blk₀ ∧ blk₀.isObject = false) : FunBack m (m.update b blk) := by
  intro b' blk' hb' hf
  rw [update_blocks] at hb'
  split at hb'
  · subst b'; cases hb'; exact h hf
  · exact ⟨blk', hb', hf⟩

theorem funBack_update_of {m : Mem} {b : BlockId} {blk₀ blk : Block} (hb : m.blocks b = some blk₀)
    (h : blk.isObject = blk₀.isObject) : FunBack m (m.update b blk) :=
  funBack_update fun hf => ⟨blk₀, hb, h ▸ hf⟩

theorem funBack_commit (m : Mem) (p : Ptr) (s : Bool) : FunBack m (m.commit p s) := .of_blocks (commit_blocks m p s)

theorem funBack_commitAdd (m : Mem) (p : Ptr) (k : Int) : FunBack m (m.commitAdd p k) :=
  .of_blocks (commitAdd_blocks m p k)

theorem funBack_alloc (m : Mem) (n al : Nat) (ty : DeclTy) (w : Bool) (o : Owner) (rl : Bool) :
    FunBack m (m.alloc n al ty (.object w) o rl).1 := by
  intro b blk hb hf
  rw [alloc_blocks] at hb
  split at hb
  · cases hb; cases hf
  · exact ⟨blk, hb, hf⟩

theorem funBack_free {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) : FunBack m (m.free b blk) := by
  intro b' blk' hb' hf
  rw [free_blocks] at hb'
  split at hb'
  · subst b'; cases hb'; exact ⟨blk, hb, hf⟩
  · exact ⟨blk', hb', hf⟩

theorem funBack_freeAll : ∀ (bs : List BlockId) (m : Mem), FunBack m (m.freeAll bs)
  | [], m => .refl m
  | b :: bs, m => by
    simp only [Mem.freeAll]
    split
    · rename_i blk hb
      exact (funBack_free hb).trans (funBack_freeAll bs _)
    · exact funBack_freeAll bs m

theorem funBack_reveal {m m' : Mem} {b : BlockId} {a : Nat} (h : Reveal m b m' a) : FunBack m m' := by
  cases h with
  | known => exact .refl _
  | fresh hb => exact funBack_update_of hb (by rfl)

theorem funBack_vaOvfNext {m m' : Mem} {b : BlockId} {o : Nat} {np : Ptr} (h : VaOvfNext m b o m' np) :
    FunBack m m' := by
  cases h with
  | inBlock => exact .refl _
  | past _ _ hr => exact funBack_reveal hr

theorem funBack_expose {m m' : Mem} {b a} (h : Expose m b m' a) : FunBack m m' := by
  cases h with
  | mk hr hb => exact (funBack_reveal hr).trans (funBack_update_of hb (by rfl))

theorem funBack_share {m m' : Mem} {b a} (h : Share m b m' a) : FunBack m m' := by
  cases h with
  | mk hr hb => exact (funBack_reveal hr).trans (funBack_update_of hb (by rfl))

theorem funBack_ptrToInt {m m' : Mem} {p v} (h : PtrToInt m p m' v) : FunBack m m' := by
  cases h with
  | blk _ _ h => exact funBack_expose h
  | addr => exact .refl _
  | amb h => exact funBack_expose h

theorem funBack_revealPtr {m m' : Mem} {q : Ptr} (h : RevealPtr m q m') : FunBack m m' := by
  cases h with
  | blk hr => exact funBack_reveal hr
  | addr => exact .refl _
  | amb hr => exact funBack_reveal hr

theorem funBack_revealDead {m m' : Mem} {p} (h : RevealDead m p m') : FunBack m m' := by
  cases h with
  | fresh hb => exact funBack_update_of hb (by rfl)
  | _ => exact .refl _

theorem funBack_revealShared {m m' : Mem} (h : RevealShared m m') : FunBack m m' := by
  induction h with
  | done => exact .refl _
  | step _ hr _ ih => exact (funBack_revealDead hr).trans ih
  | live _ _ hv _ ih => exact (funBack_reveal hv).trans ih

theorem funBack_exposeFrags {m m' : Mem} {bs} (h : ExposeFrags m bs m') : FunBack m m' := by
  induction h with
  | nil => exact .refl _
  | fragLive _ h _ ih => exact (funBack_ptrToInt h).trans ih
  | fragDead _ h _ ih => exact (funBack_revealDead h).trans ih
  | other _ _ ih => exact ih

theorem funBack_revealFrags {m m' : Mem} {bs} (h : RevealFrags m bs m') : FunBack m m' := by
  induction h with
  | nil => exact .refl _
  | fragLive _ h _ ih => exact (funBack_revealPtr h).trans ih
  | fragDead _ h _ ih => exact (funBack_revealDead h).trans ih
  | other _ _ ih => exact ih

theorem funBack_exposeClosure {roots} {m m' : Mem} (h : ExposeClosure roots m m') : FunBack m m' := by
  induction h with
  | done => exact .refl _
  | step h _ ih =>
    cases h with
    | mk _ _ _ h => exact (funBack_share h).trans ih

theorem funBack_readOK {m m' : Mem} {a v} (h : ReadOK m a v m') : FunBack m m' := by
  obtain ⟨_, _, _, _, _, h2, _, h4⟩ := h
  exact (funBack_exposeFrags h2).trans (funBack_exposeClosure h4)

theorem funBack_decode {m m' : Mem} {c bs v} (h : Decode m c bs m' v) : FunBack m m' := by
  cases h with
  | ptrWhole => exact .refl _
  | ptrInts _ h => exact (funBack_revealFrags h).trans (.of_blocks rfl)
  | int h => exact funBack_exposeFrags h
  | bool h => exact funBack_exposeFrags h
  | flt h => exact funBack_exposeFrags h
  | cplx h => exact funBack_exposeFrags h
  | indet _ _ h => exact funBack_exposeFrags h
  | ptrIndet _ h => exact funBack_revealFrags h
  | fnWhole => exact .refl _
  | fnInts _ h => exact funBack_revealFrags h
  | fnIndet _ h => exact funBack_revealFrags h

theorem funBack_load {m m' : Mem} {c al p b off v} (h : m.Load c al p b off m' v) : FunBack m m' := by
  cases h with
  | mk _ _ hd => exact (funBack_commit _ _ _).trans (funBack_decode hd)

theorem funBack_loadV {m m' : Mem} {c al p b off v} (h : m.LoadV c al p b off m' v) : FunBack m m' := by
  rcases loadV_frame h with h | ⟨_, _, _, _, hl, hb₀, rfl, -⟩ | ⟨_, _, _, _, _, -, hbw, -, hlw⟩
  · exact funBack_load h
  · exact (funBack_load hl).trans (funBack_update_of hb₀ (by rfl))
  · exact (funBack_update_of hbw (by rfl)).trans (funBack_load hlw)

theorem funBack_store {m m' : Mem} {c al p v b off} (h : m.Store c al p v b off m') : FunBack m m' := by
  cases h with
  | mk _ hb _ _ =>
    exact (funBack_commit _ _ _).trans (funBack_update_of (by rw [commit_blocks]; exact hb) (by rfl))

theorem funBack_initialise {m m' : Mem} {c al p v b off} (h : m.Initialise c al p v b off m') : FunBack m m' := by
  cases h with
  | mk _ hb _ =>
    exact (funBack_commit _ _ _).trans (funBack_update_of (by rw [commit_blocks]; exact hb) (by rfl))

theorem funBack_bfRead {m m' : Mem} {bf b o v} (h : m.BFRead bf b o m' v) : FunBack m m' := by
  cases h with
  | mk _ he => exact funBack_exposeFrags he

theorem funBack_bfWrite {m m' : Mem} {bf b o x} (h : m.BFWrite bf b o x m') : FunBack m m' := by
  cases h with
  | mk _ he hb₁ _ => exact (funBack_exposeFrags he).trans (funBack_update_of hb₁ (by rfl))
theorem funBack_storeAgg {m m' : Mem} {n al p bs b off} (h : m.StoreAgg n al p bs b off m') : FunBack m m' := by
  cases h with
  | mk _ hb _ _ =>
    exact (funBack_commit _ _ _).trans (funBack_update_of (by rw [commit_blocks]; exact hb) (by rfl))

theorem funBack_initAgg {m m' : Mem} {n al p bs b off} (h : m.InitAgg n al p bs b off m') : FunBack m m' := by
  cases h with
  | mk _ hb _ =>
    exact (funBack_commit _ _ _).trans (funBack_update_of (by rw [commit_blocks]; exact hb) (by rfl))

theorem funBack_loadAgg {m m' : Mem} {n al p b off bs} (h : m.LoadAgg n al p b off m' bs) : FunBack m m' := by
  cases h with
  | mk _ _ => exact funBack_commit _ _ _

theorem funBack_sameObj {m m' : Mem} {p q bk o₁ o₂} (h : m.SameObj p q m' bk o₁ o₂) : FunBack m m' := by
  cases h <;> first | exact .refl _ | exact funBack_commit _ _ _ | exact (funBack_commit _ _ _).trans (funBack_commit _ _ _) | exact .of_blocks rfl

theorem funBack_conv {T : Target} {P : LeanCFrontend.Ast.Program} {m m' : Mem} {k s d v v'} (h : Conv T P m k s d v m' v') : FunBack m m' := by
  cases h <;> first | exact .refl _ | (rename_i h; exact funBack_ptrToInt h) | exact .of_blocks rfl

-- Varargs.
theorem funBack_setAt (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) : FunBack m (m.setAt b off bs) := by
  unfold Mem.setAt
  split
  · next blk hb => exact funBack_update_of hb (by rfl)
  · exact .refl _

theorem funBack_vaPtrField {m m' : Mem} {bs : List AByte} {q : Ptr} (h : VaPtrField m bs m' q) : FunBack m m' := by
  cases h with
  | dec h => exact funBack_decode h
  | none _ => exact .refl _

theorem funBack_vaListGet {m m' : Mem} {p : Ptr} {b : BlockId} {off gp : Nat} {ovf reg : Ptr}
    (h : VaListGet m p b off m' gp ovf reg) : FunBack m m' := by
  cases h with
  | mk _ _ h₁ h₂ h₃ =>
    exact (funBack_commit _ _ _).trans ((funBack_decode h₁).trans ((funBack_vaPtrField h₂).trans (funBack_vaPtrField h₃)))

theorem funBack_vaListGetFp {m m' : Mem} {p : Ptr} {b : BlockId} {off fo : Nat} {ovf reg : Ptr}
    (h : VaListGetFp m p b off m' fo ovf reg) : FunBack m m' := by
  cases h with
  | mk _ _ h₁ h₂ h₃ =>
    exact (funBack_commit _ _ _).trans ((funBack_decode h₁).trans ((funBack_vaPtrField h₂).trans (funBack_vaPtrField h₃)))

theorem funBack_vaInstall (R O : BlockId) :
    ∀ (lay : List VaSlot) (m : Mem), FunBack m (m.vaInstall R O lay)
  | [], m => .refl m
  | x :: r, m => by
    simp only [Mem.vaInstall]
    exact (funBack_setAt _ _ _ _).trans ((FunBack.of_blocks rfl).trans (funBack_vaInstall R O r _))

/-- **The redex steps** make no new non-object block. -/
theorem funBack_red {X : Ctx} {r r' : RExpr} {m m' : Mem} (h : Red X r m r' m') : FunBack m m' := by
  induction h with
  | load _ _ hl => exact funBack_loadV hl
  | conv hc => exact funBack_conv hc
  | ptrRel _ _ hs => exact funBack_sameObj hs
  | ptrAdd => exact funBack_commitAdd _ _ _
  | member => exact funBack_commitAdd _ _ _
  | complexPartLoc => exact funBack_commitAdd _ _ _
  | ptrDiff _ hs => exact funBack_sameObj hs
  | assign _ _ _ hs _ => exact funBack_store hs
  | vmPtrAdd => exact funBack_commitAdd _ _ _
  | vmPtrDiff _ hs => exact funBack_sameObj hs
  | overflow _ _ _ _ hs => exact funBack_store hs
  | memcpy _ _ _ _ hb =>
    exact ((funBack_commit _ _ _).trans (funBack_commit _ _ _)).trans
      (funBack_update_of (by rw [commit_blocks, commit_blocks]; exact hb) (by rfl))
  | compound _ _ _ hl hc₁ _ _ hc₂ hs _ =>
    exact (funBack_loadV hl).trans ((funBack_conv hc₁).trans ((funBack_conv hc₂).trans (funBack_store hs)))
  | ptrCompound _ _ _ hl _ hs _ => exact (funBack_loadV hl).trans ((funBack_commitAdd _ _ _).trans (funBack_store hs))
  | incDec _ _ _ _ _ hl _ hs _ => exact (funBack_loadV hl).trans (funBack_store hs)
  | ptrIncDec _ _ hl _ hs _ => exact (funBack_loadV hl).trans ((funBack_commitAdd _ _ _).trans (funBack_store hs))
  | vmPtrCompound _ _ _ hl _ hs _ => exact (funBack_loadV hl).trans ((funBack_commitAdd _ _ _).trans (funBack_store hs))
  | vmPtrIncDec _ _ hl _ hs _ => exact (funBack_loadV hl).trans ((funBack_commitAdd _ _ _).trans (funBack_store hs))
  | vlaBoundL _ _ _ _ _ _ hi => exact funBack_initialise hi
  | litStartAgg _ _ _ _ _ _ hb => exact funBack_update_of hb (by rfl)
  | litZero _ _ _ _ _ _ _ hb => exact funBack_update_of hb (by rfl)
  | litZeroAgg _ _ _ _ _ _ _ hb => exact funBack_update_of hb (by rfl)
  | litString _ _ _ _ _ _ _ _ _ hb => exact funBack_update_of hb (by rfl)
  | litStore _ _ _ _ _ _ _ hi => exact funBack_initialise hi
  | litStoreBF _ _ _ _ _ _ hw => exact funBack_bfWrite hw
  | litBFIndet _ _ _ _ _ _ _ hw => exact funBack_bfWrite hw
  | litZeroBF _ _ _ _ _ hw => exact funBack_bfWrite hw
  | vaStart => exact ((funBack_commit _ _ _).trans (funBack_setAt _ _ _ _)).trans (.of_blocks rfl)
  | vaEnd => exact (funBack_commit _ _ _).trans (.of_blocks rfl)
  | vaCopy =>
    exact (funBack_commit _ _ _).trans (((funBack_commit _ _ _).trans (funBack_setAt _ _ _ _)).trans (.of_blocks rfl))
  | vaArgReg _ _ hg _ _ hl =>
    exact (funBack_vaListGet hg).trans ((funBack_commitAdd _ _ _).trans ((funBack_load hl).trans (funBack_setAt _ _ _ _)))
  | vaArgOvf _ _ hg _ _ _ _ _ hl _ _ _ _ _ hn =>
    exact (funBack_vaListGet hg).trans ((funBack_commit _ _ _).trans ((funBack_load hl).trans ((funBack_vaOvfNext hn).trans (funBack_setAt _ _ _ _))))
  | vaArgSse _ _ hg _ _ hl =>
    exact (funBack_vaListGetFp hg).trans ((funBack_commitAdd _ _ _).trans ((funBack_load hl).trans (funBack_setAt _ _ _ _)))
  | vaArgSseOvf _ _ hg _ _ hl _ _ _ _ hn =>
    exact (funBack_vaListGetFp hg).trans ((funBack_commit _ _ _).trans ((funBack_load hl).trans ((funBack_vaOvfNext hn).trans (funBack_setAt _ _ _ _))))
  | fcompound _ _ _ hl hc₁ _ _ hc₂ hs _ =>
    exact (funBack_loadV hl).trans ((funBack_conv hc₁).trans ((funBack_conv hc₂).trans (funBack_store hs)))
  | fincDec _ _ _ hl _ hs _ => exact (funBack_loadV hl).trans (funBack_store hs)
  | intPtrAdd _ _ _ hl _ hc hs _ =>
    exact (funBack_loadV hl).trans ((funBack_commitAdd _ _ _).trans ((funBack_conv hc).trans (funBack_store hs)))
  | loadNullptr _ _ hl => exact funBack_load hl
  | assignNullptr _ _ _ _ hs _ => exact funBack_store hs
  | bfLoad _ _ _ hr => exact (funBack_commit _ _ _).trans (funBack_bfRead hr)
  | bfAssign _ _ _ _ _ _ hw _ => exact (funBack_commit _ _ _).trans (funBack_bfWrite hw)
  | bfAssignIndet _ _ _ _ _ _ _ hw _ => exact (funBack_commit _ _ _).trans (funBack_bfWrite hw)
  | bfCompound _ _ _ _ _ hr hc₁ _ _ hc₂ hw _ =>
    exact (funBack_commit _ _ _).trans ((funBack_bfRead hr).trans ((funBack_conv hc₁).trans
      ((funBack_conv hc₂).trans (funBack_bfWrite hw))))
  | bfIncDec _ _ _ _ _ _ _ hr _ hw _ => exact (funBack_commit _ _ _).trans ((funBack_bfRead hr).trans (funBack_bfWrite hw))
  | bfFCompound _ _ _ _ _ hr hc₁ _ _ hc₂ _ hw _ =>
    exact (funBack_commit _ _ _).trans ((funBack_bfRead hr).trans ((funBack_conv hc₁).trans
      ((funBack_conv hc₂).trans (funBack_bfWrite hw))))
  | loadAgg _ _ _ _ _ hl => exact funBack_loadAgg hl
  | assignAgg _ _ _ _ _ _ _ hs _ _ => exact funBack_storeAgg hs
  | memberVal _ _ _ _ hd => exact funBack_decode hd
  | defer _ _ _ _ _ _ hb₂ _ ih => exact ih.trans (funBack_update_of hb₂ rfl)
  | pendFire hb => exact funBack_update_of hb rfl
  | @compoundHeld _ _ _ _ _ _ bs _ _ _ _ _ off blk _ _ _ _ _ _ hb _ ih =>
    exact (funBack_update_of (blk := Mem.setBytes blk off bs) hb rfl).trans ih
  | @vmCompoundHeld _ _ _ _ _ _ _ _ _ bs _ _ _ _ _ _ off blk _ _ _ _ _ hb _ ih =>
    exact (funBack_update_of (blk := Mem.setBytes blk off bs) hb rfl).trans ih
  | memcpyZero _ _ hZd hZs => exact .of_blocks (hZs.blocks.trans hZd.blocks)
  | _ => first | exact .refl _ | exact .of_blocks rfl

theorem funBack_toAbi {T : Target} {cs es} {m m' : Mem} {t v a} (h : ToAbi T cs es m t v m' a) : FunBack m m' := by
  induction h with
  | int | f32 | f64 => exact .refl _
  | ptr _ h => exact funBack_ptrToInt h
  | agg _ _ h _ => exact funBack_exposeFrags h
  | enum _ _ _ ih => exact ih

theorem funBack_toAbiList {T : Target} {cs es} {m m' : Mem} {vs as} (h : ToAbiList T cs es m vs m' as) : FunBack m m' := by
  induction h with
  | nil => exact .refl _
  | cons h _ ih => exact (funBack_toAbi h).trans ih

theorem funBack_toAbiRet {L : Linked} {cs es} {m m' : Mem} {t v r} (h : ToAbiRet L cs es m t v m' r) : FunBack m m' := by
  cases h with
  | void => exact .refl _
  | val h => exact funBack_toAbi h
  | missing | missingFlt => exact .refl _
  | missingAgg | missingEnum => exact .refl _

theorem funBack_ofAbi {T : Target} {cs es} {m m' : Mem} {t a v} (h : OfAbi T cs es m t a m' v) : FunBack m m' := by
  induction h with
  | enum _ _ _ ih => exact ih
  | _ => exact .refl _

theorem funBack_volAbi {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {m m' : Mem} {t v a} (h : VolAbi T es m t v m' a) : FunBack m m' := by
  induction h with
  | int => exact .refl _
  | ptr _ h _ => exact funBack_revealPtr h
  | f32 | f64 => exact .refl _
  | enum _ _ ih => exact ih

theorem funBack_volStep {L : Linked} {a : Act} {r r' : RExpr} {m m' : Mem} {ev : Event} (h : VolStep L a r m ev r' m') :
    FunBack m m' := by
  cases h with
  | load _ _ hl _ hr ht => exact (funBack_loadV hl).trans ((funBack_reveal hr).trans (funBack_volAbi ht))
  | store _ _ _ hs _ hr ht => exact (funBack_store hs).trans ((funBack_reveal hr).trans (funBack_volAbi ht))

theorem funBack_volRMW {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {P : LeanCFrontend.Ast.Program} {r r' : RExpr} {m m' : Mem} {evs : List Event} (h : VolRMW T es P r m evs r' m') :
    FunBack m m' := by
  cases h with
  | compound _ _ _ hl hr ha hc₁ _ _ hc₂ hs _ hb =>
    exact (funBack_loadV hl).trans ((funBack_reveal hr).trans ((funBack_volAbi ha).trans ((funBack_conv hc₁).trans
      ((funBack_conv hc₂).trans ((funBack_store hs).trans (funBack_volAbi hb))))))
  | ptrCompound _ _ _ hl hr ha _ hs _ hb | ptrIncDec _ _ hl hr ha _ hs _ hb
  | vmPtrCompound _ _ _ hl hr ha _ hs _ hb | vmPtrIncDec _ _ hl hr ha _ hs _ hb =>
    exact (funBack_loadV hl).trans ((funBack_reveal hr).trans ((funBack_volAbi ha).trans
      ((funBack_commitAdd _ _ _).trans ((funBack_store hs).trans (funBack_volAbi hb)))))
  | incDec _ _ _ _ _ hl hr ha _ hs _ hb =>
    exact (funBack_loadV hl).trans ((funBack_reveal hr).trans ((funBack_volAbi ha).trans
      ((funBack_store hs).trans (funBack_volAbi hb))))

theorem recordEvs_scopes : ∀ (evs : List Event) (stk : List Frame), stkScopes (evs.foldl recordEv stk) = stkScopes stk
  | [], _ => rfl
  | ev :: evs, stk => by simp only [List.foldl_cons, recordEvs_scopes evs, recordEv_scopes]
/-- Atomics: an atomic read-modify-write's new value makes no new non-object block. -/
theorem funBack_atomicRMWNew {T : Target} {P : LeanCFrontend.Ast.Program} {A : CType} {op} {m m' : Mem} {x y z}
    (h : AtomicRMWNew T P A op m x y m' z) : FunBack m m' := by
  cases h with
  | arith h₁ _ _ h₂ => exact (funBack_conv h₁).trans (funBack_conv h₂)
  | nand h₁ _ _ _ h₂ => exact (funBack_conv h₁).trans (funBack_conv h₂)
  | farith _ h₁ _ h₂ => exact (funBack_conv h₁).trans (funBack_conv h₂)
  | ptrAdd => exact funBack_commitAdd _ _ _
  | ptrAddr h₁ h₂ => exact (funBack_conv h₁).trans (funBack_conv h₂)

/-- Atomics: a compare-exchange's comparison makes no new block. -/
theorem funBack_atomicSame {m m' : Mem} {v e r} (h : AtomicSame m v e m' r) : FunBack m m' := by
  cases h <;> first | exact .refl _ | exact .of_blocks rfl

/-- Atomics: **an atomic operation** makes no new non-object block. -/
theorem funBack_atomicStep {X : Ctx} {r r' : RExpr} {m m' : Mem} {acc} (h : AtomicStep X r m acc r' m') :
    FunBack m m' := by
  cases h with
  | load _ _ hl => exact funBack_loadV hl
  | store _ _ _ hs => exact funBack_store hs
  | exchange _ _ h => exact (funBack_loadV h.1).trans (funBack_store h.2)
  | rmw _ _ hn h => exact (funBack_loadV h.1).trans ((funBack_atomicRMWNew hn).trans (funBack_store h.2))
  | casOk _ _ _ _ _ hl' he h =>
    exact (funBack_loadV h.1).trans ((funBack_load hl').trans ((funBack_atomicSame he).trans (funBack_store h.2)))
  | casOkWB _ _ _ _ _ hl' he hw h =>
    obtain ⟨_, _, _, hb, _, rfl⟩ := hw
    exact (funBack_loadV h.1).trans ((funBack_load hl').trans ((funBack_atomicSame he).trans
      ((funBack_update_of hb (by rfl)).trans (funBack_store h.2))))
  | casFail _ _ _ _ _ hl _ hl' he _ _ hs =>
    obtain ⟨_, _, _, hb, _, rfl⟩ := hs
    exact (funBack_loadV hl).trans ((funBack_load hl').trans ((funBack_atomicSame he).trans
      (funBack_update_of hb (by rfl))))
  | fence => exact .refl _
  | signalFence => exact .refl _

/-- Atomics: a volatile atomic load or store makes no new non-object block. -/
theorem funBack_atomicVolStep {L : Linked} {a : Act} {r r' : RExpr} {m m' : Mem} {ev : Event}
    (h : AtomicVolStep L a r m ev r' m') : FunBack m m' := by
  cases h with
  | load _ ha hr ht => exact (funBack_atomicStep ha).trans ((funBack_reveal hr).trans (funBack_volAbi ht))
  | store _ ha hr ht => exact (funBack_atomicStep ha).trans ((funBack_reveal hr).trans (funBack_volAbi ht))
  | exchange _ ha hr ht₁ ht₂ =>
    exact (funBack_atomicStep ha).trans ((funBack_reveal hr).trans ((funBack_volAbi ht₁).trans (funBack_volAbi ht₂)))
  | hitLoad ha _ he => cases he with | load _ hr ht => exact (funBack_atomicStep ha).trans ((funBack_reveal hr).trans (funBack_volAbi ht))
  | hitStore ha _ he => cases he with | store _ hr ht => exact (funBack_atomicStep ha).trans ((funBack_reveal hr).trans (funBack_volAbi ht))
  | hitExchange ha _ he => cases he with | exchange _ hr ht₁ ht₂ => exact (funBack_atomicStep ha).trans ((funBack_reveal hr).trans ((funBack_volAbi ht₁).trans (funBack_volAbi ht₂)))
  | hitRMW ha _ he => cases he with | rmw hr ht₁ ht₂ => exact (funBack_atomicStep ha).trans ((funBack_reveal hr).trans ((funBack_volAbi ht₁).trans (funBack_volAbi ht₂)))
  | hitCas ha _ he =>
    cases he with
    | casOk hr ht₁ ht₂ => exact (funBack_atomicStep ha).trans ((funBack_reveal hr).trans ((funBack_volAbi ht₁).trans (funBack_volAbi ht₂)))
    | casFail hr ht => exact (funBack_atomicStep ha).trans ((funBack_reveal hr).trans (funBack_volAbi ht))

theorem funBack_ofAbiList {T : Target} {cs es} {m m' : Mem} {ts as vs} (h : OfAbiList T cs es m ts as m' vs) : FunBack m m' := by
  induction h with
  | nil => exact .refl _
  | cons h _ ih => exact (funBack_ofAbi h).trans ih

theorem funBack_inArgs {L : Linked} {m m' : Mem} {u d body args vs dest} (h : InArgs L m u d body args m' vs dest) :
    FunBack m m' := by
  cases h with
  | scalar _ h => exact funBack_ofAbiList h
  | mem _ ha _ _ _ _ _ _ h => exact (funBack_ofAbi ha).trans (funBack_ofAbiList h)

theorem funBack_ofAbiRet {L : Linked} {cs es} {m m' : Mem} {t r v} (h : OfAbiRet L cs es m t r m' v) : FunBack m m' := by
  cases h with
  | void => exact .refl _
  | val h => exact funBack_ofAbi h

theorem funBack_extRetVal {L : Linked} {m m' : Mem} {a rt r v} (h : ExtRetVal L m a rt r m' v) : FunBack m m' := by
  unfold ExtRetVal at h
  split at h
  · obtain ⟨-, _, _, _, _, _, _, -, -, -, hl, -⟩ := h
    exact funBack_loadAgg hl
  · exact funBack_ofAbiRet h

theorem funBack_allocEq {m m' : Mem} {n al ty w o rl b} (h : m.alloc n al ty (.object w) o rl = (m', b)) :
    FunBack m m' := by
  have := funBack_alloc m n al ty w o rl; rw [h] at this; exact this

/-- **The environment's operations** make no new non-object block: it
allocates objects. -/
theorem funBack_envOps {A} {m m' : Mem} {ops} (h : EnvOps A m ops m') : FunBack m m' := by
  induction h with
  | nil => exact .refl _
  | read h _ ih => exact (funBack_readOK h).trans ih
  | write h1 _ _ ih => exact (funBack_update_of h1.1 (by rfl)).trans ih
  | @alloc m _ _ n _ blk _ _ hb _ _ _ ih =>
    refine ((funBack_alloc m n 1 .unknown true .envHeap false).trans (funBack_update_of hb (by rfl))).trans ih
  | free hb _ _ _ _ ih => exact (funBack_free hb).trans ih
  | output _ ih => exact ih
  | input _ ih => exact ih
  | loaderWrite _ hb _ _ _ _ _ ih => exact (funBack_update_of hb (by rfl)).trans ih
  | handoff _ _ _ ih => exact ih

/-! The memory operations of an `asm` block make no new non-object block. -/

theorem asmAccess_blocks {mem rs m w a b blk base} (h : Mem.AsmAccess mem rs m w a b blk base) :
    m.blocks b = some blk := by
  rcases h with ⟨_, _, _, _, hb, false, _⟩ | ⟨_, hs, _⟩
  · exact hb
  · exact hs.1

theorem funBack_asmShare {mem roots} {m m' : Mem} (h : AsmShare mem roots m m') : FunBack m m' := by
  cases h with
  | memory h => exact funBack_exposeClosure h
  | none => exact .refl _

theorem funBack_revealMore {m m' : Mem} (h : RevealMore m m') : FunBack m m' := by
  induction h with
  | refl => exact .refl _
  | step hr _ ih => exact (funBack_reveal hr).trans ih
  | dead hr _ ih => exact (funBack_revealDead hr).trans ih

theorem funBack_asmKill (rs : List AsmRegion) (m : Mem) : FunBack m (asmKill rs m) := by
  intro b blk' hb hf
  simp only [asmKill, Option.map_eq_some_iff] at hb
  obtain ⟨blk, hb0, rfl⟩ := hb
  exact ⟨blk, hb0, hf⟩

theorem funBack_asmOps {A mem rs} {m m' : Mem} {ops} (h : Mem.AsmOps A mem rs m ops m') : FunBack m m' := by
  induction h with
  | nil => exact .refl _
  | read _ h2 _ h4 _ ih => exact ((funBack_exposeFrags h2).trans (funBack_asmShare h4)).trans ih
  | write h _ ih => exact (funBack_update_of (asmAccess_blocks h) (by rfl)).trans ih
  | alloc _ h _ ih => exact (funBack_envOps h).trans ih
  | free _ h _ ih => exact (funBack_envOps h).trans ih
  | output _ ih => exact ih
  | input _ ih => exact ih

theorem funBack_asmArgs {T cs es} {m m' : Mem} {items ins vals rs ds xs ws roots}
    (h : AsmArgs T cs es m items m' ins vals rs ds xs ws roots) : FunBack m m' := by
  induction h with
  | nil => exact .refl _
  | outW _ _ _ _ _ _ _ ih => exact (funBack_commit _ _ _).trans ih
  | outRW _ _ _ _ _ hl ht _ ih => exact (funBack_load hl).trans ((funBack_toAbi ht).trans ih)
  | outMem _ _ _ _ _ _ _ _ hr _ ih => exact ((funBack_commit _ _ _).trans (funBack_expose hr)).trans ih
  | inVal _ _ ht _ ih => exact (funBack_toAbi ht).trans ih
  | inMem _ _ _ _ _ hr _ ih => exact ((funBack_commit _ _ _).trans (funBack_expose hr)).trans ih


theorem funBack_asmStores {es : Array LeanCFrontend.Ast.EnumInfo} {T} {m m' : Mem} {ds vs} (h : AsmStores T es m ds vs m') : FunBack m m' := by
  induction h with
  | nil => exact .refl _
  | cons _ hs _ ih => exact (funBack_store hs).trans ih

/-- **Allocating a block's objects**: their blocks are objects. -/
theorem allocLocals_objs {L : Linked} {a a' : Act} {m m' : Mem} {xs bs} (h : AllocLocals L a m xs a' m' bs) :
    FunBack m m' ∧ ScopeObjs m' bs := by
  induction h with
  | nil => exact ⟨.refl _, fun _ h => by cases h⟩
  | @cons a m x xs lv n a' m' bs _ _ _ _ ih =>
    have hk : FunBack m (m.alloc n (localAlign L.target (L.comps a.unit) (L.enums a.unit) lv) (L.declTy a.unit lv.type) (.object true) .unit (regLikeIn a.body lv)).1 := funBack_alloc m _ _ _ _ _ _
    have hnew : ScopeObjs (m.alloc n (localAlign L.target (L.comps a.unit) (L.enums a.unit) lv) (L.declTy a.unit lv.type) (.object true) .unit (regLikeIn a.body lv)).1 [(m.alloc n (localAlign L.target (L.comps a.unit) (L.enums a.unit) lv) (L.declTy a.unit lv.type) (.object true) .unit (regLikeIn a.body lv)).2] := by
      intro b hb blk hblk
      simp only [List.mem_singleton, alloc_snd] at hb; subst hb
      rw [alloc_blocks, ite_eq_left rfl] at hblk; cases hblk; rfl
    exact ⟨hk.trans ih.1, fun b hb => by
      rcases List.mem_cons.1 hb with rfl | hb
      · exact (hnew.back ih.1) _ (List.mem_singleton_self _)
      · exact ih.2 b hb⟩

/-- **Binding parameters**: their blocks are objects. -/
theorem bindParams_objs {L : Linked} {a a' : Act} {m m' : Mem} {ps : List Param} {vs bs}
    (h : BindParams L a m ps vs a' m' bs) : FunBack m m' ∧ ScopeObjs m' bs := by
  induction h with
  | nil => exact ⟨.refl _, fun _ h => by cases h⟩
  | @cons a m p ps v vs n c al m₂ a' m' bs _ _ _ hin _ ih =>
    have hk : FunBack m (m.alloc n p.var.align (L.declTy a.unit p.var.type) (.object true) .unit false).1 := funBack_alloc m _ _ _ _ _ _
    have hk₂ := funBack_initialise hin
    have hnew : ScopeObjs (m.alloc n p.var.align (L.declTy a.unit p.var.type) (.object true) .unit false).1
        [(m.alloc n p.var.align (L.declTy a.unit p.var.type) (.object true) .unit false).2] := by
      intro b hb blk hblk
      simp only [List.mem_singleton, alloc_snd] at hb; subst hb
      rw [alloc_blocks, ite_eq_left rfl] at hblk; cases hblk; rfl
    exact ⟨(hk.trans hk₂).trans ih.1, fun b hb => by
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ((hnew.back hk₂).back ih.1) _ (List.mem_singleton_self _)
      · exact ih.2 b hb⟩
  | @consAgg a m p ps c bs ws vs n m₂ a' m' bs' _ _ _ _ _ _ hin _ ih =>
    have hk : FunBack m (m.alloc n p.var.align (L.declTy a.unit p.var.type) (.object true) .unit false).1 := funBack_alloc m _ _ _ _ _ _
    have hk₂ := funBack_initAgg hin
    have hnew : ScopeObjs (m.alloc n p.var.align (L.declTy a.unit p.var.type) (.object true) .unit false).1
        [(m.alloc n p.var.align (L.declTy a.unit p.var.type) (.object true) .unit false).2] := by
      intro b hb blk hblk
      simp only [List.mem_singleton, alloc_snd] at hb; subst hb
      rw [alloc_blocks, ite_eq_left rfl] at hblk; cases hblk; rfl
    exact ⟨(hk.trans hk₂).trans ih.1, fun b hb => by
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ((hnew.back hk₂).back ih.1) _ (List.mem_singleton_self _)
      · exact ih.2 b hb⟩

  | @consFlt a m p ps v vs n c al m₂ a' m' bs _ _ _ _ _ _ _ _ _ _ _ _ _ _ hin _ ih =>
    have hk : FunBack m (m.alloc n p.var.align (L.declTy a.unit p.var.type) (.object true) .unit false).1 := funBack_alloc m _ _ _ _ _ _
    have hk₂ := funBack_initialise hin
    have hnew : ScopeObjs (m.alloc n p.var.align (L.declTy a.unit p.var.type) (.object true) .unit false).1
        [(m.alloc n p.var.align (L.declTy a.unit p.var.type) (.object true) .unit false).2] := by
      intro b hb blk hblk
      simp only [List.mem_singleton, alloc_snd] at hb; subst hb
      rw [alloc_blocks, ite_eq_left rfl] at hblk; cases hblk; rfl
    exact ⟨(hk.trans hk₂).trans ih.1, fun b hb => by
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ((hnew.back hk₂).back ih.1) _ (List.mem_singleton_self _)
      · exact ih.2 b hb⟩
end

/-- **Entering blocks by a jump**: their blocks are objects, on top of
the scopes the jump starts from. -/
theorem enter_objs {L : Linked} {a a' : Act} {m m' : Mem} {fs : List PathFrame} {k k' : Cont}
    (h : Enter L a m fs k a' m' k') : FunBack m m' ∧ ∃ new, k'.scopes = new ++ k.scopes ∧ ScopeObjs m' new := by
  induction h with
  | nil => exact ⟨.refl _, [], rfl, fun _ h => by cases h⟩
  | seq _ ih | loopWhile _ ih | loopDo _ ih | loopFor _ ih | endSwitch _ ih =>
    obtain ⟨hb, new, h, hn⟩ := ih; exact ⟨hb, new, by simpa [Cont.scopes] using h, hn⟩
  | @block _ _ _ _ _ _ _ bs _ _ _ hal _ ih =>
    obtain ⟨hb, new, h, hn⟩ := ih
    obtain ⟨hk, ho⟩ := allocLocals_objs hal
    exact ⟨hk.trans hb, new ++ bs, by simp [h, Cont.scopes], hn.append (ho.back hb)⟩

/-! ### Scopes along the steps -/

theorem breakOut_scopes : ∀ {k : Cont} {bs k'}, k.breakOut = some (bs, k') → k.scopes = bs ++ k'.scopes
  | .stop, _, _, h => by cases h
  | .seq _ k, _, _, h => breakOut_scopes (k := k) h
  | .initRest _ _ _ k, _, _, h | .initSlots _ _ _ k, _, _, h => breakOut_scopes (k := k) h
  | .endBlock bs₀ k, bs, k', h => by
    simp only [Cont.breakOut, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', k''⟩, h, he⟩ := h
    cases he
    simp [Cont.scopes, breakOut_scopes h]
  | .stmtExpr bs₀ _ _ _ _ k, bs, k', h => by
    simp only [Cont.breakOut, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', k''⟩, h, he⟩ := h
    cases he
    simp [Cont.scopes, breakOut_scopes h]
  | .loopWhile .., _, _, h | .loopDo .., _, _, h | .loopFor .., _, _, h | .endSwitch _, _, _, h => by cases h; rfl

theorem continueAt_scopes : ∀ {k : Cont} {bs k'}, k.continueAt = some (bs, k') → k.scopes = bs ++ k'.scopes
  | .stop, _, _, h => by cases h
  | .seq _ k, _, _, h => continueAt_scopes (k := k) h
  | .initRest _ _ _ k, _, _, h | .initSlots _ _ _ k, _, _, h => continueAt_scopes (k := k) h
  | .endSwitch k, _, _, h => continueAt_scopes (k := k) h
  | .endBlock bs₀ k, bs, k', h => by
    simp only [Cont.continueAt, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', k''⟩, h, he⟩ := h
    cases he
    simp [Cont.scopes, continueAt_scopes h]
  | .stmtExpr bs₀ _ _ _ _ k, bs, k', h => by
    simp only [Cont.continueAt, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', k''⟩, h, he⟩ := h
    cases he
    simp [Cont.scopes, continueAt_scopes h]
  | .loopWhile .., _, _, h | .loopDo .., _, _, h | .loopFor .., _, _, h => by cases h; rfl

/-- The scopes after leaving `bs` (freed). -/
theorem ScopeObjs.leave {m : Mem} {bs rest : List BlockId} (h : ScopeObjs m (bs ++ rest)) (bs' : List BlockId) :
    ScopeObjs (m.freeAll bs') rest :=
  (h.sub fun _ hb => List.mem_append_right _ hb).back (funBack_freeAll bs' m)

/-- The scopes after an `alloca` adds its block to the outermost frame. -/
theorem mem_scopes_addBase {b x : BlockId} {k : Cont} (h : x ∈ (k.addBase b).scopes) : x ∈ k.scopes ∨ x = b := by
  induction k with
  | stop => simp [Cont.addBase, Cont.scopes] at h
  | endBlock bs k ih =>
    cases k with
    | stop => simpa [Cont.addBase, Cont.scopes] using h
    | _ =>
      simp only [Cont.addBase, Cont.scopes, List.mem_append] at h ih ⊢
      rcases h with h | h
      · exact .inl (.inl h)
      · rcases ih h with h | h
        · exact .inl (.inr h)
        · exact .inr h
  | stmtExpr bs _ _ _ _ k ih =>
    simp only [Cont.addBase, Cont.scopes, List.mem_append] at h ⊢
    rcases h with h | h
    · exact .inl (.inl h)
    · rcases ih h with h | h
      · exact .inl (.inr h)
      · exact .inr h
  | _ => rename_i ih; simp only [Cont.addBase, Cont.scopes] at h ⊢; exact ih h

/-- The scopes after the end of a full expression drops its temporaries
from the outermost frame (`Step.tmpsEnd`). -/
theorem mem_scopes_dropBase {bs : List BlockId} {x : BlockId} {k : Cont} (h : x ∈ (k.dropBase bs).scopes) :
    x ∈ k.scopes := by
  induction k with
  | stop => simp [Cont.dropBase, Cont.scopes] at h
  | endBlock bs' k ih =>
    cases k with
    | stop =>
      simp only [Cont.dropBase, Cont.scopes, List.mem_append, List.mem_filter] at h ⊢
      rcases h with h | h
      · exact .inl h.1
      · exact .inr h
    | _ =>
      simp only [Cont.dropBase, Cont.scopes, List.mem_append] at h ih ⊢
      rcases h with h | h
      · exact .inl h
      · exact .inr (ih h)
  | stmtExpr bs' _ _ _ _ k ih =>
    simp only [Cont.dropBase, Cont.scopes, List.mem_append] at h ⊢
    rcases h with h | h
    · exact .inl h
    · exact .inr (ih h)
  | _ => rename_i ih; simp only [Cont.dropBase, Cont.scopes] at h ⊢; exact ih h

/-- A fresh object block is an object (`CallStep.internalMem`'s result
object). -/
theorem alloc_objs_eq {m m' : Mem} {n al ty w o rl b} (h : m.alloc n al ty (.object w) o rl = (m', b)) :
    ScopeObjs m' [b] := by
  intro x hx blk hblk
  simp only [List.mem_singleton] at hx
  subst hx
  have h1 : m' = (m.alloc n al ty (.object w) o rl).1 := by rw [h]
  have h2 : x = (m.alloc n al ty (.object w) o rl).2 := by rw [h]
  subst h1 h2
  rw [alloc_blocks, ite_eq_left (by simp)] at hblk; cases hblk; rfl

variable {L : Linked} {E : EnvSpec} {log : List Event}

/-- Entering a variadic function (`CallStep.internalVa`): the parameters'
blocks and the two areas are objects. -/
theorem stateObjs_vaEntry {L : Linked} {a a' : Act} {m m' : Mem} {ps : List Param} {vs bs ks osz lay}
    (hs : ScopeObjs m ks) (hb : BindParams L a m ps vs a' m' bs) :
    ScopeObjs (((m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc osz 16 .untyped (.object true) .unit false).1.vaInstall (m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).2
        ((m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc osz 16 .untyped (.object true) .unit false).2 lay)
      ((bs ++ [(m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).2, ((m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc osz 16 .untyped (.object true) .unit false).2]) ++ ks) := by
  obtain ⟨hk, hn⟩ := bindParams_objs hb
  have hk₁ : FunBack m' ((m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc osz 16 .untyped (.object true) .unit false).1 :=
    (funBack_alloc _ _ _ _ _ _ _).trans (funBack_alloc _ _ _ _ _ _ _)
  have hk₂ := funBack_vaInstall ((m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).2) (((m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc osz 16 .untyped (.object true) .unit false).2)
    lay ((m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc osz 16 .untyped (.object true) .unit false).1
  have hRO : ScopeObjs ((m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc osz 16 .untyped (.object true) .unit false).1
      [(m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).2, ((m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc osz 16 .untyped (.object true) .unit false).2] := by
    intro b hb blk hblk
    simp only [List.mem_cons, List.not_mem_nil, or_false, alloc_snd] at hb
    rw [alloc_blocks, alloc_blocks] at hblk
    rcases hb with rfl | rfl
    · have hne : m'.next ≠ (m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1.next := by simp [Mem.alloc]
      rw [if_neg hne, if_pos rfl] at hblk; cases hblk; rfl
    · rw [if_pos rfl] at hblk; cases hblk; rfl
  exact (((hn.back hk₁).append hRO).back hk₂).append (hs.back ((hk.trans hk₁).trans hk₂))

/-- **Every step keeps the scopes' blocks objects.** -/
theorem stateObjs_step {s s' : State} {l : Option Event} (h : Step L E log s l s') (hs : StateObjs s) : StateObjs s' := by
  cases h with
  | nullEnd => exact ScopeObjs.leave (by simpa [StateObjs, Cont.scopes, List.append_assoc] using hs) _
  | block hal =>
    obtain ⟨hk, hn⟩ := allocLocals_objs hal
    simpa [StateObjs, Cont.scopes, List.append_assoc] using hn.append (ScopeObjs.back hs hk)
  | initZero _ _ _ _ hb => exact ScopeObjs.back hs (funBack_update_of hb (by rfl))
  | initString _ _ _ _ _ _ _ hb => exact ScopeObjs.back hs (funBack_update_of hb (by rfl))
  | initZeroVol _ _ _ _ hb _ _ _ hr =>
    simp only [StateObjs, recordEv_scopes] at hs ⊢
    exact ScopeObjs.back hs ((funBack_update_of hb (by rfl)).trans (funBack_reveal hr))
  | initAgg _ _ _ _ _ hb => exact ScopeObjs.back hs (funBack_update_of hb (by rfl))
  | initZeroSplit => exact hs
  | initZeroBF _ _ hw => exact ScopeObjs.back hs (funBack_bfWrite hw)
  | initBFV _ _ hw => exact ScopeObjs.back hs (funBack_bfWrite hw)
  | initBFIndet _ _ _ hw => exact ScopeObjs.back hs (funBack_bfWrite hw)
  | breakS hb =>
    simp only [StateObjs] at hs ⊢
    rw [breakOut_scopes hb, List.append_assoc] at hs
    exact hs.leave _
  | continueS hb =>
    simp only [StateObjs] at hs ⊢
    rw [continueAt_scopes hb, List.append_assoc] at hs
    exact hs.leave _
  | exprStep _ _ hr => exact ScopeObjs.back hs (funBack_red hr)
  | vol _ _ hv =>
    simp only [StateObjs, recordEv_scopes] at hs ⊢
    exact ScopeObjs.back hs (funBack_volStep hv)
  | volRMW _ _ hv =>
    simp only [StateObjs, recordEvs_scopes] at hs ⊢
    exact ScopeObjs.back hs (funBack_volRMW hv)
  | atomic _ _ _ ha => exact ScopeObjs.back hs (funBack_atomicStep ha)
  | atomicVol _ _ hv =>
    simp only [StateObjs, recordEv_scopes] at hs ⊢
    exact ScopeObjs.back hs (funBack_atomicVolStep hv)
  | call _ hc =>
    cases hc with
    | internal _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb | internalVol _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb =>
      obtain ⟨hk, hn⟩ := bindParams_objs hb
      simpa [StateObjs, Cont.scopes, stkScopes_cons, Frame.scopes] using hn.append (ScopeObjs.back hs hk)
    | internalVa _ _ _ _ _ _ _ _ _ _ _ _ _ hb =>
      simpa [StateObjs, Cont.scopes, stkScopes_cons, Frame.scopes, List.append_assoc] using
        stateObjs_vaEntry (by simpa [StateObjs] using hs) hb
    | internalMem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hal hb | internalMemVol _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hal hb =>
      obtain ⟨hk, hn⟩ := bindParams_objs hb
      simp only [StateObjs] at hs
      have h1 := ((hs.back (funBack_allocEq hal)).append (alloc_objs_eq hal)).back hk
      simp only [StateObjs, Cont.scopes, stkScopes_cons, Frame.scopes, List.append_nil]
      intro x hx blk hblk
      rcases List.mem_append.1 hx with hx | hx
      · exact hn x hx blk hblk
      · refine h1 x ?_ blk hblk
        rcases List.mem_append.1 hx with hx | hx
        · rcases mem_scopes_addBase hx with hx | rfl
          · exact List.mem_append_left _ (List.mem_append_left _ hx)
          · exact List.mem_append_right _ (List.mem_singleton_self _)
        · exact List.mem_append_left _ (List.mem_append_right _ hx)
    | placeRefused => trivial
    | placeMemRefused => trivial
    | external _ _ _ _ _ _ _ _ _ _ _ ht _ hx hrs _ =>
      have := ScopeObjs.back hs (((funBack_toAbiList ht).trans (funBack_exposeClosure hx)).trans
        (funBack_revealShared hrs))
      simp only [StateObjs, stkScopes_cons, Frame.scopes]
      exact this
    | @externalMem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ blkT _ _ _ _ _ _ _ _ _ _ _ ht _ hx hrs _ _ _ hal hr hbt =>
      simp only [StateObjs] at hs
      have h0 := hs.back ((((funBack_toAbiList ht).trans (funBack_exposeClosure hx)).trans
        (funBack_revealShared hrs)).trans (funBack_allocEq hal))
      have h1 := (h0.append (alloc_objs_eq hal)).back
        ((funBack_reveal hr).trans (funBack_update_of (blk := { blkT with shared := true }) hbt rfl))
      simp only [StateObjs, stkScopes_cons, Frame.scopes]
      intro x hx blk hblk
      refine h1 x ?_ blk hblk
      rcases List.mem_append.1 hx with hx | hx
      · rcases mem_scopes_addBase hx with hx | rfl
        · exact List.mem_append_left _ (List.mem_append_left _ hx)
        · exact List.mem_append_right _ (List.mem_singleton_self _)
      · exact List.mem_append_left _ (List.mem_append_right _ hx)
  | initV _ _ hi => exact ScopeObjs.back hs (funBack_initialise hi)
  | initNullptr _ _ _ hi => exact ScopeObjs.back hs (funBack_initialise hi)
  | initIndet _ _ _ hb => exact ScopeObjs.back hs (funBack_update_of hb (by rfl))
  | initAggV _ _ _ _ _ hi => exact ScopeObjs.back hs (funBack_initAgg hi)
  | initVol _ _ hi hr ht =>
    simp only [StateObjs, recordEv_scopes] at hs ⊢
    exact ScopeObjs.back hs ((funBack_initialise hi).trans ((funBack_reveal hr).trans (funBack_volAbi ht)))
  | retInternal =>
    simp only [StateObjs, stkScopes_cons, Frame.scopes] at hs ⊢
    exact hs.leave _
  | retInternalMem _ _ _ _ _ _ hst _ =>
    simp only [StateObjs, stkScopes_cons, Frame.scopes] at hs ⊢
    exact (hs.back (funBack_storeAgg hst)).leave _
  | retInternalMemMissing =>
    simp only [StateObjs, stkScopes_cons, Frame.scopes] at hs ⊢
    exact hs.leave _
  | tmpsEnd =>
    simp only [StateObjs] at hs ⊢
    exact (hs.sub fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ (mem_scopes_dropBase hx)
      · exact List.mem_append_right _ hx).back (funBack_freeAll _ _)
  | retOut _ _ hr hx hrs =>
    simp only [StateObjs, recordEv_scopes] at hs ⊢
    exact (ScopeObjs.back hs (funBack_toAbiRet hr)).leave _ |>.back (funBack_exposeClosure hx)
      |>.back (funBack_revealShared hrs) |>.back (FunBack.refl _)
  | retOutMem _ _ _ _ _ _ hst hf hr hx hrs =>
    simp only [StateObjs, recordEv_scopes] at hs ⊢
    exact (ScopeObjs.back hs (((funBack_storeAgg hst).trans (funBack_exposeFrags hf)).trans (funBack_toAbi hr))).leave _
      |>.back (funBack_exposeClosure hx) |>.back (funBack_revealShared hrs) |>.back (FunBack.refl _)
  | retOutMemMissing _ _ hx hrs =>
    simp only [StateObjs, recordEv_scopes] at hs ⊢
    exact (hs.leave _).back (funBack_exposeClosure hx) |>.back (funBack_revealShared hrs) |>.back (FunBack.refl _)
  | extRet _ hops hv _ =>
    simp only [StateObjs, stkScopes_cons, Frame.scopes] at hs ⊢
    exact (ScopeObjs.back hs ((funBack_envOps hops).trans (funBack_extRetVal hv))).back (funBack_endEnvWrite _ _)
  | callIn _ _ _ hops hv _ hb | callInVol _ _ _ hops hv _ hb =>
    obtain ⟨hk, hn⟩ := bindParams_objs hb
    have := hn.append (ScopeObjs.back hs (((funBack_envOps hops).trans (funBack_inArgs hv)).trans hk))
    simpa [StateObjs, Cont.scopes, recordEv_scopes] using this
  | envStep _ hops =>
    simp only [StateObjs, stkScopes_cons, Frame.scopes] at hs ⊢
    exact ScopeObjs.back hs (funBack_envOps hops)
  | asmEnter _ _ _ hrm _ ha _ _ hsh _ =>
    simp only [StateObjs, stkScopes_cons, Frame.scopes, recordEv_scopes] at hs ⊢
    exact ScopeObjs.back hs ((funBack_revealMore hrm).trans
      (((funBack_asmArgs ha).trans (funBack_asmKill _ _)).trans (funBack_asmShare hsh))) |>.back (FunBack.refl _)
  | asmS0 _ hrm _ hsh _ =>
    simp only [StateObjs, stkScopes_cons, Frame.scopes, recordEv_scopes] at hs ⊢
    exact ScopeObjs.back hs ((funBack_revealMore hrm).trans (funBack_asmShare hsh)) |>.back (FunBack.refl _)
  | asmRet _ ho hv hst =>
    simp only [StateObjs, stkScopes_cons, Frame.scopes, recordEv_scopes] at hs ⊢
    exact ScopeObjs.back hs (((funBack_asmOps ho).trans (funBack_ofAbiList hv)).trans (funBack_asmStores hst)) |>.back (FunBack.refl _)
  | asmStep _ ho =>
    simp only [StateObjs, stkScopes_cons, Frame.scopes] at hs ⊢
    exact ScopeObjs.back hs (funBack_asmOps ho)
  | whileV => simp only [StateObjs] at hs; split <;> simpa [StateObjs, Cont.scopes] using hs
  | doV => simp only [StateObjs] at hs; split <;> simpa [StateObjs, Cont.scopes] using hs
  | forV => simp only [StateObjs] at hs; split <;> simpa [StateObjs, Cont.scopes] using hs
  | gotoLeave _ hkp _ =>
    simp only [StateObjs] at hs ⊢
    exact (hs.sub fun b hb => by
      rcases List.mem_append.1 hb with hb | hb
      · exact List.mem_append_left _ (goto_kept hkp b hb)
      · exact List.mem_append_right _ hb).back (funBack_freeAll _ _)
  | gotoS _ hkp _ hen =>
    simp only [StateObjs] at hs ⊢
    obtain ⟨hb, new, hsc, hn⟩ := enter_objs hen
    rw [hsc, List.append_assoc]
    exact hn.append ((hs.sub fun b hb => by
      rcases List.mem_append.1 hb with hb | hb
      · exact List.mem_append_left _ (goto_kept hkp b hb)
      · exact List.mem_append_right _ hb).back hb)
  | switchV _ hen =>
    simp only [StateObjs] at hs ⊢
    obtain ⟨hb, new, hsc, hn⟩ := enter_objs hen
    rw [hsc, List.append_assoc]
    exact hn.append (by simpa [Cont.scopes] using hs.back hb)
  | vlaBoundV _ _ _ _ hi => exact ScopeObjs.back hs (funBack_initialise hi)
  | vlaAllocV => exact ScopeObjs.back hs (funBack_alloc _ _ _ _ _ _ _)
  | vlaFreeS => exact ScopeObjs.back hs (funBack_freeAll _ _)
  | vlaExitS _ hl =>
    simp only [StateObjs, Cont.scopes, List.append_assoc] at hs ⊢
    refine ScopeObjs.append (fun b hb blk hblk => ?_) hs
    obtain ⟨blk', h₁, -, h₂⟩ := hl b hb
    rw [h₁] at hblk; cases hblk; exact h₂
  | alloca =>
    simp only [StateObjs] at hs ⊢
    intro x hx blk hblk
    rcases List.mem_append.1 hx with hx | hx
    · rcases mem_scopes_addBase hx with hx | rfl
      · exact (hs.back (funBack_alloc _ _ _ _ true .unit _)) x (List.mem_append_left _ hx) blk hblk
      · rw [alloc_blocks, ite_eq_left (by simp)] at hblk; cases hblk; rfl
    · exact (hs.back (funBack_alloc _ _ _ _ true .unit _)) x (List.mem_append_right _ hx) blk hblk
  | stmtExprS _ _ hal =>
    obtain ⟨hk, hn⟩ := allocLocals_objs hal
    simpa [StateObjs, Cont.scopes, List.append_assoc] using hn.append (ScopeObjs.back hs hk)
  | stmtExprVal | stmtExprLoc | stmtExprVoid =>
    exact ScopeObjs.leave (by simpa [StateObjs, Cont.scopes, List.append_assoc] using hs) _
  | gotoInLeave hf hkp _ =>
    simp only [StateObjs] at hs ⊢
    exact (hs.sub fun b hb => by
      rcases List.mem_append.1 hb with hb | hb
      · exact List.mem_append_left _ (gotoIn_kept hf hkp b hb)
      · exact List.mem_append_right _ hb).back (funBack_freeAll _ _)
  | gotoInS hf hkp _ hen =>
    simp only [StateObjs] at hs ⊢
    obtain ⟨hb, new, hsc, hn⟩ := enter_objs hen
    rw [hsc, List.append_assoc]
    exact hn.append ((hs.sub fun b hb => by
      rcases List.mem_append.1 hb with hb | hb
      · exact List.mem_append_left _ (gotoIn_kept hf hkp b hb)
      · exact List.mem_append_right _ hb).back hb)
  | _ => first | trivial | exact hs | (simpa [StateObjs, Cont.scopes] using hs)

end VerifiedCC.Proof.Lower
