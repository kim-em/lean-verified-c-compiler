/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Desig
import VerifiedCC.Proof.CStep.Alloc
import VerifiedCC.Proof.Lower.AutoVol

/-!
# The designation invariant's blocks along the memory operations

`TyKeep m m'`: the blocks of `m'` are those of `m`, with the same
declared types and sizes, so the facts of a block that depend only on
those (its volatile bits, `Block.VolatileAt`, and D1, `VolDeclOK`) carry
over (`VolDeclOK.keep`). The lemmas follow `NoVol.lean`'s `noVolMem_*`,
operation by operation, to the redex steps (`TyKeep.red`, `TyKeep.rstar`).

An allocation adds a block. For it, `TyGrow` (every block of `m` is one
of `m'`, of its declared type and size; the allocated identifier is
fresh by `MInv`) and `NVBack` (every block of `m'` with a volatile bit is
one of `m`, of its declared type and size) carry D1 (`VolDeclOK.back`)
and a block's lack of volatile bits (`LocalNoVol.back`): the
environment's operations allocate blocks of no declared type
(`envOps_grow`), and the objects of a definition have none
(`allocLocals_grow`, `bindParams_grow`, `enter_grow`, given `TyNoVol`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Proof.CStep

/-- A block's declared type, size and kind: its volatile bits
(`Block.VolatileAt`) depend on the first two, and whether it is writable
storage (`Block.isWritable`, for `LocalTys`) on the kind. -/
def tySize (blk : C.Block) : C.DeclTy × Nat × C.BlockKind := (blk.ty, blk.size, blk.kind)

/-- The blocks of `m'` are those of `m`, with the same declared types and sizes. -/
def TyKeep (m m' : C.Mem) : Prop := ∀ b, (m'.blocks b).map tySize = (m.blocks b).map tySize

namespace TyKeep

theorem refl (m : C.Mem) : TyKeep m m := fun _ => rfl

theorem trans {m₁ m₂ m₃ : C.Mem} (h₁ : TyKeep m₁ m₂) (h₂ : TyKeep m₂ m₃) : TyKeep m₁ m₃ := fun b =>
  (h₂ b).trans (h₁ b)

theorem of_blocks {m m' : C.Mem} (h : m'.blocks = m.blocks) : TyKeep m m' := fun b => by rw [h]

/-- A block of `m'` is one of `m`, of its declared type and size. -/
theorem blk {m m' : C.Mem} (h : TyKeep m m') {b : C.BlockId} {blk' : C.Block} (hb : m'.blocks b = some blk') :
    ∃ blk, m.blocks b = some blk ∧ blk'.ty = blk.ty ∧ blk'.size = blk.size := by
  have := h b
  rw [hb] at this
  cases hm : m.blocks b with
  | none => rw [hm] at this; cases this
  | some blk =>
    rw [hm] at this
    simp only [Option.map_some, Option.some.injEq, tySize, Prod.mk.injEq] at this
    exact ⟨blk, rfl, this.1, this.2.1⟩

/-- A block of `m` is one of `m'`, of its declared type and size. -/
theorem fwd {m m' : C.Mem} (h : TyKeep m m') {b : C.BlockId} {blk : C.Block} (hb : m.blocks b = some blk) :
    ∃ blk', m'.blocks b = some blk' ∧ blk'.ty = blk.ty ∧ blk'.size = blk.size := by
  have := h b
  rw [hb] at this
  cases hm : m'.blocks b with
  | none => rw [hm] at this; cases this
  | some blk' =>
    rw [hm] at this
    simp only [Option.map_some, Option.some.injEq, tySize, Prod.mk.injEq] at this
    exact ⟨blk', rfl, this.1, this.2.1⟩

/-- A block of `m'` is one of `m`, of its declared type, size and kind. -/
theorem blk_tySize {m m' : C.Mem} (h : TyKeep m m') {b : C.BlockId} {blk' : C.Block} (hb : m'.blocks b = some blk') :
    ∃ blk, m.blocks b = some blk ∧ tySize blk' = tySize blk := by
  have := h b
  rw [hb] at this
  cases hm : m.blocks b with
  | none => rw [hm] at this; cases this
  | some blk => rw [hm] at this; exact ⟨blk, rfl, Option.some.inj this⟩

/-- A block of `m` is one of `m'`, of its declared type, size and kind. -/
theorem fwd_tySize {m m' : C.Mem} (h : TyKeep m m') {b : C.BlockId} {blk : C.Block} (hb : m.blocks b = some blk) :
    ∃ blk', m'.blocks b = some blk' ∧ tySize blk' = tySize blk := by
  have := h b
  rw [hb] at this
  cases hm : m'.blocks b with
  | none => rw [hm] at this; cases this
  | some blk' => rw [hm] at this; exact ⟨blk', rfl, Option.some.inj this⟩

/-- Replacing a block by one of its declared type and size. -/
theorem update {m : C.Mem} {b : C.BlockId} {blk blk' : C.Block} (hb : m.blocks b = some blk)
    (ht : blk'.ty = blk.ty) (hs : blk'.size = blk.size) (hk : blk'.kind = blk.kind := by rfl) :
    TyKeep m (m.update b blk') := by
  intro b'
  rw [update_blocks]
  split
  · next he => subst he; rw [hb]; simp [tySize, ht, hs, hk]
  · rfl

theorem setBytes {m : C.Mem} {b : C.BlockId} {blk : C.Block} (hb : m.blocks b = some blk) (o : Nat)
    (bs : List C.AByte) : TyKeep m (m.update b (C.Mem.setBytes blk o bs)) :=
  update hb rfl rfl

theorem commit (m : C.Mem) (p : C.Ptr) (s : Bool) : TyKeep m (m.commit p s) :=
  of_blocks (commit_blocks m p s)

theorem commitAdd (m : C.Mem) (p : C.Ptr) (k : Int) : TyKeep m (m.commitAdd p k) :=
  of_blocks (commitAdd_blocks m p k)

theorem reveal {m m' : C.Mem} {b : C.BlockId} {a : Nat} (h : Reveal m b m' a) : TyKeep m m' := by
  cases h with
  | known => exact refl _
  | @fresh blk _ hb => exact update hb rfl rfl

theorem vaOvfNext {m m' : C.Mem} {b : C.BlockId} {o : Nat} {np : C.Ptr} (h : VaOvfNext m b o m' np) : TyKeep m m' := by
  cases h with
  | inBlock => exact refl _
  | past _ _ hr => exact reveal hr

theorem revealPtr {m m' : C.Mem} {q : C.Ptr} (h : RevealPtr m q m') : TyKeep m m' := by
  cases h with
  | blk hr => exact reveal hr
  | addr => exact refl _
  | amb hr => exact reveal hr

theorem revealDead {m m' : C.Mem} {q : C.Ptr} (h : RevealDead m q m') : TyKeep m m' := by
  cases h with
  | known => exact refl _
  | @fresh _ _ _ blk _ hb => exact update hb rfl rfl
  | none => exact refl _
  | other => exact refl _

theorem revealShared {m m' : C.Mem} (h : RevealShared m m') : TyKeep m m' := by
  induction h with
  | done => exact refl _
  | step _ hd _ ih => exact (revealDead hd).trans ih
  | live _ _ hr _ ih => exact (reveal hr).trans ih

theorem revealFrags {m m' : C.Mem} {bs : List C.AByte} (h : RevealFrags m bs m') : TyKeep m m' := by
  induction h with
  | nil => exact refl _
  | fragLive _ hq _ ih => exact (revealPtr hq).trans ih
  | fragDead _ hd _ ih => exact (revealDead hd).trans ih
  | other _ _ ih => exact ih

theorem expose {m m' : C.Mem} {b a} (h : Expose m b m' a) : TyKeep m m' := by
  cases h with
  | @mk m₁ blk _ hr hb => exact (reveal hr).trans (update hb rfl rfl)

theorem ptrToInt {m m' : C.Mem} {p v} (h : PtrToInt m p m' v) : TyKeep m m' := by
  cases h with
  | blk _ _ h => exact expose h
  | addr => exact refl _
  | amb h => exact expose h

theorem exposeFrags {m m' : C.Mem} {bs} (h : ExposeFrags m bs m') : TyKeep m m' := by
  induction h with
  | nil => exact refl _
  | fragLive _ h _ ih => exact (ptrToInt h).trans ih
  | fragDead _ hd _ ih => exact (revealDead hd).trans ih
  | other _ _ ih => exact ih

theorem decode {m m' : C.Mem} {c bs v} (h : Decode m c bs m' v) : TyKeep m m' := by
  cases h with
  | ptrWhole => exact refl _
  | ptrInts _ h => exact (revealFrags h).trans (of_blocks rfl)
  | int h => exact exposeFrags h
  | bool h => exact exposeFrags h
  | flt h => exact exposeFrags h
  | cplx h => exact exposeFrags h
  | indet _ _ h => exact exposeFrags h
  | ptrIndet _ h => exact revealFrags h
  | fnWhole => exact refl _
  | fnInts _ h => exact revealFrags h
  | fnIndet _ h => exact revealFrags h

theorem load {m m' : C.Mem} {c al p b off v} (h : m.Load c al p b off m' v) : TyKeep m m' := by
  cases h with
  | mk _ _ hd => exact (commit m p true).trans (decode hd)

theorem loadV {m m' : C.Mem} {c al p b off v} (h : m.LoadV c al p b off m' v) : TyKeep m m' := by
  rcases loadV_cases h with ⟨h, -⟩ | ⟨_, _, _, _, rfl, hl, hb, -, hu, rfl, -⟩ | ⟨_, _, _, _, -, -, -, hp, hl⟩
  · exact load h
  · obtain ⟨-, hb₀⟩ := pick_mem hl hb hu
    exact (load hl).trans (setBytes hb₀ _ _)
  · cases hp with
    | mk hb _ _ _ => exact (setBytes hb _ _).trans (load hl)

theorem free {m : C.Mem} {b : C.BlockId} {blk : C.Block} (hb : m.blocks b = some blk) : TyKeep m (m.free b blk) := by
  intro b'
  rw [free_blocks]
  split
  · next he => subst he; rw [hb]; rfl
  · rfl

theorem freeAll : ∀ (bs : List C.BlockId) (m : C.Mem), TyKeep m (m.freeAll bs)
  | [], m => refl m
  | b :: bs, m => by
    simp only [C.Mem.freeAll]
    split
    · rename_i blk hb
      exact (free hb).trans (freeAll bs _)
    · exact freeAll bs m

theorem setBytes' {m : C.Mem} {b : C.BlockId} {blk : C.Block} {p : C.Ptr} {s : Bool} (hb : m.blocks b = some blk)
    (o : Nat) (bs : List C.AByte) : TyKeep m ((m.commit p s).update b (C.Mem.setBytes blk o bs)) :=
  (commit m p s).trans (setBytes (by rw [commit_blocks]; exact hb) o bs)

theorem store {m m' : C.Mem} {c al p v b off} (h : m.Store c al p v b off m') : TyKeep m m' := by
  cases h with
  | mk _ hb _ _ => exact setBytes' hb _ _

theorem storeAgg {m m' : C.Mem} {n al p bs b off} (h : m.StoreAgg n al p bs b off m') : TyKeep m m' := by
  cases h with
  | mk _ hb _ _ => exact setBytes' hb _ _

theorem initialise {m m' : C.Mem} {c al p v b off} (h : m.Initialise c al p v b off m') : TyKeep m m' := by
  cases h with
  | mk _ hb _ => exact setBytes' hb _ _

theorem initAgg {m m' : C.Mem} {n al p bs b off} (h : m.InitAgg n al p bs b off m') : TyKeep m m' := by
  cases h with
  | mk _ hb _ => exact setBytes' hb _ _

theorem loadAgg {m m' : C.Mem} {n al p b off bs} (h : m.LoadAgg n al p b off m' bs) : TyKeep m m' := by
  cases h with
  | mk _ _ => exact commit _ _ _

theorem bfRead {m m' : C.Mem} {bf b o v} (h : m.BFRead bf b o m' v) : TyKeep m m' := by
  cases h with
  | mk _ he => exact exposeFrags he

theorem bfWrite {m m' : C.Mem} {bf b o x} (h : m.BFWrite bf b o x m') : TyKeep m m' := by
  cases h with
  | mk _ he hb₁ _ => exact (exposeFrags he).trans (setBytes hb₁ _ _)

theorem setAt (m : C.Mem) (b : C.BlockId) (off : Nat) (bs : List C.AByte) : TyKeep m (m.setAt b off bs) := by
  unfold C.Mem.setAt
  split
  · next blk hb => exact setBytes hb _ _
  · exact refl _

/-- Installing a variadic layout (`Mem.vaInstall`) writes contents only. -/
theorem vaInstall (R O : C.BlockId) (lay : List C.VaSlot) : ∀ m : C.Mem, TyKeep m (m.vaInstall R O lay) := by
  induction lay with
  | nil => exact refl
  | cons x r ih =>
    intro m
    obtain ⟨pl, bs, arg, gp, fp, ovf⟩ := x
    cases pl with
    | reg off => exact ((setAt m R off bs).trans (of_blocks rfl)).trans (ih _)
    | ovf off => exact ((setAt m O off bs).trans (of_blocks rfl)).trans (ih _)

theorem conv {T : Target} {P : LeanCFrontend.Ast.Program} {m m' : C.Mem} {k s d v v'}
    (h : Conv T P m k s d v m' v') : TyKeep m m' := by
  cases h <;> first | exact refl _ | exact of_blocks rfl | (rename_i h; exact ptrToInt h)

theorem sameObj {m m' : C.Mem} {p q bk o₁ o₂} (h : m.SameObj p q m' bk o₁ o₂) : TyKeep m m' := by
  cases h <;> first | exact refl _ | exact commit _ _ _ | exact (commit _ _ _).trans (commit _ _ _) |
    exact of_blocks rfl

theorem share {m m' : C.Mem} {b a} (h : Share m b m' a) : TyKeep m m' := by
  cases h with
  | @mk m₁ blk _ hr hb => exact (reveal hr).trans (update hb rfl rfl)

theorem exposeClosure {roots} {m m' : C.Mem} (h : ExposeClosure roots m m') : TyKeep m m' := by
  induction h with
  | done => exact refl _
  | step h _ ih =>
    cases h with
    | mk _ _ _ h => exact (share h).trans ih

theorem readOK {m m' : C.Mem} {a v} (h : ReadOK m a v m') : TyKeep m m' := by
  obtain ⟨_, _, _, _, _, h2, _, h4⟩ := h
  exact (exposeFrags h2).trans (exposeClosure h4)

theorem vaPtrField {m m' : C.Mem} {bs : List C.AByte} {q : C.Ptr} (h : VaPtrField m bs m' q) : TyKeep m m' := by
  cases h with
  | dec h => exact decode h
  | none _ => exact refl _

theorem vaListGet {m m' : C.Mem} {p : C.Ptr} {b : C.BlockId} {off gp : Nat} {ovf reg : C.Ptr}
    (h : VaListGet m p b off m' gp ovf reg) : TyKeep m m' := by
  cases h with
  | mk _ _ h₁ h₂ h₃ => exact ((commit _ _ _).trans (decode h₁)).trans ((vaPtrField h₂).trans (vaPtrField h₃))

theorem vaListGetFp {m m' : C.Mem} {p : C.Ptr} {b : C.BlockId} {off fo : Nat} {ovf reg : C.Ptr}
    (h : VaListGetFp m p b off m' fo ovf reg) : TyKeep m m' := by
  cases h with
  | mk _ _ h₁ h₂ h₃ => exact ((commit _ _ _).trans (decode h₁)).trans ((vaPtrField h₂).trans (vaPtrField h₃))

theorem ofAbi {T : Target} {cs es} {m m' : C.Mem} {t a v} (h : OfAbi T cs es m t a m' v) : TyKeep m m' := by
  induction h with
  | enum _ _ _ ih => exact ih
  | _ => first | exact refl _ | exact of_blocks rfl

theorem ofAbiList {T : Target} {cs es} {m m' : C.Mem} {ts as vs} (h : OfAbiList T cs es m ts as m' vs) :
    TyKeep m m' := by
  induction h with
  | nil => exact refl _
  | cons h _ ih => exact (ofAbi h).trans ih

theorem inArgs {L : C.Linked} {m m' : C.Mem} {u d body args vs dest} (h : InArgs L m u d body args m' vs dest) :
    TyKeep m m' := by
  cases h with
  | scalar _ h => exact ofAbiList h
  | mem _ ha _ _ _ _ _ _ h => exact (ofAbi ha).trans (ofAbiList h)

theorem ofAbiRet {L : C.Linked} {cs es} {m m' : C.Mem} {t r v} (h : OfAbiRet L cs es m t r m' v) : TyKeep m m' := by
  cases h with
  | void => exact refl _
  | val h => exact ofAbi h

theorem toAbi {T : Target} {cs es} {m m' : C.Mem} {t v a} (h : C.ToAbi T cs es m t v m' a) : TyKeep m m' := by
  induction h with
  | int | f32 | f64 => exact refl _
  | ptr _ h => exact ptrToInt h
  | agg _ _ h _ => exact exposeFrags h
  | enum _ _ _ ih => exact ih

theorem toAbiRet {L : C.Linked} {cs es} {m m' : C.Mem} {t v r} (h : C.ToAbiRet L cs es m t v m' r) : TyKeep m m' := by
  cases h with
  | val h => exact toAbi h
  | _ => exact refl _

theorem toAbiList {T : Target} {cs es} {m m' : C.Mem} {vs as} (h : ToAbiList T cs es m vs m' as) : TyKeep m m' := by
  induction h with
  | nil => exact refl _
  | cons h _ ih => exact (toAbi h).trans ih

/-- **The redex steps** keep every block's declared type and size. -/
theorem red {X : Ctx} {r r' : RExpr} {m m' : C.Mem} (h : Red X r m r' m') : TyKeep m m' := by
  induction h with
  | defer _ _ _ _ _ _ hb₂ _ ih => exact ih.trans (setBytes hb₂ _ _)
  | pendFire hb _ => exact setBytes hb _ _
  | compoundHeld _ _ _ hb _ ih => exact (setBytes hb _ _).trans ih
  | vmCompoundHeld _ _ hb _ ih => exact (setBytes hb _ _).trans ih
  | load _ _ hl => exact loadV hl
  | conv hc => exact conv hc
  | ptrRel _ _ hs => exact sameObj hs
  | ptrAdd => exact commitAdd _ _ _
  | member => exact commitAdd _ _ _
  | complexPartLoc => exact commitAdd _ _ _
  | ptrDiff _ hs => exact sameObj hs
  | assign _ _ _ hs _ => exact store hs
  | vmPtrAdd => exact commitAdd _ _ _
  | vmPtrDiff _ hs => exact sameObj hs
  | overflow _ _ _ _ hs => exact store hs
  | memcpy _ _ _ _ hb =>
    exact ((commit _ _ _).trans (commit _ _ _)).trans (setBytes (by rw [commit_blocks, commit_blocks]; exact hb) _ _)
  | compound _ _ _ hl hc₁ _ _ hc₂ hs _ => exact (loadV hl).trans ((conv hc₁).trans ((conv hc₂).trans (store hs)))
  | ptrCompound _ _ _ hl _ hs _ => exact (loadV hl).trans ((commitAdd _ _ _).trans (store hs))
  | incDec _ _ _ _ _ hl _ hs _ => exact (loadV hl).trans (store hs)
  | ptrIncDec _ _ hl _ hs _ => exact (loadV hl).trans ((commitAdd _ _ _).trans (store hs))
  | vmPtrCompound _ _ _ hl _ hs _ => exact (loadV hl).trans ((commitAdd _ _ _).trans (store hs))
  | vmPtrIncDec _ _ hl _ hs _ => exact (loadV hl).trans ((commitAdd _ _ _).trans (store hs))
  | vlaBoundL _ _ _ _ _ _ hi => exact initialise hi
  | litStartAgg _ _ _ _ _ _ hb => exact setBytes hb _ _
  | litZero _ _ _ _ _ _ hb => exact setBytes hb _ _
  | litZeroAgg _ _ _ _ _ _ hb => exact setBytes hb _ _
  | litString _ _ _ _ _ _ _ _ _ hb => exact setBytes hb _ _
  | litStore _ _ _ _ _ _ hi => exact initialise hi
  | litStoreBF _ _ _ _ _ _ hw => exact bfWrite hw
  | litBFIndet _ _ _ _ _ _ _ hw => exact bfWrite hw
  | litZeroBF _ _ _ _ _ hw => exact bfWrite hw
  | vaStart => exact (commit _ _ _).trans ((setAt _ _ _ _).trans (of_blocks rfl))
  | vaEnd => exact (commit _ _ _).trans (of_blocks rfl)
  | vaCopy _ hg => exact (vaListGet hg).trans ((commit _ _ _).trans ((setAt _ _ _ _).trans (of_blocks rfl)))
  | vaArgReg _ _ hg _ _ hl => exact (vaListGet hg).trans ((commitAdd _ _ _).trans ((load hl).trans (setAt _ _ _ _)))
  | vaArgOvf _ _ hg _ _ _ _ _ hl _ _ _ _ _ hn => exact (vaListGet hg).trans ((commit _ _ _).trans ((load hl).trans ((vaOvfNext hn).trans (setAt _ _ _ _))))
  | vaArgSse _ _ hg _ _ hl => exact (vaListGetFp hg).trans ((commitAdd _ _ _).trans ((load hl).trans (setAt _ _ _ _)))
  | vaArgSseOvf _ _ hg _ _ hl _ _ _ _ hn => exact (vaListGetFp hg).trans ((commit _ _ _).trans ((load hl).trans ((vaOvfNext hn).trans (setAt _ _ _ _))))
  | fcompound _ _ _ hl hc₁ _ _ hc₂ hs _ => exact (loadV hl).trans ((conv hc₁).trans ((conv hc₂).trans (store hs)))
  | fincDec _ _ _ hl _ hs _ => exact (loadV hl).trans (store hs)
  | intPtrAdd _ _ _ hl _ hc hs _ => exact (loadV hl).trans ((commitAdd _ _ _).trans ((conv hc).trans (store hs)))
  | loadNullptr _ _ hl => exact load hl
  | assignNullptr _ _ _ _ hs _ => exact store hs
  | bfLoad _ _ _ hr => exact (commit _ _ _).trans (bfRead hr)
  | bfAssign _ _ _ _ _ _ hw _ => exact (commit _ _ _).trans (bfWrite hw)
  | bfAssignIndet _ _ _ _ _ _ _ hw _ => exact (commit _ _ _).trans (bfWrite hw)
  | bfCompound _ _ _ _ _ hr hc₁ _ _ hc₂ hw _ =>
    exact (commit _ _ _).trans ((bfRead hr).trans ((conv hc₁).trans ((conv hc₂).trans (bfWrite hw))))
  | bfIncDec _ _ _ _ _ _ _ hr _ hw _ => exact (commit _ _ _).trans ((bfRead hr).trans (bfWrite hw))
  | bfFCompound _ _ _ _ _ hr hc₁ _ _ hc₂ _ hw _ =>
    exact (commit _ _ _).trans ((bfRead hr).trans ((conv hc₁).trans ((conv hc₂).trans (bfWrite hw))))
  | loadAgg _ _ _ _ _ hl => exact loadAgg hl
  | assignAgg _ _ _ _ _ _ _ hs _ _ => exact storeAgg hs
  | memberVal _ _ _ _ hd => exact decode hd
  | memcpyZero _ _ hZd hZs => exact of_blocks (hZs.blocks.trans hZd.blocks)
  | _ => exact refl _

/-- Redex steps keep every block's declared type and size. -/
theorem rstar {L : C.Linked} {a : C.Act} {x x' : C.RExpr} {m m' : C.Mem} (h : CStep.RStar L a x m x' m') :
    TyKeep m m' := by
  induction h with
  | refl => exact refl _
  | step hs _ ih =>
    obtain ⟨_, _, _, _, hr⟩ := hs
    exact (red hr).trans ih

/-- The ABI value of a volatile access's event reveals at most a pointer's
block (`VolAbi.ptr`). -/
theorem volAbi {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {m m' : C.Mem} {t v av} (h : C.VolAbi T es m t v m' av) : TyKeep m m' := by
  induction h with
  | ptr _ hr _ => exact revealPtr hr
  | enum _ _ ih => exact ih
  | _ => exact refl _

/-- A volatile load or assignment (`C.VolStep`) keeps every block's
declared type and size. -/
theorem volStep {L : C.Linked} {a : C.Act} {r r' : C.RExpr} {m m' : C.Mem} {ev} (h : C.VolStep L a r m ev r' m') : TyKeep m m' := by
  cases h with
  | load _ _ hl _ hr ha => exact (loadV hl).trans ((reveal hr).trans (volAbi ha))
  | store _ _ _ hs _ hr ha => exact (store hs).trans ((reveal hr).trans (volAbi ha))

end TyKeep

/-- D1 carries over to a memory whose blocks keep their declared types and sizes. -/
theorem VolDeclOK.keep {m m' : C.Mem} (h : VolDeclOK m) (hk : TyKeep m m') : VolDeclOK m' := by
  intro b blk' O hb ht
  obtain ⟨blk, hb₀, hty, hsz⟩ := hk.blk hb
  rcases h b blk O hb₀ (hty ▸ ht) with h₁ | h₁
  · refine .inl fun j k hv => h₁ j k ?_
    unfold C.Block.VolatileAt at hv ⊢
    rwa [← hty, ← hsz]
  · exact .inr h₁

/-- D1 after allocating a block whose declared type has no volatile bit
or a volatile part. -/
theorem VolDeclOK.alloc {m : C.Mem} (h : VolDeclOK m) {n al t k o} {rl : Bool}
    (ht : ∀ O, t = .declared O → (∀ j k, ¬ C.VolatileAt .empty O n j k) ∨ hasVolatile O.type = true) :
    VolDeclOK (m.alloc n al t k o rl).1 := by
  intro b blk O hb hty
  rw [alloc_blocks] at hb
  split at hb
  · cases hb
    rcases ht O hty with h₁ | h₁
    · refine .inl fun j k hv => ?_
      unfold C.Block.VolatileAt at hv
      simp only [newBlock] at hv hty
      subst hty
      exact h₁ j k hv.2
    · exact .inr h₁
  · exact h b blk O hb hty

/-! ### Allocation: growing the memory

An allocation adds a block. Two facts survive it: every block of `m` is
one of `m'` of its declared type and size (`TyGrow`, given the
allocated identifier is fresh, `MInv`), and every block of `m'` with a
volatile bit is one of `m`, of its declared type and size (`NVBack`,
given the new block's declared type has no volatile bit). -/

theorem volatileAt_congr {blk blk' : C.Block} (h : tySize blk' = tySize blk) (j k : Nat) :
    blk'.VolatileAt j k ↔ blk.VolatileAt j k := by
  simp only [tySize, Prod.mk.injEq] at h
  unfold C.Block.VolatileAt
  rw [h.1, h.2.1]

/-- Every block of `m` is one of `m'`, of its declared type and size. -/
def TyGrow (m m' : C.Mem) : Prop :=
  ∀ b blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ tySize blk' = tySize blk

/-- Every block of `m'` has no volatile bit or is one of `m`, of its
declared type and size. -/
def NVBack (m m' : C.Mem) : Prop :=
  ∀ b blk', m'.blocks b = some blk' → (∀ j k, ¬ blk'.VolatileAt j k) ∨
    ∃ blk, m.blocks b = some blk ∧ tySize blk' = tySize blk

theorem TyGrow.refl (m : C.Mem) : TyGrow m m := fun _ blk h => ⟨blk, h, rfl⟩

theorem TyGrow.trans {m₁ m₂ m₃ : C.Mem} (h₁ : TyGrow m₁ m₂) (h₂ : TyGrow m₂ m₃) : TyGrow m₁ m₃ := fun b blk h => by
  obtain ⟨blk₂, hb₂, he₂⟩ := h₁ b blk h
  obtain ⟨blk₃, hb₃, he₃⟩ := h₂ b blk₂ hb₂
  exact ⟨blk₃, hb₃, he₃.trans he₂⟩

theorem NVBack.refl (m : C.Mem) : NVBack m m := fun _ blk h => .inr ⟨blk, h, rfl⟩

theorem NVBack.trans {m₁ m₂ m₃ : C.Mem} (h₁ : NVBack m₁ m₂) (h₂ : NVBack m₂ m₃) : NVBack m₁ m₃ := fun b blk h => by
  rcases h₂ b blk h with h | ⟨blk₂, hb₂, he₂⟩
  · exact .inl h
  · rcases h₁ b blk₂ hb₂ with h' | ⟨blk₁, hb₁, he₁⟩
    · exact .inl fun j k hv => h' j k ((volatileAt_congr he₂ j k).1 hv)
    · exact .inr ⟨blk₁, hb₁, he₂.trans he₁⟩

theorem TyKeep.grow {m m' : C.Mem} (h : TyKeep m m') : TyGrow m m' := fun _ _ hb => by
  obtain ⟨blk', hb', hk⟩ := h.fwd_tySize hb
  exact ⟨blk', hb', hk⟩

theorem TyKeep.nvBack {m m' : C.Mem} (h : TyKeep m m') : NVBack m m' := fun _ _ hb => by
  obtain ⟨blk, hb₀, hk⟩ := h.blk_tySize hb
  exact .inr ⟨blk, hb₀, hk⟩

/-- D1 carries back. -/
theorem VolDeclOK.back {m m' : C.Mem} (h : VolDeclOK m) (hk : NVBack m m') : VolDeclOK m' := by
  intro b blk' O hb ht
  rcases hk b blk' hb with h₁ | ⟨blk, hb₀, he⟩
  · exact .inl h₁
  · have hty : blk.ty = .declared O := by simp only [tySize, Prod.mk.injEq] at he; rw [← he.1, ht]
    rcases h b blk O hb₀ hty with h₁ | h₁
    · exact .inl fun j k hv => h₁ j k ((volatileAt_congr he j k).1 hv)
    · exact .inr h₁

/-- A block with no volatile bit keeps none. -/
theorem LocalNoVol.back {m m' : C.Mem} {b : C.BlockId} (h : LocalNoVol m b) (hk : NVBack m m') : LocalNoVol m' b := by
  intro blk' hb j k hv
  rcases hk b blk' hb with h₁ | ⟨blk, hb₀, he⟩
  · exact h₁ j k hv
  · exact h blk hb₀ j k ((volatileAt_congr he j k).1 hv)

theorem LocalNoVolAt.back {m m' : C.Mem} {bs : List C.BlockId} (h : LocalNoVolAt m bs) (hk : NVBack m m') :
    LocalNoVolAt m' bs := fun b hb => (h b hb).back hk

theorem tyGrow_alloc {m : C.Mem} (hw : MInv m) (n al : Nat) (t : C.DeclTy) (k : C.BlockKind) (o : C.Owner) (rl : Bool) :
    TyGrow m (m.alloc n al t k o rl).1 := fun b blk hb =>
  ⟨blk, by rw [alloc_blocks]; simp only [Nat.ne_of_lt (hw.lt_next hb), ↓reduceIte]; exact hb, rfl⟩

theorem nvBack_alloc (m : C.Mem) {n al : Nat} {t : C.DeclTy} (k : C.BlockKind) (o : C.Owner) (rl : Bool)
    (hv : IR.NoVolTy t) : NVBack m (m.alloc n al t k o rl).1 := by
  intro b blk hb
  rw [alloc_blocks] at hb
  split at hb
  · cases hb; exact .inl (IR.NoVolTy.block (by simpa [newBlock] using hv))
  · exact .inr ⟨blk, hb, rfl⟩

/-- The allocated block has no volatile bit. -/
theorem localNoVol_alloc (m : C.Mem) {n al : Nat} {t : C.DeclTy} (k : C.BlockKind) (o : C.Owner) (rl : Bool)
    (hv : IR.NoVolTy t) : LocalNoVol (m.alloc n al t k o rl).1 (m.alloc n al t k o rl).2 := by
  intro blk hb
  rw [alloc_snd, alloc_new] at hb; cases hb
  exact IR.NoVolTy.block (by simpa [newBlock] using hv)

/-- **The environment's operations** grow the memory by blocks with no
declared type. -/
theorem envOps_grow {A} {m m' : C.Mem} {ops} (h : EnvOps A m ops m') (hw : MInv m) : TyGrow m m' ∧ NVBack m m' := by
  induction h with
  | nil => exact ⟨.refl _, .refl _⟩
  | read h _ ih =>
    have := (TyKeep.readOK h)
    obtain ⟨h₁, h₂⟩ := ih (readOK_pres h hw).1
    exact ⟨this.grow.trans h₁, this.nvBack.trans h₂⟩
  | @write m _ a v _ b blk base h1 h2 hops ih =>
    have := TyKeep.setBytes h1.1 (a - base) [.int v]
    obtain ⟨h₁, h₂⟩ := ih (envOps_pres (A := A) (.write h1 h2 .nil) hw).1
    exact ⟨this.grow.trans h₁, this.nvBack.trans h₂⟩
  | @alloc m _ a n _ blk h0 h1 hb hv hkb hops ih =>
    obtain ⟨h₁, h₂⟩ := ih (envOps_pres (A := A) (.alloc h0 h1 hb hv hkb .nil) hw).1
    have hb' := hb
    rw [alloc_blocks] at hb'; simp only [↓reduceIte, Option.some.injEq] at hb'
    have hu : TyKeep (m.alloc n 1 .unknown (.object true) .envHeap false).1
        ((m.alloc n 1 .unknown (.object true) .envHeap false).1.update m.next
          { blk with addr := some a, exposed := true, shared := true }) := TyKeep.update hb rfl rfl
    exact ⟨((tyGrow_alloc hw _ _ _ _ _ _).trans hu.grow).trans h₁,
      ((nvBack_alloc m (t := .unknown) _ _ _ trivial).trans hu.nvBack).trans h₂⟩
  | @free m _ _ _ b blk hb h1 h2 h3 hops ih =>
    have := TyKeep.free hb
    obtain ⟨h₁, h₂⟩ := ih (envOps_pres (A := A) (.free hb h1 h2 h3 .nil) hw).1
    exact ⟨this.grow.trans h₁, this.nvBack.trans h₂⟩
  | @loaderWrite m _ _ off v _ b blk h0 hb hd ha ho hwb hops ih =>
    have := TyKeep.setBytes hb off [.int v]
    obtain ⟨h₁, h₂⟩ := ih (envOps_pres (A := A) (.loaderWrite h0 hb hd ha ho hwb .nil) hw).1
    exact ⟨this.grow.trans h₁, this.nvBack.trans h₂⟩
  | handoff _ _ _ ih => exact ih ⟨hw.bounded, hw.died, hw.consistent⟩
  | output _ ih => exact ih hw
  | input _ ih => exact ih hw

/-- **Allocating objects with no volatile part**: their blocks have no
volatile bit. -/
theorem allocLocals_grow {L : C.Linked} {a a' : C.Act} {m m' : C.Mem} {xs bs} (h : AllocLocals L a m xs a' m' bs)
    (hv : ∀ x lv, a.localVar x = some lv → TyNoVol (L.comps a.unit) lv.type) (hw : MInv m) :
    TyGrow m m' ∧ NVBack m m' ∧ LocalNoVolAt m' bs ∧ MInv m' := by
  induction h with
  | nil => exact ⟨.refl _, .refl _, (fun _ h => by cases h), hw⟩
  | @cons a m x xs lv n a' m' bs hlv _ hc _ ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih hv (alloc_pres hc hw).1
    have hn : IR.NoVolTy (L.declTy a.unit lv.type) := hv _ _ hlv _ _ _
    exact ⟨(tyGrow_alloc hw _ _ _ _ _ _).trans h₁, (nvBack_alloc _ _ _ _ hn).trans h₂, fun b hb => by
      rcases List.mem_cons.1 hb with rfl | hb
      · exact (localNoVol_alloc _ _ _ _ hn).back h₂
      · exact h₃ b hb, h₄⟩

/-- **Binding parameters with no volatile part**: their blocks have no
volatile bit. -/
theorem bindParams_grow {L : C.Linked} {a a' : C.Act} {m m' : C.Mem} {ps : List Param} {vs bs}
    (h : BindParams L a m ps vs a' m' bs) (hv : ∀ p ∈ ps, TyNoVol (L.comps a.unit) p.var.type) (hw : MInv m) :
    TyGrow m m' ∧ NVBack m m' ∧ LocalNoVolAt m' bs ∧ MInv m' := by
  induction h with
  | nil => exact ⟨.refl _, .refl _, (fun _ h => by cases h), hw⟩
  | @cons a m p ps v vs n c al m₂ a' m' bs _ _ hc hin _ ih
  | @consFlt a m p ps v vs n c al m₂ a' m' bs _ _ _ _ _ _ _ hc _ _ _ _ _ _ hin _ ih =>
    have hw₁ := (alloc_pres hc hw).1
    have hk := TyKeep.initialise hin
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih (fun p hp' => hv p (by simp [hp'])) (initialise_pres hin hw₁).1
    have hn : IR.NoVolTy (L.declTy a.unit p.var.type) := hv p (by simp) _ _ _
    exact ⟨((tyGrow_alloc hw _ _ _ _ _ _).trans hk.grow).trans h₁,
      ((nvBack_alloc _ _ _ _ hn).trans hk.nvBack).trans h₂, fun b hb => by
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ((localNoVol_alloc _ _ _ _ hn).back hk.nvBack).back h₂
      · exact h₃ b hb, h₄⟩
  | @consAgg a m p ps c bs ws vs n m₂ a' m' bs' _ _ _ _ hc _ hin _ ih =>
    have hw₁ := (alloc_pres hc hw).1
    have hk := TyKeep.initAgg hin
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih (fun p hp' => hv p (by simp [hp'])) (initAgg_pres hin hw₁).1
    have hn : IR.NoVolTy (L.declTy a.unit p.var.type) := hv p (by simp) _ _ _
    exact ⟨((tyGrow_alloc hw _ _ _ _ _ _).trans hk.grow).trans h₁,
      ((nvBack_alloc _ _ _ _ hn).trans hk.nvBack).trans h₂, fun b hb => by
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ((localNoVol_alloc _ _ _ _ hn).back hk.nvBack).back h₂
      · exact h₃ b hb, h₄⟩

theorem allocLocals_act {L : C.Linked} {a a' : C.Act} {m m' : C.Mem} {xs bs} (h : AllocLocals L a m xs a' m' bs) :
    a'.body = a.body ∧ a'.unit = a.unit := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ _ ih => exact ih

/-- **Entering blocks by a jump**: their blocks have no volatile bit, on
top of the scopes the jump starts from. -/
theorem enter_grow {L : C.Linked} {a a' : C.Act} {m m' : C.Mem} {fs : List PathFrame} {k k' : C.Cont}
    (h : Enter L a m fs k a' m' k') (hv : ∀ x lv, a.localVar x = some lv → TyNoVol (L.comps a.unit) lv.type)
    (hw : MInv m) : TyGrow m m' ∧ NVBack m m' ∧ ∃ new, k'.scopes = new ++ k.scopes ∧ LocalNoVolAt m' new := by
  induction h with
  | nil => exact ⟨.refl _, .refl _, [], rfl, fun _ h => by cases h⟩
  | seq _ ih | loopWhile _ ih | loopDo _ ih | loopFor _ ih | endSwitch _ ih =>
    obtain ⟨h₁, h₂, new, h, hn⟩ := ih hv hw; exact ⟨h₁, h₂, new, by simpa [C.Cont.scopes] using h, hn⟩
  | @block a m xs _ _ a₁ m₁ bs _ _ _ hal _ ih =>
    obtain ⟨g₁, n₁, ho, hw₁⟩ := allocLocals_grow hal hv hw
    have ha := allocLocals_act hal
    obtain ⟨h₁, h₂, new, h, hn⟩ := ih (fun x lv h => by
      have : a₁.localVar x = a.localVar x := by simp [C.Act.localVar, ha.1]
      rw [this] at h; rw [ha.2]; exact hv x lv h) hw₁
    exact ⟨g₁.trans h₁, n₁.trans h₂, new ++ bs, by simp [h, C.Cont.scopes], fun b hb => by
      rcases List.mem_append.1 hb with hb | hb
      · exact hn b hb
      · exact (ho b hb).back h₂⟩

/-- The symbols' blocks keep their types as the memory grows. -/
theorem GlobalTys.grow {L : C.Linked} {m m' : C.Mem} (h : GlobalTys L m) (hk : TyGrow m m') : GlobalTys L m' := by
  intro b s hs
  obtain ⟨blk, hb, blk₀, hi, ht⟩ := h b s hs
  obtain ⟨blk', hb', he⟩ := hk b blk hb
  simp only [tySize, Prod.mk.injEq] at he
  exact ⟨blk', hb', blk₀, hi, he.1.trans ht⟩

/-- **The startup memory** gives each symbol's block its type. -/
theorem globalTys_init {L : C.Linked} {m₀ : C.Mem} (hm : C.InitMem L m₀) : GlobalTys L m₀ := by
  intro b s hs
  obtain ⟨blk, hb, hi, -⟩ := hm.blocks b s hs
  exact ⟨blk, hb, blk, hi, rfl⟩

open VolFree in
/-- **D1 at startup** (`VolDeclOK`), for units each of which `Admit`s
and that link (`Linked.WF`), whose retained declarations
(`Linked.retained`) have `RetainedOK`'s facts, from a valid startup memory (`InitMem`): a function's block and the environment's own storage
have no declared type, a string literal's is an array of characters; a
unit's object is a kept global (`Admit.globals`); an object no unit
defines has the declared type of one of its declarations, compatible
with a kept or retained one (`kept_decl`, `Linked.WF.sameObjType`;
`Admit.globals` or `RetainedOK`): with no volatile
part itself, a `Good` kept one gives it no volatile bit
(`noVolTy_compat`, with `Admit.inc` of its own unit), and a kept one
with a volatile part would give it one (`compat_transfer`). -/
theorem volDeclOK_init {L : C.Linked} {m₀ : C.Mem} (hwf : L.WF) (hk : RetainedOK L)
    (hA : ∀ (u : Nat) P, L.units[u]? = some P → Admit P) (hm : C.InitMem L m₀) : VolDeclOK m₀ := by
  intro b blk O hb hO
  by_cases hs : b < L.syms.length
  · obtain ⟨blk', hb', hib, -⟩ := hm.blocks b _ (List.getElem?_eq_getElem hs)
    rw [hb] at hb'; cases hb'
    have hsym : L.syms[b] ∈ L.syms := List.getElem_mem hs
    cases hib with
    | fnUnit _ _ _ _ _ hty => rw [hty] at hO; cases hO
    | fnEnv _ _ _ _ _ _ hty => rw [hty] at hO; cases hO
    | @objUnit u g n bs _ hd _ _ _ _ _ _ _ hty =>
      have hmem : (u, g) ∈ L.objDefs L.syms[b] := by rw [hd]; exact List.mem_singleton_self _
      obtain ⟨hdecl, hdef⟩ := List.mem_filter.1 (VerifiedCC.C.mem_keepFirstCommon hmem)
      obtain ⟨P, hP, hg⟩ := objDecls_mem hdecl
      rw [hty] at hO; cases hO
      rcases (hA _ _ hP).globals g hg (Bool.or_eq_true_iff.2 (.inl hdef)) with hgood | hv
      · refine .inl (IR.NoVolTy.block ?_)
        rw [hty]
        have : WellTyped.Good (L.comps u) (L.enums u) g.type := by rw [CStep.comps_of_unit hP, CStep.enums_of_unit hP]; exact hgood
        exact noVolTy_good this _ _ _
      · exact .inr hv
    | @objEnv u g _ hd0 _ _ _ _ _ _ _ hdt =>
      obtain ⟨d, hd, hdty, -⟩ := hdt
      rw [hdty] at hO; cases hO
      cases hvd : hasVolatile d.2.type with
      | true => exact .inr rfl
      | false =>
        refine .inl (IR.NoVolTy.block ?_)
        rw [hdty]
        obtain ⟨d₀, hd₀, P₀, hP₀, hg₀, hk₀⟩ := kept_decl hwf hsym (List.ne_nil_of_mem hd0)
        obtain ⟨P₁, hP₁, -⟩ := objDecls_mem hd
        have hgv : WellTyped.Good P₀.composites P₀.enums d₀.2.type ∨ hasVolatile d₀.2.type = true := by
          rcases hk₀ with hk₀ | hk₀
          · exact (hA _ _ hP₀).globals _ hg₀ hk₀
          · exact (hk _ _ hP₀ _ hg₀ hk₀).1
        rcases hgv with hgood | hv
        · have hgood : WellTyped.Good (L.comps d₀.1) (L.enums d₀.1) d₀.2.type := by rw [CStep.comps_of_unit hP₀, CStep.enums_of_unit hP₀]; exact hgood
          obtain ⟨hcvr, R, hR, -, hty⟩ := hwf.sameObjType _ hsym d hd d₀ hd₀
          have hq := congrArg Quals.volatile hcvr
          refine noVolTy_compat (b := d₀.2.type) hR ?_ hq hty hgood _ _ _
          intro c e hce hcomp
          rw [CStep.comps_of_unit hP₁] at hce
          exact (hA _ _ hP₁).inc e (Array.mem_toList_iff.2 (Array.mem_of_getElem? hce)) hcomp
        · obtain ⟨hcvr, R, -, -, hty⟩ := hwf.sameObjType _ hsym d₀ hd₀ d hd
          have hq := congrArg Quals.volatile hcvr
          have := (compat_transfer hq hty hvd).1
          rw [hv] at this; cases this
  · by_cases hss : b < L.syms.length + L.strs.length
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hs)
      have hlt : i < L.strs.length := Nat.lt_of_add_lt_add_left hss
      obtain ⟨blk', hb', -, -, -, -, hty⟩ := hm.strs i _ (List.getElem?_eq_getElem hlt)
      rw [hb] at hb'; cases hb'
      refine .inl (IR.NoVolTy.block ?_)
      rw [hty]
      exact C.VolFree.noVolTy_nil (fun _ => False) (fun _ _ h => h.elim) (by simp [C.strTy, C.hasVolatile])
        (by simp [C.strTy, C.topComps]) _ _ _
    by_cases hn : b < m₀.next
    · obtain ⟨blk', hb', hst⟩ := hm.envStatic b (Nat.le_of_not_lt hss) hn
      rw [hb] at hb'; cases hb'
      rw [hst.2.2.2.2.2.2] at hO; cases hO
    · rw [hm.noOther b (Nat.le_of_not_lt hn)] at hb; cases hb

/-! ### The scopes and activations of a state (`locals`, c-2a-ii settled item 14)

`StateLocals s`, shaped like `ScopeObjs.StateObjs`: the blocks of the
scopes of `s` (the current continuation's and the suspended frames'),
and the automatic objects being initialised (`ecInits`, `contInits`),
have no volatile bit (`LocalNoVolAt`); and so has every block an
activation of `s` names (`ActNoVol`: the current one's and the frames'). -/

/-- Every block the activation `a` names has no volatile bit. -/
def ActNoVol (m : C.Mem) (a : C.Act) : Prop := ∀ x b, a.locals x = some b → LocalNoVol m b

/-- The automatic object an expression continuation initialises. -/
def ecInits : C.ExprCont → List C.BlockId
  | .init b _ _ | .initBF b _ _ _ | .initHold b _ _ _ _ _ => [b]
  | _ => []

/-- The automatic objects a statement continuation is initialising. -/
def contInits : C.Cont → List C.BlockId
  | .stop => []
  | .initRest b _ _ k | .initSlots b _ _ k => b :: contInits k
  | .stmtExpr _ _ _ _ c k => ecInits c ++ contInits k
  | .seq _ k | .endBlock _ k | .loopWhile _ _ k | .loopDo _ _ k | .loopFor _ _ _ _ k | .endSwitch k => contInits k

/-- The blocks of a suspended frame: its scopes and the objects it is
initialising. -/
def frameLocals : C.Frame → List C.BlockId
  | .internal _ c k _ | .pending _ _ _ _ _ c k _ => k.scopes ++ ecInits c ++ contInits k
  | .asm _ _ _ _ _ k _ => k.scopes ++ contInits k

/-- A suspended frame's activation. -/
def frameAct : C.Frame → C.Act
  | .internal _ _ _ a | .pending _ _ _ _ _ _ _ a | .asm _ _ _ _ _ _ a => a

/-- The blocks of the suspended frames. -/
def stkLocals (stk : List C.Frame) : List C.BlockId := stk.flatMap frameLocals

/-- **The scopes, the objects being initialised and the activations'
blocks of a state have no volatile bit** (settled item 14). -/
def StateLocals : C.State → Prop
  | .stmt _ k a stk m | .ret _ k a stk m =>
    LocalNoVolAt m (k.scopes ++ contInits k ++ stkLocals stk) ∧ ActNoVol m a ∧ ∀ f ∈ stk, ActNoVol m (frameAct f)
  | .expr _ c k a stk m =>
    LocalNoVolAt m (ecInits c ++ k.scopes ++ contInits k ++ stkLocals stk) ∧ ActNoVol m a ∧
      ∀ f ∈ stk, ActNoVol m (frameAct f)
  | .wait stk m => LocalNoVolAt m (stkLocals stk) ∧ ∀ f ∈ stk, ActNoVol m (frameAct f)
  | .emit _ s => StateLocals s
  | _ => True

theorem recordEv_stkLocals : ∀ (stk : List C.Frame) (ev : C.Event), stkLocals (C.recordEv stk ev) = stkLocals stk
  | [], _ => rfl
  | .internal .. :: stk, ev => by
    simp only [C.recordEv, stkLocals, List.flatMap_cons] at *
    rw [show (C.recordEv stk ev).flatMap frameLocals = stk.flatMap frameLocals from recordEv_stkLocals stk ev]
  | .pending .. :: _, _ => rfl
  | .asm .. :: _, _ => rfl

theorem recordEv_acts : ∀ (stk : List C.Frame) (ev : C.Event), (C.recordEv stk ev).map frameAct = stk.map frameAct
  | [], _ => rfl
  | .internal .. :: stk, ev => by simp only [C.recordEv, List.map_cons, recordEv_acts stk ev, frameAct]
  | .pending .. :: _, _ => rfl
  | .asm .. :: _, _ => rfl

theorem recordEvs_stkLocals : ∀ (evs : List C.Event) (stk : List C.Frame),
    stkLocals (evs.foldl C.recordEv stk) = stkLocals stk
  | [], _ => rfl
  | ev :: evs, stk => by simp only [List.foldl_cons]; rw [recordEvs_stkLocals evs, recordEv_stkLocals]

theorem recordEvs_acts : ∀ (evs : List C.Event) (stk : List C.Frame),
    (evs.foldl C.recordEv stk).map frameAct = stk.map frameAct
  | [], _ => rfl
  | ev :: evs, stk => by simp only [List.foldl_cons]; rw [recordEvs_acts evs, recordEv_acts]

/-- **The scopes after a return out**: the suspended frames' blocks and
activations, kept back (`NVBack`). -/
theorem stateLocals_wait {stk : List C.Frame} {m m' : C.Mem} (ev : C.Event)
    (h : LocalNoVolAt m (stkLocals stk)) (ha : ∀ f ∈ stk, ActNoVol m (frameAct f)) (hk : NVBack m m') :
    StateLocals (.wait (C.recordEv stk ev) m') := by
  refine ⟨by rw [recordEv_stkLocals]; exact h.back hk, fun f hf x b hx => ?_⟩
  have : frameAct f ∈ stk.map frameAct := by rw [← recordEv_acts stk ev]; exact List.mem_map_of_mem hf
  obtain ⟨f', hf', he⟩ := List.mem_map.1 this
  exact (ha f' hf' x b (he ▸ hx)).back hk

theorem breakOut_inits : ∀ {k : C.Cont} {bs k'}, k.breakOut = some (bs, k') → ∀ b ∈ contInits k', b ∈ contInits k
  | .stop, _, _, h => by cases h
  | .seq _ k, _, _, h => fun b hb => by simpa [contInits] using breakOut_inits (k := k) h b hb
  | .initRest _ _ _ k, _, _, h | .initSlots _ _ _ k, _, _, h => fun b hb => by
    simp [contInits, breakOut_inits (k := k) h b hb]
  | .endBlock bs₀ k, bs, k', h | .stmtExpr bs₀ _ _ _ _ k, bs, k', h => by
    simp only [C.Cont.breakOut, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', k''⟩, h, he⟩ := h
    cases he
    intro b hb; simp [contInits, breakOut_inits h b hb]
  | .loopWhile .., _, _, h | .loopDo .., _, _, h | .loopFor .., _, _, h | .endSwitch _, _, _, h => by
    cases h; intro b hb; simpa [contInits] using hb

theorem continueAt_inits : ∀ {k : C.Cont} {bs k'}, k.continueAt = some (bs, k') → ∀ b ∈ contInits k', b ∈ contInits k
  | .stop, _, _, h => by cases h
  | .seq _ k, _, _, h | .endSwitch k, _, _, h => fun b hb => by simpa [contInits] using continueAt_inits (k := k) h b hb
  | .initRest _ _ _ k, _, _, h | .initSlots _ _ _ k, _, _, h => fun b hb => by
    simp [contInits, continueAt_inits (k := k) h b hb]
  | .endBlock bs₀ k, bs, k', h | .stmtExpr bs₀ _ _ _ _ k, bs, k', h => by
    simp only [C.Cont.continueAt, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', k''⟩, h, he⟩ := h
    cases he
    intro b hb; simp [contInits, continueAt_inits h b hb]
  | .loopWhile .., _, _, h | .loopDo .., _, _, h | .loopFor .., _, _, h => by cases h; exact fun _ => id

theorem base_inits : ∀ k : C.Cont, contInits k.base = []
  | .stop => rfl
  | .endBlock _ .stop => rfl
  | .seq _ k | .loopWhile _ _ k | .loopDo _ _ k | .loopFor _ _ _ _ k | .initRest _ _ _ k
  | .endSwitch k | .initSlots _ _ _ k | .stmtExpr _ _ _ _ _ k => by simp only [C.Cont.base]; exact base_inits k
  | .endBlock _ (.seq _ k) | .endBlock _ (.endBlock _ k) | .endBlock _ (.loopWhile _ _ k)
  | .endBlock _ (.loopDo _ _ k) | .endBlock _ (.loopFor _ _ _ _ k) | .endBlock _ (.initRest _ _ _ k)
  | .endBlock _ (.endSwitch k) | .endBlock _ (.initSlots _ _ _ k) | .endBlock _ (.stmtExpr _ _ _ _ _ k) => by
    simp only [C.Cont.base]; exact base_inits _

theorem keptPart_inits (a : C.Act) (keep : List C.BlockId) :
    ∀ (fs : List C.PathFrame) (k : C.Cont), contInits (C.keptPart a keep fs k).1 = contInits k
  | [], _ => rfl
  | .seq _ :: fs, k | .loopWhile _ _ :: fs, k | .loopDo _ _ :: fs, k | .loopFor _ _ _ _ :: fs, k
  | .endSwitch :: fs, k => by simp only [C.keptPart]; rw [keptPart_inits a keep fs]; rfl
  | .block xs :: fs, k => by
    simp only [C.keptPart]
    cases C.keptOf a keep xs with
    | none => rfl
    | some bs => simp only; rw [keptPart_inits a keep fs]; rfl

theorem seekIn_inits {l : String} : ∀ {k : C.Cont} {fs t f}, k.seekIn l = some (fs, t, f) →
    ∀ b ∈ contInits f, b ∈ contInits k
  | .stop, _, _, _, h => by cases h
  | .seq _ k, _, _, _, h | .endBlock _ k, _, _, _, h | .loopWhile _ _ k, _, _, _, h | .loopDo _ _ k, _, _, _, h
  | .loopFor _ _ _ _ k, _, _, _, h | .endSwitch k, _, _, _, h => fun b hb => by
    simpa [contInits] using seekIn_inits (k := k) h b hb
  | .initRest _ _ _ k, _, _, _, h | .initSlots _ _ _ k, _, _, _, h => fun b hb => by
    simp [contInits, seekIn_inits (k := k) h b hb]
  | .stmtExpr _ _ body _ _ k, _, _, _, h => by
    simp only [C.Cont.seekIn] at h
    split at h
    · cases h; exact fun _ => id
    · intro b hb; simp [contInits, seekIn_inits h b hb]

/-- The blocks an allocation binds are those it allocates. -/
theorem allocLocals_locals {L : C.Linked} {a a' : C.Act} {m m' : C.Mem} {xs bs} (h : C.AllocLocals L a m xs a' m' bs) :
    ∀ x b, a'.locals x = some b → a.locals x = some b ∨ b ∈ bs := by
  induction h with
  | nil => exact fun _ _ h => .inl h
  | cons _ _ _ _ ih =>
    intro x b hb
    rcases ih x b hb with h | h
    · simp only [C.Act.bind] at h
      split at h
      · cases h; exact .inr (List.mem_cons_self ..)
      · exact .inl h
    · exact .inr (List.mem_cons_of_mem _ h)

theorem bindParams_locals {L : C.Linked} {a a' : C.Act} {m m' : C.Mem} {ps : List Param} {vs bs}
    (h : C.BindParams L a m ps vs a' m' bs) : ∀ x b, a'.locals x = some b → a.locals x = some b ∨ b ∈ bs := by
  induction h with
  | nil => exact fun _ _ h => .inl h
  | cons _ _ _ _ _ ih | consFlt _ _ _ _ _ _ _ _ _ _ _ ih | consAgg _ _ _ _ _ _ _ _ ih =>
    intro x b hb
    rcases ih x b hb with h | h
    · simp only [C.Act.bind] at h
      split at h
      · cases h; exact .inr (List.mem_cons_self ..)
      · exact .inl h
    · exact .inr (List.mem_cons_of_mem _ h)

/-- **Entering blocks by a jump** binds the blocks it enters, and keeps the
continuation's objects being initialised. -/
theorem enter_locals {L : C.Linked} {a a' : C.Act} {m m' : C.Mem} {fs : List PathFrame} {k k' : C.Cont}
    (h : C.Enter L a m fs k a' m' k') : contInits k' = contInits k ∧ (∀ b ∈ k.scopes, b ∈ k'.scopes) ∧
      ∀ x b, a'.locals x = some b → a.locals x = some b ∨ b ∈ k'.scopes := by
  induction h with
  | nil => exact ⟨rfl, fun _ h => h, fun _ _ h => .inl h⟩
  | seq _ ih | loopWhile _ ih | loopDo _ ih | loopFor _ ih | endSwitch _ ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    exact ⟨by simpa [contInits] using h₁, fun b hb => h₂ b (by simpa [C.Cont.scopes] using hb), h₃⟩
  | block hal _ ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    refine ⟨by simpa [contInits] using h₁, fun b hb => h₂ b (by simp [C.Cont.scopes, hb]), fun x b hb => ?_⟩
    rcases h₃ x b hb with h | h
    · rcases allocLocals_locals hal x b h with h | h
      · exact .inl h
      · exact .inr (h₂ b (by simp [C.Cont.scopes, h]))
    · exact .inr h

/-! ### The activations' blocks' declared types (`LocalTys`, c-2a-iii-2d-2b)

Every block an activation names is writable storage of the declared type
of one of its definition's objects by that name (`C.AllocLocals`,
`C.BindParams` allocate it so), kept along every step (`TyGrow`, which
keeps each block's kind too). The volatile initialisation of an
automatic object reads it (`InvAt.initWritable`). -/

/-- The objects of a definition: its parameters, then its locals. -/
def bodyVars (body : FunctionBody) : List LocalVar := body.params.toList.map (·.var) ++ body.locals.toList

/-- **Every block the activation `a` names is writable storage of the
declared type of the activation's object by that name.** -/
def LocalTys (L : C.Linked) (m : C.Mem) (a : C.Act) : Prop :=
  ∀ x b, a.locals x = some b → ∃ blk, m.blocks b = some blk ∧ blk.isWritable = true ∧
    ∃ v ∈ bodyVars a.body, v.name = x ∧ blk.ty = L.declTy a.unit v.type

/-- `LocalTys` of the activations of a state: the current one's and the
suspended frames'. -/
def StateLocalTys (L : C.Linked) : C.State → Prop
  | .stmt _ _ a stk m | .expr _ _ _ a stk m | .ret _ _ a stk m => LocalTys L m a ∧ ∀ f ∈ stk, LocalTys L m (frameAct f)
  | .wait stk m => ∀ f ∈ stk, LocalTys L m (frameAct f)
  | .emit _ s => StateLocalTys L s
  | _ => True

theorem LocalTys.grow {L : C.Linked} {m m' : C.Mem} {a : C.Act} (h : LocalTys L m a) (hk : TyGrow m m') :
    LocalTys L m' a := by
  intro x b hx
  obtain ⟨blk, hb, hw, v, hv, hn, ht⟩ := h x b hx
  obtain ⟨blk', hb', he⟩ := hk b blk hb
  simp only [tySize, Prod.mk.injEq] at he
  exact ⟨blk', hb', by simpa [C.Block.isWritable, he.2.2] using hw, v, hv, hn, he.1.trans ht⟩

/-- A fresh block of the allocation, of its declared type and kind. -/
theorem localTyNew_alloc {L : C.Linked} {m m' : C.Mem} {n al : Nat} {u : Nat} {v : LocalVar} {rl : Bool}
    (hk : TyGrow (m.alloc n al (L.declTy u v.type) (.object true) .unit rl).1 m') :
    ∃ blk, m'.blocks (m.alloc n al (L.declTy u v.type) (.object true) .unit rl).2 = some blk ∧
      blk.isWritable = true ∧ blk.ty = L.declTy u v.type := by
  obtain ⟨blk, hb, he⟩ := hk _ _ (alloc_new m n al (.object true) .unit)
  simp only [tySize, Prod.mk.injEq, newBlock] at he
  exact ⟨blk, hb, by simp [C.Block.isWritable, he.2.2], he.1⟩

/-- **Allocating the locals `xs`** binds each to a fresh writable block
of its declared type, and grows the memory. -/
theorem allocLocals_tys {L : C.Linked} {a a' : C.Act} {m m' : C.Mem} {xs bs} (h : C.AllocLocals L a m xs a' m' bs)
    (hw : MInv m) : MInv m' ∧ TyGrow m m' ∧ a'.body = a.body ∧ a'.unit = a.unit ∧ ∀ x b, a'.locals x = some b →
      a.locals x = some b ∨ ∃ blk, m'.blocks b = some blk ∧ blk.isWritable = true ∧
        ∃ v ∈ bodyVars a.body, v.name = x ∧ blk.ty = L.declTy a.unit v.type := by
  induction h with
  | nil => exact ⟨hw, .refl _, rfl, rfl, fun _ _ h => .inl h⟩
  | @cons a m x xs lv n a' m' bs hlv _ hc _ ih =>
    have hw₁ := (alloc_pres hc hw).1
    obtain ⟨hw', hk, hbody, hunit, hl⟩ := ih hw₁
    refine ⟨hw', (tyGrow_alloc hw _ _ _ _ _ _).trans hk, hbody, hunit, fun y b hy => ?_⟩
    rcases hl y b hy with h | h
    · simp only [C.Act.bind] at h
      split at h
      · next he =>
        cases h; subst he
        obtain ⟨blk, hb, hwr, hty⟩ := localTyNew_alloc (u := a.unit) (v := lv) hk
        have hm := List.mem_of_find?_eq_some hlv
        have hn := List.find?_some hlv
        exact .inr ⟨blk, hb, hwr, lv, hm, by simpa using hn, hty⟩
      · exact .inl h
    · exact .inr h

/-- **Binding the parameters `ps`** of the activation's definition binds
each to a fresh writable block of its declared type, and grows the
memory. -/
theorem bindParams_tys {L : C.Linked} {a a' : C.Act} {m m' : C.Mem} {ps : List Param} {vs bs}
    (h : C.BindParams L a m ps vs a' m' bs) (hps : ∀ p ∈ ps, p.var ∈ bodyVars a.body) (hw : MInv m) :
    MInv m' ∧ TyGrow m m' ∧ a'.body = a.body ∧ a'.unit = a.unit ∧ ∀ x b, a'.locals x = some b →
      a.locals x = some b ∨ ∃ blk, m'.blocks b = some blk ∧ blk.isWritable = true ∧
        ∃ v ∈ bodyVars a.body, v.name = x ∧ blk.ty = L.declTy a.unit v.type := by
  induction h with
  | nil => exact ⟨hw, .refl _, rfl, rfl, fun _ _ h => .inl h⟩
  | @cons a m p ps v vs n c al m₂ a' m' bs _ _ hc hin _ ih
  | @consFlt a m p ps v vs n c al m₂ a' m' bs _ _ _ _ _ _ _ hc _ _ _ _ _ _ hin _ ih =>
    have hw₁ := (alloc_pres hc hw).1
    obtain ⟨hw', hk, hbody, hunit, hl⟩ := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) (initialise_pres hin hw₁).1
    have hk' := (TyKeep.initialise hin).grow.trans hk
    refine ⟨hw', (tyGrow_alloc hw _ _ _ _ _ _).trans hk', hbody, hunit, fun y b hy => ?_⟩
    rcases hl y b hy with h | h
    · simp only [C.Act.bind] at h
      split at h
      · next he =>
        cases h; subst he
        obtain ⟨blk, hb, hwr, hty⟩ := localTyNew_alloc (u := a.unit) (v := p.var) hk'
        exact .inr ⟨blk, hb, hwr, p.var, hps p (List.mem_cons_self ..), rfl, hty⟩
      · exact .inl h
    · exact .inr h
  | @consAgg a m p ps c bs ws vs n m₂ a' m' bs' _ _ _ _ hc _ hin _ ih =>
    have hw₁ := (alloc_pres hc hw).1
    obtain ⟨hw', hk, hbody, hunit, hl⟩ := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) (initAgg_pres hin hw₁).1
    have hk' := (TyKeep.initAgg hin).grow.trans hk
    refine ⟨hw', (tyGrow_alloc hw _ _ _ _ _ _).trans hk', hbody, hunit, fun y b hy => ?_⟩
    rcases hl y b hy with h | h
    · simp only [C.Act.bind] at h
      split at h
      · next he =>
        cases h; subst he
        obtain ⟨blk, hb, hwr, hty⟩ := localTyNew_alloc (u := a.unit) (v := p.var) hk'
        exact .inr ⟨blk, hb, hwr, p.var, hps p (List.mem_cons_self ..), rfl, hty⟩
      · exact .inl h
    · exact .inr h

/-- **Entering blocks by a jump** binds the locals of each block it
enters to fresh writable blocks of their declared types, and grows the
memory. -/
theorem enter_tys {L : C.Linked} {a a' : C.Act} {m m' : C.Mem} {fs : List PathFrame} {k k' : C.Cont}
    (h : C.Enter L a m fs k a' m' k') (hw : MInv m) : TyGrow m m' ∧ a'.body = a.body ∧ a'.unit = a.unit ∧
      ∀ x b, a'.locals x = some b → a.locals x = some b ∨ ∃ blk, m'.blocks b = some blk ∧ blk.isWritable = true ∧
        ∃ v ∈ bodyVars a.body, v.name = x ∧ blk.ty = L.declTy a.unit v.type := by
  induction h with
  | nil => exact ⟨.refl _, rfl, rfl, fun _ _ h => .inl h⟩
  | seq _ ih | loopWhile _ ih | loopDo _ ih | loopFor _ ih | endSwitch _ ih => exact ih hw
  | @block a m xs _ _ a₁ m₁ bs _ _ _ hal _ ih =>
    obtain ⟨hw₁, g₁, hb₁, hu₁, hl₁⟩ := allocLocals_tys hal hw
    obtain ⟨g₂, hb₂, hu₂, hl₂⟩ := ih hw₁
    refine ⟨g₁.trans g₂, hb₂.trans hb₁, hu₂.trans hu₁, fun x b hx => ?_⟩
    rcases hl₂ x b hx with h | ⟨blk, hb, hwr, v, hv, hn, ht⟩
    · rcases hl₁ x b h with h | ⟨blk, hb, hwr, v, hv, hn, ht⟩
      · exact .inl h
      · obtain ⟨blk', hb', he⟩ := g₂ b blk hb
        simp only [tySize, Prod.mk.injEq] at he
        exact .inr ⟨blk', hb', by simpa [C.Block.isWritable, he.2.2] using hwr, v, hv, hn, he.1.trans ht⟩
    · exact .inr ⟨blk, hb, hwr, v, by rw [← hb₁]; exact hv, hn, by rw [← hu₁]; exact ht⟩

end VerifiedCC.Proof.Lower
