/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.CStep.Placed
import VerifiedCC.C.VolFacts
import VerifiedCC.IR.Instr.Sem
import VerifiedCC.Proof.Lower.MemExt

/-!
# No block has a volatile bit, along the C operations

`IR.NoVolMem m`: no bit of any block of `m` is volatile
(`Block.VolatileAt`, of the block's declared type).
`Lc`'s ordinary accesses are undefined on a volatile bit (`IR.NoVolHit`,
volatile part (c), c-1c-ii), except an `entry` load (`IR.LoadOk`), which
must read one of the activation's slots instead. The lowering's
invariant no longer carries `NoVolMem` of C's memories (the former
`InvAt.novol`): since c-2c a program's memory may have volatile bits,
and the simulation discharges `NoVolHit` as an obligation of each
access it builds. The lemmas here remain for the memories that do have
no volatile bit (`NoVolMem.hit` gives `NoVolHit` there): each operation
keeps each block's declared type and size, or allocates a block with no
declared type (the environment's), or one of a declared type with no
volatile bit (`NoVolTy`). The
register-save and overflow areas a variadic call allocates
(`CallStep.internalVa`) are such blocks, and installing the layout in
them keeps every block's list (`noVolMem_vaInstall`, InvStep.lean).

These are the operations' lemmas, as `ObjPos`'s (`objPos_*`, InvStep.lean
and SimEnv.lean): `noVolMem_update`, `noVolMem_alloc`, the reveals,
exposures, loads, stores, conversions, the environment's operations,
binding parameters and allocating locals.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR
open VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Proof.CStep

/-- C's and `Lc`'s equal memories (`MemEq`) have the same blocks. -/
theorem _root_.VerifiedCC.IR.NoVolMem.memEq {mC mL : Mem} (hm : MemEq mC mL) (h : NoVolMem mC) : NoVolMem mL :=
  .of_blocks hm.blocks.symm h

theorem _root_.VerifiedCC.IR.NoVolMem.memEq' {mC mL : Mem} (hm : MemEq mC mL) (h : NoVolMem mL) : NoVolMem mC :=
  .of_blocks hm.blocks h

/-- An access to a block with no volatile bit hits none. -/
theorem _root_.VerifiedCC.IR.NoVolHit.of_block {m : Mem} {b : BlockId} {blk : Block} {off n : Nat}
    (hb : m.blocks b = some blk) (h : ∀ j k, ¬ blk.VolatileAt j k) : NoVolHit m b off n :=
  .of_none fun blk' h' => by rw [hb] at h'; cases h'; exact h

theorem noVolMem_update {m : Mem} (hp : NoVolMem m) {b : BlockId} {blk : Block} (h : ∀ j k, ¬ blk.VolatileAt j k) :
    NoVolMem (m.update b blk) := by
  intro b' blk' hb'
  rw [update_blocks] at hb'
  split at hb'
  · cases hb'; exact h
  · exact hp _ _ hb'

theorem noVolMem_commit {m : Mem} (hp : NoVolMem m) (p : Ptr) (s : Bool) : NoVolMem (m.commit p s) :=
  NoVolMem.of_blocks (commit_blocks m p s) hp

theorem noVolMem_commitAdd {m : Mem} (hp : NoVolMem m) (p : Ptr) (k : Int) : NoVolMem (m.commitAdd p k) :=
  NoVolMem.of_blocks (commitAdd_blocks m p k) hp

/-- Writing bytes into a block keeps its volatile bits (`setBytes`
leaves its declared type and size unchanged). -/
theorem noVolMem_setBytes {m : Mem} (hp : NoVolMem m) {b : BlockId} {blk : Block} (hb : m.blocks b = some blk)
    (off : Nat) (bs : List AByte) : NoVolMem (m.update b (setBytes blk off bs)) :=
  noVolMem_update hp (hp b blk hb)

theorem noVolMem_alloc {m : Mem} (hp : NoVolMem m) {n al t k o} {rl : Bool} (hv : NoVolTy t) :
    NoVolMem (m.alloc n al t k o rl).1 := by
  intro b blk hb
  rw [alloc_blocks] at hb
  split at hb
  · cases hb; exact hv.block
  · exact hp _ _ hb

theorem noVolMem_free {m : Mem} (hp : NoVolMem m) {b blk} (hb : ∀ j k, ¬ blk.VolatileAt j k) :
    NoVolMem (m.free b blk) := by
  intro b' blk' hb'
  rw [free_blocks] at hb'
  split at hb'
  · cases hb'; exact hb
  · exact hp _ _ hb'

theorem noVolMem_freeAll : ∀ (bs : List C.BlockId) {m : C.Mem}, NoVolMem m → NoVolMem (m.freeAll bs)
  | [], _, hp => hp
  | b :: bs, m, hp => by
    simp only [C.Mem.freeAll]
    split
    · rename_i blk hb
      exact noVolMem_freeAll bs (noVolMem_free hp (hp _ blk hb))
    · exact noVolMem_freeAll bs hp

theorem noVolMem_reveal {m m' : Mem} {b : BlockId} {a : Nat} (h : Reveal m b m' a) (hp : NoVolMem m) : NoVolMem m' := by
  cases h with
  | known => exact hp
  | @fresh blk _ hb => exact noVolMem_update hp (hp _ blk hb)

theorem noVolMem_vaOvfNext {m m' : Mem} {b : BlockId} {o : Nat} {np : Ptr} (h : VaOvfNext m b o m' np)
    (hp : NoVolMem m) : NoVolMem m' := by
  cases h with
  | inBlock => exact hp
  | past _ _ hr => exact noVolMem_reveal hr hp

theorem noVolMem_revealPtr {m m' : Mem} {q : Ptr} (h : RevealPtr m q m') (hp : NoVolMem m) : NoVolMem m' := by
  cases h with
  | blk hr => exact noVolMem_reveal hr hp
  | addr => exact hp
  | amb hr => exact noVolMem_reveal hr hp

theorem noVolMem_revealDead {m m' : Mem} {q : Ptr} (h : RevealDead m q m') (hp : NoVolMem m) : NoVolMem m' := by
  cases h with
  | @fresh _ _ _ blk _ hb => exact noVolMem_update hp (hp _ blk hb)
  | _ => exact hp

theorem noVolMem_revealFrags {m m' : Mem} {bs : List AByte} (h : RevealFrags m bs m') (hp : NoVolMem m) :
    NoVolMem m' := by
  induction h with
  | nil => exact hp
  | fragLive _ hq _ ih => exact ih (noVolMem_revealPtr hq hp)
  | fragDead _ hd _ ih => exact ih (noVolMem_revealDead hd hp)
  | other _ _ ih => exact ih hp

theorem noVolMem_expose {m m' : Mem} {b a} (h : Expose m b m' a) (hp : NoVolMem m) : NoVolMem m' := by
  cases h with
  | @mk m₁ blk _ hr hb =>
    have hp₁ := noVolMem_reveal hr hp
    exact noVolMem_update hp₁ (hp₁ _ blk hb)

theorem noVolMem_share {m m' : Mem} {b a} (h : Share m b m' a) (hp : NoVolMem m) : NoVolMem m' := by
  cases h with
  | @mk m₁ blk _ hr hb =>
    have hp₁ := noVolMem_reveal hr hp
    exact noVolMem_update hp₁ (hp₁ _ blk hb)

theorem noVolMem_ptrToInt {m m' : Mem} {p v} (h : PtrToInt m p m' v) (hp : NoVolMem m) : NoVolMem m' := by
  cases h with
  | blk _ _ h => exact noVolMem_expose h hp
  | addr => exact hp
  | amb h => exact noVolMem_expose h hp

theorem noVolMem_exposeFrags {m m' : Mem} {bs} (h : ExposeFrags m bs m') (hp : NoVolMem m) : NoVolMem m' := by
  induction h with
  | nil => exact hp
  | fragLive _ h _ ih => exact ih (noVolMem_ptrToInt h hp)
  | fragDead _ hd _ ih => exact ih (noVolMem_revealDead hd hp)
  | other _ _ ih => exact ih hp

theorem noVolMem_exposeClosure {roots} {m m' : Mem} (h : ExposeClosure roots m m') (hp : NoVolMem m) :
    NoVolMem m' := by
  induction h with
  | done => exact hp
  | step h _ ih =>
    cases h with
    | mk _ _ _ h => exact ih (noVolMem_share h hp)

theorem noVolMem_revealShared {m m' : Mem} (h : RevealShared m m') (hp : NoVolMem m) : NoVolMem m' := by
  induction h with
  | done => exact hp
  | step _ hd _ ih => exact ih (noVolMem_revealDead hd hp)
  | live _ _ hr _ ih => exact ih (noVolMem_reveal hr hp)

theorem noVolMem_readOK {m m' : Mem} {a v} (h : ReadOK m a v m') (hp : NoVolMem m) : NoVolMem m' := by
  obtain ⟨_, _, _, _, _, h2, _, h4⟩ := h
  exact noVolMem_exposeClosure h4 (noVolMem_exposeFrags h2 hp)

/-- **The environment's operations** add no volatile bit: the block an
allocation creates has no declared type (`EnvOps.alloc`). -/
theorem noVolMem_envOps {A} {m m' : Mem} {ops} (h : EnvOps A m ops m') (hp : NoVolMem m) : NoVolMem m' := by
  induction h with
  | nil => exact hp
  | read h _ ih => exact ih (noVolMem_readOK h hp)
  | @write m _ _ _ _ b blk _ h1 _ _ ih => exact ih (noVolMem_update hp (hp _ blk h1.1))
  | @alloc m _ _ n _ blk hn _ hb _ _ _ ih =>
    refine ih (noVolMem_update (noVolMem_alloc (t := .unknown) hp trivial) ?_)
    rw [alloc_blocks] at hb; simp only [↓reduceIte, Option.some.injEq] at hb; subst hb
    exact fun _ _ => id
  | @free m _ _ _ b blk hb _ _ _ _ ih => exact ih (noVolMem_free hp (hp _ blk hb))
  | output _ ih => exact ih hp
  | input _ ih => exact ih hp
  | @loaderWrite m _ _ _ _ _ b blk _ hb _ _ _ _ _ ih => exact ih (noVolMem_update hp (hp _ blk hb))
  | handoff _ _ _ ih => exact ih hp

theorem noVolMem_ofAbi {T : Target} {cs es} {m m' : Mem} {t a v} (h : OfAbi T cs es m t a m' v) (hp : NoVolMem m) :
    NoVolMem m' := by
  induction h with
  | enum _ _ _ ih => exact ih
  | _ => exact hp

theorem noVolMem_ofAbiList {T : Target} {cs es} {m m' : Mem} {ts as vs} (h : OfAbiList T cs es m ts as m' vs)
    (hp : NoVolMem m) : NoVolMem m' := by
  induction h with
  | nil => exact hp
  | cons h _ ih => exact ih (noVolMem_ofAbi h hp)

/-- A call in's arguments (`InArgs`) keep `NoVolMem`: the result
object's address, if any, then the parameters'. -/
theorem noVolMem_inArgs {L : Linked} {m m' : Mem} {u d body args vs dest} (h : InArgs L m u d body args m' vs dest)
    (hp : NoVolMem m) : NoVolMem m' := by
  cases h with
  | scalar _ h => exact noVolMem_ofAbiList h hp
  | mem _ ha _ _ _ _ _ _ h => exact noVolMem_ofAbiList h (noVolMem_ofAbi ha hp)

theorem noVolMem_ofAbiRet {L : Linked} {cs es} {m m' : Mem} {t r v} (h : OfAbiRet L cs es m t r m' v)
    (hp : NoVolMem m) : NoVolMem m' := by
  cases h with
  | void => exact hp
  | val h => exact noVolMem_ofAbi h hp

theorem noVolMem_toAbi {T : Target} {cs es} {m m' : C.Mem} {t v a} (h : C.ToAbi T cs es m t v m' a) (hp : NoVolMem m) :
    NoVolMem m' := by
  induction h with
  | int | f32 | f64 => exact hp
  | ptr _ h => exact noVolMem_ptrToInt h hp
  | agg _ _ h _ => exact noVolMem_exposeFrags h hp
  | enum _ _ _ ih => exact ih

theorem noVolMem_toAbiRet {L : C.Linked} {cs es} {m m' : C.Mem} {t v r} (h : C.ToAbiRet L cs es m t v m' r)
    (hp : NoVolMem m) : NoVolMem m' := by
  cases h with
  | void => exact hp
  | val h => exact noVolMem_toAbi h hp
  | missing | missingFlt => exact hp
  | missingAgg | missingEnum => exact hp

theorem noVolMem_toAbiList {T : Target} {cs es} {m m' : Mem} {vs as} (h : ToAbiList T cs es m vs m' as)
    (hp : NoVolMem m) : NoVolMem m' := by
  induction h with
  | nil => exact hp
  | cons h _ ih => exact ih (noVolMem_toAbi h hp)

theorem noVolMem_initialise {m m' : Mem} {c al p v b off} (h : m.Initialise c al p v b off m') (hp : NoVolMem m) :
    NoVolMem m' := by
  cases h with
  | @mk blk _ _ hb _ => exact noVolMem_update (noVolMem_commit hp _ _) (hp _ blk hb)

theorem noVolMem_initAgg {m m' : Mem} {n al p bs b off} (h : m.InitAgg n al p bs b off m') (hp : NoVolMem m) :
    NoVolMem m' := by
  cases h with
  | @mk blk _ hb _ => exact noVolMem_update (noVolMem_commit hp _ _) (hp _ blk hb)

/-- Binding parameters with no volatile part. -/
theorem noVolMem_bindParams {L : Linked} {a a' : Act} {m m' : Mem} {ps : List Param} {vs bs}
    (h : BindParams L a m ps vs a' m' bs)
    (hv : ∀ p ∈ ps, TyNoVol (L.comps a.unit) p.var.type) (hp : NoVolMem m) : NoVolMem m' := by
  induction h with
  | nil => exact hp
  | cons _ _ _ hin _ ih =>
    exact ih (fun p hp' => hv p (by simp [hp'])) (noVolMem_initialise hin (noVolMem_alloc hp (hv _ (by simp) _ _ _)))
  | consFlt _ _ _ _ _ _ _ _ _ hin _ ih =>
    exact ih (fun p hp' => hv p (by simp [hp'])) (noVolMem_initialise hin (noVolMem_alloc hp (hv _ (by simp) _ _ _)))
  | consAgg _ _ _ _ _ _ hin _ ih =>
    exact ih (fun p hp' => hv p (by simp [hp'])) (noVolMem_initAgg hin (noVolMem_alloc hp (hv _ (by simp) _ _ _)))

/-- Allocating objects with no volatile part. -/
theorem noVolMem_allocLocals {L : Linked} {a a' : Act} {m m' : Mem} {xs bs} (h : AllocLocals L a m xs a' m' bs)
    (hv : ∀ x lv, a.localVar x = some lv → TyNoVol (L.comps a.unit) lv.type)
    (hp : NoVolMem m) : NoVolMem m' := by
  induction h with
  | nil => exact hp
  | cons hlv _ _ _ ih => exact ih hv (noVolMem_alloc hp (hv _ _ hlv _ _ _))

theorem noVolMem_decode {m m' : Mem} {c bs v} (h : Decode m c bs m' v) (hp : NoVolMem m) : NoVolMem m' := by
  cases h with
  | ptrWhole => exact hp
  | ptrInts _ h => have h₁ := noVolMem_revealFrags h hp; exact h₁
  | int h => exact noVolMem_exposeFrags h hp
  | bool h => exact noVolMem_exposeFrags h hp
  | flt h => exact noVolMem_exposeFrags h hp
  | cplx h => exact noVolMem_exposeFrags h hp
  | indet _ _ h => exact noVolMem_exposeFrags h hp
  | ptrIndet _ h => exact noVolMem_revealFrags h hp
  | fnWhole => exact hp
  | fnInts _ h => exact noVolMem_revealFrags h hp
  | fnIndet _ h => exact noVolMem_revealFrags h hp

theorem noVolMem_load {m m' : Mem} {c al p b off v} (h : m.Load c al p b off m' v) (hp : NoVolMem m) :
    NoVolMem m' := by
  cases h with
  | mk _ _ hd => exact noVolMem_decode hd (noVolMem_commit hp _ _)

theorem noVolMem_loadV {m m' : Mem} {c al p b off v} (h : m.LoadV c al p b off m' v) (hp : NoVolMem m) :
    NoVolMem m' := by
  rcases loadV_frame h with h | ⟨_, _, _, _, hl, hb₀, rfl, -⟩ | ⟨_, _, _, _, _, -, hbw, -, hlw⟩
  · exact noVolMem_load h hp
  · exact noVolMem_setBytes (noVolMem_load hl hp) hb₀ _ _
  · exact noVolMem_load hlw (noVolMem_setBytes hp hbw _ _)

theorem noVolMem_store {m m' : Mem} {c al p v b off} (h : m.Store c al p v b off m') (hp : NoVolMem m) :
    NoVolMem m' := by
  cases h with
  | mk _ hb _ _ => exact noVolMem_setBytes (noVolMem_commit hp _ _) (by rw [commit_blocks]; exact hb) _ _

theorem noVolMem_bfRead {m m' : Mem} {bf b o v} (h : m.BFRead bf b o m' v) (hp : NoVolMem m) : NoVolMem m' := by
  cases h with
  | mk _ he => exact noVolMem_exposeFrags he hp

theorem noVolMem_bfWrite {m m' : Mem} {bf b o x} (h : m.BFWrite bf b o x m') (hp : NoVolMem m) : NoVolMem m' := by
  cases h with
  | mk _ he hb₁ _ => exact noVolMem_setBytes (noVolMem_exposeFrags he hp) hb₁ _ _

theorem noVolMem_loadAgg {m m' : Mem} {n al p b off bs} (h : m.LoadAgg n al p b off m' bs) (hp : NoVolMem m) :
    NoVolMem m' := by
  cases h with
  | mk _ _ => exact noVolMem_commit hp _ _

theorem noVolMem_storeAgg {m m' : Mem} {n al p bs b off} (h : m.StoreAgg n al p bs b off m') (hp : NoVolMem m) :
    NoVolMem m' := by
  cases h with
  | mk _ hb _ _ => exact noVolMem_setBytes (noVolMem_commit hp _ _) (by rw [commit_blocks]; exact hb) _ _

theorem noVolMem_sameObj {m m' : Mem} {p q bk o₁ o₂} (h : m.SameObj p q m' bk o₁ o₂) (hp : NoVolMem m) :
    NoVolMem m' := by
  cases h <;> first | exact hp | exact noVolMem_commit hp _ _ | exact noVolMem_commit (noVolMem_commit hp _ _) _ _ |
    exact NoVolMem.of_blocks rfl hp

theorem noVolMem_conv {T : Target} {P : LeanCFrontend.Ast.Program} {m m' : Mem} {k s d v v'}
    (h : Conv T P m k s d v m' v') (hp : NoVolMem m) : NoVolMem m' := by
  cases h <;> first | exact hp | (rename_i h; exact noVolMem_ptrToInt h hp)

theorem noVolMem_setAt {m : Mem} (hp : NoVolMem m) (b : BlockId) (off : Nat) (bs : List AByte) :
    NoVolMem (m.setAt b off bs) := by
  unfold Mem.setAt
  split
  · next blk hb => exact noVolMem_setBytes hp hb _ _
  · exact hp

theorem noVolMem_vaPtrField {m m' : Mem} {bs : List AByte} {q : Ptr} (h : VaPtrField m bs m' q) (hp : NoVolMem m) :
    NoVolMem m' := by
  cases h with
  | dec h => exact noVolMem_decode h hp
  | none _ => exact hp

theorem noVolMem_vaListGet {m m' : Mem} {p : Ptr} {b : BlockId} {off gp : Nat} {ovf reg : Ptr}
    (h : VaListGet m p b off m' gp ovf reg) (hp : NoVolMem m) : NoVolMem m' := by
  cases h with
  | mk _ _ h₁ h₂ h₃ =>
    exact noVolMem_vaPtrField h₃ (noVolMem_vaPtrField h₂ (noVolMem_decode h₁ (noVolMem_commit hp _ _)))

theorem noVolMem_vaListGetFp {m m' : Mem} {p : Ptr} {b : BlockId} {off fo : Nat} {ovf reg : Ptr}
    (h : VaListGetFp m p b off m' fo ovf reg) (hp : NoVolMem m) : NoVolMem m' := by
  cases h with
  | mk _ _ h₁ h₂ h₃ =>
    exact noVolMem_vaPtrField h₃ (noVolMem_vaPtrField h₂ (noVolMem_decode h₁ (noVolMem_commit hp _ _)))

/-- **The redex steps** add no volatile bit. -/
theorem noVolMem_red {X : Ctx} {r r' : RExpr} {m m' : Mem} (h : Red X r m r' m') (hp : NoVolMem m) :
    NoVolMem m' := by
  induction h with
  | defer _ _ _ _ _ _ hb₂ _ ih => exact noVolMem_setBytes (ih hp) hb₂ _ _
  | pendFire hb _ => exact noVolMem_setBytes hp hb _ _
  | compoundHeld _ _ _ hb _ ih => exact ih (noVolMem_setBytes hp hb _ _)
  | vmCompoundHeld _ _ hb _ ih => exact ih (noVolMem_setBytes hp hb _ _)
  | load _ _ hl => exact noVolMem_loadV hl hp
  | conv hc => exact noVolMem_conv hc hp
  | ptrRel _ _ hs => exact noVolMem_sameObj hs hp
  | ptrAdd => exact noVolMem_commitAdd hp _ _
  | member => exact noVolMem_commitAdd hp _ _
  | complexPartLoc => exact noVolMem_commitAdd hp _ _
  | ptrDiff _ hs => exact noVolMem_sameObj hs hp
  | assign _ _ _ hs _ => exact noVolMem_store hs hp
  | vmPtrAdd => exact noVolMem_commitAdd hp _ _
  | vmPtrDiff _ hs => exact noVolMem_sameObj hs hp
  | overflow _ _ _ _ hs => exact noVolMem_store hs hp
  | memcpy _ _ _ _ hb =>
    exact noVolMem_setBytes (noVolMem_commit (noVolMem_commit hp _ _) _ _)
      (by rw [commit_blocks, commit_blocks]; exact hb) _ _
  | compound _ _ _ hl hc₁ _ _ hc₂ hs _ =>
    exact noVolMem_store hs (noVolMem_conv hc₂ (noVolMem_conv hc₁ (noVolMem_loadV hl hp)))
  | ptrCompound _ _ _ hl _ hs _ => exact noVolMem_store hs (noVolMem_commitAdd (noVolMem_loadV hl hp) _ _)
  | incDec _ _ _ _ _ hl _ hs _ => exact noVolMem_store hs (noVolMem_loadV hl hp)
  | ptrIncDec _ _ hl _ hs _ => exact noVolMem_store hs (noVolMem_commitAdd (noVolMem_loadV hl hp) _ _)
  | vmPtrCompound _ _ _ hl _ hs _ => exact noVolMem_store hs (noVolMem_commitAdd (noVolMem_loadV hl hp) _ _)
  | vmPtrIncDec _ _ hl _ hs _ => exact noVolMem_store hs (noVolMem_commitAdd (noVolMem_loadV hl hp) _ _)
  | vlaBoundL _ _ _ _ _ _ hi => exact noVolMem_initialise hi hp
  | litStartAgg _ _ _ _ _ _ hb => exact noVolMem_setBytes hp hb _ _
  | litZero _ _ _ _ _ _ hb => exact noVolMem_setBytes hp hb _ _
  | litZeroAgg _ _ _ _ _ _ hb => exact noVolMem_setBytes hp hb _ _
  | litString _ _ _ _ _ _ _ _ _ hb => exact noVolMem_setBytes hp hb _ _
  | litStore _ _ _ _ _ _ hi => exact noVolMem_initialise hi hp
  | litStoreBF _ _ _ _ _ _ hw => exact noVolMem_bfWrite hw hp
  | litBFIndet _ _ _ _ _ _ _ hw => exact noVolMem_bfWrite hw hp
  | litZeroBF _ _ _ _ _ hw => exact noVolMem_bfWrite hw hp
  | vaStart => exact NoVolMem.of_blocks rfl (noVolMem_setAt (noVolMem_commit hp _ _) _ _ _)
  | vaEnd => exact NoVolMem.of_blocks rfl (noVolMem_commit hp _ _)
  | vaCopy _ hg =>
    exact NoVolMem.of_blocks rfl (noVolMem_setAt (noVolMem_commit (noVolMem_vaListGet hg hp) _ _) _ _ _)
  | vaArgReg _ _ hg _ _ hl =>
    exact noVolMem_setAt (noVolMem_load hl (noVolMem_commitAdd (noVolMem_vaListGet hg hp) _ _)) _ _ _
  | vaArgOvf _ _ hg _ _ _ _ _ hl _ _ _ _ _ hn =>
    exact noVolMem_setAt (noVolMem_vaOvfNext hn (noVolMem_load hl (noVolMem_commit (noVolMem_vaListGet hg hp) _ _))) _ _ _
  | vaArgSse _ _ hg _ _ hl =>
    exact noVolMem_setAt (noVolMem_load hl (noVolMem_commitAdd (noVolMem_vaListGetFp hg hp) _ _)) _ _ _
  | vaArgSseOvf _ _ hg _ _ hl _ _ _ _ hn =>
    exact noVolMem_setAt (noVolMem_vaOvfNext hn (noVolMem_load hl (noVolMem_commit (noVolMem_vaListGetFp hg hp) _ _))) _ _ _
  | fcompound _ _ _ hl hc₁ _ _ hc₂ hs _ =>
    exact noVolMem_store hs (noVolMem_conv hc₂ (noVolMem_conv hc₁ (noVolMem_loadV hl hp)))
  | fincDec _ _ _ hl _ hs _ => exact noVolMem_store hs (noVolMem_loadV hl hp)
  | intPtrAdd _ _ _ hl _ hc hs _ =>
    exact noVolMem_store hs (noVolMem_conv hc (noVolMem_commitAdd (noVolMem_loadV hl hp) _ _))
  | loadNullptr _ _ hl => exact noVolMem_load hl hp
  | assignNullptr _ _ _ _ hs _ => exact noVolMem_store hs hp
  | bfLoad _ _ _ hr => exact noVolMem_bfRead hr (noVolMem_commit hp _ _)
  | bfAssign _ _ _ _ _ _ hw _ => exact noVolMem_bfWrite hw (noVolMem_commit hp _ _)
  | bfAssignIndet _ _ _ _ _ _ _ hw _ => exact noVolMem_bfWrite hw (noVolMem_commit hp _ _)
  | bfCompound _ _ _ _ _ hr hc₁ _ _ hc₂ hw _ =>
    exact noVolMem_bfWrite hw (noVolMem_conv hc₂ (noVolMem_conv hc₁ (noVolMem_bfRead hr (noVolMem_commit hp _ _))))
  | bfIncDec _ _ _ _ _ _ _ hr _ hw _ => exact noVolMem_bfWrite hw (noVolMem_bfRead hr (noVolMem_commit hp _ _))
  | bfFCompound _ _ _ _ _ hr hc₁ _ _ hc₂ _ hw _ =>
    exact noVolMem_bfWrite hw (noVolMem_conv hc₂ (noVolMem_conv hc₁ (noVolMem_bfRead hr (noVolMem_commit hp _ _))))
  | loadAgg _ _ _ _ _ hl => exact noVolMem_loadAgg hl hp
  | assignAgg _ _ _ _ _ _ _ hs _ _ => exact noVolMem_storeAgg hs hp
  | memberVal _ _ _ _ hd => exact noVolMem_decode hd hp
  | memcpyZero _ _ hZd hZs => exact NoVolMem.of_blocks (hZs.blocks.trans hZd.blocks) hp
  | _ => exact hp

end VerifiedCC.Proof.Lower
