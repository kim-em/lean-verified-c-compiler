/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.CStep.Placed
import VerifiedCC.Proof.CStep.VaEntry

/-!
# Exposed blocks have addresses

`ExpAddr m`: every exposed block of `m` has a revealed address. A
startup memory has it (`expAddr_init`: an exposed block is shared, and a
shared one revealed, `InitMem.exposedShared`, `InitMem.revealed`), and
every memory operation of the C semantics keeps it: an operation exposes
a block only after revealing it (`Expose`, `Share`, `EnvOps.alloc`), and
no operation forgets an address. It is what makes the integer-to-pointer
candidates (`Mem.IntToPtr`) the same in a memory and in its address
fill (`fillAddr`), for the placed lemmas of `va_arg`.
-/

namespace VerifiedCC.Proof.CStep

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C.Mem

section
open VerifiedCC.C

/-- A block that is exposed has an address. -/
def EA (blk : Block) : Prop := blk.exposed = true → blk.addr.isSome = true

/-- **Every exposed block of `m` has an address.** -/
def ExpAddr (m : Mem) : Prop := ∀ b blk, m.blocks b = some blk → EA blk

variable {L : Linked}

/-- **A startup memory's exposed blocks have addresses.** -/
theorem expAddr_init {m : Mem} (hm : InitMem L m) : ExpAddr m := by
  intro b blk hb he
  rw [hm.revealed b blk hb, ← hm.exposedShared b blk hb]; exact he

theorem expAddr_of_blocks {m m' : Mem} (h : m'.blocks = m.blocks) (hp : ExpAddr m) : ExpAddr m' := by
  intro b blk hb; rw [h] at hb; exact hp b blk hb

theorem expAddr_update {m : Mem} (hp : ExpAddr m) {b : BlockId} {blk : Block}
    (h : EA blk) : ExpAddr (m.update b blk) := by
  intro b' blk' hb'
  rw [update_blocks] at hb'
  split at hb'
  · subst b'; cases hb'; exact h
  · exact hp _ _ hb'

/-- Writing bytes into a block keeps its kind. -/
theorem expAddr_setBytes {m : Mem} (hp : ExpAddr m) {b : BlockId} {blk : Block} (hb : m.blocks b = some blk)
    (off : Nat) (bs : List AByte) : ExpAddr (m.update b (setBytes blk off bs)) :=
  expAddr_update hp (hp b blk hb)

theorem expAddr_alloc {m : Mem} (hp : ExpAddr m) {n al ty k o} {rl : Bool} :
    ExpAddr (m.alloc n al ty k o rl).1 := by
  intro b blk hb
  rw [alloc_blocks] at hb
  split at hb
  · cases hb; intro h; cases h
  · exact hp _ _ hb

theorem expAddr_free {m : Mem} (hp : ExpAddr m) {b blk} (hb : m.blocks b = some blk) :
    ExpAddr (m.free b blk) := by
  intro b' blk' hb'
  rw [free_blocks] at hb'
  split at hb'
  · subst b'; cases hb'; exact hp _ blk hb
  · exact hp _ _ hb'

theorem expAddr_reveal {m m' : Mem} {b : BlockId} {a : Nat} (h : Reveal m b m' a) (hp : ExpAddr m) :
    ExpAddr m' := by
  cases h with
  | known => exact hp
  | fresh => exact expAddr_update hp fun _ => rfl

theorem expAddr_vaOvfNext {m m' : Mem} {b : BlockId} {o : Nat} {np : Ptr} (h : VaOvfNext m b o m' np)
    (hp : ExpAddr m) : ExpAddr m' := by
  cases h with
  | inBlock => exact hp
  | past _ _ hr => exact expAddr_reveal hr hp

theorem expAddr_revealPtr {m m' : Mem} {q : Ptr} (h : RevealPtr m q m') (hp : ExpAddr m) : ExpAddr m' := by
  cases h with
  | blk hr => exact expAddr_reveal hr hp
  | addr => exact hp
  | amb hr => exact expAddr_reveal hr hp

theorem expAddr_revealDead {m m' : Mem} {q : Ptr} (h : RevealDead m q m') (hp : ExpAddr m) : ExpAddr m' := by
  cases h with
  | fresh => exact expAddr_update hp fun _ => rfl
  | _ => exact hp

theorem expAddr_revealShared {m m' : Mem} (h : RevealShared m m') (hp : ExpAddr m) : ExpAddr m' := by
  induction h with
  | done => exact hp
  | step _ hd _ ih => exact ih (expAddr_revealDead hd hp)
  | live _ _ hr _ ih => exact ih (expAddr_reveal hr hp)

theorem expAddr_revealFrags {m m' : Mem} {bs : List AByte} (h : RevealFrags m bs m') (hp : ExpAddr m) : ExpAddr m' := by
  induction h with
  | nil => exact hp
  | fragLive _ hq _ ih => exact ih (expAddr_revealPtr hq hp)
  | fragDead _ hd _ ih => exact ih (expAddr_revealDead hd hp)
  | other _ _ ih => exact ih hp

theorem expAddr_expose {m m' : Mem} {b a} (h : Expose m b m' a) (hp : ExpAddr m) : ExpAddr m' := by
  cases h with
  | @mk m₁ blk _ hr hb =>
    have hp₁ := expAddr_reveal hr hp
    have ha := (reveal_addrKeep hr).2
    simp only [addrAt, hb, Option.bind_some] at ha
    exact expAddr_update hp₁ fun _ => by simp [ha]

theorem expAddr_share {m m' : Mem} {b a} (h : Share m b m' a) (hp : ExpAddr m) : ExpAddr m' := by
  cases h with
  | @mk m₁ blk _ hr hb =>
    have hp₁ := expAddr_reveal hr hp
    have ha := (reveal_addrKeep hr).2
    simp only [addrAt, hb, Option.bind_some] at ha
    exact expAddr_update hp₁ fun _ => by simp [ha]

theorem expAddr_ptrToInt {m m' : Mem} {p v} (h : PtrToInt m p m' v) (hp : ExpAddr m) : ExpAddr m' := by
  cases h with
  | blk _ _ h => exact expAddr_expose h hp
  | addr => exact hp
  | amb h => exact expAddr_expose h hp

theorem expAddr_exposeFrags {m m' : Mem} {bs} (h : ExposeFrags m bs m') (hp : ExpAddr m) : ExpAddr m' := by
  induction h with
  | nil => exact hp
  | fragLive _ h _ ih => exact ih (expAddr_ptrToInt h hp)
  | fragDead _ hd _ ih => exact ih (expAddr_revealDead hd hp)
  | other _ _ ih => exact ih hp

/-- Recording a return's mask (`Mem.recordRet`) keeps `ExpAddr`. -/
theorem expAddr_recordRet {m : Mem} (h : ExpAddr m) : ExpAddr m.recordRet := h

theorem expAddr_exposeClosure {roots} {m m' : Mem} (h : ExposeClosure roots m m') (hp : ExpAddr m) : ExpAddr m' := by
  induction h with
  | done => exact hp
  | step h _ ih =>
    cases h with
    | mk _ _ _ h => exact ih (expAddr_share h hp)

theorem expAddr_readOK {m m' : Mem} {a v} (h : ReadOK m a v m') (hp : ExpAddr m) : ExpAddr m' := by
  obtain ⟨_, _, _, _, _, h2, _, h4⟩ := h
  exact expAddr_exposeClosure h4 (expAddr_exposeFrags h2 hp)

theorem expAddr_ofAbi {T : Target} {cs es} {m m' : Mem} {t a v} (h : OfAbi T cs es m t a m' v) (hp : ExpAddr m) : ExpAddr m' := by
  induction h with
  | int => exact hp
  | bool => exact hp
  | ptr => exact hp
  | funPtr => exact hp
  | f32 | f64 => exact hp
  | agg => exact hp
  | enum _ _ _ ih => exact ih

theorem expAddr_ofAbiList {T : Target} {cs es} {m m' : Mem} {ts as vs} (h : OfAbiList T cs es m ts as m' vs) (hp : ExpAddr m) :
    ExpAddr m' := by
  induction h with
  | nil => exact hp
  | cons h _ ih => exact ih (expAddr_ofAbi h hp)


/-- A call in's arguments (`InArgs`) keep `FunBlocks`. -/
theorem expAddr_inArgs {m m' : Mem} {u d body args vs dest} (h : InArgs L m u d body args m' vs dest)
    (hp : ExpAddr m) : ExpAddr m' := by
  cases h with
  | scalar _ h => exact expAddr_ofAbiList h hp
  | mem _ ha _ _ _ _ _ _ h => exact expAddr_ofAbiList h (expAddr_ofAbi ha hp)
theorem expAddr_ofAbiRet {L : Linked} {cs es} {m m' : Mem} {t r v} (h : OfAbiRet L cs es m t r m' v) (hp : ExpAddr m) : ExpAddr m' := by
  cases h with
  | void => exact hp
  | val h => exact expAddr_ofAbi h hp

theorem expAddr_initialise {m m' : Mem} {c al p v b off} (h : m.Initialise c al p v b off m') (hp : ExpAddr m) :
    ExpAddr m' := by
  cases h with
  | @mk blk _ _ hb _ =>
    have hp₁ : ExpAddr (m.commit p true) := fun b blk h => hp b blk (by rwa [commit_blocks] at h)
    exact expAddr_update hp₁ (hp _ blk hb)

theorem expAddr_initAgg {m m' : Mem} {n al p bs b off} (h : m.InitAgg n al p bs b off m') (hp : ExpAddr m) :
    ExpAddr m' := by
  cases h with
  | @mk blk _ hb _ =>
    have hp₁ : ExpAddr (m.commit p true) := fun b blk h => hp b blk (by rwa [commit_blocks] at h)
    exact expAddr_update hp₁ (hp _ blk hb)


theorem expAddr_commit {m : Mem} (hp : ExpAddr m) (p : Ptr) (s : Bool) : ExpAddr (m.commit p s) :=
  expAddr_of_blocks (commit_blocks m p s) hp

theorem expAddr_commitAdd {m : Mem} (hp : ExpAddr m) (p : Ptr) (k : Int) : ExpAddr (m.commitAdd p k) :=
  expAddr_of_blocks (commitAdd_blocks m p k) hp

theorem expAddr_bumpAmb {m : Mem} (hp : ExpAddr m) : ExpAddr m.bumpAmb := hp

theorem expAddr_recordExt {m : Mem} (hp : ExpAddr m) (sym h c) : ExpAddr (m.recordExt sym h c) := hp

theorem expAddr_pushView {m : Mem} (hp : ExpAddr m) : ExpAddr m.pushView := hp

theorem expAddr_popView {m : Mem} (hp : ExpAddr m) : ExpAddr m.popView := hp

theorem expAddr_decode {m m' : Mem} {c bs v} (h : Decode m c bs m' v) (hp : ExpAddr m) : ExpAddr m' := by
  cases h with
  | ptrWhole => exact hp
  | ptrInts _ h => exact expAddr_bumpAmb (expAddr_revealFrags h hp)
  | int h => exact expAddr_exposeFrags h hp
  | bool h => exact expAddr_exposeFrags h hp
  | flt h => exact expAddr_exposeFrags h hp
  | cplx h => exact expAddr_exposeFrags h hp
  | indet _ _ h => exact expAddr_exposeFrags h hp
  | ptrIndet _ h => exact expAddr_revealFrags h hp
  | fnWhole => exact hp
  | fnInts _ h => exact expAddr_revealFrags h hp
  | fnIndet _ h => exact expAddr_revealFrags h hp

theorem expAddr_load {m m' : Mem} {c al p b off v} (h : m.Load c al p b off m' v) (hp : ExpAddr m) : ExpAddr m' := by
  cases h with
  | mk _ _ hd => exact expAddr_decode hd (expAddr_commit hp _ _)

theorem expAddr_loadV {m m' : Mem} {c al p b off v} (h : m.LoadV c al p b off m' v) (hp : ExpAddr m) : ExpAddr m' := by
  rcases loadV_frame h with h | ⟨_, _, _, _, hl, hb₀, rfl, -⟩ | ⟨_, _, _, _, _, -, hbw, -, hlw⟩
  · exact expAddr_load h hp
  · exact expAddr_setBytes (expAddr_load hl hp) hb₀ _ _
  · exact expAddr_load hlw (expAddr_setBytes hp hbw _ _)

theorem expAddr_store {m m' : Mem} {c al p v b off} (h : m.Store c al p v b off m') (hp : ExpAddr m) : ExpAddr m' := by
  cases h with
  | mk _ hb _ _ =>
    exact expAddr_setBytes (expAddr_commit hp _ _) (by rw [commit_blocks]; exact hb) _ _

theorem expAddr_bfRead {m m' : Mem} {bf b o v} (h : m.BFRead bf b o m' v) (hp : ExpAddr m) : ExpAddr m' := by
  cases h with
  | mk _ he => exact expAddr_exposeFrags he hp

theorem expAddr_bfWrite {m m' : Mem} {bf b o x} (h : m.BFWrite bf b o x m') (hp : ExpAddr m) : ExpAddr m' := by
  cases h with
  | mk _ he hb₁ _ => exact expAddr_setBytes (expAddr_exposeFrags he hp) hb₁ _ _
theorem expAddr_loadAgg {m m' : Mem} {n al p b off bs} (h : m.LoadAgg n al p b off m' bs) (hp : ExpAddr m) : ExpAddr m' := by
  cases h with
  | mk _ _ => exact expAddr_commit hp _ _

theorem expAddr_storeAgg {m m' : Mem} {n al p bs b off} (h : m.StoreAgg n al p bs b off m') (hp : ExpAddr m) : ExpAddr m' := by
  cases h with
  | mk _ hb _ _ =>
    exact expAddr_setBytes (expAddr_commit hp _ _) (by rw [commit_blocks]; exact hb) _ _

theorem expAddr_sameObj {m m' : Mem} {p q bk o₁ o₂} (h : m.SameObj p q m' bk o₁ o₂) (hp : ExpAddr m) : ExpAddr m' := by
  cases h <;> first | exact hp | exact expAddr_commit hp _ _ | exact expAddr_commit (expAddr_commit hp _ _) _ _ | exact expAddr_of_blocks rfl hp

theorem expAddr_conv {T : Target} {P : LeanCFrontend.Ast.Program} {m m' : Mem} {k s d v v'} (h : Conv T P m k s d v m' v') (hp : ExpAddr m) :
    ExpAddr m' := by
  cases h <;> first | exact hp | (rename_i h; exact expAddr_ptrToInt h hp)

-- Varargs.
theorem expAddr_setAt {m : Mem} (hp : ExpAddr m) (b : BlockId) (off : Nat) (bs : List AByte) :
    ExpAddr (m.setAt b off bs) := by
  unfold Mem.setAt
  split
  · next blk hb => exact expAddr_setBytes hp hb _ _
  · exact hp

theorem expAddr_vaPtrField {m m' : Mem} {bs : List AByte} {q : Ptr} (h : VaPtrField m bs m' q) (hp : ExpAddr m) :
    ExpAddr m' := by
  cases h with
  | dec h => exact expAddr_decode h hp
  | none _ => exact hp

theorem expAddr_vaListGet {m m' : Mem} {p : Ptr} {b : BlockId} {off gp : Nat} {ovf reg : Ptr}
    (h : VaListGet m p b off m' gp ovf reg) (hp : ExpAddr m) : ExpAddr m' := by
  cases h with
  | mk _ _ h₁ h₂ h₃ => exact expAddr_vaPtrField h₃ (expAddr_vaPtrField h₂ (expAddr_decode h₁ (expAddr_commit hp _ _)))

theorem expAddr_vaListGetFp {m m' : Mem} {p : Ptr} {b : BlockId} {off fo : Nat} {ovf reg : Ptr}
    (h : VaListGetFp m p b off m' fo ovf reg) (hp : ExpAddr m) : ExpAddr m' := by
  cases h with
  | mk _ _ h₁ h₂ h₃ => exact expAddr_vaPtrField h₃ (expAddr_vaPtrField h₂ (expAddr_decode h₁ (expAddr_commit hp _ _)))

/-- The ABI value of a volatile access reveals at most a pointer's block. -/
theorem expAddr_volAbi {T : Target} {es : Array EnumInfo} {m m' : Mem} {t v av} (h : VolAbi T es m t v m' av)
    (hp : ExpAddr m) : ExpAddr m' := by
  induction h with
  | ptr _ hr _ => exact expAddr_revealPtr hr hp
  | enum _ _ ih => exact ih
  | _ => exact hp

/-- A volatile load or assignment (`VolStep`) keeps `ExpAddr`: every
exposed block still has an address. -/
theorem expAddr_volStep {a : Act} {r r' : RExpr} {m m' : Mem} {ev : Event} (h : VolStep L a r m ev r' m')
    (hp : ExpAddr m) : ExpAddr m' := by
  have hab : ∀ {T es t v m₁ m₂ av}, VolAbi T es m₁ t v m₂ av → ExpAddr m₁ → ExpAddr m₂ := expAddr_volAbi
  cases h with
  | load _ _ hl _ hr ha => exact hab ha (expAddr_reveal hr (expAddr_loadV hl hp))
  | store _ _ _ hs _ hr ha => exact hab ha (expAddr_reveal hr (expAddr_store hs hp))
/-- The comparison of a compare-exchange (`AtomicSame`) keeps `ExpAddr`. -/
theorem expAddr_atomicSame {m m' : Mem} {v e r} (h : AtomicSame m v e m' r) (hp : ExpAddr m) : ExpAddr m' := by
  cases h <;> exact hp

theorem expAddr_casWriteBack {m m' : Mem} {b off size eb eoff} (h : m.CasWriteBack b off size eb eoff m') (hp : ExpAddr m) :
    ExpAddr m' := by
  obtain ⟨_, _, -, he, -, rfl⟩ := h
  exact expAddr_setBytes hp he _ _

theorem expAddr_atomicRMWNew {T : Target} {P : LeanCFrontend.Ast.Program} {A op} {m m' : Mem} {x y z}
    (h : AtomicRMWNew T P A op m x y m' z) (hp : ExpAddr m) : ExpAddr m' := by
  cases h with
  | arith h₁ _ _ h₂ => exact expAddr_conv h₂ (expAddr_conv h₁ hp)
  | nand h₁ _ _ _ h₂ => exact expAddr_conv h₂ (expAddr_conv h₁ hp)
  | farith _ h₁ _ h₂ => exact expAddr_conv h₂ (expAddr_conv h₁ hp)
  | ptrAdd => exact expAddr_commitAdd hp _ _
  | ptrAddr h₁ h₂ => exact expAddr_conv h₂ (expAddr_conv h₁ hp)

/-- An atomic operation (`AtomicStep`) keeps `ExpAddr` (docs/design/ATOMICS.md, A5-4):
its memory effects are those of the sequential relations: the atomic
object's read and write (`Mem.LoadV`, `Mem.Store`, the conversions), atomic
in C (C17 5.1.2.4), and a compare-exchange's ordinary read of `*expected`
(`Mem.Load`) and its write-back there (`CasWriteBack`, of a failure or of
GNU's successful form), a byte copy without decoding (C17 7.17.7.4p2-4). -/
theorem expAddr_atomicStep {X : Ctx} {r r' : RExpr} {m m' : Mem} {acc} (h : AtomicStep X r m acc r' m') (hp : ExpAddr m) :
    ExpAddr m' := by
  cases h with
  | load _ _ hl => exact expAddr_loadV hl hp
  | store _ _ _ hs => exact expAddr_store hs hp
  | exchange _ _ hr => exact expAddr_store hr.2 (expAddr_loadV hr.1 hp)
  | rmw _ _ hn hr => exact expAddr_store hr.2 (expAddr_atomicRMWNew hn (expAddr_loadV hr.1 hp))
  | casOk _ _ _ _ _ hl hs hr => exact expAddr_store hr.2 (expAddr_atomicSame hs (expAddr_load hl (expAddr_loadV hr.1 hp)))
  | casOkWB _ _ _ _ _ hl hs hw hr =>
    exact expAddr_store hr.2 (expAddr_casWriteBack hw (expAddr_atomicSame hs (expAddr_load hl (expAddr_loadV hr.1 hp))))
  | casFail _ _ _ _ _ hf _ hl hs _ _ hw =>
    exact expAddr_casWriteBack hw (expAddr_atomicSame hs (expAddr_load hl (expAddr_loadV hf hp)))
  | fence => exact hp
  | signalFence => exact hp

theorem expAddr_hitEv {a : Act} {r acc ev} {m m' : Mem} (h : HitEv L a r acc m ev m') (hp : ExpAddr m) : ExpAddr m' := by
  cases h with
  | load _ hr ha => exact expAddr_volAbi ha (expAddr_reveal hr hp)
  | store _ hr ha => exact expAddr_volAbi ha (expAddr_reveal hr hp)
  | exchange _ hr h₁ h₂ => exact expAddr_volAbi h₂ (expAddr_volAbi h₁ (expAddr_reveal hr hp))
  | rmw hr h₁ h₂ => exact expAddr_volAbi h₂ (expAddr_volAbi h₁ (expAddr_reveal hr hp))
  | casOk hr h₁ h₂ => exact expAddr_volAbi h₂ (expAddr_volAbi h₁ (expAddr_reveal hr hp))
  | casFail hr ha => exact expAddr_volAbi ha (expAddr_reveal hr hp)

/-- So does a volatile atomic access (`AtomicVolStep`). -/
theorem expAddr_atomicVolStep {a : Act} {r r' : RExpr} {m m' : Mem} {ev} (h : AtomicVolStep L a r m ev r' m')
    (hp : ExpAddr m) : ExpAddr m' := by
  cases h with
  | load _ ha hr hv => exact expAddr_volAbi hv (expAddr_reveal hr (expAddr_atomicStep ha hp))
  | store _ ha hr hv => exact expAddr_volAbi hv (expAddr_reveal hr (expAddr_atomicStep ha hp))
  | exchange _ ha hr h₁ h₂ => exact expAddr_volAbi h₂ (expAddr_volAbi h₁ (expAddr_reveal hr (expAddr_atomicStep ha hp)))
  | hitLoad ha _ he => exact expAddr_hitEv he (expAddr_atomicStep ha hp)
  | hitStore ha _ he => exact expAddr_hitEv he (expAddr_atomicStep ha hp)
  | hitExchange ha _ he => exact expAddr_hitEv he (expAddr_atomicStep ha hp)
  | hitRMW ha _ he => exact expAddr_hitEv he (expAddr_atomicStep ha hp)
  | hitCas ha _ he => exact expAddr_hitEv he (expAddr_atomicStep ha hp)


/-- A volatile read-modify-write (`VolRMW`) keeps `ExpAddr`: its read, the
address revealed, the computation and the write. -/
theorem expAddr_volRMW {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {P : LeanCFrontend.Ast.Program} {r r' : RExpr}
    {m m' : Mem} {evs : List Event} (h : VolRMW T es P r m evs r' m') (hp : ExpAddr m) : ExpAddr m' := by
  cases h with
  | compound _ _ _ hl hr ha hc₁ _ _ hc₂ hs _ hb =>
    exact expAddr_volAbi hb (expAddr_store hs (expAddr_conv hc₂ (expAddr_conv hc₁ (expAddr_volAbi ha (expAddr_reveal hr (expAddr_loadV hl hp))))))
  | ptrCompound _ _ _ hl hr ha _ hs _ hb | ptrIncDec _ _ hl hr ha _ hs _ hb
  | vmPtrCompound _ _ _ hl hr ha _ hs _ hb | vmPtrIncDec _ _ hl hr ha _ hs _ hb =>
    exact expAddr_volAbi hb (expAddr_store hs (expAddr_commitAdd (expAddr_volAbi ha (expAddr_reveal hr (expAddr_loadV hl hp))) _ _))
  | incDec _ _ _ _ _ hl hr ha _ hs _ hb =>
    exact expAddr_volAbi hb (expAddr_store hs (expAddr_volAbi ha (expAddr_reveal hr (expAddr_loadV hl hp))))

/-- **The redex steps** keep `FunBlocks`: every function block stays the
link definition of its symbol or an environment one. -/
theorem expAddr_red {X : Ctx} {r r' : RExpr} {m m' : Mem} (h : Red X r m r' m') (hp : ExpAddr m) : ExpAddr m' := by
  induction h with
  | defer _ _ _ _ _ _ hb₂ _ ih => exact expAddr_setBytes (ih hp) hb₂ _ _
  | pendFire hb _ => exact expAddr_setBytes hp hb _ _
  | compoundHeld _ _ _ hb _ ih => exact ih (expAddr_setBytes hp hb _ _)
  | vmCompoundHeld _ _ hb _ ih => exact ih (expAddr_setBytes hp hb _ _)
  | load _ _ hl => exact expAddr_loadV hl hp
  | conv hc => exact expAddr_conv hc hp
  | ptrRel _ _ hs => exact expAddr_sameObj hs hp
  | ptrAdd => exact expAddr_commitAdd hp _ _
  | member => exact expAddr_commitAdd hp _ _
  | complexPartLoc => exact expAddr_commitAdd hp _ _
  | ptrDiff _ hs => exact expAddr_sameObj hs hp
  | assign _ _ _ hs _ => exact expAddr_store hs hp
  | vmPtrAdd => exact expAddr_commitAdd hp _ _
  | vmPtrDiff _ hs => exact expAddr_sameObj hs hp
  | overflow _ _ _ _ hs => exact expAddr_store hs hp
  | memcpy _ _ _ _ hb =>
    exact expAddr_setBytes (expAddr_commit (expAddr_commit hp _ _) _ _)
      (by rw [commit_blocks, commit_blocks]; exact hb) _ _
  | compound _ _ _ hl hc₁ _ _ hc₂ hs _ => exact expAddr_store hs (expAddr_conv hc₂ (expAddr_conv hc₁ (expAddr_loadV hl hp)))
  | ptrCompound _ _ _ hl _ hs _ => exact expAddr_store hs (expAddr_commitAdd (expAddr_loadV hl hp) _ _)
  | incDec _ _ _ _ _ hl _ hs _ => exact expAddr_store hs (expAddr_loadV hl hp)
  | ptrIncDec _ _ hl _ hs _ => exact expAddr_store hs (expAddr_commitAdd (expAddr_loadV hl hp) _ _)
  | vmPtrCompound _ _ _ hl _ hs _ => exact expAddr_store hs (expAddr_commitAdd (expAddr_loadV hl hp) _ _)
  | vmPtrIncDec _ _ hl _ hs _ => exact expAddr_store hs (expAddr_commitAdd (expAddr_loadV hl hp) _ _)
  | vlaBoundL _ _ _ _ _ _ hi => exact expAddr_initialise hi hp
  | litStartAgg _ _ _ _ _ _ hb => exact expAddr_setBytes hp hb _ _
  | litZero _ _ _ _ _ _ _ hb => exact expAddr_setBytes hp hb _ _
  | litZeroAgg _ _ _ _ _ _ _ hb => exact expAddr_setBytes hp hb _ _
  | litString _ _ _ _ _ _ _ _ _ hb => exact expAddr_setBytes hp hb _ _
  | litStore _ _ _ _ _ _ _ hi => exact expAddr_initialise hi hp
  | litStoreBF _ _ _ _ _ _ hw => exact expAddr_bfWrite hw hp
  | litBFIndet _ _ _ _ _ _ _ hw => exact expAddr_bfWrite hw hp
  | litZeroBF _ _ _ _ _ hw => exact expAddr_bfWrite hw hp
  | vaStart => exact expAddr_of_blocks rfl (expAddr_setAt (expAddr_commit hp _ _) _ _ _)
  | vaEnd => exact expAddr_of_blocks rfl (expAddr_commit hp _ _)
  | vaCopy => exact expAddr_of_blocks rfl (expAddr_setAt (expAddr_commit (expAddr_commit hp _ _) _ _) _ _ _)
  | vaArgReg _ _ hg _ _ hl => exact expAddr_setAt (expAddr_load hl (expAddr_commitAdd (expAddr_vaListGet hg hp) _ _)) _ _ _
  | vaArgOvf _ _ hg _ _ _ _ _ hl _ _ _ _ _ hn =>
    exact expAddr_setAt (expAddr_vaOvfNext hn (expAddr_load hl (expAddr_commit (expAddr_vaListGet hg hp) _ _))) _ _ _
  | vaArgSse _ _ hg _ _ hl => exact expAddr_setAt (expAddr_load hl (expAddr_commitAdd (expAddr_vaListGetFp hg hp) _ _)) _ _ _
  | vaArgSseOvf _ _ hg _ _ hl _ _ _ _ hn =>
    exact expAddr_setAt (expAddr_vaOvfNext hn (expAddr_load hl (expAddr_commit (expAddr_vaListGetFp hg hp) _ _))) _ _ _
  | fcompound _ _ _ hl hc₁ _ _ hc₂ hs _ =>
    exact expAddr_store hs (expAddr_conv hc₂ (expAddr_conv hc₁ (expAddr_loadV hl hp)))
  | fincDec _ _ _ hl _ hs _ => exact expAddr_store hs (expAddr_loadV hl hp)
  | intPtrAdd _ _ _ hl _ hc hs _ =>
    exact expAddr_store hs (expAddr_conv hc (expAddr_commitAdd (expAddr_loadV hl hp) _ _))
  | loadNullptr _ _ hl => exact expAddr_load hl hp
  | assignNullptr _ _ _ _ hs _ => exact expAddr_store hs hp
  | bfLoad _ _ _ hr => exact expAddr_bfRead hr (expAddr_commit hp _ _)
  | bfAssign _ _ _ _ _ _ hw _ => exact expAddr_bfWrite hw (expAddr_commit hp _ _)
  | bfAssignIndet _ _ _ _ _ _ _ hw _ => exact expAddr_bfWrite hw (expAddr_commit hp _ _)
  | bfCompound _ _ _ _ _ hr hc₁ _ _ hc₂ hw _ =>
    exact expAddr_bfWrite hw (expAddr_conv hc₂ (expAddr_conv hc₁ (expAddr_bfRead hr (expAddr_commit hp _ _))))
  | bfIncDec _ _ _ _ _ _ _ hr _ hw _ => exact expAddr_bfWrite hw (expAddr_bfRead hr (expAddr_commit hp _ _))
  | bfFCompound _ _ _ _ _ hr hc₁ _ _ hc₂ _ hw _ =>
    exact expAddr_bfWrite hw (expAddr_conv hc₂ (expAddr_conv hc₁ (expAddr_bfRead hr (expAddr_commit hp _ _))))
  | loadAgg _ _ _ _ _ hl => exact expAddr_loadAgg hl hp
  | assignAgg _ _ _ _ _ _ _ hs _ _ => exact expAddr_storeAgg hs hp
  | memberVal _ _ _ _ hd => exact expAddr_decode hd hp
  | memcpyZero _ _ hZd hZs => exact expAddr_of_blocks (hZs.blocks.trans hZd.blocks) hp
  | _ => exact hp

theorem expAddr_toAbi {T : Target} {cs es} {m m' : C.Mem} {t v a} (h : C.ToAbi T cs es m t v m' a) (hp : ExpAddr m) : ExpAddr m' := by
  induction h with
  | int | f32 | f64 => exact hp
  | ptr _ h => exact expAddr_ptrToInt h hp
  | agg _ _ h _ => exact expAddr_exposeFrags h hp
  | enum _ _ _ ih => exact ih

theorem expAddr_toAbiRet {L : C.Linked} {cs es} {m m' : C.Mem} {t v r} (h : C.ToAbiRet L cs es m t v m' r) (hp : ExpAddr m) :
    ExpAddr m' := by
  cases h with
  | void => exact hp
  | val h => exact expAddr_toAbi h hp
  | missing | missingFlt => exact hp
  | missingAgg | missingEnum => exact hp

theorem expAddr_toAbiList {T : Target} {cs es} {m m' : Mem} {vs as} (h : ToAbiList T cs es m vs m' as) (hp : ExpAddr m) : ExpAddr m' := by
  induction h with
  | nil => exact hp
  | cons h _ ih => exact ih (expAddr_toAbi h hp)


theorem expAddr_envOps {A} {m m' : Mem} {ops} (h : EnvOps A m ops m') (hp : ExpAddr m) : ExpAddr m' := by
  induction h with
  | nil => exact hp
  | read h _ ih => exact ih (expAddr_readOK h hp)
  | @write m _ _ _ _ b blk _ h1 _ _ ih =>
    exact ih (expAddr_update hp (hp _ blk h1.1))
  | @alloc m _ _ n _ blk hn _ hb _ _ _ ih =>
    exact ih (expAddr_update (expAddr_alloc hp) fun _ => rfl)
  | free hb _ _ _ _ ih => exact ih (expAddr_free hp hb)
  | output _ ih => exact ih hp
  | input _ ih => exact ih hp
  | @loaderWrite m _ _ _ _ _ b blk _ hb _ _ _ _ _ ih =>
    exact ih (expAddr_update hp (hp _ blk hb))
  | handoff _ _ _ ih => exact ih hp

theorem expAddr_bindParams {a a' : Act} {m m' : Mem} {ps : List Param} {vs bs}
    (h : BindParams L a m ps vs a' m' bs) (hp : ExpAddr m) : ExpAddr m' := by
  induction h with
  | nil => exact hp
  | cons _ _ _ hin _ ih => exact ih (expAddr_initialise hin (expAddr_alloc hp))
  | consFlt _ _ _ _ _ _ _ _ _ hin _ ih => exact ih (expAddr_initialise hin (expAddr_alloc hp))
  | consAgg _ _ _ _ _ _ hin _ ih => exact ih (expAddr_initAgg hin (expAddr_alloc hp))

theorem expAddr_freeAll : ∀ (bs : List C.BlockId) {m : C.Mem}, ExpAddr m → ExpAddr (m.freeAll bs)
  | [], _, hp => hp
  | b :: bs, m, hp => by
    simp only [C.Mem.freeAll]
    split
    · next blk hb => exact expAddr_freeAll bs (expAddr_free hp hb)
    · exact expAddr_freeAll bs hp

theorem expAddr_allocLocals {a a' : Act} {m m' : Mem} {xs bs} (h : AllocLocals L a m xs a' m' bs)
    (hp : ExpAddr m) : ExpAddr m' := by
  induction h with
  | nil => exact hp
  | cons _ _ _ _ ih => exact ih (expAddr_alloc hp)

/-- Installing a variadic layout keeps every block's address and exposure. -/
theorem expAddr_vaInstall {m : Mem} (hp : ExpAddr m) (R O : BlockId) (lay : List VaSlot) :
    ExpAddr (m.vaInstall R O lay) := by
  intro b blk hb
  obtain ⟨blk₀, hb₀, e⟩ := vaInstall_blocks R O lay m b blk hb
  rw [e]; exact hp b blk₀ hb₀

end

end VerifiedCC.Proof.CStep
