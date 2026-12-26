/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.CStep.Placed
import VerifiedCC.Proof.Lower.SimCtl

/-!
# The function blocks of a memory

`FunBlocks L m`: every function block of `m` (`BlockKind.function uo x`)
is the block of a symbol `s` of the linked program `L` (block `b` is
`L.syms[b]`), named `s.name`, of the unit that defines `s`
(`uo = some u`, `L.funDefs s = [(u, f, body)]`) or of the environment
(`uo = none`, no unit defines `s`). A startup memory has it
(`funBlocks_init`, from `C.InitMem`'s `InitBlock`), and every memory
operation of the C semantics keeps it: the operations change a block
only keeping its kind, and allocate objects only (`funBlocks_alloc`).
It is stated for every function block, so a call through any pointer to
a function, direct or not, can tell which definition it reaches.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

section
open VerifiedCC.C

/-- What a function block `b` of kind `.function uo x` is in `L`: the
block of the symbol `s` named `x`, of the unit defining `s`, or of the
environment if no unit does. -/
def FunOK (L : Linked) (b : BlockId) (uo : Option Nat) (x : String) : Prop :=
  ∃ s, L.syms[b]? = some s ∧ x = s.name ∧
    ((∃ u f body, L.funDefs s = [(u, f, body)] ∧ uo = some u) ∨ (L.funDefs s = [] ∧ uo = none))

/-- **Every function block of `m` is the block of its symbol** (`FunOK`). -/
def FunBlocks (L : Linked) (m : Mem) : Prop :=
  ∀ b blk, m.blocks b = some blk → ∀ uo x, blk.kind = .function uo x → FunOK L b uo x

/-- A block kind that is not a function's. -/
def NotFn (k : BlockKind) : Prop := ∀ uo x, k ≠ .function uo x

theorem notFn_object (w : Bool) : NotFn (.object w) := fun _ _ h => nomatch h

variable {L : Linked}

/-- **A startup memory's function blocks are its symbols'.** -/
theorem funBlocks_init {m : Mem} (hm : InitMem L m) : FunBlocks L m := by
  intro b blk hb uo x hk
  by_cases hs : b < L.syms.length
  · obtain ⟨blk', hb', hib, -⟩ := hm.blocks b _ (List.getElem?_eq_getElem hs)
    rw [hb] at hb'; cases hb'
    refine ⟨_, List.getElem?_eq_getElem hs, ?_⟩
    cases hib with
    | fnUnit hd hk' => rw [hk'] at hk; cases hk; exact ⟨rfl, .inl ⟨_, _, _, hd, rfl⟩⟩
    | fnEnv _ hd hk' => rw [hk'] at hk; cases hk; exact ⟨rfl, .inr ⟨hd, rfl⟩⟩
    | objUnit _ _ _ _ _ hk' => rw [hk'] at hk; cases hk
    | objEnv _ _ _ _ _ hk' => rw [hk'] at hk; cases hk
  · by_cases hss : b < L.syms.length + L.strs.length
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hs)
      have hlt : i < L.strs.length := Nat.lt_of_add_lt_add_left hss
      obtain ⟨blk', hb', hsb, -⟩ := hm.strs i _ (List.getElem?_eq_getElem hlt)
      rw [hb] at hb'; cases hb'
      rw [hsb.kind] at hk; cases hk
    by_cases hn : b < m.next
    · obtain ⟨blk', hb', hst⟩ := hm.envStatic b (Nat.le_of_not_lt hss) hn
      rw [hb] at hb'; cases hb'
      have ho := hst.1
      simp [C.Block.isObject, hk] at ho
    · rw [hm.noOther b (Nat.le_of_not_lt hn)] at hb; cases hb

theorem funBlocks_of_blocks {m m' : Mem} (h : m'.blocks = m.blocks) (hp : FunBlocks L m) : FunBlocks L m' := by
  intro b blk hb; rw [h] at hb; exact hp b blk hb

theorem funBlocks_update {m : Mem} (hp : FunBlocks L m) {b : BlockId} {blk : Block}
    (h : ∀ uo x, blk.kind = .function uo x → FunOK L b uo x) : FunBlocks L (m.update b blk) := by
  intro b' blk' hb' uo x hk
  rw [update_blocks] at hb'
  split at hb'
  · subst b'; cases hb'; exact h uo x hk
  · exact hp _ _ hb' _ _ hk

/-- Writing bytes into a block keeps its kind. -/
theorem funBlocks_setBytes {m : Mem} (hp : FunBlocks L m) {b : BlockId} {blk : Block} (hb : m.blocks b = some blk)
    (off : Nat) (bs : List AByte) : FunBlocks L (m.update b (setBytes blk off bs)) :=
  funBlocks_update hp fun uo x hk => hp b blk hb uo x hk

theorem funBlocks_alloc {m : Mem} (hp : FunBlocks L m) {n al ty k o} {rl : Bool} (hk : NotFn k) :
    FunBlocks L (m.alloc n al ty k o rl).1 := by
  intro b blk hb uo x hk'
  rw [alloc_blocks] at hb
  split at hb
  · cases hb; exact absurd hk' (hk uo x)
  · exact hp _ _ hb _ _ hk'

theorem funBlocks_free {m : Mem} (hp : FunBlocks L m) {b blk} (hb : m.blocks b = some blk) :
    FunBlocks L (m.free b blk) := by
  intro b' blk' hb' uo x hk
  rw [free_blocks] at hb'
  split at hb'
  · subst b'; cases hb'; exact hp _ _ hb _ _ hk
  · exact hp _ _ hb' _ _ hk

theorem funBlocks_reveal {m m' : Mem} {b : BlockId} {a : Nat} (h : Reveal m b m' a) (hp : FunBlocks L m) :
    FunBlocks L m' := by
  cases h with
  | known => exact hp
  | @fresh blk _ hb => exact funBlocks_update hp fun uo x hk => hp _ blk hb uo x hk

theorem funBlocks_vaOvfNext {m m' : Mem} {b : BlockId} {o : Nat} {np : Ptr} (h : VaOvfNext m b o m' np)
    (hp : FunBlocks L m) : FunBlocks L m' := by
  cases h with
  | inBlock => exact hp
  | past _ _ hr => exact funBlocks_reveal hr hp

theorem funBlocks_revealPtr {m m' : Mem} {q : Ptr} (h : RevealPtr m q m') (hp : FunBlocks L m) : FunBlocks L m' := by
  cases h with
  | blk hr => exact funBlocks_reveal hr hp
  | addr => exact hp
  | amb hr => exact funBlocks_reveal hr hp

theorem funBlocks_revealDead {m m' : Mem} {q : Ptr} (h : RevealDead m q m') (hp : FunBlocks L m) : FunBlocks L m' := by
  cases h with
  | @fresh _ _ _ blk _ hb => exact funBlocks_update hp fun uo x hk => hp _ blk hb uo x hk
  | _ => exact hp

theorem funBlocks_revealShared {m m' : Mem} (h : RevealShared m m') (hp : FunBlocks L m) : FunBlocks L m' := by
  induction h with
  | done => exact hp
  | step _ hd _ ih => exact ih (funBlocks_revealDead hd hp)
  | live _ _ hr _ ih => exact ih (funBlocks_reveal hr hp)

theorem funBlocks_revealFrags {m m' : Mem} {bs : List AByte} (h : RevealFrags m bs m') (hp : FunBlocks L m) : FunBlocks L m' := by
  induction h with
  | nil => exact hp
  | fragLive _ hq _ ih => exact ih (funBlocks_revealPtr hq hp)
  | fragDead _ hd _ ih => exact ih (funBlocks_revealDead hd hp)
  | other _ _ ih => exact ih hp

theorem funBlocks_expose {m m' : Mem} {b a} (h : Expose m b m' a) (hp : FunBlocks L m) : FunBlocks L m' := by
  cases h with
  | @mk m₁ blk _ hr hb =>
    have hp₁ := funBlocks_reveal hr hp
    exact funBlocks_update hp₁ fun uo x hk => hp₁ _ blk hb uo x hk

theorem funBlocks_share {m m' : Mem} {b a} (h : Share m b m' a) (hp : FunBlocks L m) : FunBlocks L m' := by
  cases h with
  | @mk m₁ blk _ hr hb =>
    have hp₁ := funBlocks_reveal hr hp
    exact funBlocks_update hp₁ fun uo x hk => hp₁ _ blk hb uo x hk

theorem funBlocks_ptrToInt {m m' : Mem} {p v} (h : PtrToInt m p m' v) (hp : FunBlocks L m) : FunBlocks L m' := by
  cases h with
  | blk _ _ h => exact funBlocks_expose h hp
  | addr => exact hp
  | amb h => exact funBlocks_expose h hp

theorem funBlocks_exposeFrags {m m' : Mem} {bs} (h : ExposeFrags m bs m') (hp : FunBlocks L m) : FunBlocks L m' := by
  induction h with
  | nil => exact hp
  | fragLive _ h _ ih => exact ih (funBlocks_ptrToInt h hp)
  | fragDead _ hd _ ih => exact ih (funBlocks_revealDead hd hp)
  | other _ _ ih => exact ih hp

/-- Recording a return's mask (`Mem.recordRet`) keeps `FunBlocks L`. -/
theorem funBlocks_recordRet {m : Mem} (h : FunBlocks L m) : FunBlocks L m.recordRet := h

theorem funBlocks_exposeClosure {roots} {m m' : Mem} (h : ExposeClosure roots m m') (hp : FunBlocks L m) : FunBlocks L m' := by
  induction h with
  | done => exact hp
  | step h _ ih =>
    cases h with
    | mk _ _ _ h => exact ih (funBlocks_share h hp)

theorem funBlocks_readOK {m m' : Mem} {a v} (h : ReadOK m a v m') (hp : FunBlocks L m) : FunBlocks L m' := by
  obtain ⟨_, _, _, _, _, h2, _, h4⟩ := h
  exact funBlocks_exposeClosure h4 (funBlocks_exposeFrags h2 hp)

theorem funBlocks_ofAbi {T : Target} {cs es} {m m' : Mem} {t a v} (h : OfAbi T cs es m t a m' v) (hp : FunBlocks L m) : FunBlocks L m' := by
  induction h with
  | int => exact hp
  | bool => exact hp
  | ptr => exact hp
  | funPtr => exact hp
  | f32 | f64 => exact hp
  | agg => exact hp
  | enum _ _ _ ih => exact ih

theorem funBlocks_ofAbiList {T : Target} {cs es} {m m' : Mem} {ts as vs} (h : OfAbiList T cs es m ts as m' vs) (hp : FunBlocks L m) :
    FunBlocks L m' := by
  induction h with
  | nil => exact hp
  | cons h _ ih => exact ih (funBlocks_ofAbi h hp)


/-- A call in's arguments (`InArgs`) keep `FunBlocks`. -/
theorem funBlocks_inArgs {m m' : Mem} {u d body args vs dest} (h : InArgs L m u d body args m' vs dest)
    (hp : FunBlocks L m) : FunBlocks L m' := by
  cases h with
  | scalar _ h => exact funBlocks_ofAbiList h hp
  | mem _ ha _ _ _ _ _ _ h => exact funBlocks_ofAbiList h (funBlocks_ofAbi ha hp)
theorem funBlocks_ofAbiRet {L : Linked} {cs es} {m m' : Mem} {t r v} (h : OfAbiRet L cs es m t r m' v) (hp : FunBlocks L m) : FunBlocks L m' := by
  cases h with
  | void => exact hp
  | val h => exact funBlocks_ofAbi h hp

theorem funBlocks_initialise {m m' : Mem} {c al p v b off} (h : m.Initialise c al p v b off m') (hp : FunBlocks L m) :
    FunBlocks L m' := by
  cases h with
  | @mk blk _ _ hb _ =>
    have hp₁ : FunBlocks L (m.commit p true) := fun b blk h => hp b blk (by rwa [commit_blocks] at h)
    exact funBlocks_update hp₁ fun uo x hk => hp _ blk hb uo x hk

theorem funBlocks_initAgg {m m' : Mem} {n al p bs b off} (h : m.InitAgg n al p bs b off m') (hp : FunBlocks L m) :
    FunBlocks L m' := by
  cases h with
  | @mk blk _ hb _ =>
    have hp₁ : FunBlocks L (m.commit p true) := fun b blk h => hp b blk (by rwa [commit_blocks] at h)
    exact funBlocks_update hp₁ fun uo x hk => hp _ blk hb uo x hk


theorem funBlocks_commit {m : Mem} (hp : FunBlocks L m) (p : Ptr) (s : Bool) : FunBlocks L (m.commit p s) :=
  funBlocks_of_blocks (commit_blocks m p s) hp

theorem funBlocks_commitAdd {m : Mem} (hp : FunBlocks L m) (p : Ptr) (k : Int) : FunBlocks L (m.commitAdd p k) :=
  funBlocks_of_blocks (commitAdd_blocks m p k) hp

theorem funBlocks_bumpAmb {m : Mem} (hp : FunBlocks L m) : FunBlocks L m.bumpAmb := hp

theorem funBlocks_recordExt {m : Mem} (hp : FunBlocks L m) (sym h c) : FunBlocks L (m.recordExt sym h c) := hp

theorem funBlocks_pushView {m : Mem} (hp : FunBlocks L m) : FunBlocks L m.pushView := hp

theorem funBlocks_popView {m : Mem} (hp : FunBlocks L m) : FunBlocks L m.popView := hp

theorem funBlocks_decode {m m' : Mem} {c bs v} (h : Decode m c bs m' v) (hp : FunBlocks L m) : FunBlocks L m' := by
  cases h with
  | ptrWhole => exact hp
  | ptrInts _ h => exact funBlocks_bumpAmb (funBlocks_revealFrags h hp)
  | int h => exact funBlocks_exposeFrags h hp
  | bool h => exact funBlocks_exposeFrags h hp
  | flt h => exact funBlocks_exposeFrags h hp
  | cplx h => exact funBlocks_exposeFrags h hp
  | indet _ _ h => exact funBlocks_exposeFrags h hp
  | ptrIndet _ h => exact funBlocks_revealFrags h hp
  | fnWhole => exact hp
  | fnInts _ h => exact funBlocks_revealFrags h hp
  | fnIndet _ h => exact funBlocks_revealFrags h hp

theorem funBlocks_load {m m' : Mem} {c al p b off v} (h : m.Load c al p b off m' v) (hp : FunBlocks L m) : FunBlocks L m' := by
  cases h with
  | mk _ _ hd => exact funBlocks_decode hd (funBlocks_commit hp _ _)

theorem funBlocks_loadV {m m' : Mem} {c al p b off v} (h : m.LoadV c al p b off m' v) (hp : FunBlocks L m) : FunBlocks L m' := by
  rcases loadV_frame h with h | ⟨_, _, _, _, hl, hb₀, rfl, -⟩ | ⟨_, _, _, _, _, -, hbw, -, hlw⟩
  · exact funBlocks_load h hp
  · exact funBlocks_setBytes (funBlocks_load hl hp) hb₀ _ _
  · exact funBlocks_load hlw (funBlocks_setBytes hp hbw _ _)

theorem funBlocks_store {m m' : Mem} {c al p v b off} (h : m.Store c al p v b off m') (hp : FunBlocks L m) : FunBlocks L m' := by
  cases h with
  | mk _ hb _ _ =>
    exact funBlocks_setBytes (funBlocks_commit hp _ _) (by rw [commit_blocks]; exact hb) _ _

theorem funBlocks_bfRead {m m' : Mem} {bf b o v} (h : m.BFRead bf b o m' v) (hp : FunBlocks L m) : FunBlocks L m' := by
  cases h with
  | mk _ he => exact funBlocks_exposeFrags he hp

theorem funBlocks_bfWrite {m m' : Mem} {bf b o x} (h : m.BFWrite bf b o x m') (hp : FunBlocks L m) : FunBlocks L m' := by
  cases h with
  | mk _ he hb₁ _ => exact funBlocks_setBytes (funBlocks_exposeFrags he hp) hb₁ _ _
theorem funBlocks_loadAgg {m m' : Mem} {n al p b off bs} (h : m.LoadAgg n al p b off m' bs) (hp : FunBlocks L m) : FunBlocks L m' := by
  cases h with
  | mk _ _ => exact funBlocks_commit hp _ _

theorem funBlocks_storeAgg {m m' : Mem} {n al p bs b off} (h : m.StoreAgg n al p bs b off m') (hp : FunBlocks L m) : FunBlocks L m' := by
  cases h with
  | mk _ hb _ _ =>
    exact funBlocks_setBytes (funBlocks_commit hp _ _) (by rw [commit_blocks]; exact hb) _ _

theorem funBlocks_sameObj {m m' : Mem} {p q bk o₁ o₂} (h : m.SameObj p q m' bk o₁ o₂) (hp : FunBlocks L m) : FunBlocks L m' := by
  cases h <;> first | exact hp | exact funBlocks_commit hp _ _ | exact funBlocks_commit (funBlocks_commit hp _ _) _ _ | exact funBlocks_of_blocks rfl hp

theorem funBlocks_conv {T : Target} {P : LeanCFrontend.Ast.Program} {m m' : Mem} {k s d v v'} (h : Conv T P m k s d v m' v') (hp : FunBlocks L m) :
    FunBlocks L m' := by
  cases h <;> first | exact hp | (rename_i h; exact funBlocks_ptrToInt h hp)

-- Varargs.
theorem funBlocks_setAt {m : Mem} (hp : FunBlocks L m) (b : BlockId) (off : Nat) (bs : List AByte) :
    FunBlocks L (m.setAt b off bs) := by
  unfold Mem.setAt
  split
  · next blk hb => exact funBlocks_setBytes hp hb _ _
  · exact hp

theorem funBlocks_vaPtrField {m m' : Mem} {bs : List AByte} {q : Ptr} (h : VaPtrField m bs m' q) (hp : FunBlocks L m) :
    FunBlocks L m' := by
  cases h with
  | dec h => exact funBlocks_decode h hp
  | none _ => exact hp

theorem funBlocks_vaListGet {m m' : Mem} {p : Ptr} {b : BlockId} {off gp : Nat} {ovf reg : Ptr}
    (h : VaListGet m p b off m' gp ovf reg) (hp : FunBlocks L m) : FunBlocks L m' := by
  cases h with
  | mk _ _ h₁ h₂ h₃ => exact funBlocks_vaPtrField h₃ (funBlocks_vaPtrField h₂ (funBlocks_decode h₁ (funBlocks_commit hp _ _)))

theorem funBlocks_vaListGetFp {m m' : Mem} {p : Ptr} {b : BlockId} {off fo : Nat} {ovf reg : Ptr}
    (h : VaListGetFp m p b off m' fo ovf reg) (hp : FunBlocks L m) : FunBlocks L m' := by
  cases h with
  | mk _ _ h₁ h₂ h₃ => exact funBlocks_vaPtrField h₃ (funBlocks_vaPtrField h₂ (funBlocks_decode h₁ (funBlocks_commit hp _ _)))

/-- The ABI value of a volatile access reveals at most a pointer's block. -/
theorem funBlocks_volAbi {T : Target} {es : Array EnumInfo} {m m' : Mem} {t v av} (h : VolAbi T es m t v m' av)
    (hp : FunBlocks L m) : FunBlocks L m' := by
  induction h with
  | ptr _ hr _ => exact funBlocks_revealPtr hr hp
  | enum _ _ ih => exact ih
  | _ => exact hp

/-- A volatile load or assignment (`VolStep`) keeps the function blocks. -/
theorem funBlocks_volStep {a : Act} {r r' : RExpr} {m m' : Mem} {ev : Event} (h : VolStep L a r m ev r' m')
    (hp : FunBlocks L m) : FunBlocks L m' := by
  have hab : ∀ {T es t v m₁ m₂ av}, VolAbi T es m₁ t v m₂ av → FunBlocks L m₁ → FunBlocks L m₂ := funBlocks_volAbi
  cases h with
  | load _ _ hl _ hr ha => exact hab ha (funBlocks_reveal hr (funBlocks_loadV hl hp))
  | store _ _ _ hs _ hr ha => exact hab ha (funBlocks_reveal hr (funBlocks_store hs hp))
/-- The comparison of a compare-exchange (`AtomicSame`) keeps `FunBlocks`. -/
theorem funBlocks_atomicSame {m m' : Mem} {v e r} (h : AtomicSame m v e m' r) (hp : FunBlocks L m) : FunBlocks L m' := by
  cases h <;> exact hp

theorem funBlocks_casWriteBack {m m' : Mem} {b off size eb eoff} (h : m.CasWriteBack b off size eb eoff m') (hp : FunBlocks L m) :
    FunBlocks L m' := by
  obtain ⟨_, _, -, he, -, rfl⟩ := h
  exact funBlocks_setBytes hp he _ _

theorem funBlocks_atomicRMWNew {T : Target} {P : LeanCFrontend.Ast.Program} {A op} {m m' : Mem} {x y z}
    (h : AtomicRMWNew T P A op m x y m' z) (hp : FunBlocks L m) : FunBlocks L m' := by
  cases h with
  | arith h₁ _ _ h₂ => exact funBlocks_conv h₂ (funBlocks_conv h₁ hp)
  | nand h₁ _ _ _ h₂ => exact funBlocks_conv h₂ (funBlocks_conv h₁ hp)
  | farith _ h₁ _ h₂ => exact funBlocks_conv h₂ (funBlocks_conv h₁ hp)
  | ptrAdd => exact funBlocks_commitAdd hp _ _
  | ptrAddr h₁ h₂ => exact funBlocks_conv h₂ (funBlocks_conv h₁ hp)

/-- An atomic operation (`AtomicStep`) keeps `FunBlocks` (docs/design/ATOMICS.md, A5-4):
its memory effects are those of the sequential relations: the atomic
object's read and write (`Mem.LoadV`, `Mem.Store`, the conversions), atomic
in C (C17 5.1.2.4), and a compare-exchange's ordinary read of `*expected`
(`Mem.Load`) and its write-back there (`CasWriteBack`, of a failure or of
GNU's successful form), a byte copy without decoding (C17 7.17.7.4p2-4). -/
theorem funBlocks_atomicStep {X : Ctx} {r r' : RExpr} {m m' : Mem} {acc} (h : AtomicStep X r m acc r' m') (hp : FunBlocks L m) :
    FunBlocks L m' := by
  cases h with
  | load _ _ hl => exact funBlocks_loadV hl hp
  | store _ _ _ hs => exact funBlocks_store hs hp
  | exchange _ _ hr => exact funBlocks_store hr.2 (funBlocks_loadV hr.1 hp)
  | rmw _ _ hn hr => exact funBlocks_store hr.2 (funBlocks_atomicRMWNew hn (funBlocks_loadV hr.1 hp))
  | casOk _ _ _ _ _ hl hs hr => exact funBlocks_store hr.2 (funBlocks_atomicSame hs (funBlocks_load hl (funBlocks_loadV hr.1 hp)))
  | casOkWB _ _ _ _ _ hl hs hw hr =>
    exact funBlocks_store hr.2 (funBlocks_casWriteBack hw (funBlocks_atomicSame hs (funBlocks_load hl (funBlocks_loadV hr.1 hp))))
  | casFail _ _ _ _ _ hf _ hl hs _ _ hw =>
    exact funBlocks_casWriteBack hw (funBlocks_atomicSame hs (funBlocks_load hl (funBlocks_loadV hf hp)))
  | fence => exact hp
  | signalFence => exact hp

theorem funBlocks_hitEv {a : Act} {r acc ev} {m m' : Mem} (h : HitEv L a r acc m ev m') (hp : FunBlocks L m) : FunBlocks L m' := by
  cases h with
  | load _ hr ha => exact funBlocks_volAbi ha (funBlocks_reveal hr hp)
  | store _ hr ha => exact funBlocks_volAbi ha (funBlocks_reveal hr hp)
  | exchange _ hr h₁ h₂ => exact funBlocks_volAbi h₂ (funBlocks_volAbi h₁ (funBlocks_reveal hr hp))
  | rmw hr h₁ h₂ => exact funBlocks_volAbi h₂ (funBlocks_volAbi h₁ (funBlocks_reveal hr hp))
  | casOk hr h₁ h₂ => exact funBlocks_volAbi h₂ (funBlocks_volAbi h₁ (funBlocks_reveal hr hp))
  | casFail hr ha => exact funBlocks_volAbi ha (funBlocks_reveal hr hp)

/-- So does a volatile atomic access (`AtomicVolStep`). -/
theorem funBlocks_atomicVolStep {a : Act} {r r' : RExpr} {m m' : Mem} {ev} (h : AtomicVolStep L a r m ev r' m')
    (hp : FunBlocks L m) : FunBlocks L m' := by
  cases h with
  | load _ ha hr hv => exact funBlocks_volAbi hv (funBlocks_reveal hr (funBlocks_atomicStep ha hp))
  | store _ ha hr hv => exact funBlocks_volAbi hv (funBlocks_reveal hr (funBlocks_atomicStep ha hp))
  | exchange _ ha hr h₁ h₂ => exact funBlocks_volAbi h₂ (funBlocks_volAbi h₁ (funBlocks_reveal hr (funBlocks_atomicStep ha hp)))
  | hitLoad ha _ he => exact funBlocks_hitEv he (funBlocks_atomicStep ha hp)
  | hitStore ha _ he => exact funBlocks_hitEv he (funBlocks_atomicStep ha hp)
  | hitExchange ha _ he => exact funBlocks_hitEv he (funBlocks_atomicStep ha hp)
  | hitRMW ha _ he => exact funBlocks_hitEv he (funBlocks_atomicStep ha hp)
  | hitCas ha _ he => exact funBlocks_hitEv he (funBlocks_atomicStep ha hp)


/-- A volatile read-modify-write (`VolRMW`) keeps the function blocks: its read, the
address revealed, the computation and the write. -/
theorem funBlocks_volRMW {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {P : LeanCFrontend.Ast.Program} {r r' : RExpr}
    {m m' : Mem} {evs : List Event} (h : VolRMW T es P r m evs r' m') (hp : FunBlocks L m) : FunBlocks L m' := by
  cases h with
  | compound _ _ _ hl hr ha hc₁ _ _ hc₂ hs _ hb =>
    exact funBlocks_volAbi hb (funBlocks_store hs (funBlocks_conv hc₂ (funBlocks_conv hc₁ (funBlocks_volAbi ha (funBlocks_reveal hr (funBlocks_loadV hl hp))))))
  | ptrCompound _ _ _ hl hr ha _ hs _ hb | ptrIncDec _ _ hl hr ha _ hs _ hb
  | vmPtrCompound _ _ _ hl hr ha _ hs _ hb | vmPtrIncDec _ _ hl hr ha _ hs _ hb =>
    exact funBlocks_volAbi hb (funBlocks_store hs (funBlocks_commitAdd (funBlocks_volAbi ha (funBlocks_reveal hr (funBlocks_loadV hl hp))) _ _))
  | incDec _ _ _ _ _ hl hr ha _ hs _ hb =>
    exact funBlocks_volAbi hb (funBlocks_store hs (funBlocks_volAbi ha (funBlocks_reveal hr (funBlocks_loadV hl hp))))

/-- **The redex steps** keep `FunBlocks`: every function block stays the
link definition of its symbol or an environment one. -/
theorem funBlocks_red {X : Ctx} {r r' : RExpr} {m m' : Mem} (h : Red X r m r' m') (hp : FunBlocks L m) : FunBlocks L m' := by
  induction h with
  | defer _ _ _ _ _ _ hb₂ _ ih => exact funBlocks_setBytes (ih hp) hb₂ _ _
  | pendFire hb _ => exact funBlocks_setBytes hp hb _ _
  | compoundHeld _ _ _ hb _ ih => exact ih (funBlocks_setBytes hp hb _ _)
  | vmCompoundHeld _ _ hb _ ih => exact ih (funBlocks_setBytes hp hb _ _)
  | load _ _ hl => exact funBlocks_loadV hl hp
  | conv hc => exact funBlocks_conv hc hp
  | ptrRel _ _ hs => exact funBlocks_sameObj hs hp
  | ptrAdd => exact funBlocks_commitAdd hp _ _
  | member => exact funBlocks_commitAdd hp _ _
  | complexPartLoc => exact funBlocks_commitAdd hp _ _
  | ptrDiff _ hs => exact funBlocks_sameObj hs hp
  | assign _ _ _ hs _ => exact funBlocks_store hs hp
  | vmPtrAdd => exact funBlocks_commitAdd hp _ _
  | vmPtrDiff _ hs => exact funBlocks_sameObj hs hp
  | overflow _ _ _ _ hs => exact funBlocks_store hs hp
  | memcpy _ _ _ _ hb =>
    exact funBlocks_setBytes (funBlocks_commit (funBlocks_commit hp _ _) _ _)
      (by rw [commit_blocks, commit_blocks]; exact hb) _ _
  | compound _ _ _ hl hc₁ _ _ hc₂ hs _ => exact funBlocks_store hs (funBlocks_conv hc₂ (funBlocks_conv hc₁ (funBlocks_loadV hl hp)))
  | ptrCompound _ _ _ hl _ hs _ => exact funBlocks_store hs (funBlocks_commitAdd (funBlocks_loadV hl hp) _ _)
  | incDec _ _ _ _ _ hl _ hs _ => exact funBlocks_store hs (funBlocks_loadV hl hp)
  | ptrIncDec _ _ hl _ hs _ => exact funBlocks_store hs (funBlocks_commitAdd (funBlocks_loadV hl hp) _ _)
  | vmPtrCompound _ _ _ hl _ hs _ => exact funBlocks_store hs (funBlocks_commitAdd (funBlocks_loadV hl hp) _ _)
  | vmPtrIncDec _ _ hl _ hs _ => exact funBlocks_store hs (funBlocks_commitAdd (funBlocks_loadV hl hp) _ _)
  | vlaBoundL _ _ _ _ _ _ hi => exact funBlocks_initialise hi hp
  | litStartAgg _ _ _ _ _ _ hb => exact funBlocks_setBytes hp hb _ _
  | litZero _ _ _ _ _ _ _ hb => exact funBlocks_setBytes hp hb _ _
  | litZeroAgg _ _ _ _ _ _ _ hb => exact funBlocks_setBytes hp hb _ _
  | litString _ _ _ _ _ _ _ _ _ hb => exact funBlocks_setBytes hp hb _ _
  | litStore _ _ _ _ _ _ _ hi => exact funBlocks_initialise hi hp
  | litStoreBF _ _ _ _ _ _ hw => exact funBlocks_bfWrite hw hp
  | litBFIndet _ _ _ _ _ _ _ hw => exact funBlocks_bfWrite hw hp
  | litZeroBF _ _ _ _ _ hw => exact funBlocks_bfWrite hw hp
  | vaStart => exact funBlocks_of_blocks rfl (funBlocks_setAt (funBlocks_commit hp _ _) _ _ _)
  | vaEnd => exact funBlocks_of_blocks rfl (funBlocks_commit hp _ _)
  | vaCopy => exact funBlocks_of_blocks rfl (funBlocks_setAt (funBlocks_commit (funBlocks_commit hp _ _) _ _) _ _ _)
  | vaArgReg _ _ hg _ _ hl => exact funBlocks_setAt (funBlocks_load hl (funBlocks_commitAdd (funBlocks_vaListGet hg hp) _ _)) _ _ _
  | vaArgOvf _ _ hg _ _ _ _ _ hl _ _ _ _ _ hn => exact funBlocks_setAt (funBlocks_vaOvfNext hn (funBlocks_load hl (funBlocks_commit (funBlocks_vaListGet hg hp) _ _))) _ _ _
  | vaArgSse _ _ hg _ _ hl => exact funBlocks_setAt (funBlocks_load hl (funBlocks_commitAdd (funBlocks_vaListGetFp hg hp) _ _)) _ _ _
  | vaArgSseOvf _ _ hg _ _ hl _ _ _ _ hn => exact funBlocks_setAt (funBlocks_vaOvfNext hn (funBlocks_load hl (funBlocks_commit (funBlocks_vaListGetFp hg hp) _ _))) _ _ _
  | fcompound _ _ _ hl hc₁ _ _ hc₂ hs _ =>
    exact funBlocks_store hs (funBlocks_conv hc₂ (funBlocks_conv hc₁ (funBlocks_loadV hl hp)))
  | fincDec _ _ _ hl _ hs _ => exact funBlocks_store hs (funBlocks_loadV hl hp)
  | intPtrAdd _ _ _ hl _ hc hs _ =>
    exact funBlocks_store hs (funBlocks_conv hc (funBlocks_commitAdd (funBlocks_loadV hl hp) _ _))
  | loadNullptr _ _ hl => exact funBlocks_load hl hp
  | assignNullptr _ _ _ _ hs _ => exact funBlocks_store hs hp
  | bfLoad _ _ _ hr => exact funBlocks_bfRead hr (funBlocks_commit hp _ _)
  | bfAssign _ _ _ _ _ _ hw _ => exact funBlocks_bfWrite hw (funBlocks_commit hp _ _)
  | bfAssignIndet _ _ _ _ _ _ _ hw _ => exact funBlocks_bfWrite hw (funBlocks_commit hp _ _)
  | bfCompound _ _ _ _ _ hr hc₁ _ _ hc₂ hw _ =>
    exact funBlocks_bfWrite hw (funBlocks_conv hc₂ (funBlocks_conv hc₁ (funBlocks_bfRead hr (funBlocks_commit hp _ _))))
  | bfIncDec _ _ _ _ _ _ _ hr _ hw _ => exact funBlocks_bfWrite hw (funBlocks_bfRead hr (funBlocks_commit hp _ _))
  | bfFCompound _ _ _ _ _ hr hc₁ _ _ hc₂ _ hw _ =>
    exact funBlocks_bfWrite hw (funBlocks_conv hc₂ (funBlocks_conv hc₁ (funBlocks_bfRead hr (funBlocks_commit hp _ _))))
  | loadAgg _ _ _ _ _ hl => exact funBlocks_loadAgg hl hp
  | assignAgg _ _ _ _ _ _ _ hs _ _ => exact funBlocks_storeAgg hs hp
  | memberVal _ _ _ _ hd => exact funBlocks_decode hd hp
  | memcpyZero _ _ hZd hZs => exact funBlocks_of_blocks (hZs.blocks.trans hZd.blocks) hp
  | _ => exact hp

theorem funBlocks_toAbi {T : Target} {cs es} {m m' : C.Mem} {t v a} (h : C.ToAbi T cs es m t v m' a) (hp : FunBlocks L m) : FunBlocks L m' := by
  induction h with
  | int | f32 | f64 => exact hp
  | ptr _ h => exact funBlocks_ptrToInt h hp
  | agg _ _ h _ => exact funBlocks_exposeFrags h hp
  | enum _ _ _ ih => exact ih

theorem funBlocks_toAbiRet {L : C.Linked} {cs es} {m m' : C.Mem} {t v r} (h : C.ToAbiRet L cs es m t v m' r) (hp : FunBlocks L m) :
    FunBlocks L m' := by
  cases h with
  | void => exact hp
  | val h => exact funBlocks_toAbi h hp
  | missing | missingFlt => exact hp
  | missingAgg | missingEnum => exact hp

theorem funBlocks_toAbiList {T : Target} {cs es} {m m' : Mem} {vs as} (h : ToAbiList T cs es m vs m' as) (hp : FunBlocks L m) : FunBlocks L m' := by
  induction h with
  | nil => exact hp
  | cons h _ ih => exact ih (funBlocks_toAbi h hp)


theorem funBlocks_envOps {A} {m m' : Mem} {ops} (h : EnvOps A m ops m') (hp : FunBlocks L m) : FunBlocks L m' := by
  induction h with
  | nil => exact hp
  | read h _ ih => exact ih (funBlocks_readOK h hp)
  | @write m _ _ _ _ b blk _ h1 _ _ ih =>
    exact ih (funBlocks_update hp fun uo x hk => hp _ blk h1.1 uo x hk)
  | @alloc m _ _ n _ blk hn _ hb _ _ _ ih =>
    refine ih (funBlocks_update (funBlocks_alloc hp (notFn_object true)) fun uo x hk => ?_)
    rw [alloc_blocks] at hb; simp only [↓reduceIte, Option.some.injEq] at hb; subst hb; cases hk
  | free hb _ _ _ _ ih => exact ih (funBlocks_free hp hb)
  | output _ ih => exact ih hp
  | input _ ih => exact ih hp
  | @loaderWrite m _ _ _ _ _ b blk _ hb _ _ _ _ _ ih =>
    exact ih (funBlocks_update hp fun uo x hk => hp _ blk hb uo x hk)
  | handoff _ _ _ ih => exact ih hp

theorem funBlocks_bindParams {a a' : Act} {m m' : Mem} {ps : List Param} {vs bs}
    (h : BindParams L a m ps vs a' m' bs) (hp : FunBlocks L m) : FunBlocks L m' := by
  induction h with
  | nil => exact hp
  | cons _ _ _ hin _ ih => exact ih (funBlocks_initialise hin (funBlocks_alloc hp (notFn_object _)))
  | consFlt _ _ _ _ _ _ _ _ _ hin _ ih => exact ih (funBlocks_initialise hin (funBlocks_alloc hp (notFn_object _)))
  | consAgg _ _ _ _ _ _ hin _ ih => exact ih (funBlocks_initAgg hin (funBlocks_alloc hp (notFn_object _)))

theorem funBlocks_freeAll : ∀ (bs : List C.BlockId) {m : C.Mem}, FunBlocks L m → FunBlocks L (m.freeAll bs)
  | [], _, hp => hp
  | b :: bs, m, hp => by
    simp only [C.Mem.freeAll]
    split
    · next blk hb => exact funBlocks_freeAll bs (funBlocks_free hp hb)
    · exact funBlocks_freeAll bs hp

theorem funBlocks_allocLocals {a a' : Act} {m m' : Mem} {xs bs} (h : AllocLocals L a m xs a' m' bs)
    (hp : FunBlocks L m) : FunBlocks L m' := by
  induction h with
  | nil => exact hp
  | cons _ _ _ _ ih => exact ih (funBlocks_alloc (rl := regLikeIn _ _) hp (notFn_object _))

end

end VerifiedCC.Proof.Lower
