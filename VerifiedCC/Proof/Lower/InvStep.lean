/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprFacts

/-!
# The invariants of the overall relation, along every C step

`InvAt ⟨fl, ps, false, false⟩ s` (`Rel.lean`) is the C semantics' progress invariant
(`Progress.SInvAt ⟨fl, vo, false, false, false⟩`, preserved by every step: `SInvAt.step`) and the positive
sizes of the live objects (`ObjPos`). Here `ObjPos` is preserved by every
step of the C semantics, given that the objects a step allocates have
positive sizes: the automatic objects of every definition of the units
and its parameters (`ObjsPos`, a fact of the first slice, whose object
types are scalars and arrays of a positive number of elements).

* the memory operations: decoding, loads, stores, initialisation,
  conversions, pointer comparisons, ABI conversions (`objPos_decode`,
  `objPos_load`, `objPos_store`, `objPos_conv`, `objPos_sameObj`,
  `objPos_toAbiList`), and the redex steps (`objPos_red`);
* allocation of a block's objects (`objPos_allocLocals`);
* `objPos_step`: every step; `InvAt.cstep`, `InvAt.star`: the invariants
  along C steps and executions.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

section
open VerifiedCC.C

theorem objPos_of_blocks {m m' : Mem} (h : m'.blocks = m.blocks) (hp : ObjPos m) : ObjPos m' := by
  intro b blk hb; rw [h] at hb; exact hp b blk hb

theorem objPos_commit {m : Mem} (hp : ObjPos m) (p : Ptr) (s : Bool) : ObjPos (m.commit p s) :=
  objPos_of_blocks (commit_blocks m p s) hp

theorem objPos_commitAdd {m : Mem} (hp : ObjPos m) (p : Ptr) (k : Int) : ObjPos (m.commitAdd p k) :=
  objPos_of_blocks (commitAdd_blocks m p k) hp

theorem objPos_bumpAmb {m : Mem} (hp : ObjPos m) : ObjPos m.bumpAmb := hp

theorem objPos_recordExt {m : Mem} (hp : ObjPos m) (sym h c) : ObjPos (m.recordExt sym h c) := hp

/-- Pushing or popping a view at a handoff (#699) keeps the blocks. -/
theorem objPos_pushView {m : Mem} (hp : ObjPos m) : ObjPos m.pushView := hp

theorem objPos_popView {m : Mem} (hp : ObjPos m) : ObjPos m.popView := hp

/-- Writing bytes into a block keeps its size, liveness and kind. -/
theorem objPos_setBytes {m : Mem} (hp : ObjPos m) {b : BlockId} {blk : Block} (hb : m.blocks b = some blk)
    (off : Nat) (bs : List AByte) : ObjPos (m.update b (setBytes blk off bs)) :=
  objPos_update hp fun hal hob => hp b blk hb hal hob

theorem objPos_decode {m m' : Mem} {c bs v} (h : Decode m c bs m' v) (hp : ObjPos m) : ObjPos m' := by
  cases h with
  | ptrWhole => exact hp
  | ptrInts _ h => exact objPos_bumpAmb (objPos_revealFrags h hp)
  | int h => exact objPos_exposeFrags h hp
  | bool h => exact objPos_exposeFrags h hp
  | flt h => exact objPos_exposeFrags h hp
  | cplx h => exact objPos_exposeFrags h hp
  | indet _ _ h => exact objPos_exposeFrags h hp
  | ptrIndet _ h => exact objPos_revealFrags h hp
  | fnWhole => exact hp
  | fnInts _ h => exact objPos_revealFrags h hp
  | fnIndet _ h => exact objPos_revealFrags h hp

theorem objPos_load {m m' : Mem} {c al p b off v} (h : m.Load c al p b off m' v) (hp : ObjPos m) : ObjPos m' := by
  cases h with
  | mk _ _ hd => exact objPos_decode hd (objPos_commit hp _ _)

theorem objPos_loadV {m m' : Mem} {c al p b off v} (h : m.LoadV c al p b off m' v) (hp : ObjPos m) : ObjPos m' := by
  rcases loadV_frame h with h | ⟨_, _, _, _, hl, hb₀, rfl, -⟩ | ⟨_, _, _, _, _, -, hbw, -, hlw⟩
  · exact objPos_load h hp
  · exact objPos_setBytes (objPos_load hl hp) hb₀ _ _
  · exact objPos_load hlw (objPos_setBytes hp hbw _ _)

theorem objPos_store {m m' : Mem} {c al p v b off} (h : m.Store c al p v b off m') (hp : ObjPos m) : ObjPos m' := by
  cases h with
  | mk _ hb _ _ =>
    exact objPos_setBytes (objPos_commit hp _ _) (by rw [commit_blocks]; exact hb) _ _

theorem objPos_bfRead {m m' : Mem} {bf b o v} (h : m.BFRead bf b o m' v) (hp : ObjPos m) : ObjPos m' := by
  cases h with
  | mk _ he => exact objPos_exposeFrags he hp

theorem objPos_bfWrite {m m' : Mem} {bf b o x} (h : m.BFWrite bf b o x m') (hp : ObjPos m) : ObjPos m' := by
  cases h with
  | mk _ he hb₁ _ => exact objPos_setBytes (objPos_exposeFrags he hp) hb₁ _ _
theorem objPos_loadAgg {m m' : Mem} {n al p b off bs} (h : m.LoadAgg n al p b off m' bs) (hp : ObjPos m) : ObjPos m' := by
  cases h with
  | mk _ _ => exact objPos_commit hp _ _

theorem objPos_storeAgg {m m' : Mem} {n al p bs b off} (h : m.StoreAgg n al p bs b off m') (hp : ObjPos m) : ObjPos m' := by
  cases h with
  | mk _ hb _ _ =>
    exact objPos_setBytes (objPos_commit hp _ _) (by rw [commit_blocks]; exact hb) _ _

theorem objPos_sameObj {m m' : Mem} {p q bk o₁ o₂} (h : m.SameObj p q m' bk o₁ o₂) (hp : ObjPos m) : ObjPos m' := by
  cases h <;> first | exact hp | exact objPos_commit hp _ _ | exact objPos_commit (objPos_commit hp _ _) _ _ | exact objPos_of_blocks rfl hp

theorem objPos_conv {T : Target} {P : LeanCFrontend.Ast.Program} {m m' : Mem} {k s d v v'} (h : Conv T P m k s d v m' v') (hp : ObjPos m) :
    ObjPos m' := by
  cases h <;> first | exact hp | (rename_i h; exact objPos_ptrToInt h hp)

-- Varargs.
theorem objPos_vaOvfNext {m m' : Mem} {b : BlockId} {o : Nat} {np : Ptr} (h : VaOvfNext m b o m' np)
    (hp : ObjPos m) : ObjPos m' := by
  cases h with
  | inBlock => exact hp
  | past _ _ hr => exact objPos_reveal hr hp

theorem objPos_setAt {m : Mem} (hp : ObjPos m) (b : BlockId) (off : Nat) (bs : List AByte) :
    ObjPos (m.setAt b off bs) := by
  unfold Mem.setAt
  split
  · next blk hb => exact objPos_setBytes hp hb _ _
  · exact hp

theorem objPos_vaPtrField {m m' : Mem} {bs : List AByte} {q : Ptr} (h : VaPtrField m bs m' q) (hp : ObjPos m) :
    ObjPos m' := by
  cases h with
  | dec h => exact objPos_decode h hp
  | none _ => exact hp

theorem objPos_vaListGet {m m' : Mem} {p : Ptr} {b : BlockId} {off gp : Nat} {ovf reg : Ptr}
    (h : VaListGet m p b off m' gp ovf reg) (hp : ObjPos m) : ObjPos m' := by
  cases h with
  | mk _ _ h₁ h₂ h₃ => exact objPos_vaPtrField h₃ (objPos_vaPtrField h₂ (objPos_decode h₁ (objPos_commit hp _ _)))

theorem objPos_vaListGetFp {m m' : Mem} {p : Ptr} {b : BlockId} {off fo : Nat} {ovf reg : Ptr}
    (h : VaListGetFp m p b off m' fo ovf reg) (hp : ObjPos m) : ObjPos m' := by
  cases h with
  | mk _ _ h₁ h₂ h₃ => exact objPos_vaPtrField h₃ (objPos_vaPtrField h₂ (objPos_decode h₁ (objPos_commit hp _ _)))

/-- The ABI value of a volatile access reveals at most a pointer's block,
keeping live objects of positive size. -/
theorem objPos_volAbi {T : Target} {es : Array EnumInfo} {m m' : Mem} {t v av} (h : VolAbi T es m t v m' av)
    (hp : ObjPos m) : ObjPos m' := by
  induction h with
  | ptr _ hr _ => exact objPos_revealPtr hr hp
  | enum _ _ ih => exact ih
  | _ => exact hp

/-- A volatile load or assignment (`VolStep`) keeps live objects of
positive size. -/
theorem objPos_volStep {L : Linked} {a : Act} {r r' : RExpr} {m m' : Mem} {ev : Event} (h : VolStep L a r m ev r' m')
    (hp : ObjPos m) : ObjPos m' := by
  have hab : ∀ {T es t v m₁ m₂ av}, VolAbi T es m₁ t v m₂ av → ObjPos m₁ → ObjPos m₂ := objPos_volAbi
  cases h with
  | load _ _ hl _ hr ha => exact hab ha (objPos_reveal hr (objPos_loadV hl hp))
  | store _ _ _ hs _ hr ha => exact hab ha (objPos_reveal hr (objPos_store hs hp))

/-- The comparison of a compare-exchange (`AtomicSame`) keeps `ObjPos`. -/
theorem objPos_atomicSame {m m' : Mem} {v e r} (h : AtomicSame m v e m' r) (hp : ObjPos m) : ObjPos m' := by
  cases h <;> exact hp

theorem objPos_casWriteBack {m m' : Mem} {b off size eb eoff} (h : m.CasWriteBack b off size eb eoff m') (hp : ObjPos m) :
    ObjPos m' := by
  obtain ⟨_, _, -, he, -, rfl⟩ := h
  exact objPos_setBytes hp he _ _

theorem objPos_atomicRMWNew {T : Target} {P : LeanCFrontend.Ast.Program} {A op} {m m' : Mem} {x y z}
    (h : AtomicRMWNew T P A op m x y m' z) (hp : ObjPos m) : ObjPos m' := by
  cases h with
  | arith h₁ _ _ h₂ => exact objPos_conv h₂ (objPos_conv h₁ hp)
  | nand h₁ _ _ _ h₂ => exact objPos_conv h₂ (objPos_conv h₁ hp)
  | farith _ h₁ _ h₂ => exact objPos_conv h₂ (objPos_conv h₁ hp)
  | ptrAdd => exact objPos_commitAdd hp _ _
  | ptrAddr h₁ h₂ => exact objPos_conv h₂ (objPos_conv h₁ hp)

/-- An atomic operation (`AtomicStep`) keeps `ObjPos` (docs/design/ATOMICS.md, A5-4):
its memory effects are those of the sequential relations: the atomic
object's read and write (`Mem.LoadV`, `Mem.Store`, the conversions), atomic
in C (C17 5.1.2.4), and a compare-exchange's ordinary read of `*expected`
(`Mem.Load`) and its write-back there (`CasWriteBack`, of a failure or of
GNU's successful form), a byte copy without decoding (C17 7.17.7.4p2-4). -/
theorem objPos_atomicStep {X : Ctx} {r r' : RExpr} {m m' : Mem} {acc} (h : AtomicStep X r m acc r' m') (hp : ObjPos m) :
    ObjPos m' := by
  cases h with
  | load _ _ hl => exact objPos_loadV hl hp
  | store _ _ _ hs => exact objPos_store hs hp
  | exchange _ _ hr => exact objPos_store hr.2 (objPos_loadV hr.1 hp)
  | rmw _ _ hn hr => exact objPos_store hr.2 (objPos_atomicRMWNew hn (objPos_loadV hr.1 hp))
  | casOk _ _ _ _ _ hl hs hr => exact objPos_store hr.2 (objPos_atomicSame hs (objPos_load hl (objPos_loadV hr.1 hp)))
  | casOkWB _ _ _ _ _ hl hs hw hr =>
    exact objPos_store hr.2 (objPos_casWriteBack hw (objPos_atomicSame hs (objPos_load hl (objPos_loadV hr.1 hp))))
  | casFail _ _ _ _ _ hf _ hl hs _ _ hw =>
    exact objPos_casWriteBack hw (objPos_atomicSame hs (objPos_load hl (objPos_loadV hf hp)))
  | fence => exact hp
  | signalFence => exact hp

theorem objPos_hitEv {L : Linked} {a : Act} {r acc ev} {m m' : Mem} (h : HitEv L a r acc m ev m') (hp : ObjPos m) : ObjPos m' := by
  cases h with
  | load _ hr ha => exact objPos_volAbi ha (objPos_reveal hr hp)
  | store _ hr ha => exact objPos_volAbi ha (objPos_reveal hr hp)
  | exchange _ hr h₁ h₂ => exact objPos_volAbi h₂ (objPos_volAbi h₁ (objPos_reveal hr hp))
  | rmw hr h₁ h₂ => exact objPos_volAbi h₂ (objPos_volAbi h₁ (objPos_reveal hr hp))
  | casOk hr h₁ h₂ => exact objPos_volAbi h₂ (objPos_volAbi h₁ (objPos_reveal hr hp))
  | casFail hr ha => exact objPos_volAbi ha (objPos_reveal hr hp)

/-- So does a volatile atomic access (`AtomicVolStep`). -/
theorem objPos_atomicVolStep {L : Linked} {a : Act} {r r' : RExpr} {m m' : Mem} {ev} (h : AtomicVolStep L a r m ev r' m')
    (hp : ObjPos m) : ObjPos m' := by
  cases h with
  | load _ ha hr hv => exact objPos_volAbi hv (objPos_reveal hr (objPos_atomicStep ha hp))
  | store _ ha hr hv => exact objPos_volAbi hv (objPos_reveal hr (objPos_atomicStep ha hp))
  | exchange _ ha hr h₁ h₂ => exact objPos_volAbi h₂ (objPos_volAbi h₁ (objPos_reveal hr (objPos_atomicStep ha hp)))
  | hitLoad ha _ he => exact objPos_hitEv he (objPos_atomicStep ha hp)
  | hitStore ha _ he => exact objPos_hitEv he (objPos_atomicStep ha hp)
  | hitExchange ha _ he => exact objPos_hitEv he (objPos_atomicStep ha hp)
  | hitRMW ha _ he => exact objPos_hitEv he (objPos_atomicStep ha hp)
  | hitCas ha _ he => exact objPos_hitEv he (objPos_atomicStep ha hp)

/-- A volatile read-modify-write (`VolRMW`) keeps live objects of positive size: its read, the
address revealed, the computation and the write. -/
theorem objPos_volRMW {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {P : LeanCFrontend.Ast.Program} {r r' : RExpr}
    {m m' : Mem} {evs : List Event} (h : VolRMW T es P r m evs r' m') (hp : ObjPos m) : ObjPos m' := by
  cases h with
  | compound _ _ _ hl hr ha hc₁ _ _ hc₂ hs _ hb =>
    exact objPos_volAbi hb (objPos_store hs (objPos_conv hc₂ (objPos_conv hc₁ (objPos_volAbi ha (objPos_reveal hr (objPos_loadV hl hp))))))
  | ptrCompound _ _ _ hl hr ha _ hs _ hb | ptrIncDec _ _ hl hr ha _ hs _ hb
  | vmPtrCompound _ _ _ hl hr ha _ hs _ hb | vmPtrIncDec _ _ hl hr ha _ hs _ hb =>
    exact objPos_volAbi hb (objPos_store hs (objPos_commitAdd (objPos_volAbi ha (objPos_reveal hr (objPos_loadV hl hp))) _ _))
  | incDec _ _ _ _ _ hl hr ha _ hs _ hb =>
    exact objPos_volAbi hb (objPos_store hs (objPos_volAbi ha (objPos_reveal hr (objPos_loadV hl hp))))

/-- **The redex steps** keep live objects of positive size. -/
theorem objPos_red {X : Ctx} {r r' : RExpr} {m m' : Mem} (h : Red X r m r' m') (hp : ObjPos m) : ObjPos m' := by
  induction h with
  | defer _ _ _ _ _ _ hb₂ _ ih => exact objPos_setBytes (ih hp) hb₂ _ _
  | pendFire hb _ => exact objPos_setBytes hp hb _ _
  | compoundHeld _ _ _ hb _ ih => exact ih (objPos_setBytes hp hb _ _)
  | vmCompoundHeld _ _ hb _ ih => exact ih (objPos_setBytes hp hb _ _)
  | load _ _ hl => exact objPos_loadV hl hp
  | conv hc => exact objPos_conv hc hp
  | ptrRel _ _ hs => exact objPos_sameObj hs hp
  | ptrAdd => exact objPos_commitAdd hp _ _
  | member => exact objPos_commitAdd hp _ _
  | complexPartLoc => exact objPos_commitAdd hp _ _
  | ptrDiff _ hs => exact objPos_sameObj hs hp
  | assign _ _ _ hs _ => exact objPos_store hs hp
  | vmPtrAdd => exact objPos_commitAdd hp _ _
  | vmPtrDiff _ hs => exact objPos_sameObj hs hp
  | overflow _ _ _ _ hs => exact objPos_store hs hp
  | memcpy _ _ _ _ hb =>
    exact objPos_setBytes (objPos_commit (objPos_commit hp _ _) _ _)
      (by rw [commit_blocks, commit_blocks]; exact hb) _ _
  | compound _ _ _ hl hc₁ _ _ hc₂ hs _ => exact objPos_store hs (objPos_conv hc₂ (objPos_conv hc₁ (objPos_loadV hl hp)))
  | ptrCompound _ _ _ hl _ hs _ => exact objPos_store hs (objPos_commitAdd (objPos_loadV hl hp) _ _)
  | incDec _ _ _ _ _ hl _ hs _ => exact objPos_store hs (objPos_loadV hl hp)
  | ptrIncDec _ _ hl _ hs _ => exact objPos_store hs (objPos_commitAdd (objPos_loadV hl hp) _ _)
  | vmPtrCompound _ _ _ hl _ hs _ => exact objPos_store hs (objPos_commitAdd (objPos_loadV hl hp) _ _)
  | vmPtrIncDec _ _ hl _ hs _ => exact objPos_store hs (objPos_commitAdd (objPos_loadV hl hp) _ _)
  | vlaBoundL _ _ _ _ _ _ hi => exact objPos_initialise hi hp
  | litStartAgg _ _ _ _ _ _ hb => exact objPos_setBytes hp hb _ _
  | litZero _ _ _ _ _ _ _ hb => exact objPos_setBytes hp hb _ _
  | litZeroAgg _ _ _ _ _ _ _ hb => exact objPos_setBytes hp hb _ _
  | litString _ _ _ _ _ _ _ _ _ hb => exact objPos_setBytes hp hb _ _
  | litStore _ _ _ _ _ _ _ hi => exact objPos_initialise hi hp
  | litStoreBF _ _ _ _ _ _ hw => exact objPos_bfWrite hw hp
  | litBFIndet _ _ _ _ _ _ _ hw => exact objPos_bfWrite hw hp
  | litZeroBF _ _ _ _ _ hw => exact objPos_bfWrite hw hp
  | vaStart => exact objPos_of_blocks rfl (objPos_setAt (objPos_commit hp _ _) _ _ _)
  | vaEnd => exact objPos_of_blocks rfl (objPos_commit hp _ _)
  | vaCopy => exact objPos_of_blocks rfl (objPos_setAt (objPos_commit (objPos_commit hp _ _) _ _) _ _ _)
  | vaArgReg _ _ hg _ _ hl => exact objPos_setAt (objPos_load hl (objPos_commitAdd (objPos_vaListGet hg hp) _ _)) _ _ _
  | vaArgOvf _ _ hg _ _ _ _ _ hl _ _ _ _ _ hn => exact objPos_setAt (objPos_vaOvfNext hn (objPos_load hl (objPos_commit (objPos_vaListGet hg hp) _ _))) _ _ _
  | vaArgSse _ _ hg _ _ hl => exact objPos_setAt (objPos_load hl (objPos_commitAdd (objPos_vaListGetFp hg hp) _ _)) _ _ _
  | vaArgSseOvf _ _ hg _ _ hl _ _ _ _ hn => exact objPos_setAt (objPos_vaOvfNext hn (objPos_load hl (objPos_commit (objPos_vaListGetFp hg hp) _ _))) _ _ _
  | fcompound _ _ _ hl hc₁ _ _ hc₂ hs _ =>
    exact objPos_store hs (objPos_conv hc₂ (objPos_conv hc₁ (objPos_loadV hl hp)))
  | fincDec _ _ _ hl _ hs _ => exact objPos_store hs (objPos_loadV hl hp)
  | intPtrAdd _ _ _ hl _ hc hs _ =>
    exact objPos_store hs (objPos_conv hc (objPos_commitAdd (objPos_loadV hl hp) _ _))
  | loadNullptr _ _ hl => exact objPos_load hl hp
  | assignNullptr _ _ _ _ hs _ => exact objPos_store hs hp
  | bfLoad _ _ _ hr => exact objPos_bfRead hr (objPos_commit hp _ _)
  | bfAssign _ _ _ _ _ _ hw _ => exact objPos_bfWrite hw (objPos_commit hp _ _)
  | bfAssignIndet _ _ _ _ _ _ _ hw _ => exact objPos_bfWrite hw (objPos_commit hp _ _)
  | bfCompound _ _ _ _ _ hr hc₁ _ _ hc₂ hw _ =>
    exact objPos_bfWrite hw (objPos_conv hc₂ (objPos_conv hc₁ (objPos_bfRead hr (objPos_commit hp _ _))))
  | bfIncDec _ _ _ _ _ _ _ hr _ hw _ => exact objPos_bfWrite hw (objPos_bfRead hr (objPos_commit hp _ _))
  | bfFCompound _ _ _ _ _ hr hc₁ _ _ hc₂ _ hw _ =>
    exact objPos_bfWrite hw (objPos_conv hc₂ (objPos_conv hc₁ (objPos_bfRead hr (objPos_commit hp _ _))))
  | loadAgg _ _ _ _ _ hl => exact objPos_loadAgg hl hp
  | assignAgg _ _ _ _ _ _ _ hs _ _ => exact objPos_storeAgg hs hp
  | memberVal _ _ _ _ hd => exact objPos_decode hd hp
  | memcpyZero _ _ hZd hZs => exact objPos_of_blocks (hZs.blocks.trans hZd.blocks) hp
  | _ => exact hp

theorem objPos_toAbiList {T : Target} {cs es} {m m' : Mem} {vs as} (h : ToAbiList T cs es m vs m' as) (hp : ObjPos m) : ObjPos m' := by
  induction h with
  | nil => exact hp
  | cons h _ ih => exact ih (objPos_toAbi h hp)

/-- Allocating objects of positive sizes. -/
theorem objPos_allocLocals {L : Linked} {a a' : Act} {m m' : Mem} {xs bs} (h : AllocLocals L a m xs a' m' bs)
    (hpos : ∀ x lv, a.localVar x = some lv → ∀ n, objSize L.target (L.comps a.unit) (L.enums a.unit) lv.type.ty = some n → 0 < n)
    (hp : ObjPos m) :
    ObjPos m' := by
  induction h with
  | nil => exact hp
  | cons hlv hsz _ _ ih => exact ih hpos (objPos_alloc (rl := regLikeIn _ _) hp (hpos _ _ hlv _ hsz))

end

theorem ObjsPos.locals {ps : List Program} [Profiles ps] (h : ObjsPos ps) {a : C.Act} (ha : ActIn (srcL ps) a) :
    ∀ x lv, a.localVar x = some lv → ∀ n, C.objSize Target.x86_64_linux ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) lv.type.ty = some n →
      0 < n := by
  intro x lv hlv
  obtain ⟨sym, hd⟩ := ha
  exact h _ _ _ _ hd lv (List.mem_of_find?_eq_some hlv)

theorem ObjsPos.params {ps : List Program} [Profiles ps] (h : ObjsPos ps) {u sym d body} (hd : (srcL ps).funDefIn u sym = some (d, body)) :
    ∀ p ∈ body.params.toList, ∀ n, C.sizeOf Target.x86_64_linux ((srcL ps).enums u) p.var.type.ty = some n → 0 < n :=
  fun p hp n hn => h _ _ _ _ hd p.var (List.mem_append_left _ (List.mem_map_of_mem hp)) n (objSize_of_sizeOf hn)

variable {ps : List Program} [Profiles ps] {E : C.EnvSpec} {log : List C.Event} {vo : Bool}

/-- Installing a variadic layout keeps every block's size, liveness and kind. -/
theorem objPos_vaInstall {m : C.Mem} (hp : ObjPos m) (R O : C.BlockId) (lay : List C.VaSlot) :
    ObjPos (m.vaInstall R O lay) := by
  intro b blk hb hal hob
  obtain ⟨blk₀, hb₀, e⟩ := CStep.vaInstall_blocks R O lay m b blk hb
  rw [e] at hal hob ⊢
  exact hp b blk₀ hb₀ hal hob

/-- And its volatile range lists. -/
theorem noVolMem_vaInstall {m : C.Mem} (hp : NoVolMem m) (R O : C.BlockId) (lay : List C.VaSlot) :
    NoVolMem (m.vaInstall R O lay) := by
  intro b blk hb
  obtain ⟨blk₀, hb₀, e⟩ := CStep.vaInstall_blocks R O lay m b blk hb
  rw [e]
  exact hp b blk₀ hb₀

/-- **Every step of the C semantics keeps live objects of positive
size**, given the objects of the units' definitions positive sizes. -/
theorem objPos_step {am mem : Bool} (hO : ObjsPos ps)
    {s s' : C.State} {l} (h : C.Step (srcL ps) E log s l s') {fl : Bool} (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps s) :
    ∀ m, memOf s' = some m → ObjPos m := by
  have hp : ∀ m, memOf s = some m → ObjPos m := hinv.pos
  intro m' hm'
  cases h with
  | nullEnd => cases hm'; exact objPos_freeAll _ (hp _ rfl)
  | block hal => cases hm'; exact objPos_allocLocals hal (hO.locals hinv.acts.1) (hp _ rfl)
  | initZero _ _ _ _ hb => cases hm'; exact objPos_setBytes (hp _ rfl) hb _ _
  | initString _ _ _ _ _ _ _ hb => cases hm'; exact objPos_setBytes (hp _ rfl) hb _ _
  | initZeroBF _ _ hw => cases hm'; exact objPos_bfWrite hw (hp _ rfl)
  | initBFV _ _ hw => cases hm'; exact objPos_bfWrite hw (hp _ rfl)
  | initBFIndet _ _ _ hw => cases hm'; exact objPos_bfWrite hw (hp _ rfl)
  | initZeroVol _ _ _ _ hb _ _ _ hr => cases hm'; exact objPos_reveal hr (objPos_setBytes (hp _ rfl) hb _ _)
  | initAgg _ _ _ _ _ hb => cases hm'; exact objPos_setBytes (hp _ rfl) hb _ _
  | breakS => cases hm'; exact objPos_freeAll _ (hp _ rfl)
  | continueS => cases hm'; exact objPos_freeAll _ (hp _ rfl)
  | exprStep _ _ hr => cases hm'; exact objPos_red hr (hp _ rfl)
  | vol _ _ hv => cases hm'; exact objPos_volStep hv (hp _ rfl)
  | volRMW _ _ hv => cases hm'; exact objPos_volRMW hv (hp _ rfl)
  | atomic _ _ _ ha => cases hm'; exact objPos_atomicStep ha (hp _ rfl)
  | atomicVol _ _ hv => cases hm'; exact objPos_atomicVolStep hv (hp _ rfl)
  | call _ hc =>
    cases hc with
    | internal _ _ _ _ _ _ _ hdef _ _ _ _ _ _ hb | internalVol _ _ _ _ _ _ _ hdef _ _ _ _ _ _ hb =>
      cases hm'; exact objPos_bindParams hb (hO.params hdef) (hp _ rfl)
    | internalMem _ _ _ _ _ _ _ hdef _ _ _ _ _ hr hsz _ hal _ hb
    | internalMemVol _ _ _ _ _ _ _ hdef _ _ _ _ _ hr hsz _ hal _ hb =>
      cases hm'
      have e := congrArg Prod.fst hal
      simp only at e
      subst e
      exact objPos_bindParams hb (hO.params hdef)
        (objPos_alloc (hp _ rfl) (Nat.lt_of_le_of_lt (Nat.zero_le _) (C.objSize_gt16_of_retInMem hr hsz)))
    | internalVa _ _ _ _ _ _ _ hdef _ _ _ _ _ hb =>
      cases hm'
      exact objPos_vaInstall (objPos_alloc (objPos_alloc (objPos_bindParams hb (hO.params hdef) (hp _ rfl))
        (by decide)) (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _))) _ _ _
    | external _ _ _ _ _ _ _ _ _ _ _ ht _ hx hrs =>
      cases hm'; exact objPos_pushView (objPos_recordExt (objPos_revealShared hrs (objPos_exposeClosure hx (objPos_toAbiList ht (hp _ rfl)))) _ _ _)
    | placeRefused | placeMemRefused => cases hm'
    | externalMem _ _ _ _ _ _ _ _ _ _ _ ht _ hx hrs hr hsz _ hal hrv hbt =>
      cases hm'
      have h₃ := objPos_revealShared hrs (objPos_exposeClosure hx (objPos_toAbiList ht (hp _ rfl)))
      have e := congrArg Prod.fst hal
      simp only at e
      subst e
      have h₄ := objPos_reveal hrv (objPos_alloc h₃ (Nat.lt_of_le_of_lt (Nat.zero_le _) (C.objSize_gt16_of_retInMem hr hsz)))
      refine objPos_pushView (objPos_recordExt (objPos_update h₄ ?_) _ _ _)
      exact (h₄ _ _ hbt : _ → _ → _)
  | initV _ _ hi => cases hm'; exact objPos_initialise hi (hp _ rfl)
  | initNullptr _ _ _ hi => cases hm'; exact objPos_initialise hi (hp _ rfl)
  | initIndet _ _ _ hb => cases hm'; exact objPos_setBytes (hp _ rfl) hb _ _
  | initAggV _ _ _ _ _ hi => cases hm'; exact objPos_initAgg hi (hp _ rfl)
  | initVol _ _ hi hr ha => cases hm'; exact objPos_volAbi ha (objPos_reveal hr (objPos_initialise hi (hp _ rfl)))
  | retInternal => cases hm'; exact objPos_freeAll _ (hp _ rfl)
  | retOutMem _ _ _ _ _ _ hst hef hto hx hrs =>
    cases hm'
    exact objPos_recordRet (objPos_revealShared hrs (objPos_exposeClosure hx (objPos_freeAll _ (objPos_toAbi hto
      (objPos_exposeFrags hef (objPos_storeAgg hst (hp _ rfl)))))))
  | retOutMemMissing _ _ hx hrs =>
    cases hm'; exact objPos_recordRet (objPos_revealShared hrs (objPos_exposeClosure hx (objPos_freeAll _ (hp _ rfl))))
  | retOutMemRefused | retOutMemMissingRefused => cases hm'
  | retOut _ _ hr hx hrs => cases hm'; exact objPos_recordRet (objPos_revealShared hrs (objPos_exposeClosure hx (objPos_freeAll _ (objPos_toAbiRet hr (hp _ rfl)))))
  | extRet _ hops hv _ =>
    cases hm'
    exact objPos_popView (C.ExtRetVal.elim (P := fun m m' => ObjPos m → ObjPos m') hv objPos_ofAbiRet objPos_loadAgg
      (objPos_envOps hops (hp _ rfl)))
  | callIn _ ht _ hops hv _ hb | callInVol _ ht _ hops hv _ hb =>
    obtain ⟨_, _, _, _, _, _, _, _, hdef, _⟩ := ht
    cases hm'; exact objPos_bindParams hb (hO.params hdef) (objPos_inArgs hv (objPos_envOps hops (hp _ rfl)))
  | envStep _ hops => cases hm'; exact objPos_envOps hops (hp _ rfl)
  | emitCons | emitNil => exact hp _ hm'
  | gotoLeave => cases hm'; exact objPos_freeAll _ (hp _ rfl)
  -- Variable length arrays and `alloca` are outside the slice.
  | vlaFreeS =>
    obtain ⟨-, -, P, B, -, hg, -⟩ := hinv.sinv
    simp [Progress.GoodSAt, Frontend.Typed.stmt] at hg
  | vlaBoundV =>
    obtain ⟨-, -, P, B, -, -, -, -, hc, -⟩ := hinv.sinv
    exact hc.elim (fun h => absurd h.1 (by simp)) (fun h => nomatch h.1)
  | vlaAllocV =>
    obtain ⟨-, -, P, B, -, -, -, -, hc, -⟩ := hinv.sinv
    exact hc.elim (fun h => h.elim) (fun h => nomatch h.1)
  | alloca _ hb _ hpl =>
    obtain ⟨-, -, P, B, -, he | ⟨-, E₀, body, hp, -⟩, -⟩ := hinv.sinv
    · exact (Progress.not_GR_alloca hb (Progress.plugRet_GR hpl he).1).elim
    · exact absurd rfl (plugRet_pos (fun h => sePre_pos hp h) hpl).not_builtinOp
  | gotoS _ _ _ hen =>
    cases hm'
    exact (Proof.CStep.Enter.allocs (P := fun a m => ActIn (srcL ps) a ∧ ObjPos m)
      (fun hal ⟨ha, hpm⟩ => ⟨ha.allocLocals hal, objPos_allocLocals hal (hO.locals ha) hpm⟩) hen
      ⟨hinv.acts.1, hp _ rfl⟩).2
  | switchV _ hen =>
    cases hm'
    exact (Proof.CStep.Enter.allocs (P := fun a m => ActIn (srcL ps) a ∧ ObjPos m)
      (fun hal ⟨ha, hpm⟩ => ⟨ha.allocLocals hal, objPos_allocLocals hal (hO.locals ha) hpm⟩) hen
      ⟨hinv.acts.1, hp _ rfl⟩).2
  | stmtExprS _ _ hal => cases hm'; exact objPos_allocLocals hal (hO.locals hinv.acts.1) (hp _ rfl)
  | stmtExprVal | stmtExprLoc | stmtExprVoid | gotoInLeave => cases hm'; exact objPos_freeAll _ (hp _ rfl)
  | gotoInS _ _ _ hen =>
    cases hm'
    exact (Proof.CStep.Enter.allocs (P := fun a m => ActIn (srcL ps) a ∧ ObjPos m)
      (fun hal ⟨ha, hpm⟩ => ⟨ha.allocLocals hal, objPos_allocLocals hal (hO.locals ha) hpm⟩) hen
      ⟨hinv.acts.1, hp _ rfl⟩).2
  | tmpsEnd => cases hm'; exact objPos_freeAll _ (hp _ rfl)
  | retInternalMem _ _ _ _ _ _ hst _ => cases hm'; exact objPos_freeAll _ (objPos_storeAgg hst (hp _ rfl))
  | retInternalMemMissing => cases hm'; exact objPos_freeAll _ (hp _ rfl)
  -- Inline assembly: the units the invariant holds of have no `asm` (`Typed`).
  | asmEnter | asmS0 | asmRet | asmStep =>
    have hs := hinv.sinv
    first
      | (simp [Progress.SInvAt, Progress.GoodSAt, VerifiedCC.Frontend.Typed.stmt] at hs; done)
      | (simp [Progress.SInvAt, Progress.GoodCAt, Progress.RetMemAt] at hs; done)
      | (simp [Progress.SInvAt, Progress.MemOKAt, Progress.FrameOKAt] at hs; done)
  | _ => first | (cases hm'; done) | (cases hm'; exact hp _ rfl) | (split at hm' <;> (cases hm'; exact hp _ rfl))

/-- **The invariants along every C step**, at `mem` (`InvAt.step`, with
`objPos_step`). -/
theorem InvAt.cstep {am mem : Bool} {fl : Bool} (hU : Progress.UnitsAt ⟨fl, vo, false, am, mem⟩ (srcL ps)) (hO : ObjsPos ps)
    (hV : ObjsVolOK ps) {s s' : C.State} {l} (h : C.Step (srcL ps) E log s l s') (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps s) :
    InvAt ⟨fl, vo, false, am, mem⟩ ps s' :=
  InvAt.step hU hV h hinv (objPos_step hO h hinv)

/-- The invariants along executions of `C.openLTS`. -/
theorem InvAt.star {am mem : Bool} {fl : Bool} (hU : Progress.UnitsAt ⟨fl, vo, false, am, mem⟩ (srcL ps)) (hO : ObjsPos ps)
    (hV : ObjsVolOK ps) {s s' : C.State × List C.Event} {tr}
    (h : Star (C.openLTS (srcL ps) E) s tr s') (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps s.1) : InvAt ⟨fl, vo, false, am, mem⟩ ps s'.1 := by
  induction h with
  | refl => exact hinv
  | step hs _ ih => exact ih (InvAt.cstep hU hO hV hs.1 hinv)

end VerifiedCC.Proof.Lower
