/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprFacts
import VerifiedCC.Proof.Lower.DesigMem

/-!
# The invariants of the overall relation, along every C step

`InvAt fl ps s` (`Rel.lean`) is the C semantics' progress invariant
(`Progress.SInvAt fl`, preserved by every step: `SInvAt.step`) and the positive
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

theorem objPos_bindExt {m : Mem} (hp : ObjPos m) (sym h t knr) : ObjPos (m.bindExt sym h t knr) := hp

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
  rcases loadV_cases h with ⟨h, -⟩ | ⟨_, _, _, _, rfl, hl, hb, -, hu, rfl, -⟩
  · exact objPos_load h hp
  · obtain ⟨-, hb₀⟩ := pick_mem hl hb hu
    exact objPos_setBytes (objPos_load hl hp) hb₀ _ _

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

/-- **The redex steps** keep live objects of positive size. -/
theorem objPos_red {X : Ctx} {r r' : RExpr} {m m' : Mem} (h : Red X r m r' m') (hp : ObjPos m) : ObjPos m' := by
  induction h with
  | defer _ _ _ _ _ _ hb₂ _ ih => exact objPos_setBytes (ih hp) hb₂ _ _
  | pendFire hb _ => exact objPos_setBytes hp hb _ _
  | compoundHeld _ _ _ hb _ ih => exact ih (objPos_setBytes hp hb _ _)
  | vmCompoundHeld _ _ hb _ ih => exact ih (objPos_setBytes hp hb _ _)
  | load _ _ hl => exact objPos_loadV hl hp
  | conv hc => exact objPos_conv hc hp
  | convEnumFlt _ _ hc => exact objPos_conv hc hp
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
  | ptrCompound _ _ _ hl _ hs _ => exact objPos_store hs (objPos_commitAdd (objPos_load hl hp) _ _)
  | incDec _ _ _ _ _ hl _ hs _ => exact objPos_store hs (objPos_loadV hl hp)
  | ptrIncDec _ _ hl _ hs _ => exact objPos_store hs (objPos_commitAdd (objPos_load hl hp) _ _)
  | vmPtrCompound _ _ _ hl _ hs _ => exact objPos_store hs (objPos_commitAdd (objPos_load hl hp) _ _)
  | vmPtrIncDec _ _ hl _ hs _ => exact objPos_store hs (objPos_commitAdd (objPos_load hl hp) _ _)
  | vlaBoundL _ _ _ _ _ _ hi => exact objPos_initialise hi hp
  | litStartAgg _ _ _ _ _ _ hb => exact objPos_setBytes hp hb _ _
  | litZero _ _ _ _ _ _ hb => exact objPos_setBytes hp hb _ _
  | litZeroAgg _ _ _ _ _ _ hb => exact objPos_setBytes hp hb _ _
  | litString _ _ _ _ _ _ _ _ _ hb => exact objPos_setBytes hp hb _ _
  | litStore _ _ _ _ _ _ hi => exact objPos_initialise hi hp
  | litStoreBF _ _ _ _ _ _ hw => exact objPos_bfWrite hw hp
  | litBFIndet _ _ _ _ _ _ _ hw => exact objPos_bfWrite hw hp
  | litZeroBF _ _ _ _ _ hw => exact objPos_bfWrite hw hp
  | vaStart => exact objPos_of_blocks rfl (objPos_setAt (objPos_commit hp _ _) _ _ _)
  | vaEnd => exact objPos_of_blocks rfl (objPos_setAt (objPos_commit hp _ _) _ _ _)
  | vaCopy _ hg => exact objPos_of_blocks rfl (objPos_setAt (objPos_commit (objPos_vaListGet hg hp) _ _) _ _ _)
  | vaArgReg _ _ hg _ _ hl => exact objPos_setAt (objPos_load hl (objPos_commitAdd (objPos_vaListGet hg hp) _ _)) _ _ _
  | vaArgOvf _ _ hg _ _ _ _ _ hl => exact objPos_setAt (objPos_load hl (objPos_commit (objPos_vaListGet hg hp) _ _)) _ _ _
  | vaArgSse _ _ hg _ _ hl => exact objPos_setAt (objPos_load hl (objPos_commitAdd (objPos_vaListGetFp hg hp) _ _)) _ _ _
  | vaArgSseOvf _ _ hg _ _ hl => exact objPos_setAt (objPos_load hl (objPos_commit (objPos_vaListGetFp hg hp) _ _)) _ _ _
  | fcompound _ _ _ hl hc₁ _ _ hc₂ hs _ =>
    exact objPos_store hs (objPos_conv hc₂ (objPos_conv hc₁ (objPos_loadV hl hp)))
  | fincDec _ _ _ hl _ hs _ => exact objPos_store hs (objPos_load hl hp)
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
    (hpos : ∀ x lv, a.localVar x = some lv → ∀ n, objSize L.target (L.comps a.unit) lv.type.ty = some n → 0 < n)
    (hp : ObjPos m) :
    ObjPos m' := by
  induction h with
  | nil => exact hp
  | cons hlv hsz _ _ ih => exact ih hpos (objPos_alloc (rl := regLikeIn _ _) hp (hpos _ _ hlv _ hsz))

end

theorem ObjsPos.locals {ps : List Program} [Profiles ps] (h : ObjsPos ps) {a : C.Act} (ha : ActIn (srcL ps) a) :
    ∀ x lv, a.localVar x = some lv → ∀ n, C.objSize Target.x86_64_linux ((srcL ps).comps a.unit) lv.type.ty = some n →
      0 < n := by
  intro x lv hlv
  obtain ⟨sym, hd⟩ := ha
  exact h _ _ _ _ hd lv (List.mem_of_find?_eq_some hlv)

theorem ObjsPos.params {ps : List Program} [Profiles ps] (h : ObjsPos ps) {u sym d body} (hd : (srcL ps).funDefIn u sym = some (d, body)) :
    ∀ p ∈ body.params.toList, ∀ n, C.sizeOf Target.x86_64_linux p.var.type.ty = some n → 0 < n :=
  fun p hp n hn => h _ _ _ _ hd p.var (List.mem_append_left _ (List.mem_map_of_mem hp)) n (objSize_of_sizeOf hn)

variable {ps : List Program} [Profiles ps] {E : C.EnvSpec} {log : List C.Event}

/-- **Every step of the C semantics keeps live objects of positive
size**, given the objects of the units' definitions positive sizes. -/
theorem objPos_step (hO : ObjsPos ps)
    (hnv : ∀ {u sym d body}, (srcL ps).funDefIn u sym = some (d, body) → d.type.variadic = false)
    {s s' : C.State} {l} (h : C.Step (srcL ps) E log s l s') {fl : Bool} (hinv : InvAt fl ps s) :
    ∀ m, memOf s' = some m → ObjPos m := by
  have hp : ∀ m, memOf s = some m → ObjPos m := hinv.pos
  intro m' hm'
  cases h with
  | nullEnd => cases hm'; exact objPos_freeAll _ (hp _ rfl)
  | block hal => cases hm'; exact objPos_allocLocals hal (hO.locals hinv.acts.1) (hp _ rfl)
  | initZero _ _ _ hb => cases hm'; exact objPos_setBytes (hp _ rfl) hb _ _
  | initString _ _ _ _ _ _ _ hb => cases hm'; exact objPos_setBytes (hp _ rfl) hb _ _
  | initZeroBF _ _ hw => cases hm'; exact objPos_bfWrite hw (hp _ rfl)
  | initBFV _ _ hw => cases hm'; exact objPos_bfWrite hw (hp _ rfl)
  | initBFIndet _ _ _ hw => cases hm'; exact objPos_bfWrite hw (hp _ rfl)
  | initZeroVol _ _ _ _ hb _ _ _ hr => cases hm'; exact objPos_reveal hr (objPos_setBytes (hp _ rfl) hb _ _)
  | initAgg _ _ _ _ _ hb => cases hm'; exact objPos_setBytes (hp _ rfl) hb _ _
  | breakS => cases hm'; exact objPos_freeAll _ (hp _ rfl)
  | continueS => cases hm'; exact objPos_freeAll _ (hp _ rfl)
  | exprStep _ _ hr => cases hm'; exact objPos_red hr (hp _ rfl)
  | vol _ hpl hv =>
    -- No volatile access in the slice (`GR.not_volStep`).
    obtain ⟨-, -, P, B, -, he | ⟨-, E₀, body, hp, -⟩, -⟩ := hinv.sinv
    · exact ((Progress.plug_GR hpl he).1.not_volStep hv).elim
    · exact ((sePre_pos hp hpl).no_vol hv).elim
  | volRMW _ hpl hv =>
    -- Nor a volatile read-modify-write (`GR.not_volRMW`).
    obtain ⟨-, -, P, B, -, he | ⟨-, E₀, body, hp, -⟩, -⟩ := hinv.sinv
    · exact ((Progress.plug_GR hpl.plug he).1.not_volRMW hv).elim
    · exact ((sePre_pos hp hpl.plug).no_volRMW hv).elim
  | atomic _ hpl _ ha =>
    -- No atomic operation in the slice (`GR.not_atomicStep`).
    obtain ⟨-, -, P, B, -, he | ⟨-, E₀, body, hp, -⟩, -⟩ := hinv.sinv
    · exact ((Progress.plug_GR hpl.plug.choose_spec.1 he).1.not_atomicStep ha).elim
    · exact ((sePre_pos hp hpl.plug.choose_spec.1).no_atomic ha).elim
  | atomicVol _ hpl hv =>
    obtain ⟨-, -, P, B, -, he | ⟨-, E₀, body, hp, -⟩, -⟩ := hinv.sinv
    · exact ((Progress.plug_GR hpl.plug.choose_spec.1 he).1.not_atomicVolStep hv).elim
    · exact ((sePre_pos hp hpl.plug.choose_spec.1).no_atomicVol hv).elim
  | call _ hc =>
    cases hc with
    | internal _ _ _ _ _ _ _ hdef _ _ _ _ _ hb | internalVol _ _ _ _ _ _ _ hdef _ _ _ _ _ hb =>
      cases hm'; exact objPos_bindParams hb (hO.params hdef) (hp _ rfl)
    | internalVa _ _ _ _ _ _ _ hdef hv => rw [hnv hdef] at hv; cases hv
    | external _ _ _ _ _ _ _ _ _ _ _ ht _ hx =>
      cases hm'; exact objPos_bindExt (objPos_exposeClosure hx (objPos_toAbiList ht (hp _ rfl))) _ _ _ _
  | initV _ _ hi => cases hm'; exact objPos_initialise hi (hp _ rfl)
  | initNullptr _ _ _ hi => cases hm'; exact objPos_initialise hi (hp _ rfl)
  | initIndet _ _ _ hb => cases hm'; exact objPos_setBytes (hp _ rfl) hb _ _
  | initAggV _ _ _ _ _ hi => cases hm'; exact objPos_initAgg hi (hp _ rfl)
  | initVol _ hv =>
    -- No volatile object in the slice (`GoodC`).
    obtain ⟨_, _, _, _, _, _, _, _, hc, _⟩ := hinv.sinv
    rw [hc.2] at hv; cases hv
  | retInternal => cases hm'; exact objPos_freeAll _ (hp _ rfl)
  | retOutMem _ h | retOutMemMissing _ h => exact nomatch hinv.1.2.2.2.symm.trans h
  | retOut _ _ hr hx => cases hm'; exact objPos_recordRet (objPos_exposeClosure hx (objPos_freeAll _ (objPos_toAbiRet hr (hp _ rfl))))
  | extRet _ hops hv _ => cases hm'; exact objPos_ofAbiRet hv (objPos_envOps hops (hp _ rfl))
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
  | vlaBoundV | vlaAllocV =>
    obtain ⟨-, -, P, B, -, -, -, -, hc, -⟩ := hinv.sinv
    exact hc.elim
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
  -- Inline assembly: the units the invariant holds of have no `asm` (`Typed`).
  | asmEnter | asmS0 | asmRet | asmStep =>
    have hs := hinv.sinv
    first
      | (simp [Progress.SInvAt, Progress.GoodSAt, VerifiedCC.Frontend.Typed.stmt] at hs; done)
      | (simp [Progress.SInvAt, Progress.GoodCAt] at hs; done)
      | (simp [Progress.SInvAt, Progress.MemOKAt, Progress.FrameOKAt] at hs; done)
  | _ => first | (cases hm'; done) | (cases hm'; exact hp _ rfl) | (split at hm' <;> (cases hm'; exact hp _ rfl))

theorem ObjsNoVol.locals {ps : List Program} [Profiles ps] (h : ObjsNoVol ps) {a : C.Act} (ha : ActIn (srcL ps) a) :
    ∀ x lv, a.localVar x = some lv → C.TyNoVol ((srcL ps).comps a.unit) lv.type := by
  intro x lv hlv
  obtain ⟨sym, hd⟩ := ha
  exact h _ _ _ _ hd lv (List.mem_of_find?_eq_some hlv)

theorem ObjsNoVol.params {ps : List Program} [Profiles ps] (h : ObjsNoVol ps) {u sym d body}
    (hd : (srcL ps).funDefIn u sym = some (d, body)) :
    ∀ p ∈ body.params.toList, C.TyNoVol ((srcL ps).comps u) p.var.type :=
  fun p hp => h _ _ _ _ hd p.var (List.mem_append_left _ (List.mem_map_of_mem hp))

/-- **Every step of the C semantics keeps every block free of volatile
bits** (`NoVolMem`), given declared types with none for the objects of
the units' definitions (`ObjsNoVol`): the other operations keep each
block's declared type and size, or allocate blocks with none. Its scope:
a state of the full invariant (`InvAt`: `acts` identifies each
activation's function and body with a linked definition, whose
declaration allocation uses; `novol` gives the incoming memory; `sinv`
excludes cases such as an atomic redex), and definitions that are not
variadic (`hnv`, which `InvAt.cstep` derives) (`noVolMem_red`, `noVolMem_envOps`, …). -/
theorem noVolMem_step (hV : ObjsNoVol ps)
    (hnv : ∀ {u sym d body}, (srcL ps).funDefIn u sym = some (d, body) → d.type.variadic = false)
    {s s' : C.State} {l} (h : C.Step (srcL ps) E log s l s') {fl : Bool} (hinv : InvAt fl ps s) :
    ∀ m, memOf s' = some m → NoVolMem m := by
  have hp : ∀ m, memOf s = some m → NoVolMem m := hinv.novol
  intro m' hm'
  cases h with
  | nullEnd => cases hm'; exact noVolMem_freeAll _ (hp _ rfl)
  | block hal => cases hm'; exact noVolMem_allocLocals hal (hV.locals hinv.acts.1) (hp _ rfl)
  | initZero _ _ _ hb => cases hm'; exact noVolMem_setBytes (hp _ rfl) hb _ _
  | initString _ _ _ _ _ _ _ hb => cases hm'; exact noVolMem_setBytes (hp _ rfl) hb _ _
  | initZeroBF _ _ hw => cases hm'; exact noVolMem_bfWrite hw (hp _ rfl)
  | initBFV _ _ hw => cases hm'; exact noVolMem_bfWrite hw (hp _ rfl)
  | initBFIndet _ _ _ hw => cases hm'; exact noVolMem_bfWrite hw (hp _ rfl)
  | initZeroVol _ _ _ _ hb _ _ _ hr => cases hm'; exact noVolMem_reveal hr (noVolMem_setBytes (hp _ rfl) hb _ _)
  | initAgg _ _ _ _ _ hb => cases hm'; exact noVolMem_setBytes (hp _ rfl) hb _ _
  | breakS => cases hm'; exact noVolMem_freeAll _ (hp _ rfl)
  | continueS => cases hm'; exact noVolMem_freeAll _ (hp _ rfl)
  | exprStep _ _ hr => cases hm'; exact noVolMem_red hr (hp _ rfl)
  | vol _ hpl hv =>
    obtain ⟨-, -, P, B, -, he | ⟨-, E₀, body, hp, -⟩, -⟩ := hinv.sinv
    · exact ((Progress.plug_GR hpl he).1.not_volStep hv).elim
    · exact ((sePre_pos hp hpl).no_vol hv).elim
  | volRMW _ hpl hv =>
    obtain ⟨-, -, P, B, -, he | ⟨-, E₀, body, hp, -⟩, -⟩ := hinv.sinv
    · exact ((Progress.plug_GR hpl.plug he).1.not_volRMW hv).elim
    · exact ((sePre_pos hp hpl.plug).no_volRMW hv).elim
  | atomic _ hpl _ ha =>
    obtain ⟨-, -, P, B, -, he | ⟨-, E₀, body, hp, -⟩, -⟩ := hinv.sinv
    · exact ((Progress.plug_GR hpl.plug.choose_spec.1 he).1.not_atomicStep ha).elim
    · exact ((sePre_pos hp hpl.plug.choose_spec.1).no_atomic ha).elim
  | atomicVol _ hpl hv =>
    obtain ⟨-, -, P, B, -, he | ⟨-, E₀, body, hp, -⟩, -⟩ := hinv.sinv
    · exact ((Progress.plug_GR hpl.plug.choose_spec.1 he).1.not_atomicVolStep hv).elim
    · exact ((sePre_pos hp hpl.plug.choose_spec.1).no_atomicVol hv).elim
  | call _ hc =>
    cases hc with
    | internal _ _ _ _ _ _ _ hdef _ _ _ _ _ hb | internalVol _ _ _ _ _ _ _ hdef _ _ _ _ _ hb =>
      cases hm'; exact noVolMem_bindParams hb (hV.params hdef) (hp _ rfl)
    | internalVa _ _ _ _ _ _ _ hdef hv => rw [hnv hdef] at hv; cases hv
    | external _ _ _ _ _ _ _ _ _ _ _ ht _ hx =>
      cases hm'; have h₁ := noVolMem_exposeClosure hx (noVolMem_toAbiList ht (hp _ rfl)); exact h₁
  | initV _ _ hi => cases hm'; exact noVolMem_initialise hi (hp _ rfl)
  | initNullptr _ _ _ hi => cases hm'; exact noVolMem_initialise hi (hp _ rfl)
  | initIndet _ _ _ hb => cases hm'; exact noVolMem_setBytes (hp _ rfl) hb _ _
  | initAggV _ _ _ _ _ hi => cases hm'; exact noVolMem_initAgg hi (hp _ rfl)
  | initVol _ hv =>
    obtain ⟨_, _, _, _, _, _, _, _, hc, _⟩ := hinv.sinv
    rw [hc.2] at hv; cases hv
  | retInternal => cases hm'; exact noVolMem_freeAll _ (hp _ rfl)
  | retOutMem _ h | retOutMemMissing _ h => exact nomatch hinv.1.2.2.2.symm.trans h
  | retOut _ _ hr hx =>
    cases hm'; have h₁ := noVolMem_exposeClosure hx (noVolMem_freeAll _ (noVolMem_toAbiRet hr (hp _ rfl))); exact h₁
  | extRet _ hops hv _ => cases hm'; exact noVolMem_ofAbiRet hv (noVolMem_envOps hops (hp _ rfl))
  | callIn _ ht _ hops hv _ hb | callInVol _ ht _ hops hv _ hb =>
    obtain ⟨_, _, _, _, _, _, _, _, hdef, _⟩ := ht
    cases hm'; exact noVolMem_bindParams hb (hV.params hdef) (noVolMem_inArgs hv (noVolMem_envOps hops (hp _ rfl)))
  | envStep _ hops => cases hm'; exact noVolMem_envOps hops (hp _ rfl)
  | emitCons | emitNil => exact hp _ hm'
  | gotoLeave => cases hm'; exact noVolMem_freeAll _ (hp _ rfl)
  | vlaFreeS =>
    obtain ⟨-, -, P, B, -, hg, -⟩ := hinv.sinv
    simp [Progress.GoodSAt, Frontend.Typed.stmt] at hg
  | vlaBoundV | vlaAllocV =>
    obtain ⟨-, -, P, B, -, -, -, -, hc, -⟩ := hinv.sinv
    exact hc.elim
  | alloca _ hb _ hpl =>
    obtain ⟨-, -, P, B, -, he | ⟨-, E₀, body, hp, -⟩, -⟩ := hinv.sinv
    · exact (Progress.not_GR_alloca hb (Progress.plugRet_GR hpl he).1).elim
    · exact absurd rfl (plugRet_pos (fun h => sePre_pos hp h) hpl).not_builtinOp
  | gotoS _ _ _ hen =>
    cases hm'
    exact (Proof.CStep.Enter.allocs (P := fun a m => ActIn (srcL ps) a ∧ NoVolMem m)
      (fun hal ⟨ha, hpm⟩ => ⟨ha.allocLocals hal, noVolMem_allocLocals hal (hV.locals ha) hpm⟩) hen
      ⟨hinv.acts.1, hp _ rfl⟩).2
  | switchV _ hen =>
    cases hm'
    exact (Proof.CStep.Enter.allocs (P := fun a m => ActIn (srcL ps) a ∧ NoVolMem m)
      (fun hal ⟨ha, hpm⟩ => ⟨ha.allocLocals hal, noVolMem_allocLocals hal (hV.locals ha) hpm⟩) hen
      ⟨hinv.acts.1, hp _ rfl⟩).2
  | stmtExprS _ _ hal => cases hm'; exact noVolMem_allocLocals hal (hV.locals hinv.acts.1) (hp _ rfl)
  | stmtExprVal | stmtExprLoc | stmtExprVoid | gotoInLeave => cases hm'; exact noVolMem_freeAll _ (hp _ rfl)
  | gotoInS _ _ _ hen =>
    cases hm'
    exact (Proof.CStep.Enter.allocs (P := fun a m => ActIn (srcL ps) a ∧ NoVolMem m)
      (fun hal ⟨ha, hpm⟩ => ⟨ha.allocLocals hal, noVolMem_allocLocals hal (hV.locals ha) hpm⟩) hen
      ⟨hinv.acts.1, hp _ rfl⟩).2
  | asmEnter | asmS0 | asmRet | asmStep =>
    have hs := hinv.sinv
    first
      | (simp [Progress.SInvAt, Progress.GoodSAt, VerifiedCC.Frontend.Typed.stmt] at hs; done)
      | (simp [Progress.SInvAt, Progress.GoodCAt] at hs; done)
      | (simp [Progress.SInvAt, Progress.MemOKAt, Progress.FrameOKAt] at hs; done)
  | _ => first | (cases hm'; done) | (cases hm'; exact hp _ rfl) | (split at hm' <;> (cases hm'; exact hp _ rfl))

/-- A call in's arguments keep the memory invariant. -/
theorem inArgs_pres {L : C.Linked} {m m' : C.Mem} {u d body args vs dest} (h : C.InArgs L m u d body args m' vs dest) :
    CStep.Pres m m' := by
  cases h with
  | scalar _ h => exact CStep.ofAbiList_pres h
  | mem _ ha _ _ _ _ _ _ h => exact (CStep.ofAbi_pres ha).trans (CStep.ofAbiList_pres h)

/-- The memory invariant of a state's memory, from the progress invariant. -/
theorem minv_of_sinv {fl : Bool} {L : C.Linked} : ∀ {s : C.State} {m : C.Mem}, Progress.SInvAt fl L s → memOf s = some m → C.MInv m
  | .stmt .., _, h, hm | .expr .., _, h, hm | .ret .., _, h, hm => by cases hm; exact h.1.1
  | .wait .., _, h, hm => by cases hm; exact h.1
  | .emit _ s, _, h, hm => minv_of_sinv (s := s) h hm
  | .wrong, _, _, hm | .envWrong, _, _, hm | .halted, _, _, hm | .trapped, _, _, hm => by cases hm

/-- **Every step of the C semantics grows the memory by blocks with no
volatile bit** (`TyGrow`, `NVBack`, DesigMem.lean), as `noVolMem_step`:
the other operations keep each block's declared type and size. -/
theorem memGrow_step (hV : ObjsNoVol ps)
    (hnv : ∀ {u sym d body}, (srcL ps).funDefIn u sym = some (d, body) → d.type.variadic = false)
    {s s' : C.State} {l} (h : C.Step (srcL ps) E log s l s') {fl : Bool} (hinv : InvAt fl ps s) :
    ∀ m', memOf s' = some m' → ∃ m, memOf s = some m ∧ TyGrow m m' ∧ NVBack m m' := by
  have hw : ∀ m, memOf s = some m → C.MInv m := fun _ hm => minv_of_sinv hinv.sinv hm
  have kp : ∀ {m m'}, memOf s = some m → TyKeep m m' → ∃ m, memOf s = some m ∧ TyGrow m m' ∧ NVBack m m' :=
    fun hm hk => ⟨_, hm, hk.grow, hk.nvBack⟩
  intro m' hm'
  cases h with
  | nullEnd => cases hm'; exact kp rfl (TyKeep.freeAll _ _)
  | block hal =>
    cases hm'; obtain ⟨h₁, h₂, -⟩ := allocLocals_grow hal (hV.locals hinv.acts.1) (hw _ rfl); exact ⟨_, rfl, h₁, h₂⟩
  | initZero _ _ _ hb => cases hm'; exact kp rfl (TyKeep.setBytes hb _ _)
  | initString _ _ _ _ _ _ _ hb => cases hm'; exact kp rfl (TyKeep.setBytes hb _ _)
  | initZeroBF _ _ hw' => cases hm'; exact kp rfl (TyKeep.bfWrite hw')
  | initBFV _ _ hw' => cases hm'; exact kp rfl (TyKeep.bfWrite hw')
  | initBFIndet _ _ _ hw' => cases hm'; exact kp rfl (TyKeep.bfWrite hw')
  | initZeroVol _ _ _ _ hb _ _ _ hr => cases hm'; exact kp rfl ((TyKeep.setBytes hb _ _).trans (TyKeep.reveal hr))
  | initAgg _ _ _ _ _ hb => cases hm'; exact kp rfl (TyKeep.setBytes hb _ _)
  | breakS => cases hm'; exact kp rfl (TyKeep.freeAll _ _)
  | continueS => cases hm'; exact kp rfl (TyKeep.freeAll _ _)
  | exprStep _ _ hr => cases hm'; exact kp rfl (TyKeep.red hr)
  | vol _ hpl hv =>
    obtain ⟨-, -, P, B, -, he | ⟨-, E₀, body, hp, -⟩, -⟩ := hinv.sinv
    · exact ((Progress.plug_GR hpl he).1.not_volStep hv).elim
    · exact ((sePre_pos hp hpl).no_vol hv).elim
  | volRMW _ hpl hv =>
    obtain ⟨-, -, P, B, -, he | ⟨-, E₀, body, hp, -⟩, -⟩ := hinv.sinv
    · exact ((Progress.plug_GR hpl.plug he).1.not_volRMW hv).elim
    · exact ((sePre_pos hp hpl.plug).no_volRMW hv).elim
  | atomic _ hpl _ ha =>
    obtain ⟨-, -, P, B, -, he | ⟨-, E₀, body, hp, -⟩, -⟩ := hinv.sinv
    · exact ((Progress.plug_GR hpl.plug.choose_spec.1 he).1.not_atomicStep ha).elim
    · exact ((sePre_pos hp hpl.plug.choose_spec.1).no_atomic ha).elim
  | atomicVol _ hpl hv =>
    obtain ⟨-, -, P, B, -, he | ⟨-, E₀, body, hp, -⟩, -⟩ := hinv.sinv
    · exact ((Progress.plug_GR hpl.plug.choose_spec.1 he).1.not_atomicVolStep hv).elim
    · exact ((sePre_pos hp hpl.plug.choose_spec.1).no_atomicVol hv).elim
  | call _ hc =>
    cases hc with
    | internal _ _ _ _ _ _ _ hdef _ _ _ _ _ hb | internalVol _ _ _ _ _ _ _ hdef _ _ _ _ _ hb =>
      cases hm'; obtain ⟨h₁, h₂, -⟩ := bindParams_grow hb (hV.params hdef) (hw _ rfl); exact ⟨_, rfl, h₁, h₂⟩
    | internalVa _ _ _ _ _ _ _ hdef hv => rw [hnv hdef] at hv; cases hv
    | external _ _ _ _ _ _ _ _ _ _ _ ht _ hx =>
      cases hm'; exact kp rfl (((TyKeep.toAbiList ht).trans (TyKeep.exposeClosure hx)).trans (TyKeep.of_blocks rfl))
  | initV _ _ hi => cases hm'; exact kp rfl (TyKeep.initialise hi)
  | initNullptr _ _ _ hi => cases hm'; exact kp rfl (TyKeep.initialise hi)
  | initIndet _ _ _ hb => cases hm'; exact kp rfl (TyKeep.setBytes hb _ _)
  | initAggV _ _ _ _ _ hi => cases hm'; exact kp rfl (TyKeep.initAgg hi)
  | initVol _ hv =>
    obtain ⟨_, _, _, _, _, _, _, _, hc, _⟩ := hinv.sinv
    rw [hc.2] at hv; cases hv
  | retInternal => cases hm'; exact kp rfl (TyKeep.freeAll _ _)
  | retOutMem _ h | retOutMemMissing _ h => exact nomatch hinv.1.2.2.2.symm.trans h
  | retOut _ _ hr hx =>
    cases hm'; exact kp rfl ((((TyKeep.toAbiRet hr).trans (TyKeep.freeAll _ _)).trans (TyKeep.exposeClosure hx)).trans (TyKeep.of_blocks rfl))
  | extRet _ hops hv _ =>
    cases hm'
    obtain ⟨h₁, h₂⟩ := envOps_grow hops (hw _ rfl)
    exact ⟨_, rfl, h₁.trans (TyKeep.ofAbiRet hv).grow, h₂.trans (TyKeep.ofAbiRet hv).nvBack⟩
  | callIn _ ht _ hops hv _ hb | callInVol _ ht _ hops hv _ hb =>
    obtain ⟨_, _, _, _, _, _, _, _, hdef, _⟩ := ht
    cases hm'
    obtain ⟨h₁, h₂⟩ := envOps_grow hops (hw _ rfl)
    have hk := TyKeep.inArgs hv
    obtain ⟨h₃, h₄, -⟩ := bindParams_grow hb (hV.params hdef)
      (inArgs_pres hv ((envOps_pres hops) (hw _ rfl)).1).1
    exact ⟨_, rfl, (h₁.trans hk.grow).trans h₃, (h₂.trans hk.nvBack).trans h₄⟩
  | envStep _ hops => cases hm'; obtain ⟨h₁, h₂⟩ := envOps_grow hops (hw _ rfl); exact ⟨_, rfl, h₁, h₂⟩
  | emitCons | emitNil => exact kp hm' (TyKeep.refl _)
  | gotoLeave => cases hm'; exact kp rfl (TyKeep.freeAll _ _)
  | vlaFreeS =>
    obtain ⟨-, -, P, B, -, hg, -⟩ := hinv.sinv
    simp [Progress.GoodSAt, Frontend.Typed.stmt] at hg
  | vlaBoundV | vlaAllocV =>
    obtain ⟨-, -, P, B, -, -, -, -, hc, -⟩ := hinv.sinv
    exact hc.elim
  | alloca _ hb _ hpl =>
    obtain ⟨-, -, P, B, -, he | ⟨-, E₀, body, hp, -⟩, -⟩ := hinv.sinv
    · exact (Progress.not_GR_alloca hb (Progress.plugRet_GR hpl he).1).elim
    · exact absurd rfl (plugRet_pos (fun h => sePre_pos hp h) hpl).not_builtinOp
  | gotoS _ _ _ hen | switchV _ hen | gotoInS _ _ _ hen =>
    cases hm'
    obtain ⟨h₁, h₂, -⟩ := enter_grow hen (hV.locals hinv.acts.1) (hw _ rfl)
    exact ⟨_, rfl, h₁, h₂⟩
  | stmtExprS _ _ hal =>
    cases hm'; obtain ⟨h₁, h₂, -⟩ := allocLocals_grow hal (hV.locals hinv.acts.1) (hw _ rfl); exact ⟨_, rfl, h₁, h₂⟩
  | stmtExprVal | stmtExprLoc | stmtExprVoid | gotoInLeave => cases hm'; exact kp rfl (TyKeep.freeAll _ _)
  | asmEnter | asmS0 | asmRet | asmStep =>
    have hs := hinv.sinv
    first
      | (simp [Progress.SInvAt, Progress.GoodSAt, VerifiedCC.Frontend.Typed.stmt] at hs; done)
      | (simp [Progress.SInvAt, Progress.GoodCAt] at hs; done)
      | (simp [Progress.SInvAt, Progress.MemOKAt, Progress.FrameOKAt] at hs; done)
  | _ => first | (cases hm'; done) | (cases hm'; exact kp rfl (TyKeep.refl _)) |
    (split at hm' <;> (cases hm'; exact kp rfl (TyKeep.refl _)))

/-- **D1 along every C step.** -/
theorem volDeclOK_step (hV : ObjsNoVol ps) (hnv : ∀ {u sym d body}, (srcL ps).funDefIn u sym = some (d, body) → d.type.variadic = false)
    {s s' : C.State} {l} (h : C.Step (srcL ps) E log s l s') {fl : Bool} (hinv : InvAt fl ps s)
    (hd : ∀ m, memOf s = some m → VolDeclOK m) : ∀ m, memOf s' = some m → VolDeclOK m := fun _ hm' => by
  obtain ⟨m, hm, -, hk⟩ := memGrow_step hV hnv h hinv _ hm'
  exact (hd m hm).back hk

/-- **The symbols' blocks' types along every C step.** -/
theorem globalTys_step (hV : ObjsNoVol ps) (hnv : ∀ {u sym d body}, (srcL ps).funDefIn u sym = some (d, body) → d.type.variadic = false)
    {s s' : C.State} {l} (h : C.Step (srcL ps) E log s l s') {fl : Bool} (hinv : InvAt fl ps s)
    (hg : ∀ m, memOf s = some m → GlobalTys (srcL ps) m) : ∀ m, memOf s' = some m → GlobalTys (srcL ps) m := fun _ hm' => by
  obtain ⟨m, hm, hk, -⟩ := memGrow_step hV hnv h hinv _ hm'
  exact (hg m hm).grow hk

/-! ### The scopes and activations along every step (`StateLocals`) -/

/-- The blocks `StateLocals` lists of a state. -/
def stLocals : C.State → List C.BlockId
  | .stmt _ k _ stk _ | .ret _ k _ stk _ => k.scopes ++ contInits k ++ stkLocals stk
  | .expr _ c k _ stk _ => ecInits c ++ k.scopes ++ contInits k ++ stkLocals stk
  | .wait stk _ => stkLocals stk
  | .emit _ s => stLocals s
  | _ => []

/-- The activations of a state. -/
def stActs : C.State → List C.Act
  | .stmt _ _ a stk _ | .ret _ _ a stk _ | .expr _ _ _ a stk _ => a :: stk.map frameAct
  | .wait stk _ => stk.map frameAct
  | .emit _ s => stActs s
  | _ => []

/-- A block `StateLocals` covers: listed, or named by an activation. -/
def Known (s : C.State) (b : C.BlockId) : Prop := b ∈ stLocals s ∨ ∃ a ∈ stActs s, ∃ x, a.locals x = some b

set_option linter.unusedSimpArgs false in
theorem stateLocals_iff : ∀ {s : C.State},
    StateLocals s ↔ ∀ m, memOf s = some m → ∀ b, Known s b → LocalNoVol m b
  | .stmt .. | .ret .. | .expr .. | .wait .. => by
    simp only [StateLocals, memOf, Known, stLocals, stActs, LocalNoVolAt, ActNoVol, Option.some.injEq, forall_eq',
      List.mem_cons, List.mem_map, forall_eq_or_imp, forall_exists_index, and_imp]
    constructor
    · rintro ⟨h₁, h₂⟩ b (hb | ⟨a, ha, x, hx⟩)
      · exact h₁ b hb
      · first
          | (rcases ha with rfl | ⟨f, hf, rfl⟩
             · exact h₂.1 x b hx
             · exact h₂.2 f hf x b hx)
          | (obtain ⟨f, hf, rfl⟩ := ha; exact h₂ f hf x b hx)
    · intro h
      first
        | exact ⟨fun b hb => h b (.inl hb), fun x b hx => h b (.inr ⟨_, .inl rfl, x, hx⟩),
            fun f hf x b hx => h b (.inr ⟨_, .inr ⟨f, hf, rfl⟩, x, hx⟩)⟩
        | exact ⟨fun b hb => h b (.inl hb), fun f hf x b hx => h b (.inr ⟨_, ⟨f, hf, rfl⟩, x, hx⟩)⟩
  | .emit _ s => by simpa [StateLocals, memOf, Known, stLocals, stActs] using stateLocals_iff (s := s)
  | .wrong | .envWrong | .halted | .trapped => by simp [StateLocals, memOf]

/-- A step's blocks are covered: each listed block of `s'`, and each
block an activation of `s'` names, is listed in `s`, named by an
activation of `s`, or one of the blocks `new` with no volatile bit. -/
theorem known_of {s s' : C.State} {m' : C.Mem} {new : List C.BlockId} (hn : LocalNoVolAt m' new)
    (h1 : ∀ b ∈ stLocals s', b ∈ stLocals s ∨ b ∈ new ∨ ∃ a ∈ stActs s, ∃ x, a.locals x = some b)
    (h2 : ∀ a ∈ stActs s', ∀ x b, a.locals x = some b →
      (∃ a ∈ stActs s, ∃ y, a.locals y = some b) ∨ b ∈ new ∨ b ∈ stLocals s) :
    ∀ b, Known s' b → Known s b ∨ LocalNoVol m' b := by
  rintro b (hb | ⟨a, ha, x, hx⟩)
  · rcases h1 b hb with h | h | h
    · exact .inl (.inl h)
    · exact .inr (hn b h)
    · exact .inl (.inr h)
  · rcases h2 a ha x b hx with h | h | h
    · exact .inl (.inr h)
    · exact .inr (hn b h)
    · exact .inl (.inl h)

/-- The new top activation `a'` extends `a` (of `s`), and the others are
`s`'s. -/
theorem acts_ext {s s' : C.State} {a a' : C.Act} {rest : List C.Act} {new : List C.BlockId}
    (hs' : stActs s' = a' :: rest) (ha : a ∈ stActs s) (hr : ∀ a ∈ rest, a ∈ stActs s)
    (hl : ∀ x b, a'.locals x = some b → a.locals x = some b ∨ b ∈ new ∨ b ∈ stLocals s) :
    ∀ a₀ ∈ stActs s', ∀ x b, a₀.locals x = some b →
      (∃ a ∈ stActs s, ∃ y, a.locals y = some b) ∨ b ∈ new ∨ b ∈ stLocals s := by
  rw [hs']
  intro a₀ ha₀ x b hx
  rcases List.mem_cons.1 ha₀ with rfl | ha₀
  · rcases hl x b hx with h | h
    · exact .inl ⟨a, ha, x, h⟩
    · exact .inr h
  · exact .inl ⟨a₀, hr a₀ ha₀, x, hx⟩

/-- The activations of `s'` are `s`'s. -/
theorem acts_sub {s s' : C.State} {new : List C.BlockId} (h : ∀ a ∈ stActs s', a ∈ stActs s) :
    ∀ a₀ ∈ stActs s', ∀ x b, a₀.locals x = some b →
      (∃ a ∈ stActs s, ∃ y, a.locals y = some b) ∨ b ∈ new ∨ b ∈ stLocals s :=
  fun a ha x _ hx => .inl ⟨a, h a ha, x, hx⟩

/-- **The scopes and activations' blocks have no volatile bit along
every C step** (settled item 14): the memory gains no volatile bit
outside the blocks it had (`memGrow_step`, `NVBack`), and every block a
step adds to the scopes, the objects being initialised or an
activation is listed or named before it, or is one the step allocates
with no volatile bit (`allocLocals_grow`, `bindParams_grow`,
`enter_grow`). -/
theorem stateLocals_step (hV : ObjsNoVol ps)
    (hnv : ∀ {u sym d body}, (srcL ps).funDefIn u sym = some (d, body) → d.type.variadic = false)
    {s s' : C.State} {l} (h : C.Step (srcL ps) E log s l s') {fl : Bool} (hinv : InvAt fl ps s)
    (hl : StateLocals s) : StateLocals s' := by
  set_option linter.unusedSimpArgs false in
  refine stateLocals_iff.2 fun m' hm' => ?_
  obtain ⟨m, hm, -, hk⟩ := memGrow_step hV hnv h hinv _ hm'
  have hw : C.MInv m := minv_of_sinv hinv.sinv hm
  have key : ∀ b, Known s b → LocalNoVol m' b := fun b hb => (stateLocals_iff.1 hl m hm b hb).back hk
  suffices hb : ∀ b, Known s' b → Known s b ∨ LocalNoVol m' b from fun b h' => (hb b h').elim (key b) id
  cases h with
  | block hal | stmtExprS _ _ hal =>
    simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
    obtain ⟨-, -, hn, -⟩ := allocLocals_grow hal (hV.locals hinv.acts.1) hw
    refine known_of hn (fun b hb => ?_) (acts_ext rfl (List.mem_cons_self ..) (fun _ h => List.mem_cons_of_mem _ h)
      fun x b h => (allocLocals_locals hal x b h).imp_right .inl)
    simp only [stLocals, contInits, C.Cont.scopes, List.mem_append] at hb ⊢
    grind
  | breakS hb' | continueS hb' =>
    simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
    first
      | (have h₁ := breakOut_scopes hb'; have h₂ := breakOut_inits hb')
      | (have h₁ := continueAt_scopes hb'; have h₂ := continueAt_inits hb')
    refine known_of (new := []) (fun _ h => by cases h) (fun b hb => .inl ?_) (acts_sub fun a h => h)
    simp only [stLocals, List.mem_append] at hb ⊢
    rw [h₁]; grind
  | gotoLeave _ hkp _ =>
    simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
    have h₁ := goto_kept hkp
    have h₂ := congrArg (fun p => contInits p.1) hkp
    simp only [keptPart_inits, base_inits] at h₂
    refine known_of (new := []) (fun _ h => by cases h) (fun b hb => .inl ?_) (acts_sub fun a h => h)
    simp only [stLocals, List.mem_append, ← h₂, List.not_mem_nil, false_or, or_false] at hb ⊢
    grind
  | gotoInLeave hf hkp _ =>
    simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
    have h₁ := gotoIn_kept hf hkp
    have h₂ := seekIn_inits hf
    have h₃ := congrArg (fun p => contInits p.1) hkp
    simp only [keptPart_inits] at h₃
    refine known_of (new := []) (fun _ h => by cases h) (fun b hb => .inl ?_) (acts_sub fun a h => h)
    simp only [stLocals, List.mem_append, ← h₃] at hb ⊢
    grind
  | @gotoS l k a stk m fs t k₁ rest a' m' k' _ hkp _ hen =>
    simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
    have hK := goto_kept hkp
    have h₂ := congrArg (fun p => contInits p.1) hkp
    simp only [keptPart_inits, base_inits] at h₂
    have hI : ∀ b ∈ contInits k₁, b ∈ contInits k := fun b hb => by rw [← h₂] at hb; cases hb
    obtain ⟨-, -, new, hsc, hn⟩ := enter_grow hen (hV.locals hinv.acts.1) hw
    obtain ⟨hi, -, hl⟩ := enter_locals hen
    refine known_of hn (fun b hb => ?_) (acts_ext rfl (List.mem_cons_self ..) (fun _ h => List.mem_cons_of_mem _ h)
      fun x b h => ?_)
    · simp only [stLocals, List.mem_append, hsc, hi, ecInits, List.not_mem_nil, false_or] at hb ⊢
      rcases hb with (hb | hb) | hb
      · rcases hb with hb | hb
        · exact .inr (.inl hb)
        · exact .inl (by have := hK b hb; grind)
      · exact .inl (by have := hI b hb; grind)
      · exact .inl (by grind)
    · rcases hl x b h with h | h
      · exact .inl h
      · rw [hsc] at h
        rcases List.mem_append.1 h with h | h
        · exact .inr (.inl h)
        · exact .inr (.inr (by have := hK b h; simp only [stLocals, List.mem_append]; grind))
  | @gotoInS l k a stk m fs t f k₁ rest a' m' k' hf hkp _ hen =>
    simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
    have hK := gotoIn_kept hf hkp
    have h₃ := congrArg (fun p => contInits p.1) hkp
    simp only [keptPart_inits] at h₃
    have hI : ∀ b ∈ contInits k₁, b ∈ contInits k := fun b hb => seekIn_inits hf b (by rw [h₃]; exact hb)
    obtain ⟨-, -, new, hsc, hn⟩ := enter_grow hen (hV.locals hinv.acts.1) hw
    obtain ⟨hi, -, hl⟩ := enter_locals hen
    refine known_of hn (fun b hb => ?_) (acts_ext rfl (List.mem_cons_self ..) (fun _ h => List.mem_cons_of_mem _ h)
      fun x b h => ?_)
    · simp only [stLocals, List.mem_append, hsc, hi, ecInits, List.not_mem_nil, false_or] at hb ⊢
      rcases hb with (hb | hb) | hb
      · rcases hb with hb | hb
        · exact .inr (.inl hb)
        · exact .inl (by have := hK b hb; grind)
      · exact .inl (by have := hI b hb; grind)
      · exact .inl (by grind)
    · rcases hl x b h with h | h
      · exact .inl h
      · rw [hsc] at h
        rcases List.mem_append.1 h with h | h
        · exact .inr (.inl h)
        · exact .inr (.inr (by have := hK b h; simp only [stLocals, List.mem_append]; grind))
  | @switchV n fp body k a stk m fs t a' m' k' _ hen =>
    simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
    have hK : ∀ b ∈ (C.Cont.endSwitch k).scopes, b ∈ k.scopes := fun b hb => hb
    have hI : ∀ b ∈ contInits (C.Cont.endSwitch k), b ∈ contInits k := fun b hb => hb
    obtain ⟨-, -, new, hsc, hn⟩ := enter_grow hen (hV.locals hinv.acts.1) hw
    obtain ⟨hi, -, hl⟩ := enter_locals hen
    refine known_of hn (fun b hb => ?_) (acts_ext rfl (List.mem_cons_self ..) (fun _ h => List.mem_cons_of_mem _ h)
      fun x b h => ?_)
    · simp only [stLocals, List.mem_append, hsc, hi, ecInits, List.not_mem_nil, false_or] at hb ⊢
      rcases hb with (hb | hb) | hb
      · rcases hb with hb | hb
        · exact .inr (.inl hb)
        · exact .inl (by have := hK b hb; grind)
      · exact .inl (by have := hI b hb; grind)
      · exact .inl (by grind)
    · rcases hl x b h with h | h
      · exact .inl h
      · rw [hsc] at h
        rcases List.mem_append.1 h with h | h
        · exact .inr (.inl h)
        · exact .inr (.inr (by have := hK b h; simp only [stLocals, List.mem_append]; grind))
  | vlaExitS hbs _ =>
    simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
    refine known_of (new := []) (fun _ h => by cases h) (fun b hb => ?_) (acts_sub fun a h => h)
    simp only [stLocals, contInits, C.Cont.scopes, List.mem_append] at hb
    rcases hb with ((hb | hb) | hb) | hb
    · obtain ⟨x, -, hx⟩ := CStep.mapM_some_mem hbs b hb
      exact .inr (.inr ⟨_, List.mem_cons_self .., x, hx⟩)
    all_goals exact .inl (by simp only [stLocals, List.mem_append]; grind)
  | call _ hc =>
    cases hc with
    | internal _ _ _ _ _ _ _ hdef _ _ _ _ _ hb | internalVol _ _ _ _ _ _ _ hdef _ _ _ _ _ hb =>
      simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
      obtain ⟨-, -, hn⟩ := bindParams_grow hb (hV.params hdef) hw
      refine known_of hn (fun b hb' => ?_) (fun a₀ ha₀ x b hx => ?_)
      · simp only [stLocals, contInits, C.Cont.scopes, stkLocals, List.flatMap_cons, frameLocals,
          List.mem_append, List.append_nil] at hb' ⊢
        grind
      · simp only [stActs, List.map_cons, frameAct, List.mem_cons] at ha₀
        rcases ha₀ with rfl | ha₀
        · rcases bindParams_locals hb x b hx with h | h
          · simp [C.Act.start] at h
          · exact .inr (.inl h)
        · exact .inl ⟨a₀, by simpa [stActs] using ha₀, x, hx⟩
    | internalVa _ _ _ _ _ _ _ hdef hv => rw [hnv hdef] at hv; cases hv
    | external =>
      simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
      refine known_of (new := []) (fun _ h => by cases h) (fun b hb => .inl ?_) (acts_sub fun a h => ?_)
      · simp only [stLocals, stkLocals, List.flatMap_cons, frameLocals, List.mem_append] at hb ⊢
        grind
      · simp only [stActs, List.map_cons, frameAct, List.mem_cons] at h ⊢
        grind
  | callIn _ ht _ hops hv _ hb | callInVol _ ht _ hops hv _ hb =>
    obtain ⟨_, _, _, _, _, _, _, _, hdef, _⟩ := ht
    simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
    obtain ⟨-, -, hn⟩ := bindParams_grow hb (hV.params hdef) (inArgs_pres hv ((envOps_pres hops) hw).1).1
    refine known_of hn (fun b hb' => ?_) (fun a₀ ha₀ x b hx => ?_)
    · simp only [stLocals, contInits, C.Cont.scopes, recordEv_stkLocals, List.mem_append, List.append_nil] at hb' ⊢
      grind
    · simp only [stActs, recordEv_acts, List.mem_cons] at ha₀
      rcases ha₀ with rfl | ha₀
      · rcases bindParams_locals hb x b hx with h | h
        · simp [C.Act.startIn, C.Act.start] at h
        · exact .inr (.inl h)
      · exact .inl ⟨a₀, by simpa [stActs] using ha₀, x, hx⟩
  | retInternal | extRet =>
    refine known_of (new := []) (fun _ h => by cases h) (fun b hb => .inl ?_) (acts_sub fun a h => ?_)
    · simp only [stLocals, stkLocals, List.flatMap_cons, frameLocals, List.mem_append] at hb ⊢
      grind
    · simp only [stActs, List.map_cons, frameAct, List.mem_cons] at h ⊢
      first | exact .inr h | exact h
  | vlaBoundV | vlaAllocV =>
    obtain ⟨-, -, P, B, -, -, -, -, hc, -⟩ := hinv.sinv
    exact hc.elim
  | alloca _ hb _ hpl =>
    obtain ⟨-, -, P, B, -, he | ⟨-, E₀, body, hp, -⟩, -⟩ := hinv.sinv
    · exact (Progress.not_GR_alloca hb (Progress.plugRet_GR hpl he).1).elim
    · exact absurd rfl (plugRet_pos (fun h => sePre_pos hp h) hpl).not_builtinOp
  | asmEnter | asmS0 | asmRet | asmStep =>
    have hs := hinv.sinv
    first
      | (simp [Progress.SInvAt, Progress.GoodSAt, VerifiedCC.Frontend.Typed.stmt] at hs; done)
      | (simp [Progress.SInvAt, Progress.GoodCAt] at hs; done)
      | (simp [Progress.SInvAt, Progress.MemOKAt, Progress.FrameOKAt] at hs; done)
  | _ =>
    first
      | (simp [memOf] at hm'; done)
      | (intro b hb; left
         simp only [Known, stLocals, stActs, contInits, ecInits, C.Cont.scopes, recordEv_stkLocals, recordEv_acts,
           recordEvs_stkLocals, recordEvs_acts, List.mem_append, List.mem_cons] at hb ⊢
         try simp only [stkLocals, List.flatMap_cons, frameLocals, frameAct, List.map_cons, List.mem_append,
           List.mem_cons] at hb ⊢
         grind)
      | (intro b hb; left
         split at hb <;>
         simp only [Known, stLocals, stActs, contInits, ecInits, C.Cont.scopes, List.mem_append, List.mem_cons] at hb ⊢ <;>
         grind)


/-- **The invariants along every C step.** -/
theorem InvAt.cstep {fl : Bool} (hU : Progress.UnitsAt fl (srcL ps)) (hO : ObjsPos ps) (hV : ObjsNoVol ps)
    {s s' : C.State} {l} (h : C.Step (srcL ps) E log s l s') (hinv : InvAt fl ps s) : InvAt fl ps s' :=
  InvAt.step hU h hinv (objPos_step hO (fun hd => Progress.def_noVariadic hU hd) h hinv)
    (noVolMem_step hV (fun hd => Progress.def_noVariadic hU hd) h hinv)

/-- The invariants along executions of `C.openLTS`. -/
theorem InvAt.star {fl : Bool} (hU : Progress.UnitsAt fl (srcL ps)) (hO : ObjsPos ps) (hV : ObjsNoVol ps)
    {s s' : C.State × List C.Event} {tr}
    (h : Star (C.openLTS (srcL ps) E) s tr s') (hinv : InvAt fl ps s.1) : InvAt fl ps s'.1 := by
  induction h with
  | refl => exact hinv
  | step hs _ ih => exact ih (InvAt.cstep hU hO hV hs.1 hinv)

end VerifiedCC.Proof.Lower
