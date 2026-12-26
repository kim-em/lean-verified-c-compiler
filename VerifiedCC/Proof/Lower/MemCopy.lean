/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.MemStep
import VerifiedCC.Proof.Lower.ExprAggCopy

/-!
# The copy of a structure assignment from a call returned in memory

`x = f(args);` (`LowSAt.assignMem`): once the call has returned, C holds
the assignment `.op (.assign lv r) ty [.loc q f₁, .val v fp]`. When `v`
is a structure value `.agg bs'`, C stores its bytes into `q`
(`Red.assignAgg`), while `Lc` copies the result object into `q`
(`Instr.copy`, from the call's result temporary). The value is the
result object's bytes (`MemValAt`), so the two stores agree:
`copy_aggVal`. A callee that reaches the end of its body without a
return fills the operand with `.void` instead (C17 6.9.1p12: the use of
its value is undefined); C's assignment of it has no step, and C goes
wrong. The result object is a temporary of the
full expression, alive (`ScopesOK`), with no declared type, so the copy's
read hits no volatile byte, and of the structure's size, so a
destination inside it is the object itself. `memExpr_copy` is the step
of `MSAt.memExpr` at the copy.

C evaluates the assignment's left designator before the call: the
operands are unsequenced (C17 6.5.16p3), and the simulation takes this
order, the lowering's (`MemCtx`).

Owner: Quake Q5 PR C2-low-1b-iii-B-2.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend VerifiedCC.C VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress
open VerifiedCC.Sem VerifiedCC.C.Mem

section
variable {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

/-- **The `copy` of a structure assignment from a returned value**: C
stores the value's bytes (`Red.assignAgg`) into the memory the `copy`
from the result object `bt` makes; or C goes wrong, stuck at the
assignment (`AggStuck`, as for a value that is not a structure's), or at
a reduction that is undefined (`RedUB`). -/
theorem copy_aggVal {lv r : Ast.Expr} {ty : QualType} {pa : Expr .ptr} {p : Nat} {ql : C.Ptr} {f₁ f₂ : C.Footprint}
    {k sz : Nat} {v : C.Val}
    (hpa : pa.eval G ρ = some (.ptr ql))
    (hk : lv.ty.ty = .composite k)
    (hsz : C.objSize L.target (L.comps a.unit) (L.enums a.unit) (.composite k) = some sz) (hsz0 : 0 < sz)
    (hpad : ∀ o, o ∈ Compile.aggPad X.T X.P.composites X.P.enums k sz ↔ o < sz ∧ C.PadAt L.target (L.comps a.unit) (L.enums a.unit) lv.ty.ty o)
    (hagl : AggOK L.target (L.comps a.unit) (L.enums a.unit) (.assign lv r) ty)
    (hva : VolAccAt L a (.op (.assign lv r) ty [.loc ql f₁, .val v f₂]) m)
    (hval : ∀ bs', v = .agg bs' → ∃ bt blkS, ρ ⟨.ptr, ⟨p⟩⟩ = .ptr (.blk bt 0 .whole) ∧ m.blocks bt = some blkS ∧
      blkS.alive = true ∧ blkS.kind = .object true ∧ blkS.ty = .untyped ∧
      bs'.length = blkS.size ∧ bs' = C.Mem.getBytes blkS 0 bs'.length) :
    (∀ ρ' m', InstrStep G ρ (.copy pa (.temp ⟨p⟩) sz (Compile.aggPad X.T X.P.composites X.P.enums k sz)) m ρ' m' →
      CUm L a G ρ' (.op (.assign lv r) ty [.loc ql f₁, .val v f₂]) m m' none) ∧
      ((¬ ∃ ρ' m', InstrStep G ρ (.copy pa (.temp ⟨p⟩) sz (Compile.aggPad X.T X.P.composites X.P.enums k sz)) m ρ' m') →
        Wrongs L a (.op (.assign lv r) ty [.loc ql f₁, .val v f₂]) m) := by
  by_cases hA : ¬ ∃ r' m₂, C.Red ⟨L, a⟩ (.op (.assign lv r) ty [.loc ql f₁, .val v f₂]) m r' m₂
  · -- C is stuck at the store.
    have hw : Wrongs L a (.op (.assign lv r) ty [.loc ql f₁, .val v f₂]) m :=
      ⟨id, _, _, IsCtx.id, .refl, .inr ⟨_, _, _, rfl, by simp [C.RExpr.done], aggOK_in hagl _, hA⟩⟩
    exact ⟨fun _ _ _ => .inr hw, fun _ => hw⟩
  rw [Classical.not_not] at hA
  obtain ⟨r₂, m₂, hr₂⟩ := hA
  cases hr₂ with
  | @assignAgg _ _ _ _ bs bs'' _ _ _ _ _ _ bD oD _ hvl hnvl hcl' hnl hall hnc hps hst hwc hov => ?_
  | assign _ hacc => simp [accessOf_comp hk] at hacc
  | assignNullptr _ ht => rw [hk] at ht; cases ht
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | defer hs hnc' => simp only [C.storeLhs, Option.some.injEq] at hs; subst hs; exact absurd hk (hnc' k)
  | compoundRead _ _ _ hd => simp [C.RExpr.done] at hd
  obtain ⟨bt, blkS, hpb, hbS, hal, hkdS, hty, hlenS, hget⟩ := hval bs rfl
  have hpb' : (Expr.temp (t := .ptr) ⟨p⟩).eval G ρ = some (.ptr (.blk bt 0 .whole)) := by
    simp [Expr.eval, hpb]
  cases hst with
  | @mk blkD hres2 hblkD hwr hlen =>
  have hnl' : C.objSize L.target (L.comps a.unit) (L.enums a.unit) lv.ty.ty = some _ := hnl
  rw [hk, hsz] at hnl'; cases hnl'
  have hlo : C.LaidOut L.target (L.comps a.unit) (L.enums a.unit) lv.ty.ty := hagl.2.2.2.2
  have hbl : bs.length = sz := hps.2.1.symm.trans hlen
  have hsS : blkS.size = sz := hlenS.symm.trans hbl
  -- The store C takes: the value's bytes, each padding byte zeroed.
  have hps' : C.PadStore L.target (L.comps a.unit) (L.enums a.unit) lv.ty.ty bs
      (zeroPad (Compile.aggPad X.T X.P.composites X.P.enums k sz) bs) := by
    refine padStore_of hlo (zeroPad_length _ _) fun i hi => ?_
    rw [zeroPad_getElem?, List.getElem?_eq_getElem hi]
    by_cases hp : C.PadAt L.target (L.comps a.unit) (L.enums a.unit) lv.ty.ty i
    · exact .inr ⟨hp, by simp [(hpad i).2 ⟨by omega, hp⟩]⟩
    · exact .inl ⟨hp, by simp [show i ∉ Compile.aggPad X.T X.P.composites X.P.enums k sz from fun h => hp ((hpad i).1 h).2]⟩
  have hr2 := C.Red.assignAgg (r := r) (ty := ty) hvl hnvl hcl' hnl hall hnc hps'
    (.mk hres2 hblkD hwr (by rw [zeroPad_length, hbl])) hwc hov
  -- An undefined store: C goes wrong; otherwise it hits no volatile byte (`VolAccAt`).
  by_cases huD : C.RedUB ⟨L, a⟩ (.op (.assign lv r) ty [.loc ql f₁, .val (.agg bs) f₂]) m
  · have hw : Wrongs L a (.op (.assign lv r) ty [.loc ql f₁, .val (.agg bs) f₂]) m :=
      ⟨id, _, _, IsCtx.id, .refl, .inl (.inr huD)⟩
    exact ⟨fun _ _ _ => .inr hw, fun _ => hw⟩
  have hvD := hva id _ _ IsCtx.id .refl bD oD sz (.agg rfl hvl hnvl hk hnl hall hres2) huD
  -- The result object: alive, of the structure's size, with no volatile byte.
  have hRs : C.Mem.Resolve m (m.norm (.blk bt 0 .whole)) sz 1 bt 0 :=
    .blk hbS hal (by simp [C.Block.isObject, hkdS]) (by omega) fun _ _ => Nat.mod_one _
  have hvS : NoVolHit m bt 0 sz := NoVolHit.of_none fun blk hb j k' hv => by
    rw [hbS] at hb; cases hb; simp [C.Block.VolatileAt, hty] at hv
  have hRd := resolve_one hres2
  have hov' : bD ≠ bt ∨ oD + sz ≤ 0 ∨ 0 + sz ≤ oD ∨ oD = 0 := by
    by_cases hb : bD = bt
    · subst hb
      have hr := hres2
      generalize m.norm ql = pq at hr
      cases hr with
      | blk h1 _ _ h4 _ => rw [hbS] at h1; cases h1; exact .inr (.inr (.inr (by omega)))
      | amb h1 _ _ h4 _ => exact .inr (.inr (.inr rfl))
    · exact .inl hb
  refine ⟨fun ρ' m' hi => ?_, fun hno => absurd ⟨ρ, _, .copy hsz0 (fun o ho => ((hpad o).1 ho).1) hpa hpb' hRd hRs hblkD hwr
    hbS hov' hvD hvS⟩ hno⟩
  cases hi with
  | @copy _ _ _ _ _ bd od bs₀ os blkd blks _ _ _ _ hd hs hRd' hRs' hbd _ hbs _ =>
    rw [hpa] at hd; cases hd
    rw [hpb'] at hs; cases hs
    obtain ⟨rfl, rfl⟩ := resolve_det hRd hRd'
    obtain ⟨rfl, rfl⟩ := resolve_det hRs hRs'
    rw [hblkD] at hbd; cases hbd
    rw [hbS] at hbs; cases hbs
    refine .inl ⟨_, _, ⟨_, _, RStar.single (RStep.red hr2), .inl ⟨rfl, ?_⟩⟩, .inr ⟨_, rfl⟩⟩
    rw [← hbl, ← hget]; rfl
  | copyZero => omega

end

section
variable {EM : EMatch} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {fl : Bool}

/-- **The copy of a structure assignment from a call returned in memory**
(`MSAt.memExpr` at the context `MemCtx.assignR` with the call's value
back, `MemValAt`): `Lc` copies the result object into the destination,
C stores the value (`copy_aggVal`), to the full expression's value,
matched as a call's at `MemCtx.top` before `endFull`; or C goes wrong. -/
theorem memExpr_copy {vo mem : Bool} (hS : SettingAt ⟨fl, vo, false, false, mem⟩ ps us)
    {E : C.EnvSpec} {log : List C.Event} {i S K a' stk' m' v fp c k bs a stk m l t' P}
    {X : SCtx} {L B} {lv r : Ast.Expr} {ty : QualType} {q : C.Ptr} {f₁ : C.Footprint} {aa : Expr .ptr} {kk sz p : Nat}
    (hA : ActRAt fl ps us P a { a' with tmps := [] }) (htm : a'.tmps = bs)
    (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E) (hV : X.vars = funcVars a.body)
    (hkk : lv.ty.ty = .composite kk) (hcp : AggCopy X.E kk sz)
    (haa : aa.eval (a'.ctx us) a'.temps = some (.ptr q))
    (hval : MemValAt a'.temps m bs [.instr (.copy aa (.temp ⟨p⟩) sz (Compile.aggPad X.E.T X.E.P.composites X.E.P.enums kk sz))] v)
    (hc : (c = .discard ∧ bs = [] ∧ ∀ v₀ fp₀, C.RExpr.val v fp ≠ .val v₀ fp₀) ∨ (bs ≠ [] ∧ c = .tmps bs .discard))
    (hk : LowKAt fl X k L B)
    (hcode : cfg S K = ([] ++ [.instr (.copy aa (.temp ⟨p⟩) sz (Compile.aggPad X.E.T X.E.P.composites X.E.P.enums kk sz))] ++
      .endFull :: L, B))
    (hme : MemEq m m') (hi : meas S K ≤ i) (hstk : StkRAt EM ps us fl stk stk') (hdc : DstChain a'.fn stk')
    (hinv : InvAt ⟨fl, vo, false, false, mem⟩ ps (.expr (.op (.assign lv r) ty [.loc q f₁, .val v fp]) c (k.addBases bs) a stk m))
    (hns : NoStutter S K) (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl EM ps us E i (.expr (.op (.assign lv r) ty [.loc q f₁, .val v fp]) c (k.addBases bs) a stk m, log) l t' := by
  rcases hc with ⟨-, -, hv⟩ | ⟨hbs, rfl⟩
  · exact (hv _ _ rfl).elim
  obtain ⟨rfl, hK₁⟩ := cfg_consD (S := S) (by rw [hcode]; rfl) hns
  have hB : (kflat K).2 = B := congrArg Prod.snd hcode
  -- The setting's facts.
  have hT : (srcL ps).target = X.E.T := by rw [hS.units.target, hX]; rfl
  have hcs : (srcL ps).comps a.unit = X.E.P.composites := by rw [CStep.comps_of_unit hA.prog, hX]; rfl
  have hes : (srcL ps).enums a.unit = X.E.P.enums := by rw [CStep.enums_of_unit hA.prog, hX]; rfl
  obtain ⟨hmo, _, _, _, _, hg, _, _, _, k₀, hk₀, hf, hgk⟩ := hinv.sinv
  obtain rfl := addBases_inj bs hk₀
  have hgr : GR (srcL ps) a (.op (.assign lv r) ty [.loc q f₁, .val v fp]) := by
    rcases hg with hg | ⟨_, E', body, hp, _⟩
    · exact hg
    · cases hp
  have hagl : AggOK (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) (.assign lv r) ty :=
    aggOK_of_noSlice (gr_op hgr).1 (fun h => by simp [C.NodeInSlice, accessOf_comp hkk] at h)
      (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun h => by simp [VolOK, accessOf_comp hkk] at h)
  have hok : Slice.copyOk ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) kk = true := by rw [hcs, hes]; exact hcp.1
  obtain ⟨n₀, -, hn₀, h0, -, -, -, hpad, -⟩ := copyOk_facts hok hkk hagl.2.2.1
  have hsz : C.objSize (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) (.composite kk) = some sz := by
    rw [hT, hcs, hes]; exact hcp.2
  rw [hkk, ← hS.units.target, hsz] at hn₀; cases hn₀
  rw [← hS.units.target] at hpad
  have hpad' : ∀ o, o ∈ Compile.aggPad X.E.T X.E.P.composites X.E.P.enums kk sz ↔
      o < sz ∧ C.PadAt (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) lv.ty.ty o := by
    intro o; rw [Compile.mem_aggPad, ← hT, ← hcs, ← hes, ← hkk, hpad o]
  -- The result object: the full expression's temporary, so alive (`ScopesOK`).
  have hval' : ∀ bs', v = .agg bs' → ∃ bt blkS, a'.temps ⟨.ptr, ⟨p⟩⟩ = .ptr (.blk bt 0 .whole) ∧ m.blocks bt = some blkS ∧
      blkS.alive = true ∧ blkS.kind = .object true ∧ blkS.ty = .untyped ∧
      bs'.length = blkS.size ∧ bs' = C.Mem.getBytes blkS 0 bs'.length := by
    intro bs' hv
    obtain ⟨bt, blkS, rfl, hpt, hb, hkd, hty, hl, hg⟩ := hval bs' hv
    have hmem : bt ∈ (k.addBases [bt]).scopes ++ stkScopes stk := by
      rw [scopes_addBases [bt] hgk.based]; simp
    obtain ⟨blk', hb', hal, -⟩ := hmo.2.1.2 bt hmem
    rw [hb] at hb'; cases hb'
    exact ⟨bt, blkS, hpt, hb, hal, hkd, hty, hl, hg⟩
  obtain ⟨h1, h2⟩ := copy_aggVal (L := srcL ps) (a := a) (X := X.E) (G := a'.ctx us) (ρ := a'.temps) (m := m)
    (f₂ := fp) haa hkk hsz h0 hpad' hagl (hinv.volAcc hS.novol) hval'
  have hsh : CodeHead (.instr (.copy aa (.temp ⟨p⟩) sz (Compile.aggPad X.E.T X.E.P.composites X.E.P.enums kk sz))) :=
    ⟨rfl, rfl⟩
  have hnc : NotCall (.instr (.copy aa (.temp ⟨p⟩) sz (Compile.aggPad X.E.T X.E.P.composites X.E.P.enums kk sz))) :=
    fun x hx => by cases hx; rfl
  obtain ⟨rfl, hstep | ⟨hstuck, rfl⟩⟩ := lcStep_code hsh hnc hst
  rotate_left
  · exact .inl (h2 ((codeStuck_memEq hme hstuck).2.of_not_va rfl)).bad
  obtain ⟨ρ', mL', s', hcs', rfl⟩ := hstep
  obtain ⟨mC', hcs'', hmem'⟩ := codeStep_memEq hme hcs'
  have hlt := codeStep_meas hcs'' K
  cases hcs'' with
  | instr hin =>
  have hρ : ρ' = a'.temps := by cases hin <;> rfl
  subst hρ
  rcases h1 _ _ hin with ⟨v', fp', hrs, -⟩ | hw
  rotate_left
  · exact .inl hw.bad
  rcases RStarB.star (E := E) (c := .tmps bs .discard) (k := k.addBases bs) (stk := stk) (log := log) hrs with hstar | hbad
  rotate_left
  · exact .inl hbad
  refine .inr ⟨meas .skip K, _, .inr ⟨hstar, by omega⟩, .inl ?_⟩
  exact .memExpr (W := .top) (post := []) hA htm hX hV (.done (n := 0) (n' := 0) (Nat.le_refl _)) .top trivial
    (.inr ⟨hbs, rfl⟩) hk (by simp [cfg, flatS, hK₁, hB]) hmem' (Nat.le_refl _) hstk hdc

end

end VerifiedCC.Proof.Lower
