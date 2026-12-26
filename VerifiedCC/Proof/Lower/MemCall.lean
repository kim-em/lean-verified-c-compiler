/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.MemStep
import VerifiedCC.Proof.Lower.SimCall
import VerifiedCC.Proof.Lower.MemCallSig

/-!
# The call of a call returned in memory

When the lowered code of `f(args);` whose result is returned in memory
(`MemMRAt.op`) has only its `callMem` left, C has evaluated, or catches
up on, the callee and the arguments, and the call node is the root of
the full expression. This file relates C's call steps there to `Lc`'s
`CallMemStep`:

* `cstep_mem_at`: a call step C makes at such a node is into a
  definition whose result is returned in memory (`CallStep.internalMem`,
  `internalMemVol`: `CIntMem`), or to a function block of no definition
  (`CExtB`); a call into a definition whose result is not returned in
  memory is refuted, the definition's result type being compatible with
  the call's (`compat_ret_notComp_l`, `Progress.def_retNotComp`).

Owner: Quake Q5 PR C2-low-1b-iii-A.
-/

namespace VerifiedCC.Proof.Lower


open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend VerifiedCC.C VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress
open VerifiedCC.Sem VerifiedCC.C.Mem

/-- A function type compatible with one returning no structure or union
is one returning none (`Progress.compat_ret_notComp`, the other side). -/
theorem compat_ret_notComp_l {L : C.Linked} {u₁ u₂ : Nat} {f g : FunType}
    (h : L.CompatTy u₁ u₂ (.function f) (.function g))
    (hf : ∀ c, f.ret.ty ≠ .composite c) : ∀ c, g.ret.ty ≠ .composite c := by
  intro c hc
  obtain ⟨R, -, -, hR⟩ := h
  obtain ⟨⟨t, q, w⟩, ps, v, p⟩ := f
  obtain ⟨⟨t', q', w'⟩, ps', v', p'⟩ := g
  simp only [QualType.ty] at hc hf
  subst hc
  simp only [tyCompatIn, funCompatIn, qtCompatIn, Bool.and_eq_true] at hR
  cases t <;> first | exact absurd rfl (hf _) | simp_all [tyCompatIn]

/-- A function type compatible with one of a structure or union result
(`C.funCompatIn`) is of one too. -/
theorem funCompatIn_ret_comp {R : Nat → Nat → Bool} {E : C.EnumCmp} {f g : FunType} (h : C.funCompatIn R E f g = true)
    {c : Nat} (hg : g.ret.ty = .composite c) : ∃ c', f.ret.ty = .composite c' := by
  obtain ⟨⟨t, q, w⟩, ps, v, p⟩ := f
  obtain ⟨⟨t', q', w'⟩, ps', v', p'⟩ := g
  simp only [QualType.ty] at hg ⊢
  subst hg
  simp only [C.funCompatIn, C.qtCompatIn, Bool.and_eq_true] at h
  cases t <;> first | exact ⟨_, rfl⟩ | simp_all [C.tyCompatIn]

/-- A result returned in memory is of a structure or union type. -/
theorem retInMem_comp {T : Target} {cs : Array Composite} {es : Array EnumInfo} {t : CType}
    (h : C.retInMem T cs es t = true) : ∃ c, t = .composite c := by
  cases t <;> simp [C.retInMem] at h ⊢

/-- The operands `valsOf` reads are values. -/
theorem valsOf_val : ∀ {ks : List C.RExpr} {ws fps}, C.valsOf ks = some (ws, fps) → ∀ k ∈ ks, ∃ v fp, k = .val v fp
  | [], _, _, _, k, hk => by simp at hk
  | k₀ :: ks, ws, fps, h, k, hk => by
    cases k₀ with
    | val v fp =>
      simp only [C.valsOf, Option.map_eq_some_iff] at h
      obtain ⟨⟨ws', fps'⟩, h', -⟩ := h
      rcases List.mem_cons.1 hk with rfl | hk
      · exact ⟨v, fp, rfl⟩
      · exact valsOf_val h' k hk
    | _ => simp [C.valsOf] at h

/-- A node whose operands are values is the only position of a redex
other than a value in it. -/
theorem plug_vals_root {n ty kids N x e'} {ws fps} (hv : C.valsOf kids = some (ws, fps))
    (hN : ∀ v fp, N ≠ .val v fp) (h : C.Plug (.op n ty kids) N x e') : N = .op n ty kids ∧ e' = x := by
  rcases plug_op_inv h with h | ⟨i, k, k', hi, hp, rfl⟩
  · exact h
  obtain ⟨v, fp, rfl⟩ := valsOf_val hv k (List.mem_of_getElem? hi)
  obtain ⟨rfl, -⟩ := plug_leaf (k := .val v fp) trivial hp
  exact absurd rfl (hN v fp)

/-- A call into a definition of the units whose result is returned in
memory, as C makes it at the call's node (`C.CallStep.internalMem`,
`C.CallStep.internalMemVol`). -/
def CIntMem (L : C.Linked) (a : C.Act) (m : C.Mem) (cargs : Array Ast.Expr) (fty : FunType) (vp : C.Val)
    (vs : List C.Val) (fps : List C.Footprint) : Prop :=
  ∃ p b s blk u sym d body n al m₀ bt a'' m'' bs, vp = .ptr p ∧ C.NoConflict fps ∧ m.norm p = .blk b 0 s ∧
    m.blocks b = some blk ∧ blk.alive ∧ blk.kind = .function (some u) sym ∧ L.funDefIn u sym = some (d, body) ∧
    d.type.variadic = false ∧ L.CompatTy u a.unit (.function d.type) (.function fty) ∧
    C.ArgsOK L.target (L.CompatTy a.unit u) (!fty.prototyped && body.knr) d.type.variadic (cargs.toList.map (·.ty.ty))
      (body.params.toList.map (·.incoming.ty.nonAtomic)) vs ∧
    (∀ v ∈ vs, C.Passable m v) ∧ C.retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty = true ∧
    C.objSize L.target (L.comps u) (L.enums u) d.type.ret.ty = some n ∧
    C.objAlign L.target (L.comps u) (L.enums u) d.type.ret.ty = some al ∧
    m.alloc n al .untyped (.object true) .unit false = (m₀, bt) ∧ (∃ pl, C.Mem.Consistent m₀ pl) ∧
    C.BindParams L (C.Act.startIn u d body (some (.blk bt 0 .whole))) m₀ body.params.toList vs a'' m'' bs

/-- The callee is a function block of no definition (an environment
function: `CallStep.external`, `placeRefused`, `externalMem`,
`placeMemRefused`). -/
def CExtB (m : C.Mem) (vp : C.Val) : Prop :=
  ∃ p b s blk sym, vp = .ptr p ∧ m.norm p = .blk b 0 s ∧ m.blocks b = some blk ∧ blk.alive ∧
    blk.kind = .function none sym

/-- **A call C makes at the root call node of a call returned in
memory** is into a definition whose result is returned in memory, or to
an environment function. -/
theorem cstep_mem_at {fl vo va mem : Bool} {L : C.Linked} (hU : Progress.UnitsAt ⟨fl, vo, va, false, mem⟩ L)
    {E : C.EnvSpec} {log : List C.Event} {c k a stk m fn cargs fty gen ty kids vp vs fps l s}
    (hv : C.valsOf kids = some (vp :: vs, fps))
    (hrm : C.retInMem L.target (L.comps a.unit) (L.enums a.unit) fty.ret.ty = true)
    (h : C.CallStep L E log (.op (.call fn cargs fty gen) ty kids) c k a stk m l s) :
    CIntMem L a m cargs fty vp vs fps ∨ CExt L E log a m cargs fty vp vs fps := by
  obtain ⟨cc, hcc⟩ := retInMem_comp hrm
  have hnc : ¬ ∀ c, fty.ret.ty ≠ .composite c := fun h => h cc hcc
  have hN : ∀ {fn' cargs' fty' gen' ty' kids'} v fp,
      (C.RExpr.op (.call fn' cargs' fty' gen') ty' kids') ≠ .val v fp := fun _ _ h => by cases h
  cases h with
  | internal hp hv' _ _ _ _ _ hdef _ hcomp _ _ _ hr _ | internalVol hp hv' _ _ _ _ _ hdef _ hcomp _ _ _ hr _ =>
    obtain ⟨h1, -⟩ := plug_vals_root hv hN hp
    cases h1
    exact (hnc (compat_ret_notComp_l hcomp (Progress.def_retNotComp hU hdef (.inl hr)))).elim
  | internalVa hp hv' _ _ _ _ _ hdef hvar _ hcomp =>
    obtain ⟨h1, -⟩ := plug_vals_root hv hN hp
    cases h1
    exact (hnc (compat_ret_notComp_l hcomp (Progress.def_retNotComp hU hdef (.inr hvar)))).elim
  | internalMem hp hv' hnf hn hb hal hk hdef hvar hcomp hargs hpass _ hr hsz hal' halloc hcons hbind
  | internalMemVol hp hv' hnf hn hb hal hk hdef hvar hcomp hargs hpass _ hr hsz hal' halloc hcons hbind =>
    obtain ⟨h1, -⟩ := plug_vals_root hv hN hp
    cases h1
    rw [hv] at hv'
    simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hv'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv'
    exact .inl ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, hnf, hn, hb, hal, hk, hdef, hvar, hcomp, hargs, hpass,
      hr, hsz, hal', halloc, hcons, hbind⟩
  | external hp hv' hnc hn hb ha hk hext _ _ _ hta hlen hx hrs
  | externalMem hp hv' hnc hn hb ha hk hext _ _ _ hta hlen hx hrs
  | placeMemRefused hp hv' hnc hn hb ha hk hext _ _ _ hta hlen hx hrs =>
    obtain ⟨h1, -⟩ := plug_vals_root hv hN hp
    cases h1
    rw [hv] at hv'
    simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hv'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv'
    exact .inr ⟨_, _, _, _, _, _, _, _, fun _ => none, _, _, _, rfl, hnc, hn, hb, ha, hk, hext,
      by rwa [C.Mem.withAddrs_none], hlen, hx, .inr ⟨rfl, _, hrs⟩⟩
  | placeRefused hp hv' hnc hn hb ha hk hext _ _ hsh _ =>
    obtain ⟨h1, -⟩ := plug_vals_root hv hN hp
    cases h1
    rw [hv] at hv'
    simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hv'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv'
    obtain ⟨f, m₁, abis, m₂, -, -, hsa, hta, hlen, hx, -⟩ := hsh
    exact .inr ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, hnc, hn, hb, ha, hk, hext, hta, hlen, hx, .inl hsa⟩

/-- **A call returned in memory ready to be made**, against `Lc`'s
`callMem` of `callee` and `vs` (`MemMRAt.op` with no code left before
the `callMem`): C goes wrong silently, or catches up on the callee and
the arguments, with no step changing the memory, to a call node whose
operands are values, the lowered callee's and arguments' values, with no
conflict. As `CallReadyAt`, at the root of the full expression. -/
def CallMemReady (ps : List Program) [Profiles ps] (us : List Lc.Unit) (E : C.EnvSpec) (log : List C.Event)
    (callee : Callee) (vs : List AExpr) (a' : Lc.Act) (fn : Ast.Expr) (cargs : Array Ast.Expr) (fty : FunType) (gen : Bool)
    (ty : QualType) (kids : List C.RExpr) (c : C.ExprCont) (k : C.Cont) (a : C.Act) (stk : List C.Frame) (m : C.Mem) :
    Prop :=
  SilentBad (C.openLTS (srcL ps) E) (.expr (.op (.call fn cargs fty gen) ty kids) c k a stk m, log) ∨
  ∃ kids' vp ws fps,
    Star (C.openLTS (srcL ps) E) (.expr (.op (.call fn cargs fty gen) ty kids) c k a stk m, log) []
      (.expr (.op (.call fn cargs fty gen) ty kids') c k a stk m, log) ∧
    ¬ C.ExprConflict (.op (.call fn cargs fty gen) ty kids') ∧
    C.valsOf kids' = some (vp :: ws, fps) ∧ Cfg.calleeVal instrSem (a'.ctx us) a'.temps callee = some vp ∧
    Pw (fun (v : AExpr) w => ValR (a'.ctx us) a'.temps w (some v)) vs ws

/-- **C catches up on a call returned in memory** whose callee and
arguments have no code left (`MCalleeAt.catchUp`, `MArgsAt.catchUp`). -/
theorem memCallReady_of {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event}
    {X : ECtx} {Y : Typed.Ctx} {fl vo : Bool} {a' : Lc.Act} {a : C.Act}
    (hAt : AtomR X (a'.ctx us) (srcL ps) a) (hE : X.P.enums = Y.P.enums)
    {m₀ : C.Mem} {kf ks n callee n₁ vs n₂ fn cargs fty gen ty c k stk m}
    (hcal : MCalleeAt X (a'.ctx us) a'.temps m₀ fl kf n [] callee n₁)
    (hargs : MArgsAt X (a'.ctx us) a'.temps m₀ fl ks n₁ [] vs n₂)
    (hgr : ∀ x ∈ kf :: ks, GR (srcL ps) a x) (hty : ∀ x ∈ kf :: ks, TRAt Y ⟨fl, vo, false, false, true⟩ x) :
    CallMemReady ps us E log callee vs a' fn cargs fty gen ty (kf :: ks) c k a stk m := by
  have hmid := isCtx_mid (.call fn cargs fty gen) ty [] ks
  rcases MCalleeAt.catchUp hAt hE hcal (hgr kf (by simp)) (hty kf (by simp)) (m := m) with
    ⟨vp, fpf, hsf, hvp⟩ | hwf
  rotate_left
  · exact .inl (hwf.ctx hmid).bad
  rcases MArgsAt.catchUp hAt hE hargs rfl (fun x hx => hgr x (by simp [hx])) (fun x hx => hty x (by simp [hx]))
    (.call fn cargs fty gen) ty [.val vp fpf] (m := m) with hwa | ⟨ks', ws, fps, hsa, hvals, hpw, -⟩
  · exact .inl (hwa.pre (hsf.ctx hmid)).bad
  have hs : RStar (srcL ps) a (.op (.call fn cargs fty gen) ty (kf :: ks)) m
      (.op (.call fn cargs fty gen) ty (.val vp fpf :: ks')) m :=
    (hsf.ctx hmid).trans (by simpa using hsa)
  rcases RStar.star (E := E) (c := c) (k := k) (stk := stk) (log := log) hs with hstar | hbad
  rotate_left
  · exact .inl hbad
  by_cases hcf : C.ExprConflict (.op (.call fn cargs fty gen) ty (.val vp fpf :: ks'))
  · exact .inl (silentBad_of_star hstar (silentBad_of_conflict hcf))
  exact .inr ⟨_, vp, ws, fpf :: fps, hstar, hcf, by simp [C.valsOf, hvals], hvp, hpw⟩

/-- The operands `valsOf` reads have no read-modify-write open. -/
theorem rmwOpenList_vals : ∀ {ks : List C.RExpr} {ws fps}, C.valsOf ks = some (ws, fps) → C.rmwOpenList ks = false
  | [], _, _, _ => rfl
  | k₀ :: ks, ws, fps, h => by
    cases k₀ with
    | val v fp =>
      simp only [C.valsOf, Option.map_eq_some_iff] at h
      obtain ⟨⟨ws', fps'⟩, h', -⟩ := h
      simp [C.rmwOpenList, C.RExpr.rmwOpen, rmwOpenList_vals h']
    | _ => simp [C.valsOf] at h

/-- A call node whose operands are values has no read-modify-write open. -/
theorem rmwOpen_callVals {fn cargs fty gen ty kids ws fps} (h : C.valsOf kids = some (ws, fps)) :
    (C.RExpr.op (.call fn cargs fty gen) ty kids).rmwOpen = false := by
  simp only [C.RExpr.rmwOpen, rmwOpenList_vals h, Bool.or_false]
  unfold C.heldRead
  split <;> first | rfl | simp_all [C.valsOf] | simp [C.compoundLhs]

/-- Compatible function types whose results are returned in memory have
results of one size and alignment (`CompMatch`: complete compatible
structures are laid out alike). -/
theorem compat_retMem_layout {L : C.Linked} {u₁ u₂ : Nat} {f g : FunType}
    (h : L.CompatTy u₁ u₂ (.function f) (.function g)) {T : Target} {es₁ es₂ : Array EnumInfo}
    (h₁ : C.retInMem T (L.comps u₁) es₁ f.ret.ty = true) (h₂ : C.retInMem T (L.comps u₂) es₂ g.ret.ty = true) :
    C.objSize T (L.comps u₁) es₁ f.ret.ty = C.objSize T (L.comps u₂) es₂ g.ret.ty ∧
      C.objAlign T (L.comps u₁) es₁ f.ret.ty = C.objAlign T (L.comps u₂) es₂ g.ret.ty := by
  obtain ⟨c₁, hc₁⟩ := retInMem_comp h₁
  obtain ⟨c₂, hc₂⟩ := retInMem_comp h₂
  obtain ⟨R, hR, -, hP⟩ := h
  obtain ⟨⟨t, q, w⟩, ps, v, p⟩ := f
  obtain ⟨⟨t', q', w'⟩, ps', v', p'⟩ := g
  simp only [QualType.ty] at hc₁ hc₂ h₁ h₂ ⊢
  subst hc₁ hc₂
  have hr : R c₁ c₂ = true := by
    simp only [tyCompatIn, funCompatIn, qtCompatIn, Bool.and_eq_true] at hP
    exact hP.1.2
  obtain ⟨d₁, d₂, hd₁, hd₂, -, -, hm⟩ := hR c₁ c₂ hr
  have hk₁ : d₁.complete = true := by
    simp only [FunType.ret, C.retInMem, hd₁] at h₁; revert h₁; cases d₁.complete <;> simp
  have hk₂ : d₂.complete = true := by
    simp only [FunType.ret, C.retInMem, hd₂] at h₂; revert h₂; cases d₂.complete <;> simp
  obtain ⟨hs, ha, -⟩ := hm (by simp [hk₁, hk₂])
  simp [FunType.ret, C.objSize, C.objAlign, C.compSize, C.compAlign, hd₁, hd₂, hs, ha, hk₁, hk₂]

/-- `def_facts` at any `mem`, for a definition whose result is returned
in memory (`DefMemOKAt`). -/
theorem def_mem_facts {ps : List Program} [Profiles ps] {us : List Lc.Unit} {fl vo mem : Bool}
    (hS : SettingAt ⟨fl, vo, false, false, mem⟩ ps us) {u sym d body}
    (hdef : (srcL ps).funDefIn u sym = some (d, body)) :
    ∃ P fn, ps[u]? = some P ∧ Lc.funcIn us u sym = some fn ∧ Lower.func Target.x86_64_linux P.view d body fl = .ok fn ∧
      (C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty = true → DefMemOKAt fl P d body fn) := by
  obtain ⟨P, fn, hP, hfi, hf⟩ := funcIn_of_funDefInAt hS.lower hdef
  exact ⟨P, fn, hP, hfi, hf, (hS.defs u sym P d body fn hP hdef hf).2⟩

theorem addBases_snoc (k : C.Cont) (bs : List BlockId) (b : BlockId) :
    (k.addBases bs).addBase b = k.addBases (bs ++ [b]) := by
  simp [C.Cont.addBases, List.foldl_append]

/-- **Transitional (Quake Q5 PR C2-low-1b-iii-A; 1b-iii-B discharges
it):** `Lc`'s callee of a `callMem` is a function of the environment (a
function block of no definition). Its three `CallMemStep`s
(`external`, `placeRefused`, `placeMemRefused`) and C's
(`externalMem`, `placeRefused`, `placeMemRefused`: `CExtB`) are
1b-iii-B's, and the typing admits such a callee (`Typed.callee` asks only
a declaration), so they cannot be refuted from the typing alone:
`callMem_reach` refutes `LcEnvCallee` by the transitional `MemDefsIn`
(`SettingAt.memDefs`, `not_lcEnvCallee`), which 1b-iii-B replaces by the
simulation of those steps. -/
def LcEnvCallee (us : List Lc.Unit) (a' : Lc.Act) (m' : C.Mem) (callee : Callee) : Prop :=
  ∃ v b sym, Cfg.calleeVal instrSem (a'.ctx us) a'.temps callee = some v ∧ CalleeBlock m' v b (.function none sym)

/-- C's environment callee is `Lc`'s (`CExtB` through equal memories). -/
theorem lcEnvCallee_of_c {us : List Lc.Unit} {a' : Lc.Act} {m m' : C.Mem} {callee : Callee} {vp : C.Val}
    (hme : MemEq m m') (hcv : Cfg.calleeVal instrSem (a'.ctx us) a'.temps callee = some vp) (h : CExtB m vp) :
    LcEnvCallee us a' m' callee := by
  obtain ⟨p, b, s, blk, sym, rfl, hn, hb, ha, hk⟩ := h
  have hnn : ∀ q, m'.norm q = m.norm q := fun q => by rw [← hme]; rfl
  exact ⟨_, b, sym, hcv, p, blk, rfl, ⟨_, by rw [hnn]; exact hn⟩, by rw [← hme.blocks]; exact hb, ha, hk⟩

section
variable {EM : EMatch} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {fl : Bool}

/-- **C enters a definition whose result is returned in memory** with
`Lc` (`CallStep.internalMem`/`internalMemVol` against
`Lc.CallMemStep.internal`): the same result object (the memories agree,
and the sizes and alignments of compatible results do,
`compat_retMem_layout`), the parameters bound alike (`actR_entry_mem`),
the caller suspended as `FrameRAt.internalMem` with the object among its
temporaries, and the callee's pointer result discarded (`DstChain`). -/
theorem callMem_enter {vo mem : Bool} (hS : SettingAt ⟨fl, vo, false, false, mem⟩ ps us)
    {E : C.EnvSpec} {log : List C.Event} {i : Nat} {K : Lc.Cont} {a' : Lc.Act} {stk' m' fn cargs fty gen ty kids c k bs}
    {a : C.Act} {stk m P} {X : SCtx} {L B n₂ vs sz al}
    (hA : ActRAt fl ps us P a { a' with tmps := [] }) (htm : a'.tmps = bs)
    (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E) (hV : X.vars = funcVars a.body)
    (hc : (c = .discard ∧ bs = []) ∨ (bs ≠ [] ∧ c = .tmps bs .discard))
    (hk : LowKAt fl X k L B) (hK : kflat K = (.endFull :: L, B)) (hme : MemEq m m')
    (hstk : StkRAt EM ps us fl stk stk') (hdc : DstChain a'.fn.sig.ret stk')
    (hn₂ : ∀ q, a.resDest = some q → n₂ ≠ resTemp.idx)
    (hrm : C.retInMem (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) fty.ret.ty = true)
    (hsz : C.objSize (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) fty.ret.ty = some sz)
    (hal : C.objAlign (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) fty.ret.ty = some al)
    (habi : Pw (AbiTyRAt ((srcL ps).enums a.unit) fl Target.x86_64_linux) (cargs.toList.map (·.ty.ty)) (vs.map (·.1)))
    {kids' p ws fps}
    (hstar : Star (C.openLTS (srcL ps) E) (.expr (.op (.call fn cargs fty gen) ty kids) c (k.addBases bs) a stk m, log) []
      (.expr (.op (.call fn cargs fty gen) ty kids') c (k.addBases bs) a stk m, log))
    (hcf : ¬ C.ExprConflict (.op (.call fn cargs fty gen) ty kids'))
    (hvals : C.valsOf kids' = some (.ptr p :: ws, fps))
    (hpw : Pw (fun (v : AExpr) w => ValR (a'.ctx us) a'.temps w (some v)) vs ws)
    (hC : CIntMem (srcL ps) a m cargs fty (.ptr p) ws fps)
    {b u sym fnL m₀ bt σ' m'' bsL}
    (hcb : CalleeBlock m' (.ptr p) b (.function (some u) sym)) (hfi : Lc.funcIn us u sym = some fnL)
    (halloc : m'.alloc sz al .untyped (.object true) .unit false = (m₀, bt))
    (hbind : BindParams fnL.slots (fnL.tables.declTy u) (fun _ => none) m₀ fnL.params
      (fnL.slotArgs (.ptr (.blk bt 0 .whole) :: ws)) σ' m'' bsL) :
    ReachAt fl EM ps us E i (.expr (.op (.call fn cargs fty gen) ty kids) c (k.addBases bs) a stk m, log) none
      (.stmt fnL.body (.scope bsL .stop) { Lc.Act.start u fnL (.ptr (.blk bt 0 .whole) :: ws) with slots := σ' }
        (.internal none K (a'.withRes ⟨n₂⟩ bt) :: stk') m'') := by
  obtain ⟨p₀, b₀, s₀, blk, u₀, sym₀, d, body, n, al₀, m₀C, btC, -, -, -, hvp, hnf, hn, hb, halv, hkd, hdef, hvar,
    hcomp, hargs, hpass, hrmd, hszd, hald, hallocC, hconsC, -⟩ := hC
  cases hvp
  obtain ⟨rfl, hk'⟩ := calleeBlock_c hme hn hb hcb
  rw [hkd] at hk'; cases hk'
  obtain ⟨P', fn₀, hP', hfi₀, hf, hok⟩ := def_mem_facts hS hdef
  rw [hfi] at hfi₀; cases hfi₀
  have hT : (srcL ps).target = Target.x86_64_linux := hS.units.target
  have hcs' : (srcL ps).comps u = P'.composites := by simp [C.Linked.comps, hP']
  have hes' : (srcL ps).enums u = P'.enums := by simp [C.Linked.enums, hP']
  have hrm' : C.retInMem Target.x86_64_linux P'.composites P'.enums d.type.ret.ty = true := by
    rw [← hT, ← hcs', ← hes']; exact hrmd
  have hok := hok hrm'
  obtain ⟨hsz', hal'⟩ := compat_retMem_layout hcomp hrmd hrm
  rw [hsz', hsz] at hszd; cases hszd
  rw [hal', hal] at hald; cases hald
  -- The same result object.
  have hallocC' : m.alloc sz al .untyped (.object true) .unit false = (m₀.withExt m.extCalls, bt) := by
    have := alloc_ext (d := m.extCalls) m' sz al .untyped (.object true) .unit false
    rw [halloc] at this
    conv => lhs; rw [hme.eq_withExt]
    exact this.symm
  rw [hallocC'] at hallocC; cases hallocC
  -- The parameters, bound alike.
  have hres := hok.entry.res
  simp only [Lc.Func.slotArgs, hres.1, slotArgs_some, List.drop_one, List.tail_cons] at hbind
  rw [hvar, hok.incoming_nonAtomic] at hargs
  have hids := entryIds_call habi (argFits_of hpw) hok.entry.params hargs (defSlice_params (def_slice hS hdef))
    (incoming_erase hS hdef) (def_slice hS hdef).nobool
  obtain ⟨a'', hbC, hA', hbody, hrd⟩ := actR_entry_mem (us := us) (p := .blk bt 0 .whole) hP' hf hok.entry hrm' hids
    (hbind.ext m.extCalls)
  rw [← hvar, ← hok.incoming_nonAtomic] at hargs
  have hpe : C.Plug (.op (.call fn cargs fty gen) ty kids') (.op (.call fn cargs fty gen) ty kids')
      (.hole fps.flatten) (.hole fps.flatten) := .here
  have hstC := entrySrc_cases (P := fun s => C.Step (srcL ps) E log _ none (.stmt s _ _ _ _))
    (fun hvp => C.Step.call hcf (C.CallStep.internalMem (L := srcL ps) (E := E) (log := log) (c := c)
      (k := k.addBases bs) (stk := stk) hpe hvals hnf hn hb halv hkd hdef hvar hcomp hargs hpass hvp hrmd (hsz'.trans hsz) (hal'.trans hal)
      hallocC' hconsC hbC) (rmwOpen_callVals hvals))
    (fun hvp => C.Step.call hcf (C.CallStep.internalMemVol (L := srcL ps) (E := E) (log := log) (c := c)
      (k := k.addBases bs) (stk := stk) hpe hvals hnf hn hb halv hkd hdef hvar hcomp hargs hpass hvp hrmd (hsz'.trans hsz) (hal'.trans hal)
      hallocC' hconsC hbC) (rmwOpen_callVals hvals))
  obtain ⟨nE, hlow⟩ := hres.2
  -- The caller, suspended with the result object among its temporaries.
  have hfr : FrameRAt EM ps us fl (.internal (.hole fps.flatten) (c.addTmp bt) ((k.addBases bs).addBase bt) a)
      (.internal none K (a'.withRes ⟨n₂⟩ bt)) := by
    rw [addBases_snoc]
    refine .internalMem (P := P) (X := X) ?_ (by simp [Lc.Act.withRes, htm]) (by simp) hX hV ⟨_, rfl⟩ ?_ hk hK
    · exact hA.temps _ fun q hq => by
        simp only [Lc.Act.withRes, Cfg.Temps.set]
        split
        · next h => exact absurd (congrArg (fun x : ATemp => x.2.idx) h).symm (hn₂ q hq)
        · rfl
    · rcases hc with ⟨rfl, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  exact .inr ⟨_, (_, log), .inl (plus_of_star_step hstar ⟨hstC, by simp⟩), .inl <| .stmt
    (X := funcCtx Target.x86_64_linux P' body) hA' (by rw [hbody]) (by rw [hbody]; rfl)
    (.run hlow.src (LowKAt.endBlock (K := .stop) (.stop rfl rfl)) (by simp [cfg, kflat]) (memEq_withExt _ _))
    (Nat.le_refl _) (.cons hfr hstk)
    ⟨.inr ⟨rfl, funcMem_sigRet hf hrm', by simp [Lc.Act.withRes]⟩, by simpa [Lc.Act.withRes] using hdc⟩⟩

/-- **`Lc` calls the definition C calls, its result returned in memory**
(`CallMemStep.internal` from `CIntMem`; as `lc_of_c`'s `CInt` case): the
same result object (`compat_retMem_layout`, the memories agree), the
parameters bound alike (`bindParams_mem_c`), and the definition's
signature the call's (`funcMem_sig`, `callMem_sig`: the `void`-result
types' signatures agree by the scalar calls' cores, the call's checks
`hcd` choosing the core). -/
theorem lcMem_of_c {fl vo mem : Bool} (hS : SettingAt ⟨fl, vo, false, false, mem⟩ ps us) {log : List C.Event} {a : C.Act} {a' : Lc.Act}
    {K stk' m₁ m' dst f sig sz al args cargs fty vp vs fps}
    (hm₁ : MemEq m₁ m')
    (hcv : Cfg.calleeVal instrSem (a'.ctx us) a'.temps f = some vp)
    (hpw : Pw (fun (v : AExpr) w => ValR (a'.ctx us) a'.temps w (some v)) args vs)
    (habi : Pw (AbiTyRAt ((srcL ps).enums a.unit) fl Target.x86_64_linux) (cargs.toList.map (·.ty.ty)) (args.map (·.1)))
    (hsig : sigOf? ((srcL ps).enums a.unit) Target.x86_64_linux (memCallType (Frontend.Slice.callType fty cargs)) fl = some sig)
    (hfv : fty.variadic = false) {Y : Typed.Ctx} (hY : Y.P.enums = (srcL ps).enums a.unit)
    (hal : Typed.argList Y cargs.toList (Frontend.Slice.callType fty cargs).params fl false vo = true)
    (hcd : ∀ p b sb blk u sym d body, vp = .ptr p → m₁.norm p = .blk b 0 sb → m₁.blocks b = some blk →
      blk.kind = .function (some u) sym → (srcL ps).funDefIn u sym = some (d, body) →
      ((d.type.prototyped = true ∧ fty.prototyped = true) ∨
        (u = a.unit ∧ ∃ b', d.body = some b' ∧ C.funCompat (Frontend.Slice.defType d b') (Frontend.Slice.callType fty cargs) = true) ∨
        Frontend.Slice.NoArgCall d fty cargs) ∨ (d.type.prototyped = false ∧ fty.prototyped = true) ∨
        (fty.prototyped = false ∧ Frontend.Slice.unprotoIndirectOk fty cargs = true) ∨
        (fty.prototyped = false ∧ fty.params = [] ∧ cargs = #[]))
    (hrm : C.retInMem (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) fty.ret.ty = true)
    (hsz : C.objSize (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) fty.ret.ty = some sz)
    (hal' : C.objAlign (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) fty.ret.ty = some al)
    (h : CIntMem (srcL ps) a m₁ cargs fty vp vs fps) :
    ∃ l s, Lc.CallMemStep us log a' K stk' m' dst f sig sz al args l s := by
  obtain ⟨p, b, sb, blk, u, sym, d, body, n, al₀, m₀C, bt, a'', m'', bs, rfl, -, hn, hb, halv, hk, hdef, hvar, hcomp,
    hargs, hpass, hrmd, hszd, hald, hallocC, hconsC, hbindC⟩ := h
  obtain ⟨P, fn, hP, hfi, hf, hok⟩ := def_mem_facts hS hdef
  have hT : (srcL ps).target = Target.x86_64_linux := hS.units.target
  have hcs : (srcL ps).comps u = P.composites := by simp [C.Linked.comps, hP]
  have hPe : (srcL ps).enums u = P.enums := by simp [C.Linked.enums, hP]
  have hrm' : C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty = true := by
    rw [← hT, ← hcs, ← hPe]; exact hrmd
  have hok := hok hrm'
  obtain ⟨hsz', hal''⟩ := compat_retMem_layout hcomp hrmd hrm
  rw [hsz', hsz] at hszd; cases hszd
  rw [hal'', hal'] at hald; cases hald
  -- `Lc`'s result object is C's.
  have hm₁' : m₁.withExt m'.extCalls = m' := hm₁
  have hallocL : m'.alloc sz al .untyped (.object true) .unit false = (m₀C.withExt m'.extCalls, bt) := by
    have := alloc_ext (d := m'.extCalls) m₁ sz al .untyped (.object true) .unit false
    rw [hallocC, hm₁'] at this
    exact this.symm
  -- The parameters, bound alike.
  have hev := evalList_of hpw
  have hfits := argFits_of hpw
  rw [hvar, hok.incoming_nonAtomic] at hargs
  have hids := entryIds_call habi hfits hok.entry.params hargs (defSlice_params (def_slice hS hdef))
    (incoming_erase hS hdef) (def_slice hS hdef).nobool
  obtain ⟨σ', hbl⟩ := bindParams_mem_c hP hf hok.entry hids hbindC
  have hres := hok.entry.res
  have hsa : fn.slotArgs (.ptr (.blk bt 0 .whole) :: vs) = vs := by
    simp only [Lc.Func.slotArgs, hres.1, slotArgs_some, List.drop_one, List.tail_cons]
  have hf' := hf
  rw [func_eq_mem hrm'] at hf'
  obtain ⟨_, prs, _, _, _, hps, _, _, _, _, _, _, hprs, _, hva, _⟩ := funcMem_inv hf'
  -- The signatures: the `void`-result types' agree.
  obtain ⟨s₁, hs₁, hfs⟩ := funcMem_sig hf hrm'
  obtain ⟨cc, hcc⟩ := C.comp_of_retInMem hrm
  obtain ⟨s₂, hs₂, rfl⟩ := callMem_sig (by rw [hcc]; nofun) hsig
  have hc' := compatTy_voidRet hcomp
  have hsg : fn.sig = memSig s₂ := by
    rw [hfs]
    congr 1
    rcases hcd _ _ _ _ _ _ _ _ rfl hn hb hk hdef with (⟨hdp, hfp⟩ | ⟨rfl, b', hb', hc''⟩ | ⟨hb', -⟩) | ⟨hdp, hfp⟩ |
        ⟨hfp, hui⟩ | ⟨hfp, hfn, hca⟩
    · rw [callType_voidRet, Frontend.Slice.callType_of_not_variadic hfv hfp] at hs₂
      exact sig_proto (d := voidDecl d) (fty := voidRet fty) hPe (by simpa [voidDecl] using hdp) (by simpa using hfp)
        hs₁ hs₂ hc'
    · obtain ⟨P', hP'⟩ := Progress.funDefIn_unit hdef
      rw [(Progress.funDefIn_mem hP' hdef).2] at hb'; cases hb'
      have hc₀ := funCompat_voidRet hc''
      rw [← defType_voidDecl, ← callType_voidRet] at hc₀
      exact sig_def hc₀ hs₁ (hPe ▸ hs₂)
    · obtain ⟨P', hP'⟩ := Progress.funDefIn_unit hdef
      rw [(Progress.funDefIn_mem hP' hdef).2] at hb'; cases hb'
    · rw [callType_voidRet, Frontend.Slice.callType_of_not_variadic hfv hfp] at hs₂
      rw [Frontend.Slice.callType_of_not_variadic hfv hfp] at hal
      have hargs' := hargs
      rw [hfp] at hargs'
      exact sig_old (d := voidDecl d) (fty := voidRet fty) hPe hY hs₁ hps (by simpa [voidDecl] using hdp)
        (by simpa using hfp) (hprs ▸ pw_imp (fun _ _ h => h.1) hok.abi) (incoming_erase hS hdef) hs₂ hc'
        (by simpa using hargs') (by simpa using hal)
    · have hds := def_slice hS hdef
      exact sig_ptr (d := voidDecl d) (fty := voidRet fty) hPe hs₁ (by rw [defType_voidDecl, voidRet_params]; exact hds.pmap)
        hds.params (by simpa using hfp) (by rw [unprotoIndirectOk_voidRet]; exact hui) hs₂ hc' hargs
    · subst hca
      have hb0 := argsOK_nil_params (by simpa using hargs)
      obtain ⟨P₀, hP₀, htf⟩ := typed_funDefIn hS.units.typed hdef
      have hdp : (Frontend.Slice.defType (voidDecl d) body).params = [] := by
        have := Progress.typed_params_length htf
        rw [List.map_eq_nil_iff.1 hb0] at this
        rw [defType_voidDecl, voidRet_params]
        exact List.eq_nil_of_length_eq_zero this.symm
      exact sig_noArg hPe hs₁ hdp (by simpa using hfp) (by simpa using hfn) rfl hs₂ hc'
  exact ⟨_, _, .internal hcv hev ⟨p, blk, rfl, ⟨_, by rw [← hm₁']; exact hn⟩, by rw [← hm₁.blocks]; exact hb, halv, hk⟩
    hfi hva hsg (fun x hx => passable_not_indet (hpass x hx)) hallocL (by obtain ⟨pl, hpl⟩ := hconsC; exact ⟨pl, hpl⟩)
    (by rw [hsa]; have := hbl.ext m'.extCalls; rwa [show m''.withExt m'.extCalls = _ from rfl] at this)⟩

/-- What a call returned in memory has of `Typed.memCallOk`: its
arguments typed against `callType`'s parameters, of the call's arity, its
type not variadic, and its callee checked against its declaration. -/
theorem memCallOk_facts {Y : Typed.Ctx} {fl vo : Bool} {fn : Ast.Expr} {cargs fty ty}
    (h : Typed.memCallOk Y fn cargs fty ty fl vo false false = true) :
    Typed.argList Y cargs.toList (Frontend.Slice.callType fty cargs).params fl false vo = true ∧
      Typed.callArity fty cargs = true ∧ fty.variadic = false ∧ Typed.calleeCompat Y fty fn = true ∧
      Frontend.Slice.unprotoCallOk Y.P.functions fn fty cargs = true := by
  simp only [Typed.memCallOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.2, h.1.1.2, h.1.1.1.1.1.1.1.1.2, h.2.1, h.2.2⟩

/-- **C goes wrong at a call returned in memory it cannot make**
(`Step.callUB`): its guards hold of a call `Typed.memCallOk` admits (the
arguments of slice or floating types, `argList_noAbiAt`; the result a
structure or union, with an ABI value; a variadic definition's result not
returned in memory). -/
theorem callUB_mem {vo mem : Bool} (hS : SettingAt ⟨fl, vo, false, false, mem⟩ ps us) {E : C.EnvSpec} {log : List C.Event}
    {fn cargs fty gen ty kids c k a stk m ws fps} {Y : Typed.Ctx}
    (hok : Typed.memCallOk Y fn cargs fty ty fl vo false false = true)
    (hvals : C.valsOf kids = some (ws, fps))
    (hno : ¬ ∃ l s, C.CallStep (srcL ps) E log (.op (.call fn cargs fty gen) ty kids) c k a stk m l s) :
    C.Step (srcL ps) E log (.expr (.op (.call fn cargs fty gen) ty kids) c k a stk m) none .wrong := by
  obtain ⟨hal, hca, -, -, -⟩ := memCallOk_facts hok
  obtain ⟨cc, hcc⟩ := memCallOk_comp hok
  exact C.Step.callUB (C.Plug.here (r' := .hole fps.flatten))
    (Progress.not_fltCallOut (fun x hx => by rw [hS.units.target]; exact (Progress.argList_noAbiAt hal x hx).1)
      (by rw [hcc]; rfl))
    (Progress.not_vaCallOut (fun h hv => Progress.def_retNotCompNA hS.units h (.inr hv))
      (fun h hv => Progress.def_vaFixed hS.units h hv) (fun h hv => Progress.def_vaShape hS.units h hv)
      (by rw [hS.units.target]; rfl) (fun x hx => by rw [hS.units.target]; exact Progress.argList_vaTrail hal hca x hx))
    ⟨Or.inl ⟨Progress.aggsLaidOut_args (fun x hx => (Progress.argList_noAbiAt hal x hx).2),
        Progress.extVarAggs_args (fun x hx => (Progress.argList_noAbiAt hal x hx).2),
        Progress.intVolAgg_none (Progress.units_paramsNotComp hS.units),
        Progress.intAtomicCplx_none (Progress.units_paramsNotAtomicCplx hS.units)⟩,
      Progress.intEnumCall_none (Progress.units_paramsNotEnum hS.units)⟩
    (valsOf_done_kids hvals) hno (rmwOpen_callVals hvals)

/-- The declaration a direct callee names, through `Typed.calleeCompat`:
its type is compatible with the call's. -/
theorem calleeCompat_decl {Y : Typed.Ctx} {fty : FunType} {fn : Ast.Expr} {g : String} {d₀ : FunctionDecl}
    (h : Typed.calleeCompat Y fty fn = true) (hd : directOf fn = some g)
    (hf : Y.P.functions.toList.find? (·.symbol == g) = some d₀) :
    C.funCompatIn (· == ·) (C.EnumCmp.within Y.P.enums) d₀.type fty = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := directOf_some hd
  simp only [Typed.calleeCompat, hf] at h
  exact h

/-- **No environment callee at a direct call returned in memory**, under
the transitional `MemDefsIn`: the callee's declaration has a structure
or union result (`funCompatIn_ret_comp`), so a definition
(`MemDefsIn`), so its symbol's block is no environment function's
(`callTarget_env`). -/
theorem not_lcEnvCallee {fl vo mem : Bool} (hD : MemDefsIn ps) (hl : LowersAt ⟨fl, vo, false, false, mem⟩ (Profiles.retained ps) ps us)
    {a : C.Act} {P : Program} (hP : ps[a.unit]? = some P) {X : ECtx} {a' : Lc.Act} (hAt : AtomR X (a'.ctx us) (srcL ps) a)
    {fn : Ast.Expr} {g : String} (hg : directOf fn = some g) {fty : FunType}
    (hcc : Typed.calleeCompat (actY P a) fty fn = true) {callee : Callee} (hco : CalleeOf X fn callee) {vp : C.Val}
    (hcv : Cfg.calleeVal instrSem (a'.ctx us) a'.temps callee = some vp) {m m' : C.Mem} (hme : MemEq m m')
    (hfb : FunBlocks (srcL ps) m) {c : Nat} (hc : fty.ret.ty = .composite c) :
    ¬ LcEnvCallee us a' m' callee := by
  rintro ⟨v, b', sym, hcv', p, blk, rfl, ⟨s, hn⟩, hb, -, hk⟩
  rw [hcv] at hcv'; cases hcv'
  obtain ⟨d₀, hfd, -⟩ : ∃ d₀, P.functions.toList.find? (·.symbol == g) = some d₀ ∧ True := by
    cases hf : P.functions.toList.find? (·.symbol == g) with
    | some d₀ => exact ⟨d₀, rfl, trivial⟩
    | none =>
      obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := directOf_some hg
      simp [Typed.calleeCompat, actY, hf] at hcc
  obtain ⟨ln, hln, rfl⟩ := hco g hg
  have hsym := hAt.sym g ln hln
  obtain ⟨bg, hres, hvpe⟩ : ∃ bg, (srcL ps).resolve a.unit g = some bg ∧ C.Val.ptr (.blk bg 0 .whole) = .ptr p := by
    simp only [Cfg.calleeVal, hsym, Option.map_eq_some_iff] at hcv
    exact hcv
  cases hvpe
  have hnn : m'.norm (.blk bg 0 .whole) = .blk bg 0 .whole := rfl
  rw [hnn] at hn; cases hn
  rw [← hme.blocks] at hb
  have hnd := callTarget_env hl hP hfd hres hfb hb hk
  obtain ⟨c', hc'⟩ := funCompatIn_ret_comp (calleeCompat_decl hcc hg hfd) hc
  have hds : d₀.symbol = g := by have := _root_.List.find?_some hfd; simpa using this
  exact hD a.unit P d₀ hP (List.mem_of_find?_eq_some hfd) ⟨c', hc'⟩ (hds ▸ hnd)

/-- A call returned in memory to a function of the environment agrees
with every declaration of it in the units (`Lc.ExtSigOK`), vacuously:
the declarations are compatible with the environment's definition and it
with the call (`C.ExtCallOK`), so their results are structures or unions
too (`compat_ret_notComp_l`), which `Lower.unit` declares nothing for
(`sigOf?_comp`). -/
theorem extSigOK_mem {L : C.Linked} {E : C.EnvSpec} {m : C.Mem} {u : Nat} {sym : String} {fty : FunType}
    {argTys : List CType} {vs : List C.Val} {h : Nat} {t : FunType} {knr : Bool} {T : Target} {fl : Bool}
    (hx : C.ExtCallOK L E m u sym fty argTys vs h t knr) {c : Nat} (hc : fty.ret.ty = .composite c)
    (decls : List (List Lc.FuncDecl))
    (hd : ∀ ds ∈ decls, ∀ d ∈ ds, d.name = { name := sym, internal := false } →
      ∃ x ∈ L.funDecls ⟨none, sym⟩, (x.2.type.prototyped = true ∨ x.2.type.params = []) ∧
        sigOf? (L.enums x.1) T x.2.type fl = some d.sig ∧ d.variadic = declVariadic x.2.type) (sig : Sig) :
    Lc.ExtSigOK decls sym sig := by
  intro ds hds d hdm hname
  obtain ⟨x, hxm, -, hxs, -⟩ := hd ds hds d hdm hname
  obtain ⟨⟨-, -, -, -, hdecl⟩, -, ⟨hcall, -⟩⟩ := hx
  obtain ⟨c', hc'⟩ : ∃ c', t.ret.ty = .composite c' := Classical.byContradiction fun hne =>
    compat_ret_notComp_l hcall (fun c' hc' => hne ⟨c', hc'⟩) c hc
  obtain ⟨c'', hc''⟩ : ∃ c'', x.2.type.ret.ty = .composite c'' := Classical.byContradiction fun hne =>
    compat_ret_notComp_l (hdecl x hxm) (fun c'' h => hne ⟨c'', h⟩) c' hc'
  rw [sigOf?_comp hc''] at hxs; cases hxs

/-- A revealed block is a block of the memory after. -/
theorem reveal_blocks {m m' : C.Mem} {b : C.BlockId} {a₀ : Nat} (h : C.Mem.Reveal m b m' a₀) :
    ∃ blk, m'.blocks b = some blk := by
  cases h with
  | known h1 => exact ⟨_, h1⟩
  | fresh => exact ⟨_, by simp [C.Mem.update]; rfl⟩

/-- **`Lc` makes a call returned in memory to the environment** where C
can (`CExt`, as `lc_of_c`'s environment case): it prepares the arguments
as C does, then places the result object (`Lc.CallMemStep.external`) or
cannot (`placeMemRefused`); where the arguments cannot be prepared,
`placeRefused`. -/
theorem lcMemExt_of_c {fl vo mem : Bool} (hS : SettingAt ⟨fl, vo, false, false, mem⟩ ps us) {E : C.EnvSpec}
    {log : List C.Event} {a : C.Act} {a' : Lc.Act}
    {K stk' m₁ m' dst f sig sz al args cargs fty vp vs fps} (hm₁ : MemEq m₁ m')
    (hcv : Cfg.calleeVal instrSem (a'.ctx us) a'.temps f = some vp)
    (hpw : Pw (fun (v : AExpr) w => ValR (a'.ctx us) a'.temps w (some v)) args vs)
    (habi : Pw (AbiTyRAt ((srcL ps).enums a.unit) fl Target.x86_64_linux) (cargs.toList.map (·.ty.ty)) (args.map (·.1)))
    {c : Nat} (hc : fty.ret.ty = .composite c)
    (h : CExt (srcL ps) E log a m₁ cargs fty vp vs fps) :
    ∃ l s, Lc.CallMemStep us log a' K stk' m' dst f sig sz al args l s := by
  obtain ⟨p, b, sb, blk, sym, hu, t, knr, f₀, m₂, abis, m₃, rfl, -, hn, hb, hal', hk, hext, hta, hlen, hx, hsa⟩ := h
  have hev := evalList_of hpw
  have hta' := (toAbiList_c habi hta).ext m'.extCalls
  rw [C.Mem.withAddrs_withExt, hm₁] at hta'
  have hes : Lc.ExtSigOK (us.map (·.decls)) sym sig :=
    extSigOK_mem hext hc (us.map (·.decls)) (decls_protoAt hS.lower sym) sig
  have hcb : CalleeBlock m' (.ptr p) b (.function none sym) :=
    ⟨p, blk, rfl, ⟨_, by rw [← hm₁]; exact hn⟩, by rw [← hm₁.blocks]; exact hb, hal', hk⟩
  by_cases hfull : ∃ m₁ abis m₂ m₃, Cfg.ToAbiList m' ((args.map (·.1)).zip vs) m₁ abis ∧ abis.length = vs.length ∧
      m₁.ExposeClosure vs m₂ ∧ m₂.RevealShared m₃
  · obtain ⟨m₁', abis', m₂', m₃', g₁, g₂, g₃, g₄⟩ := hfull
    generalize hal₃ : m₃'.alloc sz al .untyped (.object true) .unit false = r
    obtain ⟨m₃a, bt⟩ := r
    by_cases hrv : ∃ m₄ a₀, m₃a.Reveal bt m₄ a₀
    · obtain ⟨m₄, a₀, hrv⟩ := hrv
      obtain ⟨blkT, hbT⟩ := reveal_blocks hrv
      exact ⟨_, _, .external (w := 0) hcv hev hcb hes g₁ g₂ g₃ g₄ hal₃ hrv hbT⟩
    · exact ⟨_, _, .placeMemRefused hcv hev hcb hes g₁ g₂ g₃ g₄ hal₃ hrv⟩
  · rcases hsa with hsa | ⟨rfl, m₄, hrs⟩
    · exact ⟨_, _, .placeRefused hcv hev hcb hes ((hm₁.shapeAddrs _).1 hsa) hta' hlen (hx.ext _) hfull⟩
    · rw [C.Mem.withAddrs_none] at hta'
      exact absurd ⟨_, _, _, _, hta', hlen, hx.ext _, hrs.ext _⟩ hfull

/-- **C calls the environment where `Lc` does, for a call returned in
memory** (`CExt`, against `Lc`'s `CallMemStep.external`, `placeRefused`
or `placeMemRefused`): C's `CallStep.externalMem` with the same
arguments, result object and address, the caller waiting as
`FrameRAt.pendingMem`; C's `placeRefused` or `placeMemRefused`; or,
where the call's contract's precondition fails, C goes wrong
(`Step.callPreUB`, `callPreCompUB`), as for a scalar call
(`call_reach`). -/
theorem callMemExt_reach {vo mem : Bool} (hS : SettingAt ⟨fl, vo, false, false, mem⟩ ps us)
    {E : C.EnvSpec} {log : List C.Event} {i : Nat} {K : Lc.Cont} {a' : Lc.Act} {stk' m' fn cargs fty gen ty kids c k bs}
    {a : C.Act} {stk m P} {X : SCtx} {L B n₂ callee sig sz al vs l t'} {Y : Typed.Ctx}
    (hA : ActRAt fl ps us P a { a' with tmps := [] }) (htm : a'.tmps = bs)
    (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E) (hV : X.vars = funcVars a.body)
    (hc : (c = .discard ∧ bs = []) ∨ (bs ≠ [] ∧ c = .tmps bs .discard))
    (hk : LowKAt fl X k L B) (hK : kflat K = (.endFull :: L, B)) (hme : MemEq m m')
    (hstk : StkRAt EM ps us fl stk stk') (hdc : DstChain a'.fn.sig.ret stk')
    (hn₂ : ∀ q, a.resDest = some q → n₂ ≠ resTemp.idx)
    (halT : Typed.argList Y cargs.toList (Frontend.Slice.callType fty cargs).params fl false vo = true)
    (hrm : C.retInMem (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) fty.ret.ty = true)
    (hsz : C.objSize (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) fty.ret.ty = some sz)
    (hal : C.objAlign (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) fty.ret.ty = some al)
    (habi : Pw (AbiTyRAt ((srcL ps).enums a.unit) fl Target.x86_64_linux) (cargs.toList.map (·.ty.ty)) (vs.map (·.1)))
    {kids' vp ws fps}
    (hstar : Star (C.openLTS (srcL ps) E) (.expr (.op (.call fn cargs fty gen) ty kids) c (k.addBases bs) a stk m, log) []
      (.expr (.op (.call fn cargs fty gen) ty kids') c (k.addBases bs) a stk m, log))
    (hcf : ¬ C.ExprConflict (.op (.call fn cargs fty gen) ty kids'))
    (hvals : C.valsOf kids' = some (vp :: ws, fps))
    (hcv : Cfg.calleeVal instrSem (a'.ctx us) a'.temps callee = some vp)
    (hpw : Pw (fun (v : AExpr) w => ValR (a'.ctx us) a'.temps w (some v)) vs ws)
    (hext : CExt (srcL ps) E log a m cargs fty vp ws fps)
    (h : Lc.Step us E log (.stmt (.callMem ⟨n₂⟩ callee sig sz al vs) K a' stk' m') l t') :
    ReachAt fl EM ps us E i (.expr (.op (.call fn cargs fty gen) ty kids) c (k.addBases bs) a stk m, log) l t' := by
  obtain ⟨cc, hcc⟩ := retInMem_comp hrm
  have hT : (srcL ps).target = Target.x86_64_linux := hS.units.target
  have hpe : C.Plug (.op (.call fn cargs fty gen) ty kids') (.op (.call fn cargs fty gen) ty kids')
      (.hole fps.flatten) (.hole fps.flatten) := .here
  have hrmw := rmwOpen_callVals (fn := fn) (cargs := cargs) (fty := fty) (gen := gen) (ty := ty) hvals
  have hnr : noAbiTy (srcL ps).target fty.ret.ty = false := by rw [hcc]; rfl
  have hna : ∀ x ∈ cargs.toList, noAbiTy (srcL ps).target x.ty.ty = false := fun x hx => by
    rw [hT]; exact (Progress.argList_noAbiAt halT x hx).1
  have hva : ∀ n, ¬ C.VarAggs n (cargs.toList.map (·.ty.ty)) := fun n =>
    Progress.varAggs_args (fun x hx => (Progress.argList_noAbiAt halT x hx).2)
  have hext₀ := hext
  obtain ⟨p, b, sb, blk, sym, hu, t, knr, f₀, m₂, abis, m₃, rfl, hncf, hn, hb, halv, hkd, hextok, -, -, -, -⟩ := hext
  cases h with
  | callMemUB hno => exact absurd (lcMemExt_of_c hS hme hcv hpw habi hcc hext₀) hno
  | callMem hcm =>
  cases hcm with
  | internal hcv' _ hcb =>
    rw [hcv] at hcv'; cases hcv'
    obtain ⟨-, hk'⟩ := calleeBlock_c hme hn hb hcb
    rw [hkd] at hk'; cases hk'
  | @external _ _ _ symL m₁L abisL m₂L m₃L m₃'L bt m₄L a₀ blkT w hcv' hev' hcb _ hta hlen hx hrs halloc hrv hbT =>
    rw [hcv] at hcv'; cases hcv'
    rw [evalList_of hpw] at hev'; cases hev'
    obtain ⟨rfl, hk'⟩ := calleeBlock_c hme hn hb hcb
    rw [hkd] at hk'; cases hk'
    have hta' := (toAbiList_lc (tb := (srcL ps).comps a.unit) (te := (srcL ps).enums a.unit) habi hta).ext m.extCalls
    rw [← hme.eq_withExt] at hta'
    have hrs' := hrs.ext m.extCalls
    by_cases hpre : (E.contract sym).pre ((srcL ps).profile a.unit).std (C.Event.eraseLog ((m₃L.withExt m.extCalls).histView log))
        ((m₃L.withExt m.extCalls).argViewsAt (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit)
          (cargs.toList.map (·.ty.ty)) ws) (m₃L.withExt m.extCalls).sharedView
    case neg =>
      exact .inl ⟨(.wrong, log), hstar.trans (Star.single (l := none) ⟨C.Step.callPreUB (L := srcL ps) (E := E) (log := log)
        (c := c) (k := k.addBases bs) (stk := stk) hpe hvals hncf hn hb halv hkd hextok hnr hna (hva _) hpre hta'
        hlen (hx.ext m.extCalls) hrs' hrmw, by simp⟩), .inl trivial⟩
    have hallocC : (m₃L.withExt m.extCalls).alloc sz al .untyped (.object true) .unit false = (m₃'L.withExt m.extCalls, bt) := by
      rw [← alloc_ext, halloc]
    have hstC := C.Step.call hcf (C.CallStep.externalMem (L := srcL ps) (E := E) (log := log) (c := c)
      (k := k.addBases bs) (stk := stk) (sp := w) hpe hvals hncf hn hb halv hkd hextok hnr (hva _) hpre hta'
      hlen (hx.ext m.extCalls) hrs' hrm hsz hal hallocC (hrv.ext m.extCalls) (by simpa using hbT)) hrmw
    have hfr : FrameRAt EM ps us fl
        (.pending sym (.mk 64 (BitVec.ofNat 64 a₀) :: abisL) [] fty.ret (.hole fps.flatten) (c.addTmp bt)
          ((k.addBases bs).addBase bt) { a with outDest := some (.blk bt 0 .whole) })
        (.pending sym (.mk 64 (BitVec.ofNat 64 a₀) :: abisL) [] (some Lc.memRetTy) none K (a'.withRes ⟨n₂⟩ bt)) := by
      rw [addBases_snoc]
      have hA₁ : ActRAt fl ps us P a { a'.withRes ⟨n₂⟩ bt with tmps := [] } := hA.temps _ fun q hq => by
        simp only [Lc.Act.withRes, Cfg.Temps.set]
        split
        · next h => exact absurd (congrArg (fun x : ATemp => x.2.idx) h).symm (hn₂ q hq)
        · rfl
      refine .pendingMem (P := P) (X := X) ⟨hA₁.prog, hA₁.unit, hA₁.fn, hA₁.slots, hA₁.ok, hA₁.va, hA₁.res, hA₁.resVal,
        hA₁.tmps⟩ (by simp [Lc.Act.withRes, htm]) (by simp) hX hV ⟨_, rfl⟩ ?_ hk hK hrm ⟨bt, rfl⟩
      rcases hc with ⟨rfl, rfl⟩ | ⟨-, rfl⟩ <;> rfl
    exact .inr ⟨i, (_, log ++ [.extCall _ _ _]), .inl (plus_of_star_step hstar ⟨hstC, rfl⟩), .inl <| .wait
      (.cons hfr hstk) (fun _ => ⟨.inr ⟨rfl, rfl, by simp [Lc.Act.withRes]⟩, by simpa [Lc.Act.withRes] using hdc⟩)
      (by exact ((memEq_withExt (m₄L.update bt { blkT with shared := true }) m.extCalls).recordExt _ _ _).pushView)⟩
  | @placeRefused _ _ _ symL f' m₁L abisL m₂L hcv' hev' hcb _ hsa hta hlen hx hnoL =>
    rw [hcv] at hcv'; cases hcv'
    rw [evalList_of hpw] at hev'; cases hev'
    obtain ⟨rfl, hk'⟩ := calleeBlock_c hme hn hb hcb
    rw [hkd] at hk'; cases hk'
    have hta' := (toAbiList_lc (tb := (srcL ps).comps a.unit) (te := (srcL ps).enums a.unit) habi hta).ext m.extCalls
    rw [C.Mem.withAddrs_withExt, ← hme.eq_withExt] at hta'
    have hno : ¬ C.ExtPrep (srcL ps) a.unit m (cargs.toList.map (·.ty.ty)) ws := by
      rintro ⟨m₁c, abisc, m₂c, m₃c, g₁, g₂, g₃, g₄⟩
      have g₁' := (toAbiList_c habi g₁).ext m'.extCalls
      rw [hme] at g₁'
      exact hnoL ⟨_, _, _, _, g₁', g₂, g₃.ext _, g₄.ext _⟩
    by_cases hsome : C.ExtPreSome (srcL ps) E log a.unit sym m (cargs.toList.map (·.ty.ty)) ws
    case neg =>
      exact .inl ⟨(.wrong, log), hstar.trans (Star.single (l := none) ⟨C.Step.callPreCompUB (L := srcL ps) (E := E)
        (log := log) (c := c) (k := k.addBases bs) (stk := stk) hpe hvals hncf hn hb halv hkd hextok hnr hna (hva _)
        ⟨_, _, _, _, (hme.shapeAddrs _).2 hsa, hta', hlen, hx.ext m.extCalls⟩ hno hsome hrmw, by simp⟩), .inl trivial⟩
    have hstC := C.Step.call hcf (C.CallStep.placeRefused (L := srcL ps) (E := E) (log := log) (c := c)
      (k := k.addBases bs) (stk := stk) hpe hvals hncf hn hb halv hkd hextok hnr (hva _) hsome hno) hrmw
    exact .inr ⟨i, (.refused, log), .inl (plus_of_star_step hstar ⟨hstC, by simp⟩), .inl .refused⟩
  | @placeMemRefused _ _ _ symL m₁L abisL m₂L m₃L m₃'L bt hcv' hev' hcb _ hta hlen hx hrs halloc hnrv =>
    rw [hcv] at hcv'; cases hcv'
    rw [evalList_of hpw] at hev'; cases hev'
    obtain ⟨rfl, hk'⟩ := calleeBlock_c hme hn hb hcb
    rw [hkd] at hk'; cases hk'
    have hta' := (toAbiList_lc (tb := (srcL ps).comps a.unit) (te := (srcL ps).enums a.unit) habi hta).ext m.extCalls
    rw [← hme.eq_withExt] at hta'
    have hrs' := hrs.ext m.extCalls
    by_cases hpre : (E.contract sym).pre ((srcL ps).profile a.unit).std (C.Event.eraseLog ((m₃L.withExt m.extCalls).histView log))
        ((m₃L.withExt m.extCalls).argViewsAt (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit)
          (cargs.toList.map (·.ty.ty)) ws) (m₃L.withExt m.extCalls).sharedView
    case neg =>
      exact .inl ⟨(.wrong, log), hstar.trans (Star.single (l := none) ⟨C.Step.callPreUB (L := srcL ps) (E := E) (log := log)
        (c := c) (k := k.addBases bs) (stk := stk) hpe hvals hncf hn hb halv hkd hextok hnr hna (hva _) hpre hta'
        hlen (hx.ext m.extCalls) hrs' hrmw, by simp⟩), .inl trivial⟩
    have hallocC : (m₃L.withExt m.extCalls).alloc sz al .untyped (.object true) .unit false = (m₃'L.withExt m.extCalls, bt) := by
      rw [← alloc_ext, halloc]
    have hnrv' : ¬ ∃ m₄ a₀, (m₃'L.withExt m.extCalls).Reveal bt m₄ a₀ := fun ⟨m₄, a₀, hr⟩ =>
      hnrv ⟨_, _, by simpa using hr.ext m₃'L.extCalls⟩
    have hstC := C.Step.call hcf (C.CallStep.placeMemRefused (L := srcL ps) (E := E) (log := log) (c := c)
      (k := k.addBases bs) (stk := stk) hpe hvals hncf hn hb halv hkd hextok hnr (hva _) hpre hta'
      hlen (hx.ext m.extCalls) hrs' hrm hsz hal hallocC hnrv') hrmw
    exact .inr ⟨i, (.refused, log), .inl (plus_of_star_step hstar ⟨hstC, by simp⟩), .inl .refused⟩

/-- **The call of a call returned in memory** (`MSAt.memExpr` with only
the `callMem` left, against `Lc` at it): C catches up on the operands
(`memCallReady_of`) and makes the call `Lc` makes (`callMem_enter`), or
goes wrong (`callUB_mem`); `Lc` making no call while C does is refuted
(`lcMem_of_c`, `lcMemExt_of_c`). To an environment function, C makes
the call `Lc` makes, or refuses it, or goes wrong (`callMemExt_reach`). -/
theorem callMem_reach {vo mem : Bool} (hS : SettingAt ⟨fl, vo, false, false, mem⟩ ps us)
    {E : C.EnvSpec} {log : List C.Event} {i : Nat} {K : Lc.Cont} {a' : Lc.Act} {stk' m' fn cargs fty gen ty kids c k bs}
    {a : C.Act} {stk m P} {X : SCtx} {L B n code n' n₂ callee sig sz al vs l t'}
    (hA : ActRAt fl ps us P a { a' with tmps := [] }) (htm : a'.tmps = bs)
    (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E) (hV : X.vars = funcVars a.body)
    (hm : MemMRAt X.E (a'.ctx us) a'.temps m fl (.op (.call fn cargs fty gen) ty kids) n code n')
    (hcode : code = [.callMem ⟨n₂⟩ callee sig sz al vs])
    (hc : (c = .discard ∧ bs = []) ∨ (bs ≠ [] ∧ c = .tmps bs .discard))
    (hk : LowKAt fl X k L B) (hK : kflat K = (.endFull :: L, B)) (hme : MemEq m m')
    (hstk : StkRAt EM ps us fl stk stk') (hdc : DstChain a'.fn.sig.ret stk')
    (hinv : InvAt ⟨fl, vo, false, false, mem⟩ ps (.expr (.op (.call fn cargs fty gen) ty kids) c (k.addBases bs) a stk m))
    (hn₂ : ∀ q, a.resDest = some q → n₂ ≠ resTemp.idx)
    (h : Lc.Step us E log (.stmt (.callMem ⟨n₂⟩ callee sig sz al vs) K a' stk' m') l t') :
    ReachAt fl EM ps us E i (.expr (.op (.call fn cargs fty gen) ty kids) c (k.addBases bs) a stk m, log) l t' := by
  cases hm with
  | @op _ _ _ _ _ kf ks _ cc _ n₁ ca _ _ _ _ _ hcal hargs _ hrm _ _ _ hsig hsz hal hat hco _ _ _ =>
  obtain ⟨rfl, rfl⟩ : cc = [] ∧ ca = [] := by
    have := congrArg List.length hcode
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
  cases hcode
  have hAt : AtomR (funcCtx Target.x86_64_linux P a.body).E (a'.ctx us) (srcL ps) a := hA.atomR hS.lower
  rw [← hX] at hAt
  have hE : X.E.P.enums = (actY P a).P.enums := by rw [hX]; rfl
  obtain ⟨P', hP', hty, hgr, hok⟩ := hinv.memOp hrm
  rw [hA.prog] at hP'; cases hP'
  rcases memCallReady_of (E := E) (log := log) (c := c) (k := k.addBases bs) (stk := stk) hAt hE hcal hargs hgr hty with
    hbad | ⟨kids', vp, ws, fps, hstar, hcf, hvals, hcv, hpw⟩
  · exact .inl hbad
  obtain ⟨halT, -, hfv, hcc, hup⟩ := memCallOk_facts hok
  -- The call's facts at the caller's unit of C.
  have hT : (srcL ps).target = Target.x86_64_linux := hS.units.target
  have hcs : (srcL ps).comps a.unit = P.composites := CStep.comps_of_unit hA.prog
  have hes : (srcL ps).enums a.unit = P.enums := CStep.enums_of_unit hA.prog
  rw [hX] at hrm hsz hal hsig hat
  have hrm' : C.retInMem (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) fty.ret.ty = true := by
    rw [hT, hcs, hes]; exact hrm
  have hsz' : C.objSize (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) fty.ret.ty = some sz := by
    rw [hT, hcs, hes]; exact hsz
  have hal' : C.objAlign (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) fty.ret.ty = some al := by
    rw [hT, hcs, hes]; exact hal
  have hsig' : sigOf? ((srcL ps).enums a.unit) Target.x86_64_linux (memCallType (Frontend.Slice.callType fty cargs)) fl =
      some sig := by
    rw [hes]; exact hsig
  have habi : Pw (AbiTyRAt ((srcL ps).enums a.unit) fl Target.x86_64_linux) (cargs.toList.map (·.ty.ty)) (vs.map (·.1)) := by
    rw [hes]; exact argList_abi halT hat
  obtain ⟨hcd, -⟩ := callee_cases hS.lower hA.prog hAt hcc hup hco hcv (hinv.funs m rfl)
  by_cases hC : ∃ l s, C.CallStep (srcL ps) E log (.op (.call fn cargs fty gen) ty kids') c (k.addBases bs) a stk m l s
  case neg =>
    exact .inl ⟨(.wrong, log), hstar.trans (Star.single (l := none) ⟨callUB_mem hS hok hvals hC, by simp⟩), .inl trivial⟩
  obtain ⟨_, _, hcs'⟩ := hC
  rcases cstep_mem_at hS.units hvals hrm' hcs' with hCI | hext
  rotate_left
  · exact callMemExt_reach hS hA htm hX hV hc hk hK hme hstk hdc hn₂ halT hrm' hsz' hal' habi hstar hcf hvals hcv hpw hext h
  cases h with
  | callMemUB hno =>
    exact absurd (lcMem_of_c hS hme hcv hpw habi hsig' hfv (Y := actY P a) (by rw [hes]; rfl) halT hcd hrm' hsz' hal' hCI) hno
  | callMem hcm =>
    cases hcm with
    | internal hcv' hev' hcb hfi _ _ _ halloc _ hbind =>
      rw [hcv] at hcv'; cases hcv'
      rw [evalList_of hpw] at hev'; cases hev'
      obtain ⟨p, rfl⟩ : ∃ p, vp = .ptr p := by
        obtain ⟨p, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hvp, -⟩ := hCI
        exact ⟨p, hvp⟩
      exact callMem_enter hS hA htm hX hV hc hk hK hme hstk hdc hn₂ hrm' hsz' hal' habi hstar hcf hvals hpw hCI hcb hfi
        halloc hbind
    | external hcv' _ hcb | placeRefused hcv' _ hcb | placeMemRefused hcv' _ hcb =>
      rw [hcv] at hcv'; cases hcv'
      obtain ⟨p, b, s, blk, u, sym, d, body, n, al₀, m₀C, btC, -, -, -, rfl, -, hn, hb, -, hkd, -⟩ := hCI
      obtain ⟨-, hk'⟩ := calleeBlock_c hme hn hb hcb
      rw [hkd] at hk'; cases hk'

/-- **A step of the target from the match of a call returned in memory
unfolded** (`MSAt.memExpr` at `MemMRAt.op`, the target's statement no
stutter): at its lone `callMem`, `callMem_reach`; else a step of the
operands' code, `memExpr_kidStep`. -/
theorem memExpr_opStep {vo mem : Bool} (hS : SettingAt ⟨fl, vo, false, false, mem⟩ ps us)
    {E : C.EnvSpec} {log : List C.Event} {i S K a' stk' m' fn args fty gen ty kids c k bs a stk m l t' P}
    {X : SCtx} {n code n' L B}
    (hA : ActRAt fl ps us P a { a' with tmps := [] }) (htm : a'.tmps = bs)
    (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E) (hV : X.vars = funcVars a.body)
    (hm : MemMRAt X.E (a'.ctx us) a'.temps m fl (.op (.call fn args fty gen) ty kids) n code n')
    (hc : (c = .discard ∧ bs = []) ∨ (bs ≠ [] ∧ c = .tmps bs .discard))
    (hk : LowKAt fl X k L B) (hcode : cfg S K = (code ++ .endFull :: L, B)) (hme : MemEq m m') (hi : meas S K ≤ i)
    (hstk : StkRAt EM ps us fl stk stk') (hdc : DstChain a'.fn.sig.ret stk')
    (hinv : InvAt ⟨fl, vo, false, false, mem⟩ ps (.expr (.op (.call fn args fty gen) ty kids) c (k.addBases bs) a stk m))
    (hns : NoStutter S K) (hres : ActRes a'.fn S K)
    (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl EM ps us E i (.expr (.op (.call fn args fty gen) ty kids) c (k.addBases bs) a stk m, log) l t' := by
  by_cases hlone : ∃ d f sg sz al vs, code = [.callMem d f sg sz al vs]
  · obtain ⟨⟨n₂⟩, f, sg, sz, al, vs, rfl⟩ := hlone
    obtain ⟨rfl, hK₁⟩ := cfg_consD (S := S) (by rw [hcode]; rfl) hns
    have hK : kflat K = (.endFull :: L, B) := by
      have h₂ : (kflat K).2 = B := congrArg Prod.snd hcode
      exact Prod.ext hK₁ h₂
    have hn₂ : ∀ q, a.resDest = some q → n₂ ≠ resTemp.idx := fun q hq he =>
      (hres (hA.memBody hq)).2 (by simp [stWrites, he])
    exact callMem_reach hS hA htm hX hV hm rfl hc hk hK hme hstk hdc hinv hn₂ h
  · have hcm : ∀ d f sg sz al vs, code ≠ [.callMem d f sg sz al vs] := fun d f sg sz al vs he =>
      hlone ⟨d, f, sg, sz, al, vs, he⟩
    have hnc : NotCall S := by
      intro x hx
      subst hx
      cases code with
      | nil => obtain ⟨h₁, -⟩ := cfg_consD (S := .instr x) (by rw [hcode]; rfl) hns; cases h₁
      | cons s rest =>
        obtain ⟨rfl, -⟩ := cfg_consD (S := .instr x) (by rw [hcode]; rfl) hns
        have := hm.callFree.head
        cases x <;> simp_all [St.callFree, Cfg.isCall]
    exact memExpr_kidStep hS hA htm hX hV hm hc hk hcode hme hi hstk hdc hinv hnc hns hres hcm h

/-- **A step of the target from the match of a call returned in memory**
(`MSAt.memExpr`, the target's statement no stutter): before the
unfolding, C unfolds (`memExpr_unfold`) and then steps as at the unfolded
node (`memExpr_opStep`); after the call, at `endFull` (`memExpr_end`). -/
theorem memExpr_step {vo mem : Bool} (hS : SettingAt ⟨fl, vo, false, false, mem⟩ ps us)
    {E : C.EnvSpec} {log : List C.Event} {i S K a' stk' m' e c k bs a stk m l t' P}
    {X : SCtx} {n code n' L B}
    (hA : ActRAt fl ps us P a { a' with tmps := [] }) (htm : a'.tmps = bs)
    (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E) (hV : X.vars = funcVars a.body)
    (hm : MemMRAt X.E (a'.ctx us) a'.temps m fl e n code n')
    (hc : (c = .discard ∧ bs = [] ∧ ∀ v fp, e ≠ .val v fp) ∨ (bs ≠ [] ∧ c = .tmps bs .discard))
    (hk : LowKAt fl X k L B) (hcode : cfg S K = (code ++ .endFull :: L, B)) (hme : MemEq m m') (hi : meas S K ≤ i)
    (hstk : StkRAt EM ps us fl stk stk') (hdc : DstChain a'.fn.sig.ret stk')
    (hinv : InvAt ⟨fl, vo, false, false, mem⟩ ps (.expr e c (k.addBases bs) a stk m))
    (hns : NoStutter S K) (hres : ActRes a'.fn S K)
    (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl EM ps us E i (.expr e c (k.addBases bs) a stk m, log) l t' := by
  have hc' : (c = .discard ∧ bs = []) ∨ (bs ≠ [] ∧ c = .tmps bs .discard) := by
    rcases hc with ⟨h₁, h₂, -⟩ | h₁
    · exact .inl ⟨h₁, h₂⟩
    · exact .inr h₁
  cases hm with
  | @src fn args fty gen ty c₀ l₀ _ _ _ _ hlow hcf hrm =>
    have hAt : AtomR (funcCtx Target.x86_64_linux P a.body).E (a'.ctx us) (srcL ps) a := hA.atomR hS.lower
    rw [← hX] at hAt
    have hE : X.E.P.enums = (actY P a).P.enums := by rw [hX]; rfl
    obtain ⟨P', hP', hty⟩ := hinv.memSrc hrm
    rw [hA.prog] at hP'; cases hP'
    have hm₀ : MemMRAt X.E (a'.ctx us) a'.temps m fl (.src (.mk (.call fn args fty gen) ty c₀ l₀)) n code n' :=
      .src hlow hcf hrm
    have hm' := hm₀.unfold hAt.T hE hty
    rcases (RStep.red (L := srcL ps) (a := a) (m := m) (C.Red.unfold (n := .call fn args fty gen) (ty := ty)
        (cat := c₀) (loc := l₀) rfl)).plus (E := E) (c := c) (k := k.addBases bs) (stk := stk) (log := log) with hp | hb
    · exact ReachAt.pre hp.star (memExpr_opStep hS hA htm hX hV hm' hc' hk hcode hme hi hstk hdc
        (InvAt.star hS.units hS.objs (SettingAt.novol hS) hp.star hinv) hns hres h)
    · exact .inl hb
  | op hcal hargs hq hrm hna hnf hva hsig hsz hal hat hco hcf hkne hdir =>
    exact memExpr_opStep hS hA htm hX hV (.op hcal hargs hq hrm hna hnf hva hsig hsz hal hat hco hcf hkne hdir) hc' hk hcode hme hi
      hstk hdc hinv hns hres h
  | done hle =>
    exact memExpr_end hA htm hX hV hc hk hcode hme hstk hdc hinv hns h

end

end VerifiedCC.Proof.Lower
