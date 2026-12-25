/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.MemStep
import VerifiedCC.Proof.Lower.SimCall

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
  ∃ p b s blk sym, vp = .ptr p ∧ m.norm p = .blk b 0 s ∧ m.blocks b = some blk ∧ blk.kind = .function none sym

/-- **A call C makes at the root call node of a call returned in
memory** is into a definition whose result is returned in memory, or to
an environment function. -/
theorem cstep_mem_at {fl vo va mem : Bool} {L : C.Linked} (hU : Progress.UnitsAt ⟨fl, vo, va, mem⟩ L)
    {E : C.EnvSpec} {log : List C.Event} {c k a stk m fn cargs fty gen ty kids vp vs fps l s}
    (hv : C.valsOf kids = some (vp :: vs, fps))
    (hrm : C.retInMem L.target (L.comps a.unit) (L.enums a.unit) fty.ret.ty = true)
    (h : C.CallStep L E log (.op (.call fn cargs fty gen) ty kids) c k a stk m l s) :
    CIntMem L a m cargs fty vp vs fps ∨ CExtB m vp := by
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
  | external hp hv' _ hn hb _ hk | placeRefused hp hv' _ hn hb _ hk | externalMem hp hv' _ hn hb _ hk
  | placeMemRefused hp hv' _ hn hb _ hk =>
    obtain ⟨h1, -⟩ := plug_vals_root hv hN hp
    cases h1
    rw [hv] at hv'
    simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hv'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv'
    exact .inr ⟨_, _, _, _, _, rfl, hn, hb, hk⟩

end VerifiedCC.Proof.Lower
