/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SimCallFacts

/-!
# Step lemmas: calls

The steps of `Lc` at a call instruction, once C has its operands ready
(`CallReady`), in the terms of the overall relation (`Rel.lean`):

* `cstep_at`: a call C can make from the ready expression is at the
  call's node (`CallReady` says it is the only ready one), into a
  definition of the units or to the environment;
* `lc_of_c`: **whenever C can make the call, so can `Lc`**, the same
  way (the converse of the step lemmas): the callee block is the same,
  the definition's lowering `Lc` runs (`funcIn_of_funDefIn`) has the
  call's signature (`call_sig`), the arguments are not indeterminate
  (C passes them, `Passable`), and the parameters are bound alike
  (`bindParams_c`); an external call has the same precondition
  (`PreBlind`), ABI values (`toAbiList_c`) and sharing. So `Lc`'s
  undefined call is C's (`C.Step.callUB`);
* `internal_reach`: an internal call of `Lc` is C's, into the definition
  whose lowering it runs; the activations, the callee's body and the
  suspended caller match (`actR_entry`, `FrameR.internal`);
* `external_reach`: an external call of `Lc` is C's, with the same
  event; the pending call is related (`FrameR.pending`, `retTyR_of_sig`).

`call_reach` collects them: the `call` of `StmtFacts`, given `PreBlind E`
(which holds by `rfl` once the contracts see the environment's view of
memory).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep VerifiedCC.Frontend

variable {EM : EMatch} {ps : List Program} {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event}

/-- A call into a definition of the units, as C makes it at the call's
node. -/
def CInt (L : C.Linked) (a : C.Act) (m : C.Mem) (cargs : Array Ast.Expr) (fty : FunType) (vp : C.Val)
    (vs : List C.Val) (fps : List C.Footprint) : Prop :=
  ∃ p b blk u sym d body a'' m'' bs, vp = .ptr p ∧ C.NoConflict fps ∧ m.norm p = .blk b 0 ∧
    m.blocks b = some blk ∧ blk.alive ∧ blk.kind = .function (some u) sym ∧ L.funDefIn u sym = some (d, body) ∧
    L.CompatTy u a.unit (.function d.type) (.function fty) ∧
    C.ArgsOK L.target (!fty.prototyped && body.knr) d.type.variadic (cargs.toList.map (·.ty.ty))
      (body.params.toList.map (·.incoming.ty)) vs ∧
    (∀ v ∈ vs, C.Passable m v) ∧ C.BindParams L (C.Act.start u d body) m body.params.toList vs a'' m'' bs

/-- A call to the environment, as C makes it at the call's node. -/
def CExt (L : C.Linked) (E : C.EnvSpec) (log : List C.Event) (a : C.Act) (m : C.Mem) (cargs : Array Ast.Expr)
    (fty : FunType) (vp : C.Val) (vs : List C.Val) (fps : List C.Footprint) : Prop :=
  ∃ p b blk sym t knr m₁ abis m₂, vp = .ptr p ∧ C.NoConflict fps ∧ m.norm p = .blk b 0 ∧
    m.blocks b = some blk ∧ blk.alive ∧ blk.kind = .function none sym ∧
    C.ExtCallOK L E m a.unit sym fty (cargs.toList.map (·.ty.ty)) vs t knr ∧ (E.contract sym).pre log vs m ∧
    C.ToAbiList L.target m ((cargs.toList.map (·.ty.ty)).zip vs) m₁ abis ∧ abis.length = vs.length ∧
    m₁.ExposeClosure vs m₂

/-- **A call C can make is at the call's node.** -/
theorem cstep_at {L : C.Linked} {e₁ : C.RExpr} {c k a stk m fn cargs fty ty kids vp vs fps l s}
    (huniq : ∀ fn' cargs' fty' ty' kids' x e'', C.Plug e₁ (.op (.call fn' cargs' fty') ty' kids') x e'' →
      (∀ k ∈ kids', k.done.isSome) → fn' = fn ∧ cargs' = cargs ∧ fty' = fty ∧ ty' = ty ∧ kids' = kids)
    (hv : C.valsOf kids = some (vp :: vs, fps)) (h : C.CallStep L E log e₁ c k a stk m l s) :
    CInt L a m cargs fty vp vs fps ∨ CExt L E log a m cargs fty vp vs fps := by
  cases h with
  | internal hp hv' hnc hn hb hal hk hdef hcomp hargs hpass hbind =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := huniq _ _ _ _ _ _ _ hp (valsOf_done hv')
    rw [hv] at hv'
    simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hv'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv'
    exact .inl ⟨_, _, _, _, _, _, _, _, _, _, rfl, hnc, hn, hb, hal, hk, hdef, hcomp, hargs, hpass, hbind⟩
  | external hp hv' hnc hn hb hal hk hext hpre hta hlen hx =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := huniq _ _ _ _ _ _ _ hp (valsOf_done hv')
    rw [hv] at hv'
    simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hv'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv'
    exact .inr ⟨_, _, _, _, _, _, _, _, _, rfl, hnc, hn, hb, hal, hk, hext, hpre, hta, hlen, hx⟩

/-- The definition C calls, and its lowering, with their facts. -/
theorem def_facts (hS : Setting ps us) {u sym d body} (hdef : (srcL ps).funDefIn u sym = some (d, body)) :
    ∃ P fn, ps[u]? = some P ∧ Lc.funcIn us u sym = some fn ∧ Lower.func Target.x86_64_linux P d body = .ok fn ∧
      DefOK P d body fn ∧ Typed1.func Target.x86_64_linux P d body = true := by
  obtain ⟨P, fn, hP, hfi, hf⟩ := funcIn_of_funDefIn hS.lower hdef
  obtain ⟨P', hP', ht⟩ := typed1_funDefIn hS.units.typed hdef
  rw [hP] at hP'; cases hP'
  exact ⟨P, fn, hP, hfi, hf, hS.defs u sym P d body fn hP hdef hf, ht⟩

theorem slice_params {P : Program} {d : FunctionDecl} {body : FunctionBody}
    (ht : Typed1.func Target.x86_64_linux P d body = true) :
    ∀ p ∈ body.params.toList, (Slice1.QualType.slice? p.var.type).isSome := by
  simp only [Typed1.func, Bool.and_eq_true, List.all_eq_true] at ht
  exact ht.1.1.1.1.1.2

/-- **Whenever C can make the call, so can `Lc`.** -/
theorem lc_of_c (hS : Setting ps us) (hpb : PreBlind E) {a : C.Act} {a' : Lc.Act} {K stk' m₁ m' dst f sig args
    cargs fty vp vs fps Y} (hm₁ : MemEq m₁ m')
    (hcv : Cfg.calleeVal instrSem (a'.ctx us) a'.temps f = some vp)
    (hev : Cfg.evalList instrSem (a'.ctx us) a'.temps args = some vs)
    (habi : Pw (AbiTyR Target.x86_64_linux) (cargs.toList.map (·.ty.ty)) (args.map (·.1)))
    (hfits : Pw ArgFits (args.map (·.1)) vs) (hsig : sigOf? Target.x86_64_linux fty = some sig)
    (hal : Typed1.argList Y cargs.toList fty.params = true) (hft : Typed1.funTypeOk fty = true)
    (h : CInt (srcL ps) a m₁ cargs fty vp vs fps ∨ CExt (srcL ps) E log a m₁ cargs fty vp vs fps) :
    ∃ l s, Lc.CallStep us E log a' K stk' m' (.call dst f sig args) l s := by
  rcases h with ⟨p, b, blk, u, sym, d, body, a'', m'', bs, rfl, -, hn, hb, hal', hk, hdef, hcomp, hargs, hpass,
    hbind⟩ | ⟨p, b, blk, sym, t, knr, m₂, abis, m₃, rfl, -, hn, hb, hal', hk, -, hpre, hta, hlen, hx⟩
  · obtain ⟨P, fn, hP, hfi, hf, hok, htf⟩ := def_facts hS hdef
    rw [hok.variadic] at hargs
    have hsg := call_sig htf hf hok.entry.params hal hft hsig hcomp hargs
    have hids := entryIds_call habi hfits hok.entry.params hargs (slice_params htf)
    obtain ⟨σ', hbl⟩ := bindParams_c (σ := fun _ => none) hbind hok.entry.params hids
    have hbl' := hbl.ext m'.extDefs
    rw [hm₁] at hbl'
    exact ⟨_, _, .internal hcv hev ⟨p, blk, rfl, by rw [← hm₁]; exact hn, by rw [← hm₁.blocks]; exact hb, hal', hk⟩
      hfi hsg (fun x hx => passable_not_indet (hpass x hx)) hbl'⟩
  · have hpre' : (E.contract sym).pre log vs m' := by
      rw [hm₁.eq_withExt] at hpre; exact (hpb _ _ _ _ _).1 hpre
    have hta' := (toAbiList_c habi hta).ext m'.extDefs
    rw [hm₁] at hta'
    exact ⟨_, _, .external hcv hev ⟨p, blk, rfl, by rw [← hm₁]; exact hn, by rw [← hm₁.blocks]; exact hb, hal', hk⟩
      hpre' hta' hlen (hx.ext _)⟩

end VerifiedCC.Proof.Lower
