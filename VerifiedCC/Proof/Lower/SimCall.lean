/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SimCallFacts
import VerifiedCC.Proof.Lower.SimCallVa
import VerifiedCC.Proof.Lower.Progress
import VerifiedCC.Proof.Lower.Assemble
import VerifiedCC.Proof.Lower.SliceFacts
import VerifiedCC.Proof.Common.CompatSig
import VerifiedCC.Proof.Lower.CallTarget
import VerifiedCC.C.RevealSharedFacts

/-!
# Step lemmas: calls

The steps of `Lc` at a call instruction, once C has its operands ready
(`CallReady`), in the terms of the overall relation (`Rel.lean`):

* `cstep_at`: a call C can make from the ready expression is at the
  call's node (`CallReady` says it is the only ready one), into a
  definition of the units that is not variadic (`CInt`), into a
  variadic one (`CIntVa`), or to the environment (`CExt`);
* `lc_of_c`: **whenever C can make the call, so can `Lc`**, the same
  way (the converse of the step lemmas): the callee block is the same,
  the definition's lowering `Lc` runs (`funcIn_of_funDefInAt`) has the
  call's signature, or, for a variadic one, one the call's fits
  (`IR.SigFits`: `call_sigFits_va`) (`call_sig` for a prototyped definition,
  `call_sig_def` through `Slice.CallDefOK` for the unit's own one without
  a prototype, `call_sig_old` for another unit's old-style one called
  through a prototype, `call_sig_noArg` for another unit's one reached
  with no argument through `T f();`, `call_sig_ptr` for one reached
  through a pointer to a function type without a prototype), the arguments are not indeterminate
  (C passes them, `Passable`), and the parameters are bound alike
  (`bindParams_c`); a call into a variadic definition binds the named
  arguments alike and lays the trailing ones out in the same two new
  blocks (`IR.VaEntry.va`, `SimCallVa.lean`); an external call has the same ABI values
  (`toAbiList_c`) and sharing. `Lc` checks no precondition of a library
  clause, which C checks at the calling unit's edition (the contracts
  see `Mem.sharedView`, without the `extCalls` only C's memory records). So
  `Lc`'s undefined call is C's (`C.Step.callUB`);
* `call_reach`, the calls of `stmtAt_reach`: an
  internal call of `Lc` is C's, into the definition whose lowering it
  runs (`C.CallStep.internalVa` for a variadic one, `memEq_vaEntry`); the activations, the callee's body and the suspended caller match
  (`actR_entry`, `FrameRAt.internal`). An external call of `Lc` is C's,
  with the same event, when C's precondition holds on the memory after
  the sharing this call chose; the pending call is related
  (`FrameRAt.pending`, `retTyR_of_sig`). When it fails there, C goes
  silently `wrong` at that placement (`C.Step.callPreUB`; with no call
  step at all, `C.Step.callUB`), the bad prefix that every continuation
  of `Lc` refines. An undefined call of
  `Lc` is C's (`lc_of_c`).

Each holds at the flag `fl` of the lowering (`SettingAt fl`, `MSAt`,
`InvAt fl`, `CallReadyAt fl`, `ReachAt fl`): at `true` a call passes and
returns floating values (`AbiTyRAt`, `RetTyRAt` at `true`), the
received types of the callee's parameters are the declared ones up to
typedef names (`SF.defIncomingTyAt`, from `Slice.checkFunction` at the
flag), and the
units' calls have types with ABI values (`Progress.argList_noAbiAt`,
`funType_noAbiAt`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

variable {mem : Bool}

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep VerifiedCC.Frontend

variable {EM : EMatch} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event}

/-- A call into a definition of the units that is not variadic, as C
makes it at the call's node (`C.CallStep.internal`,
`C.CallStep.internalVol`). -/
def CInt (L : C.Linked) (a : C.Act) (m : C.Mem) (cargs : Array Ast.Expr) (fty : FunType) (vp : C.Val)
    (vs : List C.Val) (fps : List C.Footprint) : Prop :=
  ∃ p b s blk u sym d body a'' m'' bs, vp = .ptr p ∧ C.NoConflict fps ∧ m.norm p = .blk b 0 s ∧
    m.blocks b = some blk ∧ blk.alive ∧ blk.kind = .function (some u) sym ∧ L.funDefIn u sym = some (d, body) ∧
    d.type.variadic = false ∧ L.CompatTy u a.unit (.function d.type) (.function fty) ∧
    C.ArgsOK L.target (L.CompatTy a.unit u) (!fty.prototyped && body.knr) d.type.variadic (cargs.toList.map (·.ty.ty))
      (body.params.toList.map (·.incoming.ty.nonAtomic)) vs ∧
    (∀ v ∈ vs, C.Passable m v) ∧ C.BindParams L (C.Act.start u d body) m body.params.toList vs a'' m'' bs

/-- A call into a variadic definition of the units, as C makes it at
the call's node (`C.CallStep.internalVa`): the named parameters bound to
the first arguments, the rest laid out (`C.vaLayout`) in two areas that
have a placement. -/
def CIntVa (L : C.Linked) (a : C.Act) (m : C.Mem) (cargs : Array Ast.Expr) (fty : FunType) (vp : C.Val)
    (vs : List C.Val) (fps : List C.Footprint) : Prop :=
  ∃ p b s blk u sym d body a'' m'' bs gp fo o lay osz, vp = .ptr p ∧ C.NoConflict fps ∧ m.norm p = .blk b 0 s ∧
    m.blocks b = some blk ∧ blk.alive ∧ blk.kind = .function (some u) sym ∧ L.funDefIn u sym = some (d, body) ∧
    d.type.variadic = true ∧ L.CompatTy u a.unit (.function d.type) (.function fty) ∧
    C.ArgsOK L.target (L.CompatTy a.unit u) (!fty.prototyped && body.knr) d.type.variadic (cargs.toList.map (·.ty.ty))
      (body.params.toList.map (·.incoming.ty.nonAtomic)) vs ∧
    (∀ v ∈ vs, C.Passable m v) ∧
    C.BindParams L (C.Act.start u d body) m body.params.toList (vs.take body.params.size) a'' m'' bs ∧
    C.vaFixed L.target 0 C.vaGpEnd 0 (body.params.toList.map (C.vaTy (L.enums u) ·.incoming.ty.nonAtomic)) = some (gp, fo, o) ∧
    C.vaLayout L.target gp fo o
      (C.vaArgsOf a.unit ((cargs.toList.map (C.snapLens a m ·.ty.ty)).drop body.params.size)
        (vs.drop body.params.size)) = some (lay, osz) ∧
    (∃ pl, C.Mem.Consistent (IR.vaAlloc m'' osz).1 pl)

/-- A call to the environment, as C makes it at the call's node. -/
def CExt (L : C.Linked) (E : C.EnvSpec) (log : List C.Event) (a : C.Act) (m : C.Mem) (cargs : Array Ast.Expr)
    (fty : FunType) (vp : C.Val) (vs : List C.Val) (fps : List C.Footprint) : Prop :=
  ∃ p b s blk sym h t knr f m₁ abis m₂, vp = .ptr p ∧ C.NoConflict fps ∧ m.norm p = .blk b 0 s ∧
    m.blocks b = some blk ∧ blk.alive ∧ blk.kind = .function none sym ∧
    C.ExtCallOK L E m a.unit sym fty (cargs.toList.map (·.ty.ty)) vs h t knr ∧
    C.ToAbiList L.target (L.comps a.unit) (L.enums a.unit) (m.withAddrs f) ((cargs.toList.map (·.ty.ty)).zip vs) m₁ abis ∧
    abis.length = vs.length ∧ m₁.ExposeClosure vs m₂ ∧
    (m.ShapeAddrs f ∨ (f = (fun _ => none) ∧ ∃ m₃, m₂.RevealShared m₃))

/-- **A call C can make is at the call's node.** -/
theorem cstep_at {L : C.Linked} {e₁ : C.RExpr} {c k a stk m fn cargs fty gen ty kids vp vs fps l s}
    (huniq : ∀ fn' cargs' fty' gen' ty' kids' x e'', C.Plug e₁ (.op (.call fn' cargs' fty' gen') ty' kids') x e'' →
      (∀ k ∈ kids', k.done.isSome) → fn' = fn ∧ cargs' = cargs ∧ fty' = fty ∧ gen' = gen ∧ ty' = ty ∧ kids' = kids)
    (hv : C.valsOf kids = some (vp :: vs, fps))
    (hnc : ∀ c, fty.ret.ty ≠ .composite c)
    (h : C.CallStep L E log e₁ c k a stk m l s) :
    CInt L a m cargs fty vp vs fps ∨ CIntVa L a m cargs fty vp vs fps ∨ CExt L E log a m cargs fty vp vs fps := by
  have hrm : C.retInMem L.target (L.comps a.unit) (L.enums a.unit) fty.ret.ty = false := C.retInMem_of_notComp hnc
  cases h with
  | externalMem hp hv' _ _ _ _ _ _ _ _ _ _ _ _ _ hr | placeMemRefused hp hv' _ _ _ _ _ _ _ _ _ _ _ _ _ hr =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := huniq _ _ _ _ _ _ _ _ hp (valsOf_done_kids hv')
    rw [hrm] at hr; cases hr
  | internalVa hp hv' hnc hn hb hal hk hdef hvar _ hcomp hargs hpass hbind hfix hlay hcons _ =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := huniq _ _ _ _ _ _ _ _ hp (valsOf_done_kids hv')
    rw [hv] at hv'
    simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hv'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv'
    exact .inr (.inl ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, hnc, hn, hb, hal, hk, hdef, hvar, hcomp, hargs,
      hpass, hbind, hfix, hlay, hcons⟩)
  | internalMem hp hv' _ _ _ _ _ _ _ hcomp _ _ _ hr | internalMemVol hp hv' _ _ _ _ _ _ _ hcomp _ _ _ hr =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := huniq _ _ _ _ _ _ _ _ hp (valsOf_done_kids hv')
    rw [C.retInMem_of_notComp (Progress.compat_ret_notComp hcomp hnc)] at hr; cases hr
  | internal hp hv' hnc hn hb hal hk hdef hvar hcomp hargs hpass _ _ hbind
  | internalVol hp hv' hnc hn hb hal hk hdef hvar hcomp hargs hpass _ _ hbind =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := huniq _ _ _ _ _ _ _ _ hp (valsOf_done_kids hv')
    rw [hv] at hv'
    simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hv'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv'
    exact .inl ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, hnc, hn, hb, hal, hk, hdef, hvar, hcomp, hargs, hpass, hbind⟩
  | external hp hv' hnc hn hb hal hk hext _ _ _ hta hlen hx hrs =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := huniq _ _ _ _ _ _ _ _ hp (valsOf_done_kids hv')
    rw [hv] at hv'
    simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hv'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv'
    exact .inr (.inr ⟨_, _, _, _, _, _, _, _, fun _ => none, _, _, _, rfl, hnc, hn, hb, hal, hk, hext,
      by rwa [C.Mem.withAddrs_none], hlen, hx, .inr ⟨rfl, _, hrs⟩⟩)
  | placeRefused hp hv' hnc hn hb hal hk hext _ _ hsh _ =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := huniq _ _ _ _ _ _ _ _ hp (valsOf_done_kids hv')
    rw [hv] at hv'
    simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hv'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv'
    obtain ⟨f, m₁, abis, m₂, -, -, hsa, hta, hlen, hx, -⟩ := hsh
    exact .inr (.inr ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, hnc, hn, hb, hal, hk, hext, hta, hlen, hx, .inl hsa⟩)

/-- The definition C calls, and its lowering, with their facts. -/
theorem def_facts {am : Bool} {fl vo : Bool} (hS : SettingAt ⟨fl, vo, false, am, mem⟩ ps us) {u sym d body}
    (hdef : (srcL ps).funDefIn u sym = some (d, body)) :
    ∃ P fn, ps[u]? = some P ∧ Lc.funcIn us u sym = some fn ∧ Lower.func Target.x86_64_linux P.view d body fl = .ok fn ∧
      (C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty = false → DefOKAt fl P d body fn) ∧
      Typed.func Target.x86_64_linux P d body fl false vo am false mem = true := by
  obtain ⟨P, fn, hP, hfi, hf⟩ := funcIn_of_funDefInAt hS.lower hdef
  obtain ⟨P', hP', ht⟩ := typed_funDefIn hS.units.typed hdef
  rw [hP] at hP'; cases hP'
  exact ⟨P, fn, hP, hfi, hf, (hS.defs u sym P d body fn hP hdef hf).1, ht⟩

/-- The received parameter types of the definition C calls are the
declared ones up to typedef names and qualifiers (`Slice.checkFunction`). -/
theorem incoming_erase {am : Bool} {fl vo mem : Bool} (hS : SettingAt ⟨fl, vo, false, am, mem⟩ ps us) {u sym d body}
    (hd : (srcL ps).funDefIn u sym = some (d, body)) :
    ∀ p ∈ body.params.toList, p.incoming.ty.erase = p.var.type.ty.erase := by
  unfold C.Linked.funDefIn at hd
  cases hP : ps[u]? with
  | none => simp [hP] at hd
  | some P =>
    simp only [hP] at hd
    cases hf : P.functions.toList.find? (·.symbol == sym) with
    | none => simp [hf] at hd
    | some f =>
      simp only [hf, Option.map_eq_some_iff, Prod.mk.injEq] at hd
      obtain ⟨b, hfb, rfl, rfl⟩ := hd
      exact SF.defIncomingTyAt hS.lower (List.mem_of_getElem? hP) (List.mem_of_find?_eq_some hf) hfb

/-- The parameters of a definition the lowering accepts have slice
types at the flag `vo`, or at `true` floating ones (`SF.DefSliceAt`, of
the lowering). -/
theorem defSlice_params {fl vo : Bool} {es : Array EnumInfo} {d : FunctionDecl} {body : FunctionBody} (h : SF.DefSliceAt fl vo es d body) :
    ∀ p ∈ body.params.toList, (Slice.QualType.sliceAt? es vo p.var.type).isSome ∨ (Slice.QualType.flt? p.var.type).isSome := by
  intro p hp
  rcases h.params p hp with ⟨τ, h₁, -, -⟩ | ⟨-, k, h₁, -, -⟩
  · exact .inl (by rw [h₁]; rfl)
  · exact .inr (by rw [h₁]; rfl)

theorem funTypeOk_proto {es : Array EnumInfo} {fl : Bool} {f : FunType} (h : Typed.funTypeOk es f fl = true) : f.prototyped = true := by
  cases fl <;> simp only [Typed.funTypeOk, Bool.and_eq_true] at h <;> exact h.1.1.2

/-- The definition C calls is received at its declared types
(`SF.DefSliceAt`). -/
theorem def_slice {am : Bool} {fl vo mem : Bool} (hS : SettingAt ⟨fl, vo, false, am, mem⟩ ps us) {u sym d body}
    (hd : (srcL ps).funDefIn u sym = some (d, body)) : SF.DefSliceAt fl vo ((srcL ps).enums u) d body := by
  unfold C.Linked.funDefIn at hd
  cases hP : ps[u]? with
  | none => simp [hP] at hd
  | some P =>
    simp only [hP] at hd
    cases hf : P.functions.toList.find? (·.symbol == sym) with
    | none => simp [hf] at hd
    | some f =>
      simp only [hf, Option.map_eq_some_iff, Prod.mk.injEq] at hd
      obtain ⟨b, hfb, rfl, rfl⟩ := hd
      rw [CStep.enums_of_unit (L := srcL ps) hP]; exact SF.defSlice hS.lower hP (List.mem_of_find?_eq_some hf) hfb

/-- **Whenever C can make the call, so can `Lc`.** -/
theorem lc_of_c {am : Bool} {fl vo : Bool} (hS : SettingAt ⟨fl, vo, false, am, mem⟩ ps us) {a : C.Act} {a' : Lc.Act} {K stk' m₁ m' dst f sig args
    cargs fty vp vs fps} (hm₁ : MemEq m₁ m')
    (hcv : Cfg.calleeVal instrSem (a'.ctx us) a'.temps f = some vp)
    (hev : Cfg.evalList instrSem (a'.ctx us) a'.temps args = some vs)
    (habi : Pw (AbiTyRAt ((srcL ps).enums a.unit) fl Target.x86_64_linux) (cargs.toList.map (·.ty.ty)) (args.map (·.1)))
    (hfits : Pw ArgFits (args.map (·.1)) vs)
    (hsig : sigOf? ((srcL ps).enums a.unit) Target.x86_64_linux (Frontend.Slice.callType fty cargs) fl = some { sig with vaTys := [], va := false })
    (hvt : sig.vaTys = vaTysOf fty cargs) (hvb : sig.va = vaCallOf fty)
    (hft : Typed.funTypeOk ((srcL ps).enums a.unit) (Frontend.Slice.callType fty cargs) fl vo = true) {Y : Typed.Ctx}
    (hY : Y.P.enums = (srcL ps).enums a.unit)
    (hal : Typed.argList Y cargs.toList (Frontend.Slice.callType fty cargs).params fl false vo am = true)
    (hcd : ∀ p b sb blk u sym d body, vp = .ptr p → m₁.norm p = .blk b 0 sb → m₁.blocks b = some blk →
      blk.kind = .function (some u) sym → (srcL ps).funDefIn u sym = some (d, body) →
      ((d.type.prototyped = true ∧ fty.prototyped = true) ∨
        (u = a.unit ∧ ∃ b', d.body = some b' ∧ C.funCompat (Frontend.Slice.defType d b') (Frontend.Slice.callType fty cargs) = true) ∨
        Frontend.Slice.NoArgCall d fty cargs) ∨ (d.type.prototyped = false ∧ fty.prototyped = true) ∨
        (fty.prototyped = false ∧ Frontend.Slice.unprotoIndirectOk fty cargs = true) ∨
        (fty.prototyped = false ∧ fty.params = [] ∧ cargs = #[]))
    (hcx : ∀ p b sb blk sym, vp = .ptr p → m₁.norm p = .blk b 0 sb → m₁.blocks b = some blk →
      blk.kind = .function none sym → fty.prototyped = true ∨
        (fty.prototyped = false ∧ Frontend.Slice.unprotoIndirectOk fty cargs = true) ∨ (fty.prototyped = false ∧ fty.params = [] ∧ cargs = #[]))
    (hua : a'.unit = a.unit) (hsnap : ∀ x ∈ cargs.toList, C.snapLens a m₁ x.ty.ty = x.ty.ty)
    (h : CInt (srcL ps) a m₁ cargs fty vp vs fps ∨ CIntVa (srcL ps) a m₁ cargs fty vp vs fps ∨
      CExt (srcL ps) E log a m₁ cargs fty vp vs fps) :
    ∃ l s, Lc.CallStep us log a' K stk' m' (.call dst f sig args) l s := by
  rcases h with ⟨p, b, sb, blk, u, sym, d, body, a'', m'', bs, rfl, -, hn, hb, hal', hk, hdef, hvar, hcomp, hargs, hpass,
    hbind⟩ | ⟨p, b, sb, blk, u, sym, d, body, a'', m'', bs, gp, fo, o, lay, osz, rfl, -, hn, hb, hal', hk, hdef, hvar, hcomp,
      hargs, hpass, hbind, hfix, hlay, hcons⟩ | ⟨p, b, sb, blk, sym, hu, t, knr, f₀, m₂, abis, m₃, rfl, -, hn, hb, hal', hk, hext,
      hta, hlen, hx, hsa⟩
  case inr.inl =>
    -- A call into a variadic definition: the named parameters are bound
    -- as a call's that is not variadic are, and the trailing arguments
    -- laid out alike (`IR.VaEntry.va`).
    obtain ⟨P, fn, hP, hfi, hf, hok, htf⟩ := def_facts hS hdef
    have hrm : C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty = false :=
      C.retInMem_of_notComp (Progress.def_retNotComp hS.units hdef (.inr hvar))
    have hok := hok hrm
    have hdp := callTarget_va htf hvar
    have hT : (srcL ps).target = Target.x86_64_linux := hS.units.target
    rw [hT] at hfix hlay
    rw [CStep.enums_of_unit (L := srcL ps) hP] at hfix
    have hva := func_va_some hf hvar hfix
    have hpl : fn.params.length = body.params.size := by rw [SF.params_length hf, Array.length_toList]
    rw [hvar] at hargs
    obtain ⟨hargs', -, -⟩ := argsOK_take hargs
    have hnl : (body.params.toList.map (·.incoming.ty.nonAtomic)).length = body.params.size := by simp
    rw [hnl, hok.incoming_nonAtomic] at hargs'
    have hids := entryIds_call (pw_take body.params.size habi) (pw_take body.params.size hfits) hok.entry.params hargs'
      (defSlice_params (def_slice hS hdef)) (incoming_erase hS hdef) (def_slice hS hdef).nobool
    have hcs : (srcL ps).comps (C.Act.start u d body).unit = P.composites := by simp [C.Linked.comps, C.Act.start, hP]
    have hes : (srcL ps).enums (C.Act.start u d body).unit = P.enums := by simp [C.Linked.enums, C.Act.start, hP]
    obtain ⟨σ', hbl⟩ := bindParams_c (σ := fun _ => none) hbind (declTy_of_func hP hf) (by rw [hcs, hes]; exact hok.entry.params) hids
    have hbl' := hbl.ext m'.extCalls
    rw [hm₁] at hbl'
    have hty : sig.vaTys = (cargs.toList.map (C.snapLens a m₁ ·.ty.ty)).drop body.params.size := by
      rw [hvt]; exact vaTys_eq hdp hvar htf hcomp hsnap
    have hent := IR.VaEntry.va (T := Target.x86_64_linux) (u := a.unit)
      (tys := (cargs.toList.map (C.snapLens a m₁ ·.ty.ty)).drop body.params.size) (vs := vs.drop body.params.size)
      (m := m''.withExt m'.extCalls) (bs := bs) hlay hcons
    rw [← hty, ← hpl, ← hua, ← hva] at hent
    have hsa : fn.slotArgs vs = vs := by simp [Lc.Func.slotArgs, func_resParam hf hrm]
    exact ⟨_, _, .internal hcv hev ⟨p, blk, rfl, ⟨_, by rw [← hm₁]; exact hn⟩, by rw [← hm₁.blocks]; exact hb, hal', hk⟩
      hfi (call_sigFits_va (by simp [C.Linked.enums, hP]) hdp hvar hf hrm hsig hvt hvb hcomp hva)
      (fun x hx => passable_not_indet (hpass x hx))
      (by rw [hva, hsa]; simp only [namedArgs, Option.isSome_some, ↓reduceIte]; rw [hpl]; exact hbl') (by rw [hsa]; exact hent)⟩
  · obtain ⟨P, fn, hP, hfi, hf, hok, htf⟩ := def_facts hS hdef
    have hrm : C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty = false :=
      C.retInMem_of_notComp (Progress.compat_ret_notComp hcomp
        (by rw [← Frontend.Slice.callType_ret fty cargs]; exact (Progress.funType_noAbiAt hft).2))
    have hok := hok hrm
    -- The call's signature is the definition's: through compatible
    -- prototypes, at the type the definition is entered at
    -- (`Slice.CallDefOK`), or, through a prototype, at an old-style
    -- definition's declared parameter types, which C's check of the
    -- arguments fixes (`call_sig_old`).
    -- A call into a definition that is not variadic is through a type
    -- that is not a variadic prototype (C17 6.7.6.3p15), so it records no
    -- trailing argument type.
    have hvt' : sig.vaTys = [] := by
      rw [hvt, vaTysOf_nil fun hp => Proof.Common.compatTy_fun_not_variadic hcomp hvar hp]
    have hvb' : sig.va = false := by
      rw [hvb, vaCallOf_false fun hp => Proof.Common.compatTy_fun_not_variadic hcomp hvar hp]
    have hsg : fn.sig = sig := by
      refine Eq.trans ?_ (sig_noVa hvt' hvb')
      have hPe : (srcL ps).enums u = P.enums := by simp [C.Linked.enums, hP]
      rcases hcd _ _ _ _ _ _ _ _ rfl hn hb hk hdef with (⟨hdp, hfp⟩ | ⟨rfl, b', hb', hc'⟩ | ⟨hb', -⟩) | ⟨hdp, hfp⟩ |
          ⟨hfp, hui⟩ | ⟨hfp, hfn, hca⟩
      · -- A call into a definition of the units is through a type that is
        -- not variadic (the definition is not), so it passes its
        -- arguments as it.
        have hnv := Proof.Common.compatTy_fun_not_variadic hcomp hvar hfp
        rw [Frontend.Slice.callType_of_not_variadic hnv hfp] at hsig hft
        exact call_sig hPe hdp hf hrm hft hsig hcomp
      · obtain ⟨P', hP'⟩ := Progress.funDefIn_unit hdef
        rw [(Progress.funDefIn_mem hP' hdef).2] at hb'; cases hb'
        exact call_sig_def hf hrm hc' (hPe ▸ hsig)
      · obtain ⟨P', hP'⟩ := Progress.funDefIn_unit hdef
        rw [(Progress.funDefIn_mem hP' hdef).2] at hb'; cases hb'
      · have hnv := Proof.Common.compatTy_fun_not_variadic hcomp hvar hfp
        rw [Frontend.Slice.callType_of_not_variadic hnv hfp] at hsig hft hal
        have hargs' := hargs
        rw [hfp, hvar, hok.incoming_nonAtomic] at hargs'
        exact call_sig_old hPe hY hf hrm hdp hfp (pw_imp (fun _ _ h => h.1) hok.abi)
          (incoming_erase hS hdef) hsig hcomp (by simpa using hargs') hal
      · -- Without a prototype through a pointer (fn-ptr F3e): at the
        -- arguments' own types, pointers to object types or to `void`,
        -- which C's check makes the parameters too (`call_sig_ptr`).
        have hargs' := hargs
        rw [hvar, hok.incoming_nonAtomic] at hargs'
        have hds := def_slice hS hdef
        exact call_sig_ptr hPe hf hrm hds.pmap hds.params hfp hui hsig hcomp hargs'
      · -- A call with no argument through `T f();` of a definition of
        -- another unit: C's check of the arguments gives it no
        -- parameter (C17 6.5.2.2p6), so both are lowered at their results.
        have hargs' := hargs
        rw [hvar] at hargs'
        subst hca
        have hb0 := argsOK_nil_params (by simpa using hargs')
        exact call_sig_noArg hPe hf hrm htf hfp hfn rfl hsig hcomp (List.map_eq_nil_iff.1 hb0)
    rw [hvar, hok.incoming_nonAtomic] at hargs
    have hids := entryIds_call habi hfits hok.entry.params hargs (defSlice_params (def_slice hS hdef))
      (incoming_erase hS hdef) (def_slice hS hdef).nobool
    have hcs : (srcL ps).comps (C.Act.start u d body).unit = P.composites := by simp [C.Linked.comps, C.Act.start, hP]
    have hes : (srcL ps).enums (C.Act.start u d body).unit = P.enums := by simp [C.Linked.enums, C.Act.start, hP]
    obtain ⟨σ', hbl⟩ := bindParams_c (σ := fun _ => none) hbind (declTy_of_func hP hf) (by rw [hcs, hes]; exact hok.entry.params) hids
    have hbl' := hbl.ext m'.extCalls
    rw [hm₁] at hbl'
    have hva : fn.va = none := (func_va_none hf).2 hvar
    have hsa : fn.slotArgs vs = vs := by simp [Lc.Func.slotArgs, func_resParam hf hrm]
    exact ⟨_, _, .internal hcv hev ⟨p, blk, rfl, ⟨_, by rw [← hm₁]; exact hn⟩, by rw [← hm₁.blocks]; exact hb, hal', hk⟩
      hfi (by rw [hva, sigFits_none]; exact hsg) (fun x hx => passable_not_indet (hpass x hx))
      (by rw [hva, namedArgs_none, hsa]; exact hbl') (by rw [hva]; exact .plain)⟩
  · have hta' := (toAbiList_c habi hta).ext m'.extCalls
    rw [C.Mem.withAddrs_withExt, hm₁] at hta'
    -- Lane E6's check of the call's signature against the units'
    -- declarations, from C's check against the environment's definition.
    -- The units' declarations' signatures, each at its unit's enum table.
    have hdecl : ∀ ds ∈ us.map (·.decls), ∀ d ∈ ds, d.name = { name := sym, internal := false } →
        ∃ x ∈ (srcL ps).funDecls ⟨none, sym⟩, (x.2.type.prototyped = true ∨ x.2.type.params = []) ∧
          sigOf? ((srcL ps).enums x.1) Target.x86_64_linux x.2.type fl = some d.sig ∧ d.variadic = declVariadic x.2.type :=
      decls_protoAt hS.lower sym
    have hes : Lc.ExtSigOK (us.map (·.decls)) sym sig := by
      rcases hcx _ _ _ _ _ rfl hn hb hk with hp | ⟨hpro, hui⟩ | ⟨hp, hpn, hca⟩
      · exact Proof.Common.extSigOK_of_extCallOK Target.x86_64_linux hext (.inl hp) hsig
          (fun hv => by rw [hvt, vaTysOf_nil hv]) (fun hv => by rw [hvb, vaCallOf_false hv])
          (us.map (·.decls))
          hdecl rfl
      · -- Without a prototype through a pointer (fn-ptr F3e).
        obtain ⟨hfv, hp0, -, hptr⟩ := Frontend.Slice.unprotoIndirectOk_facts hui
        exact Proof.Common.extSigOK_of_extCallOK_ptr Target.x86_64_linux hext hpro hp0 hfv (ptrObj_args hptr) hsig
          (fun hv => by rw [hvt, vaTysOf_nil fun _ => hv]) (fun hv => by rw [hvb, vaCallOf_false fun _ => hv])
          (us.map (·.decls))
          hdecl rfl
      · exact Proof.Common.extSigOK_of_extCallOK Target.x86_64_linux hext (.inr ⟨hp, hpn, by simp [hca], hca⟩) hsig
          (fun hv => by rw [hvt, vaTysOf_nil hv]) (fun hv => by rw [hvb, vaCallOf_false hv])
          (us.map (·.decls))
          hdecl rfl
    by_cases hfull : ∃ m₁ abis m₂ m₃, Cfg.ToAbiList m' ((args.map (·.1)).zip vs) m₁ abis ∧ abis.length = vs.length ∧
        m₁.ExposeClosure vs m₂ ∧ m₂.RevealShared m₃
    · obtain ⟨m₁', abis', m₂', m₃', g₁, g₂, g₃, g₄⟩ := hfull
      exact ⟨_, _, .external (w := 0) hcv hev ⟨p, blk, rfl, ⟨_, by rw [← hm₁]; exact hn⟩, by rw [← hm₁.blocks]; exact hb, hal', hk⟩
        hes g₁ g₂ g₃ g₄⟩
    · rcases hsa with hsa | ⟨rfl, m₄, hrs⟩
      · exact ⟨_, _, .placeRefused hcv hev ⟨p, blk, rfl, ⟨_, by rw [← hm₁]; exact hn⟩, by rw [← hm₁.blocks]; exact hb, hal', hk⟩
          hes ((hm₁.shapeAddrs _).1 hsa) hta' hlen (hx.ext _) hfull⟩
      · rw [C.Mem.withAddrs_none] at hta'
        exact absurd ⟨_, _, _, _, hta', hlen, hx.ext _, hrs.ext _⟩ hfull

theorem plus_of_star_step {σ ε} {L : LTS σ ε} {a b c : σ} {l : Option ε} (h₁ : Star L a [] b) (h₂ : L.step b l c) :
    Plus L a l.toList c := by
  simpa using h₁.trans_plus (Plus.step h₂ (.refl _))

theorem calleeBlock_c {m₁ m' : C.Mem} (hm : MemEq m₁ m') {p b sb blk b' kind} (hn : m₁.norm p = .blk b 0 sb)
    (hb : m₁.blocks b = some blk) (h : CalleeBlock m' (.ptr p) b' kind) : b' = b ∧ blk.kind = kind := by
  obtain ⟨p', blk', hp, ⟨_, hn'⟩, hb', -, hk⟩ := h
  injection hp with hp; subst hp
  have hnn : ∀ q, m'.norm q = m₁.norm q := fun q => by rw [← hm]; rfl
  rw [hnn, hn] at hn'; cases hn'
  rw [hm.blocks, hb'] at hb; cases hb
  exact ⟨rfl, hk⟩

/-- **The callee C enters at a call checked against its declaration**
(`Typed.calleeCompat`, `Slice.unprotoCallOk`), whose lowered callee is
`callee` (`CalleeOf`) of value `vp`: a definition the call's type fixes
the signature of (`call_sig`, `call_sig_def`, `call_sig_old`,
`call_sig_ptr`), or an environment function through a prototype or
without one at no argument or pointer arguments. A direct call reaches
the block of its symbol (`callTarget`). Shared by `call_reach` and the
call returned in memory (`MemCall`). -/
theorem callee_cases {am : Bool} {fl vo : Bool} (hl : LowersAt ⟨fl, vo, false, am, mem⟩ (Profiles.retained ps) ps us) {a : C.Act} {P : Program}
    (hP : ps[a.unit]? = some P) {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} (hAt : AtomR X G (srcL ps) a)
    {fn : Ast.Expr} {cargs : Array Ast.Expr} {fty : FunType} {callee : Callee} {vp : C.Val} {m₁ : C.Mem}
    (hcc : Typed.calleeCompat (actY P a) fty fn = true) (hup : Slice.unprotoCallOk P.functions fn fty cargs = true)
    (hco : CalleeOf X fn callee) (hcv : Cfg.calleeVal instrSem G ρ callee = some vp) (hfb : FunBlocks (srcL ps) m₁) :
    (∀ p b sb blk u sym d body, vp = .ptr p → m₁.norm p = .blk b 0 sb → m₁.blocks b = some blk →
      blk.kind = .function (some u) sym → (srcL ps).funDefIn u sym = some (d, body) →
      ((d.type.prototyped = true ∧ fty.prototyped = true) ∨
        (u = a.unit ∧ ∃ b', d.body = some b' ∧ C.funCompat (Frontend.Slice.defType d b') (Frontend.Slice.callType fty cargs) = true) ∨
        Frontend.Slice.NoArgCall d fty cargs) ∨ (d.type.prototyped = false ∧ fty.prototyped = true) ∨
        (fty.prototyped = false ∧ Frontend.Slice.unprotoIndirectOk fty cargs = true) ∨
        (fty.prototyped = false ∧ fty.params = [] ∧ cargs = #[])) ∧
      (∀ p b sb blk sym, vp = .ptr p → m₁.norm p = .blk b 0 sb → m₁.blocks b = some blk →
      blk.kind = .function none sym → fty.prototyped = true ∨
        (fty.prototyped = false ∧ Frontend.Slice.unprotoIndirectOk fty cargs = true) ∨ (fty.prototyped = false ∧ fty.params = [] ∧ cargs = #[])) := by
  cases hg : directOf fn with
  | none =>
    have hpro' := unprotoCallOk_indirect hup hg
    cases hfp : fty.prototyped
    · have hui : Frontend.Slice.unprotoIndirectOk fty cargs = true := by simpa [hfp] using hpro'
      exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ => .inr (.inr (.inl ⟨rfl, hui⟩)),
        fun _ _ _ _ _ _ _ _ _ => .inr (.inl ⟨rfl, hui⟩)⟩
    refine ⟨fun _ _ _ _ _ _ d _ _ _ _ _ _ => ?_, fun _ _ _ _ _ _ _ _ _ => .inl rfl⟩
    cases hdp : d.type.prototyped
    · exact .inr (.inl ⟨rfl, by simp [hfp]⟩)
    · exact .inl (.inl ⟨rfl, by simp [hfp]⟩)
  | some g =>
    obtain ⟨d₀, hfd, hcdo⟩ := callee_decl ⟨hcc, hup⟩ hg
    obtain ⟨ln, hln, rfl⟩ := hco g hg
    have hsym := hAt.sym g ln hln
    obtain ⟨bg, hres, hvpe⟩ : ∃ bg, (srcL ps).resolve a.unit g = some bg ∧ C.Val.ptr (.blk bg 0 .whole) = vp := by
      simp only [Cfg.calleeVal, hsym, Option.map_eq_some_iff] at hcv
      exact hcv
    have hcd : ∀ p b sb blk u sym d body, vp = .ptr p → m₁.norm p = .blk b 0 sb → m₁.blocks b = some blk →
        blk.kind = .function (some u) sym → (srcL ps).funDefIn u sym = some (d, body) →
        ((d.type.prototyped = true ∧ fty.prototyped = true) ∨
      (u = a.unit ∧ ∃ b', d.body = some b' ∧ C.funCompat (Frontend.Slice.defType d b') (Frontend.Slice.callType fty cargs) = true) ∨
      Frontend.Slice.NoArgCall d fty cargs) ∨ (d.type.prototyped = false ∧ fty.prototyped = true) ∨
          (fty.prototyped = false ∧ Frontend.Slice.unprotoIndirectOk fty cargs = true) ∨ (fty.prototyped = false ∧ fty.params = [] ∧ cargs = #[]) := by
      intro p b sb blk u sym d body hvp hn hb hk hdef
      rw [← hvpe] at hvp; cases hvp
      cases hn
      have hA' := (callTarget hl hP hfd hres hfb hb).1 u sym d body hk hdef
      rcases hcdo with ⟨-, hfp⟩ | ⟨b₀, hb₀, hc⟩ | ⟨-, -, hfp, hfn, hca⟩
      · -- Through a prototype: to a definition with one, or to an
        -- old-style one, another unit's (`Slice.checkFunction`).
        cases hdp : d.type.prototyped
        · exact .inr (.inl ⟨rfl, hfp⟩)
        · exact .inl (.inl ⟨rfl, hfp⟩)
      · obtain ⟨hu, rfl, -⟩ := hA' b₀ hb₀
        exact .inl (.inr (.inl ⟨hu, b₀, hb₀, hc⟩))
      · -- With no argument through a declaration without a prototype,
        -- to another unit's definition.
        exact .inr (.inr (.inr ⟨hfp, hfn, hca⟩))
    have hcx : ∀ p b sb blk sym, vp = .ptr p → m₁.norm p = .blk b 0 sb → m₁.blocks b = some blk →
        blk.kind = .function none sym → fty.prototyped = true ∨
          (fty.prototyped = false ∧ Frontend.Slice.unprotoIndirectOk fty cargs = true) ∨ (fty.prototyped = false ∧ fty.params = [] ∧ cargs = #[]) := by
      intro p b sb blk sym hvp hn hb hk
      rw [← hvpe] at hvp; cases hvp
      cases hn
      have hnb := (callTarget hl hP hfd hres hfb hb).2 sym hk
      rcases hcdo with ⟨-, hfp⟩ | ⟨b₀, hb₀, -⟩ | ⟨-, -, hfp, hfn, hca⟩
      · exact .inl hfp
      · rw [hnb] at hb₀; cases hb₀
      · exact .inr (.inr ⟨hfp, hfn, hca⟩)
    exact ⟨hcd, hcx⟩

/-- **The calls of `Lc`, from a ready call of C** (the calls of `stmtAt_reach`). -/
theorem call_reach {am : Bool} {fl : Bool} {vo : Bool} (hS : SettingAt ⟨fl, vo, false, am, mem⟩ ps us) {i dst f sig args K a' stk' m' e c k a stk m l t'}
    (hms : MSAt EM ps us fl i (.stmt (.instr (.call dst f sig args)) K a' stk' m') (.expr e c k a stk m))
    (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.expr e c k a stk m)) (hR : CallReadyAt ((srcL ps).enums a.unit) fl EM ps us E log dst f sig args K a' m' e c k a stk m)
    (h : Lc.Step us E log (.stmt (.instr (.call dst f sig args)) K a' stk' m') l t') :
    ReachAt fl EM ps us E i (.expr e c k a stk m, log) l t' := by
  rcases hR with hbad | ⟨e₁, m₁, fn, cargs, fty, gen, ty, kids, vp, vs, fps, X, hst, hm₁, hnc, hrmw, hplug, hvals, huniq, hcv,
    hev, habi, hfits, hsig, hvt, hvb, hdst, hco, hXE, hXV, hsusp⟩
  · exact .inl hbad
  cases hms with
  | memExpr _ _ _ _ hm hW _ _ _ hcode =>
    exact (hm.not_call (hW.not_call _) (by rw [← List.append_assoc]; exact (congrArg Prod.fst hcode).symm)).elim
  | memLv _ _ _ _ hcf _ hm _ _ _ _ hcode => exact (memLv_not_call hcf hm hcode).elim
  | expr hA _ _ _ _ hstk hdc => ?_
  obtain ⟨e', hpe'⟩ := hplug (.hole fps.flatten)
  have hinv₁ : InvAt ⟨fl, vo, false, am, mem⟩ ps (.expr e₁ c k a stk m₁) := InvAt.star hS.units hS.objs (SettingAt.novol hS) hst hinv
  obtain ⟨Y, hYe, hal, hft, hca⟩ := call_typed hinv₁ hpe' fun k hk => by
    rw [sigOf?_comp (by rw [callType_ret]; exact hk)] at hsig; cases hsig
  rw [hYe] at hft
  -- The definition C enters is the one the call is checked against
  -- (`callTarget`): through the block of the callee's symbol.
  obtain ⟨P, hP, hcc, hup⟩ := call_callee hinv₁ hpe' fun k hk => by
    rw [sigOf?_comp (by rw [callType_ret]; exact hk)] at hsig; cases hsig
  -- The definition C enters is the one a direct call is checked against
  -- (`callTarget`): through the block of the callee's symbol. A call
  -- through a pointer to a function (fn-ptr F3a) is through a prototype,
  -- or without one at pointer arguments (fn-ptr F3e;
  -- `Slice.unprotoCallOk`), and C's checks of it fix its signature
  -- (`call_sig`, `call_sig_old`, `call_sig_ptr`).
  have hP₀ := hA.prog
  rw [hP] at hP₀; cases hP₀
  obtain ⟨hcd, hcx⟩ := callee_cases hS.lower hP (hA.atomR hS.lower) hcc hup (hXE _ hP ▸ hco) hcv (hinv₁.funs m₁ rfl)
  have hsusp' : SuspRAt EM ps us fl e' c k a dst K a' := ⟨_, X, hA, hXE _ hA.prog, hXV, hsusp e' hpe'⟩
  by_cases hC : ∃ l s, C.CallStep (srcL ps) E log e₁ c k a stk m₁ l s
  case neg =>
    exact .inl ⟨(.wrong, log), hst.trans (Star.single (l := none) ⟨C.Step.callUB hpe'
      (Progress.not_fltCallOut (fun x hx => by rw [hS.units.target]; exact (Progress.argList_noAbiAt hal x hx).1)
        (by rw [hS.units.target, ← Frontend.Slice.callType_ret fty cargs]; exact (Progress.funType_noAbiAt hft).1))
      (Progress.not_vaCallOut (fun h hv => Progress.def_retNotCompNA hS.units h (.inr hv))
        (fun h hv => Progress.def_vaFixed hS.units h hv) (fun h hv => Progress.def_vaShape hS.units h hv)
        (by rw [hS.units.target]; rfl) (fun x hx => by rw [hS.units.target]; exact Progress.argList_vaTrail hal hca x hx))
      ⟨Or.inl ⟨Progress.aggsLaidOut_args (fun x hx => (Progress.argList_noAbiAt hal x hx).2),
          Progress.extVarAggs_args (fun x hx => (Progress.argList_noAbiAt hal x hx).2),
          Progress.intVolAgg_none (Progress.units_paramsNotComp hS.units),
          Progress.intAtomicCplx_none (Progress.units_paramsNotAtomicCplx hS.units)⟩,
        Progress.intEnumCall_none (Progress.units_paramsNotEnum hS.units)⟩
      (valsOf_done_kids hvals) hC hrmw,
      by simp⟩), .inl trivial⟩
  obtain ⟨_, _, hcs⟩ := hC
  have hrm : C.retInMem (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) fty.ret.ty = false :=
    C.retInMem_call_false (Frontend.Slice.callType_ret fty cargs ▸ (Progress.funType_noAbiAt hft).2)
  have hinfo := cstep_at huniq hvals
    (by rw [← Frontend.Slice.callType_ret fty cargs]; exact (Progress.funType_noAbiAt hft).2) hcs
  cases h with
  | instr hi => cases hi
  | instrUB hc _ _ => simp [Cfg.isCall] at hc
  | vaArgPlacedUB hv => cases hv
  | vol hv => cases hv
  | atomVol hv => cases hv
  | volUB hv => cases hv
  | callUB _ hno => exact absurd (lc_of_c hS hm₁ hcv hev habi hfits hsig hvt hvb hft hYe hal hcd hcx hA.unit (argList_snap a m₁ hal) hinfo) hno
  | call hcall => ?_
  cases hcall with
  | internal hcv' hev' hcb hfi hsg _ hb hva =>
    rw [hcv] at hcv'; cases hcv'
    rw [hev] at hev'; cases hev'
    rcases hinfo with ⟨p, b, _, blk, u, sym, d, body, -, -, -, rfl, hncf, hn, hbk, hal', hk, hdef, hvar, hcomp, hargs, hpass,
      -⟩ | ⟨p, b, _, blk, u, sym, d, body, -, -, -, gp, fo, o, -, -, rfl, hncf, hn, hbk, hal', hk, hdef, hvar, hcomp, hargs,
        hpass, -, hfix, -, -⟩ | ⟨p, b, _, blk, sym, -, t, knr, -, -, -, -, rfl, -, hn, hbk, -, hk, -⟩
    · obtain ⟨rfl, hk'⟩ := calleeBlock_c hm₁ hn hbk hcb
      rw [hk] at hk'; cases hk'
      obtain ⟨P, fn₀, hP, hfi₀, hf, hok, -⟩ := def_facts hS hdef
      have hrm : C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty = false :=
        C.retInMem_of_notComp (Progress.compat_ret_notComp hcomp
          (by rw [← Frontend.Slice.callType_ret fty cargs]; exact (Progress.funType_noAbiAt hft).2))
      have hok := hok hrm
      rw [hfi] at hfi₀; cases hfi₀
      simp only [Lc.Func.slotArgs, func_resParam hf hrm, slotArgs_none] at hb hva
      have hpl := (func_va_none hf).2 hvar
      rw [hpl, sigFits_none] at hsg
      rw [hpl, namedArgs_none] at hb
      rw [hpl] at hva
      cases hva
      rw [hvar, hok.incoming_nonAtomic] at hargs
      obtain ⟨a'', hbC, hA', hbody⟩ := actR_entry (us := us) hP hf hok.entry hrm
        (entryIds_call habi hfits hok.entry.params hargs (defSlice_params (def_slice hS hdef)) (incoming_erase hS hdef)
          (def_slice hS hdef).nobool) (hb.ext m₁.extCalls)
      rw [← hm₁.eq_withExt] at hbC
      rw [← hvar, ← hok.incoming_nonAtomic] at hargs
      -- C enters `entrySrc body`: the body (`internal`) or `volEntry body` (`internalVol`).
      have hstC := entrySrc_cases (P := fun s => C.Step (srcL ps) E log _ none (.stmt s _ _ _ _))
        (fun hvp => C.Step.call hnc (C.CallStep.internal (L := srcL ps) (E := E) (log := log) (c := c) (k := k) (stk := stk) hpe' hvals hncf hn hbk hal' hk hdef
          hvar hcomp hargs hpass hvp (C.retInMem_of_notComp (Progress.compat_ret_notComp hcomp
          (by rw [← Frontend.Slice.callType_ret fty cargs]; exact (Progress.funType_noAbiAt hft).2))) hbC) hrmw)
        (fun hvp => C.Step.call hnc (C.CallStep.internalVol (L := srcL ps) (E := E) (log := log) (c := c) (k := k) (stk := stk) hpe' hvals hncf hn hbk hal' hk hdef
          hvar hcomp hargs hpass hvp (C.retInMem_of_notComp (Progress.compat_ret_notComp hcomp
          (by rw [← Frontend.Slice.callType_ret fty cargs]; exact (Progress.funType_noAbiAt hft).2))) hbC) hrmw)
      obtain ⟨-, -, -, -, n, hS'⟩ := func_inv hf hrm
      replace hS' := hS'.src
      exact .inr ⟨_, (_, log), .inl (plus_of_star_step hst ⟨hstC, by simp⟩), .inl <| .stmt (X := funcCtx Target.x86_64_linux P body) hA' (by rw [hbody]) (by rw [hbody]; rfl)
        (.run hS' (LowKAt.endBlock (K := .stop) (.stop rfl rfl)) (by simp [cfg, kflat]) (memEq_withExt _ _))
        (Nat.le_refl _) (.cons (.internal hsusp') hstk) ⟨by dsimp only [Lc.Act.start]; rw [hsg]; exact .inl hdst, hdc⟩⟩
    · -- A call into a variadic definition: `Lc`'s variadic entry is C's
      -- `internalVa`, with the same layout in the same new blocks.
      obtain ⟨rfl, hk'⟩ := calleeBlock_c hm₁ hn hbk hcb
      rw [hk] at hk'; cases hk'
      obtain ⟨P, fn₀, hP, hfi₀, hf, hok, htf⟩ := def_facts hS hdef
      have hrm : C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty = false :=
        C.retInMem_of_notComp (Progress.def_retNotComp hS.units hdef (.inr hvar))
      have hok := hok hrm
      rw [hfi] at hfi₀; cases hfi₀
      simp only [Lc.Func.slotArgs, func_resParam hf hrm, slotArgs_none] at hb hva
      have hdp := callTarget_va htf hvar
      have hT : (srcL ps).target = Target.x86_64_linux := hS.units.target
      rw [hT] at hfix
      rw [CStep.enums_of_unit (L := srcL ps) hP] at hfix
      have hpl := func_va_some hf hvar hfix
      have hpn := SF.params_length hf
      rw [Array.length_toList] at hpn
      rw [hpl] at hb hva
      simp only [namedArgs, Option.isSome_some, ↓reduceIte, hpn] at hb
      rw [hpn] at hva
      cases hva with
      | va hlayL hconsL =>
      have hargs₀ := hargs
      rw [hvar] at hargs
      obtain ⟨hargs', -, -⟩ := argsOK_take hargs
      have hnl : (body.params.toList.map (·.incoming.ty.nonAtomic)).length = body.params.size := by simp
      rw [hnl, hok.incoming_nonAtomic] at hargs'
      obtain ⟨a'', hbC, hA', hbody⟩ := actR_entry (us := us) hP hf hok.entry hrm
        (entryIds_call (pw_take body.params.size habi) (pw_take body.params.size hfits) hok.entry.params
          hargs' (defSlice_params (def_slice hS hdef)) (incoming_erase hS hdef) (def_slice hS hdef).nobool) (hb.ext m₁.extCalls)
      rw [← hm₁.eq_withExt] at hbC
      have hty : sig.vaTys = (cargs.toList.map (C.snapLens a m₁ ·.ty.ty)).drop body.params.size := by
        rw [hvt]; exact vaTys_eq hdp hvar htf hcomp (argList_snap a m₁ hal)
      rw [hty, hA.unit] at hlayL
      have hstC := C.Step.call hnc (C.CallStep.internalVa (L := srcL ps) (E := E) (log := log) (c := c) (k := k)
        (stk := stk) hpe' hvals hncf hn hbk hal' hk hdef hvar (Progress.def_retNotCompNA hS.units hdef (.inr hvar)) hcomp hargs₀
        hpass hbC (by rw [hT, CStep.enums_of_unit (L := srcL ps) hP]; exact hfix) (by rw [hT]; exact hlayL) hconsL (by rw [hT]; rfl)) hrmw
      obtain ⟨-, -, -, -, n, hS'⟩ := func_inv hf hrm
      replace hS' := hS'.src
      have hsg' := hsg.ret
      exact .inr ⟨_, (_, log), .inl (plus_of_star_step hst ⟨hstC, by simp⟩), .inl <| .stmt
        (X := funcCtx Target.x86_64_linux P body) (a := { a'' with va := _ })
        ⟨hA'.prog, hA'.unit, hA'.fn, hA'.slots, hA'.ok,
          -- The frames are equal by construction: `IR.VaEntry.va`'s
          -- blocks are `C.CallStep.internalVa`'s (`IR.vaAlloc`).
          rfl, hA'.res, fun p h => by
            simpa only [Lc.Act.start, func_resParam hf hrm, Cfg.Temps.start_none] using hA'.resVal p h, hA'.tmps⟩
          (by rw [hbody]) (by rw [hbody]; rfl)
        (.run hS' (LowKAt.endBlock (K := .stop) (.stop rfl rfl)) (by simp [cfg, kflat]; exact ⟨rfl, rfl⟩) (memEq_vaEntry _ _ _ _))
        (Nat.le_refl _) (.cons (.internal hsusp') hstk) ⟨by dsimp only [Lc.Act.start]; rw [hsg']; exact .inl hdst, hdc⟩⟩
    · obtain ⟨rfl, hk'⟩ := calleeBlock_c hm₁ hn hbk hcb
      rw [hk] at hk'; cases hk'
  | @external _ _ _ _ _ _ _ symL _ _ m₂L m₃L wL hcv' hev' hcb _ hta hlen hx hrsL =>
    rw [hcv] at hcv'; cases hcv'
    rw [hev] at hev'; cases hev'
    rcases hinfo with ⟨p, b, _, blk, u, sym, d, body, -, -, -, rfl, -, hn, hbk, -, hk, -⟩ |
      ⟨p, b, _, blk, u, sym, d, body, -, -, -, -, -, -, -, -, rfl, -, hn, hbk, -, hk, -⟩ |
      ⟨p, b, _, blk, sym, hu, t, knr, -, -, -, -, rfl, hncf, hn, hbk, hal', hk, hext, -, -, -⟩
    · obtain ⟨rfl, hk'⟩ := calleeBlock_c hm₁ hn hbk hcb
      rw [hk] at hk'; cases hk'
    · obtain ⟨rfl, hk'⟩ := calleeBlock_c hm₁ hn hbk hcb
      rw [hk] at hk'; cases hk'
    · obtain ⟨rfl, hk'⟩ := calleeBlock_c hm₁ hn hbk hcb
      rw [hk] at hk'; cases hk'
      have hta' := (toAbiList_lc (tb := (srcL ps).comps a.unit) (te := (srcL ps).enums a.unit) habi hta).ext m₁.extCalls
      rw [← hm₁.eq_withExt] at hta'
      -- The precondition sees the memory after sharing, at the placement this
      -- call chose: where it fails there, C's call is undefined (`callPreUB`).
      have hrs := hrsL.ext m₁.extCalls
      by_cases hpre : (E.contract symL).pre ((srcL ps).profile a.unit).std (C.Event.eraseLog ((m₃L.withExt m₁.extCalls).histView log))
          ((m₃L.withExt m₁.extCalls).argViewsAt (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) (cargs.toList.map (·.ty.ty)) vs)
          (m₃L.withExt m₁.extCalls).sharedView
      case neg =>
        exact .inl ⟨(.wrong, log), hst.trans (Star.single (l := none) ⟨C.Step.callPreUB (L := srcL ps) (E := E) (log := log)
          (c := c) (k := k) (stk := stk) hpe' hvals hncf hn hbk hal' hk hext
          (by rw [hS.units.target, ← Frontend.Slice.callType_ret fty cargs]; exact (Progress.funType_noAbiAt hft).1)
          (fun x hx => by rw [hS.units.target]; exact (Progress.argList_noAbiAt hal x hx).1)
          (Progress.varAggs_args (fun x hx => (Progress.argList_noAbiAt hal x hx).2)) hpre hta'
          hlen (hx.ext m₁.extCalls) hrs hrmw, by simp⟩), .inl trivial⟩
      have hstC := C.Step.call hnc (C.CallStep.external (L := srcL ps) (E := E) (log := log) (c := c) (k := k) (stk := stk)
        (sp := wL) hpe' hvals hncf hn hbk hal' hk hext
        (by rw [hS.units.target, ← Frontend.Slice.callType_ret fty cargs]; exact (Progress.funType_noAbiAt hft).1)
        (Progress.varAggs_args (fun x hx => (Progress.argList_noAbiAt hal x hx).2)) hpre hta'
        hlen (hx.ext m₁.extCalls) hrs hrm) hrmw
      have hab : sig.abiRet = sig.ret.map (abiOf (Frontend.Slice.callType fty cargs).ret.ty) :=
        sigOf?_abiRet (s := { sig with vaTys := [], va := false }) hsig
      exact .inr ⟨i, (_, log ++ [.extCall _ _ _]), .inl (plus_of_star_step hst ⟨hstC, rfl⟩), .inl <| .wait
        (.cons (by rw [hab, Frontend.Slice.callType_ret fty cargs]
                   exact .pending hsusp' (Frontend.Slice.callType_ret fty cargs ▸ retTyR_of_sig (sig := { sig with vaTys := [], va := false }) hft hsig)) hstk)
        (fun _ => ⟨by rw [Sig.abiRet_ty]; exact .inl hdst, hdc⟩)
        (((memEq_withExt _ _).recordExt _ _ _).pushView)⟩
  | @placeRefused _ _ _ _ _ _ _ symL _ _ _ _ hcv' hev' hcb _ hsa hta hlen hx hnoL =>
    rw [hcv] at hcv'; cases hcv'
    rw [hev] at hev'; cases hev'
    rcases hinfo with ⟨p, b, _, blk, u, sym, d, body, -, -, -, rfl, -, hn, hbk, -, hk, -⟩ |
      ⟨p, b, _, blk, u, sym, d, body, -, -, -, -, -, -, -, -, rfl, -, hn, hbk, -, hk, -⟩ |
      ⟨p, b, _, blk, sym, hu, t, knr, -, -, -, -, rfl, hncf, hn, hbk, hal', hk, hext, -, -, -⟩
    · obtain ⟨rfl, hk'⟩ := calleeBlock_c hm₁ hn hbk hcb
      rw [hk] at hk'; cases hk'
    · obtain ⟨rfl, hk'⟩ := calleeBlock_c hm₁ hn hbk hcb
      rw [hk] at hk'; cases hk'
    · obtain ⟨rfl, hk'⟩ := calleeBlock_c hm₁ hn hbk hcb
      rw [hk] at hk'; cases hk'
      have hta' := (toAbiList_lc (tb := (srcL ps).comps a.unit) (te := (srcL ps).enums a.unit) habi hta).ext m₁.extCalls
      rw [C.Mem.withAddrs_withExt, ← hm₁.eq_withExt] at hta'
      have hno : ¬ C.ExtPrep (srcL ps) a.unit m₁ (cargs.toList.map (·.ty.ty)) vs := by
        rintro ⟨m₁c, abisc, m₂c, m₃c, g₁, g₂, g₃, g₄⟩
        have g₁' := (toAbiList_c habi g₁).ext m'.extCalls
        rw [hm₁] at g₁'
        exact hnoL ⟨_, _, _, _, g₁', g₂, g₃.ext _, g₄.ext _⟩
      -- Where the precondition fails at every completion, C's call is
      -- undefined (`callPreCompUB`); otherwise it is refused as `Lc`'s.
      by_cases hsome : C.ExtPreSome (srcL ps) E log a.unit symL m₁ (cargs.toList.map (·.ty.ty)) vs
      case neg =>
        exact .inl ⟨(.wrong, log), hst.trans (Star.single (l := none) ⟨C.Step.callPreCompUB (L := srcL ps) (E := E)
          (log := log) (c := c) (k := k) (stk := stk) hpe' hvals hncf hn hbk hal' hk hext
          (by rw [hS.units.target, ← Frontend.Slice.callType_ret fty cargs]; exact (Progress.funType_noAbiAt hft).1)
          (fun x hx => by rw [hS.units.target]; exact (Progress.argList_noAbiAt hal x hx).1)
          (Progress.varAggs_args (fun x hx => (Progress.argList_noAbiAt hal x hx).2)) ⟨_, _, _, _, (hm₁.shapeAddrs _).2 hsa, hta', hlen, hx.ext m₁.extCalls⟩
          hno hsome hrmw, by simp⟩), .inl trivial⟩
      have hstC := C.Step.call hnc (C.CallStep.placeRefused (L := srcL ps) (E := E) (log := log) (c := c) (k := k)
        (stk := stk) hpe' hvals hncf hn hbk hal' hk hext
        (by rw [hS.units.target, ← Frontend.Slice.callType_ret fty cargs]; exact (Progress.funType_noAbiAt hft).1)
        (Progress.varAggs_args (fun x hx => (Progress.argList_noAbiAt hal x hx).2)) hsome
        hno) hrmw
      exact .inr ⟨i, (.refused, log), .inl (plus_of_star_step hst ⟨hstC, by simp⟩), .inl .refused⟩

end VerifiedCC.Proof.Lower
