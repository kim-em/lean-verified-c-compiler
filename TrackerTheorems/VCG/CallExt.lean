/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CallSpec
import TrackerTheorems.Logic.Putchar

/-!
# Calls of the environment's functions

A call `f(e₁, …, eₙ)` whose designator is a function block of the
environment (`.function none sym`): every execution makes the call (its
event `extCall`) and waits in it. From the wait it may idle there for
ever (`Step.envIdle`) or stop at an environment's violation of the
contract (`Step.envBad`), both of which `Reach.wait` admits; the rules
say what follows a successful return the function's contract allows
(its event `extRet`, with admissible operations, a decodable result and
the return's boundary check).

* `reach_callsE` drives an expression whose ready calls make events, as
  `reach_calls` does one whose calls are silent.
* `step_extWait` gives the steps of a state waiting in a call whose
  contract allows nothing but a return (`RetOnly`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
open TrackerTheorems.Run

/-! ### Expressions whose calls make events -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {log : List Event}

/-- **An expression evaluated to its calls**, under `I`, the calls'
steps any (`reach_calls` asks them silent): as `reach_calls`, every
call step going on as `hcall` says, from its successor and the trace
extended by its event. -/
theorem reach_callsE {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame}
    (P : Mem → RExpr → Prop) (μ : RExpr → Nat) (hc : NotAsm c)
    (hI : ∀ m r, P m r → I (.expr r c k a stk m, log))
    (hdone : ∀ m r, P m r → r.done.isSome → Reach (openLTS L E) I W Q (.expr r c k a stk m, log))
    (hshape : ∀ m r, P m r → r.done = none → PreOK L E log r a m ∧
      (∀ r₀ x r', Plug r r₀ x r' → InertOrCall L a m r₀) ∧ (∀ r₀ x r', PlugRet r r₀ x r' → InertOrCall L a m r₀) ∧
      ¬ ExprConflict r ∧
      (∀ fn args fty gen ty kids x e', Plug r (.op (.call fn args fty gen) ty kids) x e' →
        (∀ k ∈ kids, k.done.isSome) → r.rmwOpen = false → ∃ l s, CallStep L E log r c k a stk m l s))
    (hprog : ∀ m r, P m r → r.done = none → ∃ l s, Step L E log (.expr r c k a stk m) l s)
    (hred : ∀ m r, P m r → r.done = none → ∀ r₀ x r' m', Plug r r₀ x r' → Inert L a m r₀ → Red ⟨L, a⟩ r₀ m x m' →
      P m' r' ∧ μ r' < μ r)
    (hcall : ∀ m r, P m r → r.done = none → ∀ l s, CallStep L E log r c k a stk m l s →
      Reach (openLTS L E) I W Q (s, log ++ l.toList)) :
    ∀ m r, P m r → Reach (openLTS L E) I W Q (.expr r c k a stk m, log) := by
  intro m r
  induction hμ : μ r using Nat.strongRecOn generalizing m r with
  | _ n ih =>
    intro hP
    cases hd : r.done with
    | some fp => exact hdone m r hP (by simp [hd])
    | none =>
      obtain ⟨hpre, hp, hpr, hnc, hcs⟩ := hshape m r hP hd
      have hcls := fun {l s} (hs : Step L E log (.expr r c k a stk m) l s) =>
        step_callsP hpre hp hpr hnc hd hc hcs hs
      obtain ⟨l₀, s₀, hs₀⟩ := hprog m r hP hd
      refine .step (hI m r hP) (by simp [openLTS]) (by simp [openLTS]) (by simp [openLTS]) (by simp [openLTS])
        (by simp [openLTS]) ⟨l₀, (s₀, log ++ l₀.toList), hs₀, rfl⟩ fun l c' hs => ?_
      obtain ⟨hs, hc'⟩ := hs
      rcases c' with ⟨t, lg⟩
      simp only at hc'; subst hc'
      rcases hcls hs with ⟨rfl, r₀, x, r', m', hpl, hi, hr, rfl⟩ | hcs'
      · obtain ⟨hP', hlt⟩ := hred m r hP hd r₀ x r' m' hpl hi hr
        simpa using ih _ (hμ ▸ hlt) m' r' rfl hP'
      · exact hcall m r hP hd l t hcs'
end

/-! ### Waiting in a call -/

/-- **A contract that allows nothing but a return**: no environment
step, no callback, no termination. -/
def RetOnly (C : Contract) : Prop :=
  ∀ std log args hist V₀ V ev, C.allowed std log args hist V₀ V ev → ∃ r ops, ev = .extRet r ops

/-- An allowed return's operations exclude the `Mem.EnvPlaceFail`
fallback (it never holds of them): the operations of `malloc`, `free`,
`Libc.putchar` and `getchar` have no read. They may still fail `EnvOps`
(an allocation over a live block, say), which is the environment's
violation step. -/
def RetPlaces (C : Contract) : Prop :=
  ∀ std log args hist V₀ V r ops, C.allowed std log args hist V₀ V (.extRet r ops) →
    ∀ (A : Nat → Prop) (m : Mem), ¬ m.EnvPlaceFail A ops

/-- `RetPlaces` at one memory `m`: an allowed return's operations
exclude the `Mem.EnvPlaceFail` fallback from `m`. A contract whose
returns read memory (`Libc.putcharS`'s reads of `stdout`) need not
have it of every memory; settled reads in a closed environment suffice
(`putcharS_retPlacesAt`: `ReadsSettled` of `stdout`), though a read
need not be settled to avoid the fallback. -/
def RetPlacesAt (C : Contract) (m : Mem) : Prop :=
  ∀ std log args hist V₀ V r ops, C.allowed std log args hist V₀ V (.extRet r ops) →
    ∀ (A : Nat → Prop), ¬ m.EnvPlaceFail A ops

theorem RetPlaces.at {C : Contract} (h : RetPlaces C) (m : Mem) : RetPlacesAt C m :=
  fun std log args hist V₀ V r ops hal A => h std log args hist V₀ V r ops hal A m

/-- Operations with no read exclude the `Mem.EnvPlaceFail` fallback. -/
theorem not_placeFail_of_noRead {A : Nat → Prop} {m : Mem} {ops : List EnvOp}
    (h : ∀ a v, EnvOp.read a v ∉ ops) : ¬ m.EnvPlaceFail A ops := by
  intro hf
  revert h
  induction hf with
  | readExpose => intro h; exact h _ _ (List.mem_cons_self ..)
  | readClosure => intro h; exact h _ _ (List.mem_cons_self ..)
  | read _ _ ih => intro h; exact h _ _ (List.mem_cons_self ..)
  | write _ _ _ ih => intro h; exact ih (fun a v hm => h a v (List.mem_cons_of_mem _ hm))
  | alloc _ _ _ _ _ _ ih => intro h; exact ih (fun a v hm => h a v (List.mem_cons_of_mem _ hm))
  | free _ _ _ _ _ ih => intro h; exact ih (fun a v hm => h a v (List.mem_cons_of_mem _ hm))
  | output _ ih => intro h; exact ih (fun a v hm => h a v (List.mem_cons_of_mem _ hm))
  | input _ ih => intro h; exact ih (fun a v hm => h a v (List.mem_cons_of_mem _ hm))
  | loaderWrite _ _ _ _ _ _ _ ih => intro h; exact ih (fun a v hm => h a v (List.mem_cons_of_mem _ hm))
  | handoff _ _ _ ih => intro h; exact ih (fun a v hm => h a v (List.mem_cons_of_mem _ hm))

section
variable {L : Linked} {E : EnvSpec} {log : List Event}

/-- **The steps of a state waiting in a call whose contract allows
nothing but a return** (`RetOnly`) whose operations exclude the
`EnvPlaceFail` fallback from the waiting memory (`RetPlacesAt C m`): it idles, the environment breaks
the contract, or it returns as the contract allows, the call's value in
its hole. -/
theorem step_extWait {C : Contract} {sym : String} {args : List AbiVal} {hist : List Event}
    {rt : QualType} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame} {m : Mem}
    (hE : E.contract sym = C) (hro : RetOnly C) (hpl : RetPlacesAt C m) (hod : a.outDest = none)
    (hnr : ¬ ∃ d ∈ L.funDecls ⟨none, sym⟩, d.2.noreturn = true)
    {l : Option Event} {s : State}
    (hs : Step L E log (.wait (.pending sym args hist rt e c k a :: stk) m) l s) :
    (l = none ∧ s = .wait (.pending sym args hist rt e c k a :: stk) m) ∨
      (∃ ev, l = some ev ∧ s = .envWrong) ∨
      ∃ r ops m₁ m₂ v fp e', l = some (.extRet r ops) ∧
        C.allowed (L.profile a.unit).std (Event.eraseLog (m.histView log)) args (Event.eraseLog hist)
          m.lastView m.sharedView (.extRet r ops) ∧
        m.EnvOps (E.area log) ops m₁ ∧
        OfAbiRet L (L.comps a.unit) (L.enums a.unit) m₁ rt.ty.nonAtomic r m₂ v ∧
        PlugRet e (.hole fp) (.val v fp.settleCall) e' ∧ s = .expr e' c k a stk m₂.popView := by
  have hco : ∀ m' ev, ContractOK L E log m' (.pending sym args hist rt e c k a :: stk) ev →
      ∃ r ops, ev = .extRet r ops := by
    intro m' ev hok
    simp only [ContractOK, hE] at hok
    obtain ⟨r, ops, he⟩ := hro _ _ _ _ _ _ _ hok
    exact ⟨r, ops, erase_eq_extRet.mp he⟩
  cases hs with
  | envIdle => exact .inl ⟨rfl, rfl⟩
  | envBad => exact .inr (.inl ⟨_, rfl, rfl⟩)
  | asmBad => exact .inr (.inl ⟨_, rfl, rfl⟩)
  | extRet hal hops hof hp =>
    have ha : { a with outDest := none } = a := by cases a; cases hod; rfl
    unfold ExtRetVal at hof
    split at hof
    · obtain ⟨-, _, _, _, _, _, _, hp', -⟩ := hof
      rw [hod] at hp'; cases hp'
    · rw [hE] at hal
      exact .inr (.inr ⟨_, _, _, _, _, _, _, rfl, hal, hops, hof, hp, by rw [ha]⟩)
  | callIn hok => obtain ⟨_, _, he⟩ := hco _ _ hok; cases he
  | callInVol hok => obtain ⟨_, _, he⟩ := hco _ _ hok; cases he
  | callInUB hok => obtain ⟨_, _, he⟩ := hco _ _ hok; cases he
  | exit hok => obtain ⟨_, _, he⟩ := hco _ _ hok; cases he
  | abort hok => obtain ⟨_, _, he⟩ := hco _ _ hok; cases he
  | envStep hal => rw [hE] at hal; obtain ⟨_, _, he⟩ := hro _ _ _ _ _ _ _ hal; cases he
  | envPlaceUB hro' hok _ hpf =>
    obtain ⟨r, ops, rfl⟩ := hco _ _ hok
    simp only [envRespOps, Option.some.injEq] at hro'; subst hro'
    simp only [ContractOK, hE, Event.erase] at hok
    exact absurd hpf (hpl _ _ _ _ _ _ _ _ hok _)
  | extRetNoreturnUB _ _ _ hd => exact absurd hd hnr
end

/-! ### The call made -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {f : Ast.Expr} {es : Array Ast.Expr}
  {fty : FunType} {gen : Bool} {ty : QualType} {bg : BlockId} {fpf : Footprint} {vs : List Val} {kas : List RExpr}
  {c : ExprCont} {kk : Cont} {stk : List Frame} {blk : Block} {sym : String}

/-- The argument types of the call `f(es)`. -/
abbrev argTys (es : Array Ast.Expr) : List CType := es.toList.map (·.ty.ty)

/-- **The handoff of the arguments changes no memory**: their conversion
to ABI values, the closure of what they reach exposed, and the shared
fragments resolved all leave `m` as it is. -/
def HandoffSame (L : Linked) (a : Act) (m : Mem) (es : Array Ast.Expr) (vs : List Val) : Prop :=
  (∃ abis, ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m ((argTys es).zip vs) m abis ∧
    abis.length = vs.length) ∧ m.ExposeClosure vs m ∧ m.RevealShared m ∧
  ∀ m₁ abis m₂ m₃, ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m ((argTys es).zip vs) m₁ abis →
    m₁.ExposeClosure vs m₂ → m₂.RevealShared m₃ → m₁ = m ∧ m₃ = m

/-- **The only steps of a ready call of the environment's function
`sym`** (`CallStep.external`, its handoff changing no memory): the call
event, waiting in the call. -/
theorem callStep_readyG_ext (hav : ArgVals kas vs) (hb : m.blocks bg = some blk)
    (hkd : blk.kind = .function none sym)
    (hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) fty.ret.ty = false) (hho : HandoffSame L a m es vs)
    {l : Option Event} {s : State} (hcs : CallStep L E log (readyG f es fty gen ty bg fpf kas) c kk a stk m l s) :
    ∃ abis h t knr sp fps, C.valsOf kas = some (vs, fps) ∧ ExtCallOK L E m a.unit sym fty (argTys es) vs h t knr ∧
      ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m ((argTys es).zip vs) m abis ∧
      (E.contract sym).pre (L.profile a.unit).std (Event.eraseLog (m.histView log))
        (m.argViewsAt L.target (L.comps a.unit) (L.enums a.unit) (argTys es) vs) m.sharedView ∧
      l = some (.extCall sym abis sp) ∧
      s = .wait (.pending sym abis [] fty.ret (.hole (fpf :: fps).flatten) c kk a :: stk)
        (m.recordExt sym h ⟨a.unit, fty, argTys es, vs⟩).pushView := by
  obtain ⟨fps₀, hv₀, -⟩ := hav.valsOf
  cases hcs with
  | internal hp hv _ hn hb' _ hk =>
    rcases readyG_plug hav hp with ⟨he, -⟩ | ⟨w, fp, he⟩ <;> cases he
    simp [C.valsOf, hv₀] at hv; obtain ⟨⟨rfl, -⟩, -⟩ := hv
    simp [Mem.norm] at hn; obtain ⟨rfl, rfl⟩ := hn; rw [hb] at hb'; cases hb'; rw [hkd] at hk; cases hk
  | internalVol hp hv _ hn hb' _ hk =>
    rcases readyG_plug hav hp with ⟨he, -⟩ | ⟨w, fp, he⟩ <;> cases he
    simp [C.valsOf, hv₀] at hv; obtain ⟨⟨rfl, -⟩, -⟩ := hv
    simp [Mem.norm] at hn; obtain ⟨rfl, rfl⟩ := hn; rw [hb] at hb'; cases hb'; rw [hkd] at hk; cases hk
  | internalVa hp hv _ hn hb' _ hk | internalMem hp hv _ hn hb' _ hk | internalMemVol hp hv _ hn hb' _ hk =>
    rcases readyG_plug hav hp with ⟨he, -⟩ | ⟨w, fp, he⟩ <;> cases he
    simp [C.valsOf, hv₀] at hv; obtain ⟨⟨rfl, -⟩, -⟩ := hv
    simp [Mem.norm] at hn; obtain ⟨rfl, rfl⟩ := hn; rw [hb] at hb'; cases hb'; rw [hkd] at hk; cases hk
  | externalMem hp hv _ hn hb' _ _ _ _ _ _ _ _ _ _ hr | placeMemRefused hp hv _ hn hb' _ _ _ _ _ _ _ _ _ _ hr =>
    rcases readyG_plug hav hp with ⟨he, -⟩ | ⟨w, fp, he⟩
    · cases he; rw [hrm] at hr; cases hr
    · cases he
  | placeRefused hp hv _ hn hb' _ hk _ _ _ _ hno =>
    rcases readyG_plug hav hp with ⟨he, rfl⟩ | ⟨w, fp, he⟩
    · cases he
      simp [C.valsOf, hv₀] at hv; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
      obtain ⟨⟨abis, hta, hlen⟩, hxc, hrs, -⟩ := hho
      exact absurd ⟨_, _, _, _, hta, hlen, hxc, hrs⟩ hno
    · cases he
  | external hp hv _ hn hb' _ hk hx _ _ hpre hta' _ hxc' hrs =>
    rcases readyG_plug hav hp with ⟨he, rfl⟩ | ⟨w, fp, he⟩
    · cases he
      simp [C.valsOf, hv₀] at hv; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
      simp [Mem.norm] at hn; obtain ⟨rfl, rfl⟩ := hn; rw [hb] at hb'; cases hb'; rw [hkd] at hk; cases hk
      obtain ⟨e₁, e₃⟩ := hho.2.2.2 _ _ _ _ hta' hxc' hrs
      subst e₁ e₃
      exact ⟨_, _, _, _, _, _, hv₀, hx, hta', hpre, rfl, rfl⟩
    · cases he

/-- **A ready call of the environment's function `sym` makes its call
step**, given what `CallStep.external` asks. -/
theorem callStep_readyG_ext_exists (hf : Reads fpf) (hav : ArgVals kas vs) (hb : m.blocks bg = some blk)
    (hal : blk.alive = true) (hkd : blk.kind = .function none sym) {h : Nat} {t : FunType} {knr : Bool}
    (hx : ExtCallOK L E m a.unit sym fty (argTys es) vs h t knr) (hna : noAbiTy L.target fty.ret.ty = false)
    (hva : ¬ VarAggs t.params.length (argTys es))
    (hpre : (E.contract sym).pre (L.profile a.unit).std (Event.eraseLog (m.histView log))
        (m.argViewsAt L.target (L.comps a.unit) (L.enums a.unit) (argTys es) vs) m.sharedView)
    (hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) fty.ret.ty = false) (hho : HandoffSame L a m es vs) :
    ∃ l s, CallStep L E log (readyG f es fty gen ty bg fpf kas) c kk a stk m l s := by
  obtain ⟨fps₀, hv₀, hr₀⟩ := hav.valsOf
  obtain ⟨⟨abis, hta, hlen⟩, hxc, hrs, -⟩ := hho
  refine ⟨_, _, .external (fps := fpf :: fps₀) (p := .blk bg 0 .whole) .here (by simp [C.valsOf, hv₀]) (noConflict_reads ?_) rfl hb
    (by simp [hal]) hkd hx hna hva hpre hta hlen hxc hrs hrm (sp := 0)⟩
  intro g hg
  simp at hg
  rcases hg with rfl | hg
  · exact hf
  · exact hr₀ g hg
end


/-! ### Into the environment and back -/

/-- **A precondition that always holds**: `malloc`, `putchar` and
`getchar` have none. -/
def PreAlways (C : Contract) : Prop := ∀ std log args V, C.pre std log args V

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {f : Ast.Expr} {es : Array Ast.Expr}
  {fty : FunType} {gen : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos} {bg : BlockId} {vs : List Val}
  {sym : String}

/-- The call of a call step is a call node whose operands are values. -/
theorem callStep_call {r : RExpr} {c : ExprCont} {k : Cont} {stk : List Frame} {m : Mem} {l : Option Event} {s : State}
    (h : CallStep L E log r c k a stk m l s) :
    ∃ fn args fty gen ty kids x e', Plug r (.op (.call fn args fty gen) ty kids) x e' ∧ ∀ kd ∈ kids, kd.done.isSome := by
  cases h <;> exact ⟨_, _, _, _, _, _, _, _, ‹Plug _ _ _ _›, valsOf_done ‹C.valsOf _ = _›⟩

/-- **The ready calls' preconditions hold** (`PreOK`) when every ready
call of `r` is of `bg`, a function block of the environment's `sym`
whose contract's precondition always holds (`PreAlways`). -/
theorem preOK_ext {m : Mem} {blk : Block} (hb : m.blocks bg = some blk) (hkd : blk.kind = .function none sym)
    (hpt : PreAlways (E.contract sym)) {r : RExpr}
    (hpos : ∀ fn args fty' gen ty kids x e', Plug r (.op (.call fn args fty' gen) ty kids) x e' →
      (∀ kd ∈ kids, kd.done.isSome) → ∃ fn' gen' ty' fpf kas, Reads fpf ∧ ArgVals kas vs ∧
        RExpr.op (.call fn args fty' gen) ty kids = .op (.call fn' es fty gen') ty' (.val (.ptr (.blk bg 0 .whole)) fpf :: kas)) :
    PreOK L E log r a m := by
  have key : ∀ fn args fty' gen ty kids x e' p vs' fps b blk' sym', Plug r (.op (.call fn args fty' gen) ty kids) x e' →
      C.valsOf kids = some (.ptr p :: vs', fps) → (∃ s, m.norm p = .blk b 0 s) → m.blocks b = some blk' →
      blk'.kind = .function none sym' → sym' = sym := by
    intro fn args fty' gen ty kids x e' p vs' fps b blk' sym' hp hv hn hb' hkd'
    obtain ⟨fn', gen', ty', fpf, kas, -, hav, he⟩ := hpos _ _ _ _ _ _ _ _ hp (valsOf_done hv)
    cases he
    obtain ⟨fps₀, hv₀, -⟩ := hav.valsOf
    simp [C.valsOf, hv₀] at hv
    obtain ⟨⟨rfl, -⟩, -⟩ := hv
    obtain ⟨s, hn⟩ := hn
    simp [Mem.norm] at hn; obtain ⟨rfl, -⟩ := hn
    rw [hb] at hb'; cases hb'
    rw [hkd] at hkd'; cases hkd'; rfl
  refine ⟨fun fn args fty' gen ty kids e' p vs' fps b blk' sym' _ _ _ _ hp hv hn hb' hkd' _ _ _ => ?_,
    fun fn args fty' gen ty kids e' p vs' fps b s blk' sym' hp hv hn hb' hkd' hsh => ?_⟩
  · obtain rfl := key _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hv hn hb' hkd'
    exact hpt _ _ _ _
  · obtain rfl := key _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hv ⟨s, hn⟩ hb' hkd'
    obtain ⟨f, m₁, abis, m₂, h0, h1, h2, h3⟩ := hsh
    exact ⟨f, m₁, abis, m₂, fun _ => 0, fun _ _ => some 0, h0, h1, h2, h3, hpt _ _ _ _⟩

/-- What a call of the environment's function `sym` at `bg` needs, from
the caller's memory `m`, besides the contract's precondition: the block,
the call agreeing with the definition (`ExtCallOK`), a result returned in
registers, the function not `_Noreturn`, and a handoff of the arguments
that changes no memory (`HandoffSame`). -/
structure ExtOK (L : Linked) (E : EnvSpec) (a : Act) (sym : String) (fty : FunType) (bg : BlockId)
    (es : Array Ast.Expr) (vs : List Val) (m : Mem) : Prop where
  blk : ∃ blk, m.blocks bg = some blk ∧ blk.alive = true ∧ blk.kind = .function none sym
  call : ∃ h t knr, ExtCallOK L E m a.unit sym fty (argTys es) vs h t knr ∧ ¬ VarAggs t.params.length (argTys es)
  noAbi : noAbiTy L.target fty.ret.ty = false
  retMem : retInMem L.target (L.comps a.unit) (L.enums a.unit) fty.ret.ty = false
  noret : ¬ ∃ d ∈ L.funDecls ⟨none, sym⟩, d.2.noreturn = true
  handoff : HandoffSame L a m es vs
  outDest : a.outDest = none

end

/-- **A state waiting in a call of the environment's function `sym`**,
whose arguments, result type and memory have `P`, the call's hole at a
position its return fills (`PlugRet`, for every value, as `Step.extRet`
fills it), and the trace ending in an `extCall` of the same symbol
(its arguments and the pending history are not tied to the frame's: the
rules reach only waits with matching arguments and an empty history,
and ask `W` of this broader shape). It is the shape of
the top level's waiting states for a library call (the top-level
`LibWait` of the heap world, not yet on this branch; `CallW` and
`WaitAt` in `TrackerTheorems/Top/Outcome.lean` are the waits of a world
whose symbols are installed), so a world's waiting states discharge
it. -/
def LibWait (sym : String) (P : List AbiVal → QualType → Mem → Prop) (c : State × List Event) : Prop :=
  (∃ args hist rt e fp c' k a stk m, c.1 = .wait (.pending sym args hist rt e c' k a :: stk) m ∧
    (∀ v, ∃ e', PlugRet e (.hole fp) (.val v fp.settleCall) e') ∧ P args rt m) ∧
  ∃ p args sp, c.2 = p ++ [.extCall sym args sp]

/-- A call of `malloc`: one 64-bit argument, the result a pointer to
anything but a function, the predicate's shape. It covers the
prototype `void *malloc(size_t)` of C17 7.22.3.4p1. -/
abbrev MallocW := LibWait "malloc" fun args rt _ =>
  (∃ n, args = [.mk 64 n]) ∧ ∃ q, rt.ty.nonAtomic = .pointer q ∧ ∀ f, q.ty ≠ .function f

/-- A call of `free`: one pointer argument, a `void` result, and the
argument null or the address of a live block of the environment's heap
in the waiting memory. -/
abbrev FreeW := LibWait "free" fun args rt m => ∃ x : BitVec 64, args = [.mk 64 x] ∧ rt.ty.nonAtomic = .void ∧
  (x = 0 ∨ ∃ b blk, m.blocks b = some blk ∧ blk.alive ∧ blk.owner = .envHeap ∧ blk.addr = some x.toNat)

/-- `m'` has the same blocks as `m` (`m'.blocks = m.blocks`) and a next
block id at least `m`'s, whatever its other fields. -/
theorem Kept.of_blocks {K : BlockId → Prop} {m m' : Mem} (h : m'.blocks = m.blocks) (hn : m.next ≤ m'.next) :
    Kept K m m' :=
  ⟨fun b blk' hb => .inr ⟨blk', by rw [← h]; exact hb, rfl, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩, fun b blk hb => ⟨blk, by rw [h]; exact hb⟩, hn⟩

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType} {cat : ValueCat}
  {l : SrcPos} {bg : BlockId} {vs : List Val} {sym : String} {c : ExprCont} {kk : Cont} {stk : List Frame}

/-- The memory waiting in the call: the call recorded, a view pushed. -/
abbrev callMem (_L : Linked) (a : Act) (m : Mem) (sym : String) (h : Nat) (fty : FunType) (es : Array Ast.Expr)
    (vs : List Val) : Mem :=
  (m.recordExt sym h ⟨a.unit, fty, argTys es, vs⟩).pushView

/-- **A call of the environment's function `sym`** whose contract `C`
allows nothing but a return (`RetOnly`) whose operations exclude the
`EnvPlaceFail` fallback from each memory waiting in the call
(`RetPlacesAt`, at every home `h` the call may record): from the memory
`m₀`, every execution makes the call (its event `extCall … abis sp`,
`abis` the arguments' ABI values) and waits in it (`W`, which `LibWait`
states must meet). There it may idle or meet an environment's violation
(`Reach.wait`); after each successful return the contract allows, it
goes on with the call's value in its hole, as `h` says. `h` also gets
the call's agreement with the definition (`ExtCallOK`) at the home `h`
recorded. `I` holds at the waiting state as
`hIw` gives it. -/
theorem reach_extG {C : Contract} {m₀ : Mem} (hc : NotAsm c) (hE : E.contract sym = C) (hro : RetOnly C)
    (hpl : ∀ h, RetPlacesAt C (callMem L a m₀ sym h fty es vs)) (hk : ExtOK L E a sym fty bg es vs m₀)
    (hpo : ∀ k, CallG ⟨L, a⟩ m₀ f es fty gen ty cat l bg k → PreOK L E log k a m₀)
    (hpre : C.pre (L.profile a.unit).std (Event.eraseLog (m₀.histView log))
        (m₀.argViewsAt L.target (L.comps a.unit) (L.enums a.unit) (argTys es) vs) m₀.sharedView)
    (hIK : IKeep I K) (hI : I (.expr (.src (callGE f es fty gen ty cat l)) c kk a stk m₀, log))
    (hIw : ∀ h abis sp fp, I (.expr (.src (callGE f es fty gen ty cat l)) c kk a stk m₀, log) →
      ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m₀ ((argTys es).zip vs) m₀ abis →
      I (.wait (.pending sym abis [] fty.ret (.hole fp) c kk a :: stk) (callMem L a m₀ sym h fty es vs),
        log ++ [.extCall sym abis sp]))
    {P : List AbiVal → QualType → Mem → Prop}
    (hP : ∀ h abis, ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m₀ ((argTys es).zip vs) m₀ abis →
      P abis fty.ret (callMem L a m₀ sym h fty es vs))
    (hW : ∀ c', LibWait sym P c' → W c')
    (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f)) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (h : ∀ h abis sp r ops m₁ m₂ v fp, Reads fp →
      ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m₀ ((argTys es).zip vs) m₀ abis →
      (∃ t knr, ExtCallOK L E m₀ a.unit sym fty (argTys es) vs h t knr) →
      C.allowed (L.profile a.unit).std (Event.eraseLog ((callMem L a m₀ sym h fty es vs).histView
          (log ++ [.extCall sym abis sp]))) abis [] (callMem L a m₀ sym h fty es vs).lastView
        (callMem L a m₀ sym h fty es vs).sharedView (.extRet r ops) →
      (callMem L a m₀ sym h fty es vs).EnvOps (E.area (log ++ [.extCall sym abis sp])) ops m₁ →
      OfAbiRet L (L.comps a.unit) (L.enums a.unit) m₁ fty.ret.ty.nonAtomic r m₂ v →
      I (.wait (.pending sym abis [] fty.ret (.hole fp) c kk a :: stk) (callMem L a m₀ sym h fty es vs),
        log ++ [.extCall sym abis sp]) →
      Reach (openLTS L E) I W Q (.expr (.val v fp.settleCall) c kk a stk m₂.popView,
        log ++ [.extCall sym abis sp, .extRet r ops])) :
    Reach (openLTS L E) I W Q (.expr (.src (callGE f es fty gen ty cat l)) c kk a stk m₀, log) := by
  obtain ⟨blk, hb, hal, hkd⟩ := hk.blk
  obtain ⟨h₀, t₀, knr₀, hx₀, hva₀⟩ := hk.call
  refine reach_callsE (L := L) (E := E) (log := log) (c := c) (k := kk) (a := a) (stk := stk)
    (fun M k => M = m₀ ∧ CallG ⟨L, a⟩ M f es fty gen ty cat l bg k) μ hc ?_ ?_ ?_ ?_ ?_ ?_ m₀ _ ⟨rfl, .src⟩
  · rintro M k ⟨rfl, -⟩
    exact hIK.same rfl rfl hI
  · rintro M k ⟨rfl, h'⟩ hd
    simp [h'.done] at hd
  · rintro M k ⟨rfl, h'⟩ hd
    have hrd := h'.redexes
    refine ⟨hpo _ h', hrd.plug, hrd.plugRet, not_exprConflict_of_reads h'.reads, ?_⟩
    intro fn args fty' gen' ty' kids y e' hp hkd' _
    obtain ⟨-, fpf, kas, hrf, hav, rfl⟩ := h'.call_pos hv hp hkd'
    exact callStep_readyG_ext_exists hrf hav hb hal hkd hx₀ hk.noAbi hva₀ (by rw [hE]; exact hpre) hk.retMem hk.handoff
  · rintro M k ⟨rfl, h'⟩ hd
    rcases h'.progress hv with ⟨r₀, y, r', hp, hb', hred⟩ | ⟨fpf, kas, hrf, hav, rfl⟩
    · obtain ⟨s, hs⟩ := step_of_red (not_exprConflict_of_reads h'.reads) hb' hp hred
      exact ⟨none, s, hs⟩
    · obtain ⟨l', s, hs'⟩ := callStep_readyG_ext_exists (c := c) (kk := kk) (stk := stk) (log := log) (f := f)
        (gen := gen) (ty := ty) hrf hav hb hal hkd hx₀ hk.noAbi hva₀ (by rw [hE]; exact hpre) hk.retMem hk.handoff
      exact ⟨l', s, .call (not_exprConflict_of_reads h'.reads) hs' h'.rmwOpen⟩
  · rintro M k ⟨rfl, h'⟩ hd r₀ y r' m' hp hin hred
    obtain ⟨rfl, h'', hlt⟩ := h'.step hfs hv hp hin hred
    exact ⟨⟨rfl, h''⟩, hlt⟩
  · rintro M k ⟨rfl, h'⟩ hd l' s hcs
    obtain ⟨fn, args, fty', gen', ty', kids, y, e', hp, hkd'⟩ := callStep_call hcs
    obtain ⟨-, fpf, kas, hrf, hav, rfl⟩ := h'.call_pos hv hp hkd'
    obtain ⟨abis, hh, t, knr, sp, fps, hv₀, hx, hta, -, rfl, rfl⟩ :=
      callStep_readyG_ext hav hb hkd hk.retMem hk.handoff hcs
    obtain ⟨fps', hv₁, hr₁⟩ := hav.valsOf
    rw [hv₀] at hv₁; cases hv₁
    have hrd : Reads (fpf :: fps).flatten := by
      intro x hx'
      simp only [List.mem_flatten, List.mem_cons] at hx'
      obtain ⟨g, hg | hg, hxg⟩ := hx'
      · subst hg; exact hrf x hxg
      · exact hr₁ g hg x hxg
    have hIw' := hIw hh abis sp (fpf :: fps).flatten (hIK.same rfl rfl hI) hta
    refine .wait (hW _ ⟨⟨_, _, _, _, _, _, _, _, _, _, rfl, fun _ => ⟨_, .here⟩, hP hh abis hta⟩, log, _, sp, rfl⟩) hIw' (by simp [openLTS])
      fun l₂ c₂ hs₂ hn hbad => ?_
    obtain ⟨hs₂, hc₂⟩ := hs₂
    rcases c₂ with ⟨t₂, lg₂⟩
    simp only at hc₂ hs₂; subst hc₂
    rcases step_extWait hE hro (hpl hh) hk.outDest hk.noret hs₂ with ⟨rfl, rfl⟩ | ⟨ev, rfl, rfl⟩ |
        ⟨r, ops, m₁, m₂, v, fp, e₂, rfl, hal', hops, hof, hpr, rfl⟩
    · exact absurd ⟨by simp, rfl⟩ hn
    · exact absurd (by simp [openLTS]) hbad
    · obtain ⟨he, rfl⟩ := plugRet_hole hpr
      cases he
      simpa using h hh abis sp r ops m₁ m₂ v _ hrd hta ⟨t, knr, hx⟩ hal' hops hof hIw'
end

end VerifiedCC.Logic.VCG
