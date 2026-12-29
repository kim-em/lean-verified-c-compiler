/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CallExt
import TrackerTheorems.VCG.HeapStep

/-!
# A call of the environment's function inside an expression

`reach_extG` covers a call of the environment's function that is the
whole expression. Here the call sits at one position of a larger
expression, and the operands around it are evaluated before the call
or after its return in any order the semantics allows.

* `callStep_ext_at`: the only call steps of an expression whose ready
  calls are all `f(es)` at `bg` (`hpos`). Each is the call event, and
  the expression then waits with a hole where the call was (`Plug … (.hole fp) e'`).
* `callStep_ext_at_exists`: the step exists.
* `reach_extCtxM`: `reach_extG` over a family `P` of memories and
  expressions before the call, whose steps may change the memory (an
  operand's commit of an ambiguous pointer). It is given every return
  the contract allows, from the memory the call is made in, with the
  expression the return plugs (`PlugRet`).
* `reach_extCtx`: its instance with the memory fixed at `m₀`.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
open TrackerTheorems.Run

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {f : Ast.Expr} {es : Array Ast.Expr}
  {fty : FunType} {gen : Bool} {ty : QualType} {bg : BlockId} {vs : List Val}
  {c : ExprCont} {kk : Cont} {stk : List Frame} {blk : Block} {sym : String} {r : RExpr}

/-- The ready calls of `r` are all `f(es)` at `bg` with the arguments `vs`. -/
def ReadyAt (f : Ast.Expr) (es : Array Ast.Expr) (fty : FunType) (gen : Bool) (ty : QualType) (bg : BlockId)
    (vs : List Val) (r : RExpr) : Prop :=
  ∀ fn args fty' gen' ty' kids x e', Plug r (.op (.call fn args fty' gen') ty' kids) x e' →
    (∀ kd ∈ kids, kd.done.isSome) → ∃ fpf kas, Reads fpf ∧ ArgVals kas vs ∧
      RExpr.op (.call fn args fty' gen') ty' kids = readyG f es fty gen ty bg fpf kas

/-- **The only call steps of `r`**, its ready calls all `f(es)` at the
environment's `sym` (`ReadyAt`), the handoff changing no memory: the
call event, the expression waiting with a hole at the call. -/
theorem callStep_ext_at (hpos : ReadyAt f es fty gen ty bg vs r) (hb : m.blocks bg = some blk)
    (hkd : blk.kind = .function none sym)
    (hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) fty.ret.ty = false) (hho : HandoffSame L a m es vs)
    {l : Option Event} {s : State} (hcs : CallStep L E log r c kk a stk m l s) :
    ∃ abis h t knr sp fpf kas fps e', Reads fpf ∧ ArgVals kas vs ∧ C.valsOf kas = some (vs, fps) ∧
      Plug r (readyG f es fty gen ty bg fpf kas) (.hole (fpf :: fps).flatten) e' ∧
      ExtCallOK L E m a.unit sym fty (argTys es) vs h t knr ∧
      ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m ((argTys es).zip vs) m abis ∧
      (E.contract sym).pre (L.profile a.unit).std (Event.eraseLog (m.histView log))
        (m.argViewsAt L.target (L.comps a.unit) (L.enums a.unit) (argTys es) vs) m.sharedView ∧
      l = some (.extCall sym abis sp) ∧
      s = .wait (.pending sym abis [] fty.ret e' c kk a :: stk) (m.recordExt sym h ⟨a.unit, fty, argTys es, vs⟩).pushView := by
  cases hcs with
  | internal hp hv _ hn hb' _ hk =>
    obtain ⟨fpf, kas, -, hav, he⟩ := hpos _ _ _ _ _ _ _ _ hp (valsOf_done hv)
    cases he
    obtain ⟨fps₀, hv₀, -⟩ := hav.valsOf
    simp [C.valsOf, hv₀] at hv; obtain ⟨⟨rfl, -⟩, -⟩ := hv
    simp [Mem.norm] at hn; obtain ⟨rfl, rfl⟩ := hn; rw [hb] at hb'; cases hb'; rw [hkd] at hk; cases hk
  | internalVol hp hv _ hn hb' _ hk =>
    obtain ⟨fpf, kas, -, hav, he⟩ := hpos _ _ _ _ _ _ _ _ hp (valsOf_done hv)
    cases he
    obtain ⟨fps₀, hv₀, -⟩ := hav.valsOf
    simp [C.valsOf, hv₀] at hv; obtain ⟨⟨rfl, -⟩, -⟩ := hv
    simp [Mem.norm] at hn; obtain ⟨rfl, rfl⟩ := hn; rw [hb] at hb'; cases hb'; rw [hkd] at hk; cases hk
  | internalVa hp hv _ hn hb' _ hk | internalMem hp hv _ hn hb' _ hk | internalMemVol hp hv _ hn hb' _ hk =>
    obtain ⟨fpf, kas, -, hav, he⟩ := hpos _ _ _ _ _ _ _ _ hp (valsOf_done hv)
    cases he
    obtain ⟨fps₀, hv₀, -⟩ := hav.valsOf
    simp [C.valsOf, hv₀] at hv; obtain ⟨⟨rfl, -⟩, -⟩ := hv
    simp [Mem.norm] at hn; obtain ⟨rfl, rfl⟩ := hn; rw [hb] at hb'; cases hb'; rw [hkd] at hk; cases hk
  | externalMem hp hv _ hn hb' _ _ _ _ _ _ _ _ _ _ hr | placeMemRefused hp hv _ hn hb' _ _ _ _ _ _ _ _ _ _ hr =>
    obtain ⟨fpf, kas, -, hav, he⟩ := hpos _ _ _ _ _ _ _ _ hp (valsOf_done hv)
    cases he
    rw [hrm] at hr; cases hr
  | placeRefused hp hv _ hn hb' _ hk _ _ _ _ hno =>
    obtain ⟨fpf, kas, -, hav, he⟩ := hpos _ _ _ _ _ _ _ _ hp (valsOf_done hv)
    cases he
    obtain ⟨fps₀, hv₀, -⟩ := hav.valsOf
    simp [C.valsOf, hv₀] at hv; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
    obtain ⟨⟨abis, hta, hlen⟩, hxc, hrs, -⟩ := hho
    exact absurd ⟨_, _, _, _, hta, hlen, hxc, hrs⟩ hno
  | external hp hv _ hn hb' _ hk hx _ _ hpre hta' _ hxc' hrs =>
    obtain ⟨fpf, kas, hrf, hav, he⟩ := hpos _ _ _ _ _ _ _ _ hp (valsOf_done hv)
    cases he
    obtain ⟨fps₀, hv₀, -⟩ := hav.valsOf
    simp [C.valsOf, hv₀] at hv; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
    simp [Mem.norm] at hn; obtain ⟨rfl, rfl⟩ := hn; rw [hb] at hb'; cases hb'; rw [hkd] at hk; cases hk
    obtain ⟨e₁, e₃⟩ := hho.2.2.2 _ _ _ _ hta' hxc' hrs
    subst e₁ e₃
    exact ⟨_, _, _, _, _, _, _, _, _, hrf, hav, hv₀, hp, hx, hta', hpre, rfl, rfl⟩

/-- **A ready call of the environment's function `sym` inside `r` makes
its call step**, given what `CallStep.external` asks. -/
theorem callStep_ext_at_exists {fpf : Footprint} {kas : List RExpr} {y e' : RExpr} (hf : Reads fpf)
    (hav : ArgVals kas vs) (hp : Plug r (readyG f es fty gen ty bg fpf kas) y e') (hb : m.blocks bg = some blk)
    (hal : blk.alive = true) (hkd : blk.kind = .function none sym) {h : Nat} {t : FunType} {knr : Bool}
    (hx : ExtCallOK L E m a.unit sym fty (argTys es) vs h t knr) (hna : noAbiTy L.target fty.ret.ty = false)
    (hva : ¬ VarAggs t.params.length (argTys es))
    (hpre : (E.contract sym).pre (L.profile a.unit).std (Event.eraseLog (m.histView log))
        (m.argViewsAt L.target (L.comps a.unit) (L.enums a.unit) (argTys es) vs) m.sharedView)
    (hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) fty.ret.ty = false) (hho : HandoffSame L a m es vs) :
    ∃ l s, CallStep L E log r c kk a stk m l s := by
  obtain ⟨fps₀, hv₀, hr₀⟩ := hav.valsOf
  obtain ⟨⟨abis, hta, hlen⟩, hxc, hrs, -⟩ := hho
  obtain ⟨e'', hp'⟩ := plug_refill hp (.hole (fpf :: fps₀).flatten)
  refine ⟨_, _, .external (fps := fpf :: fps₀) (p := .blk bg 0 .whole) hp' (by simp [C.valsOf, hv₀])
    (noConflict_reads ?_) rfl hb (by simp [hal]) hkd hx hna hva hpre hta hlen hxc hrs hrm (sp := 0)⟩
  intro g hg
  simp at hg
  rcases hg with rfl | hg
  · exact hf
  · exact hr₀ g hg
end

/-! ### Into the environment and back, from inside an expression -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType}
  {bg : BlockId} {vs : List Val} {sym : String} {c : ExprCont} {kk : Cont} {stk : List Frame}

/-- **A call of the environment's function `sym` inside an expression,
the memory moving before the call**: proved from `reach_callsE`, over a
family `P` of the memories and expressions before the call; `reach_extCtx`
is its instance at a fixed memory. Each step before the call
stays in the family (`hred`), and may change the memory (a commit of an
ambiguous pointer by an operand's step, say); the call is made in the
memory `M` of the family it is reached in, and the premises on the call
(`hk`, `hpre`, `hpl`) and the continuation are stated for every member. -/
theorem reach_extCtxM {C : Contract} (P : Mem → RExpr → Prop) (μ' : RExpr → Nat) (hc : NotAsm c)
    (hE : E.contract sym = C) (hro : RetOnly C)
    (hpl : ∀ M r h, P M r → RetPlacesAt C (callMem L a M sym h fty es vs))
    (hk : ∀ M r, P M r → ExtOK L E a sym fty bg es vs M)
    (hpre : ∀ M r, P M r → C.pre (L.profile a.unit).std (Event.eraseLog (M.histView log))
        (M.argViewsAt L.target (L.comps a.unit) (L.enums a.unit) (argTys es) vs) M.sharedView)
    (hnd : ∀ M r, P M r → r.done = none)
    (hsh : ∀ M r, P M r → PreOK L E log r a M ∧ (∀ r₀ x r', Plug r r₀ x r' → InertOrCall L a M r₀) ∧
      (∀ r₀ x r', PlugRet r r₀ x r' → InertOrCall L a M r₀) ∧ ¬ ExprConflict r ∧ r.rmwOpen = false)
    (hpos : ∀ M r, P M r → ReadyAt f es fty gen ty bg vs r)
    (hprog : ∀ M r, P M r → (∃ r₀ x r' m', Plug r r₀ x r' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ M x m') ∨
      ∃ fpf kas y e', Reads fpf ∧ ArgVals kas vs ∧ Plug r (readyG f es fty gen ty bg fpf kas) y e')
    (hred : ∀ M r, P M r → ∀ r₀ x r' m', Plug r r₀ x r' → Inert L a M r₀ → Red ⟨L, a⟩ r₀ M x m' →
      P m' r' ∧ μ' r' < μ' r)
    (hret : ∀ M r fpf kas fp e', P M r → Plug r (readyG f es fty gen ty bg fpf kas) (.hole fp) e' →
      ∀ v, ∃ e'', PlugRet e' (.hole fp) (.val v fp.settleCall) e'')
    (hI : ∀ M r, P M r → I (.expr r c kk a stk M, log))
    (hIw : ∀ M r e' h abis sp, P M r → I (.expr r c kk a stk M, log) →
      ToAbiList L.target (L.comps a.unit) (L.enums a.unit) M ((argTys es).zip vs) M abis →
      I (.wait (.pending sym abis [] fty.ret e' c kk a :: stk) (callMem L a M sym h fty es vs),
        log ++ [.extCall sym abis sp]))
    {Pw : List AbiVal → QualType → Mem → Prop}
    (hP : ∀ M r h abis, P M r → ToAbiList L.target (L.comps a.unit) (L.enums a.unit) M ((argTys es).zip vs) M abis →
      Pw abis fty.ret (callMem L a M sym h fty es vs))
    (hW : ∀ c', LibWait sym Pw c' → W c')
    (h : ∀ M r e' e'' h abis sp rr ops m₁ m₂ v fp, P M r →
      (∃ fpf kas fp₀, Plug r (readyG f es fty gen ty bg fpf kas) (.hole fp₀) e' ∧ Reads fp₀) →
      ToAbiList L.target (L.comps a.unit) (L.enums a.unit) M ((argTys es).zip vs) M abis →
      (∃ t knr, ExtCallOK L E M a.unit sym fty (argTys es) vs h t knr) →
      C.allowed (L.profile a.unit).std (Event.eraseLog ((callMem L a M sym h fty es vs).histView
          (log ++ [.extCall sym abis sp]))) abis [] (callMem L a M sym h fty es vs).lastView
        (callMem L a M sym h fty es vs).sharedView (.extRet rr ops) →
      (callMem L a M sym h fty es vs).EnvOps (E.area (log ++ [.extCall sym abis sp])) ops m₁ →
      OfAbiRet L (L.comps a.unit) (L.enums a.unit) m₁ fty.ret.ty.nonAtomic rr m₂ v →
      PlugRet e' (.hole fp) (.val v fp.settleCall) e'' →
      I (.wait (.pending sym abis [] fty.ret e' c kk a :: stk) (callMem L a M sym h fty es vs),
        log ++ [.extCall sym abis sp]) →
      Reach (openLTS L E) I W Q (.expr e'' c kk a stk m₂.popView, log ++ [.extCall sym abis sp, .extRet rr ops])) :
    ∀ M r, P M r → Reach (openLTS L E) I W Q (.expr r c kk a stk M, log) := by
  refine reach_callsE (L := L) (E := E) (log := log) (c := c) (k := kk) (a := a) (stk := stk)
    P μ' hc hI ?_ ?_ ?_ ?_ ?_
  · rintro M k h' hd
    simp [hnd _ _ h'] at hd
  · rintro M k h' -
    obtain ⟨blk, hb, hal, hkd⟩ := (hk _ _ h').blk
    obtain ⟨h₀, t₀, knr₀, hx₀, hva₀⟩ := (hk _ _ h').call
    obtain ⟨hpo, hp₁, hp₂, hnc, -⟩ := hsh _ _ h'
    refine ⟨hpo, hp₁, hp₂, hnc, ?_⟩
    intro fn args fty' gen' ty' kids y e' hp hkd' _
    obtain ⟨fpf, kas, hrf, hav, he⟩ := hpos _ _ h' _ _ _ _ _ _ _ _ hp hkd'
    rw [he] at hp
    exact callStep_ext_at_exists hrf hav hp hb hal hkd hx₀ (hk _ _ h').noAbi hva₀ (by rw [hE]; exact hpre _ _ h')
      (hk _ _ h').retMem (hk _ _ h').handoff
  · rintro M k h' -
    obtain ⟨blk, hb, hal, hkd⟩ := (hk _ _ h').blk
    obtain ⟨h₀, t₀, knr₀, hx₀, hva₀⟩ := (hk _ _ h').call
    obtain ⟨-, -, -, hnc, hro'⟩ := hsh _ _ h'
    rcases hprog _ _ h' with ⟨r₀, y, r', m', hp, hb', hred'⟩ | ⟨fpf, kas, y, e', hrf, hav, hp⟩
    · obtain ⟨s, hs⟩ := step_of_red hnc hb' hp hred'
      exact ⟨none, s, hs⟩
    · obtain ⟨l', s, hs'⟩ := callStep_ext_at_exists (c := c) (kk := kk) (stk := stk) (log := log) hrf hav hp hb hal hkd
        hx₀ (hk _ _ h').noAbi hva₀ (by rw [hE]; exact hpre _ _ h') (hk _ _ h').retMem (hk _ _ h').handoff
      exact ⟨l', s, .call hnc hs' hro'⟩
  · rintro M k h' - r₀ y r' m' hp hin hred'
    exact hred _ _ h' r₀ y r' m' hp hin hred'
  · rintro M k h' - l' s hcs
    obtain ⟨blk, hb, hal, hkd⟩ := (hk _ _ h').blk
    obtain ⟨abis, hh, t, knr, sp, fpf, kas, fps, e', hrf, hav, hv₀, hp, hx, hta, -, rfl, rfl⟩ :=
      callStep_ext_at (hpos _ _ h') hb hkd (hk _ _ h').retMem (hk _ _ h').handoff hcs
    obtain ⟨fps', hv₁, hr₁⟩ := hav.valsOf
    rw [hv₀] at hv₁; cases hv₁
    have hrd : Reads (fpf :: fps).flatten := by
      intro x hx'
      simp only [List.mem_flatten, List.mem_cons] at hx'
      obtain ⟨g, hg | hg, hxg⟩ := hx'
      · subst hg; exact hrf x hxg
      · exact hr₁ g hg x hxg
    have hIw' := hIw _ _ e' hh abis sp h' (hI _ _ h') hta
    refine .wait (hW _ ⟨⟨_, _, _, _, _, _, _, _, _, _, rfl, hret _ _ _ _ _ _ h' hp, hP _ _ hh abis h' hta⟩, log, _, sp,
      rfl⟩) hIw' (by simp [openLTS]) fun l₂ c₂ hs₂ hn hbad => ?_
    obtain ⟨hs₂, hc₂⟩ := hs₂
    rcases c₂ with ⟨t₂, lg₂⟩
    simp only at hc₂ hs₂; subst hc₂
    rcases step_extWait hE hro (hpl _ _ hh h') (hk _ _ h').outDest (hk _ _ h').noret hs₂ with ⟨rfl, rfl⟩ |
        ⟨ev, rfl, rfl⟩ | ⟨rr, ops, m₁, m₂, v, fp, e₂, rfl, hal', hops, hof, hpr, rfl⟩
    · exact absurd ⟨by simp, rfl⟩ hn
    · exact absurd (by simp [openLTS]) hbad
    · simpa using h _ _ e' e₂ hh abis sp rr ops m₁ m₂ v fp h' ⟨fpf, kas, _, hp, hrd⟩ hta ⟨t, knr, hx⟩ hal' hops hof
        hpr hIw'

/-- **A call of the environment's function `sym` inside an expression**
(`reach_extG`, the call at a position of `r`): `P` is the family of
the expression's forms before the call, in the memory `m₀` of the call.
None is done; each is evaluated by silent steps that change no memory
(`hred`) until its ready call is `f(es)` at `bg` (`ReadyAt`, `hprog`).
Every execution makes the call and waits in it with the hole at the
call (`hret`: the return can fill it). After each successful return
the contract allows, it goes on with the expression the return plugs
(`PlugRet e' (.hole fp) (.val v fp.settleCall) e''`), as `h` says;
`h` is told the waiting expression `e'` is `r` with a hole of a
footprint of reads at the call, and works out from `e'`'s shape which
hole the return filled. It is `reach_extCtxM` with the memory fixed. -/
theorem reach_extCtx {C : Contract} {m₀ : Mem} (P : RExpr → Prop) (μ' : RExpr → Nat) (hc : NotAsm c)
    (hE : E.contract sym = C) (hro : RetOnly C)
    (hpl : ∀ h, RetPlacesAt C (callMem L a m₀ sym h fty es vs)) (hk : ExtOK L E a sym fty bg es vs m₀)
    (hpre : C.pre (L.profile a.unit).std (Event.eraseLog (m₀.histView log))
        (m₀.argViewsAt L.target (L.comps a.unit) (L.enums a.unit) (argTys es) vs) m₀.sharedView)
    (hnd : ∀ r, P r → r.done = none)
    (hsh : ∀ r, P r → PreOK L E log r a m₀ ∧ (∀ r₀ x r', Plug r r₀ x r' → InertOrCall L a m₀ r₀) ∧
      (∀ r₀ x r', PlugRet r r₀ x r' → InertOrCall L a m₀ r₀) ∧ ¬ ExprConflict r ∧ r.rmwOpen = false)
    (hpos : ∀ r, P r → ReadyAt f es fty gen ty bg vs r)
    (hprog : ∀ r, P r → (∃ r₀ x r', Plug r r₀ x r' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ m₀ x m₀) ∨
      ∃ fpf kas y e', Reads fpf ∧ ArgVals kas vs ∧ Plug r (readyG f es fty gen ty bg fpf kas) y e')
    (hred : ∀ r, P r → ∀ r₀ x r' m', Plug r r₀ x r' → Inert L a m₀ r₀ → Red ⟨L, a⟩ r₀ m₀ x m' →
      m' = m₀ ∧ P r' ∧ μ' r' < μ' r)
    (hret : ∀ r fpf kas fp e', P r → Plug r (readyG f es fty gen ty bg fpf kas) (.hole fp) e' →
      ∀ v, ∃ e'', PlugRet e' (.hole fp) (.val v fp.settleCall) e'')
    (hIK : IKeep I K) {r₀ : RExpr} (hP₀ : P r₀) (hI : I (.expr r₀ c kk a stk m₀, log))
    (hIw : ∀ r e' h abis sp, P r → I (.expr r c kk a stk m₀, log) →
      ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m₀ ((argTys es).zip vs) m₀ abis →
      I (.wait (.pending sym abis [] fty.ret e' c kk a :: stk) (callMem L a m₀ sym h fty es vs),
        log ++ [.extCall sym abis sp]))
    {Pw : List AbiVal → QualType → Mem → Prop}
    (hP : ∀ h abis, ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m₀ ((argTys es).zip vs) m₀ abis →
      Pw abis fty.ret (callMem L a m₀ sym h fty es vs))
    (hW : ∀ c', LibWait sym Pw c' → W c')
    (h : ∀ r e' e'' h abis sp rr ops m₁ m₂ v fp, P r →
      (∃ fpf kas fp₀, Plug r (readyG f es fty gen ty bg fpf kas) (.hole fp₀) e' ∧ Reads fp₀) →
      ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m₀ ((argTys es).zip vs) m₀ abis →
      (∃ t knr, ExtCallOK L E m₀ a.unit sym fty (argTys es) vs h t knr) →
      C.allowed (L.profile a.unit).std (Event.eraseLog ((callMem L a m₀ sym h fty es vs).histView
          (log ++ [.extCall sym abis sp]))) abis [] (callMem L a m₀ sym h fty es vs).lastView
        (callMem L a m₀ sym h fty es vs).sharedView (.extRet rr ops) →
      (callMem L a m₀ sym h fty es vs).EnvOps (E.area (log ++ [.extCall sym abis sp])) ops m₁ →
      OfAbiRet L (L.comps a.unit) (L.enums a.unit) m₁ fty.ret.ty.nonAtomic rr m₂ v →
      PlugRet e' (.hole fp) (.val v fp.settleCall) e'' →
      I (.wait (.pending sym abis [] fty.ret e' c kk a :: stk) (callMem L a m₀ sym h fty es vs),
        log ++ [.extCall sym abis sp]) →
      Reach (openLTS L E) I W Q (.expr e'' c kk a stk m₂.popView, log ++ [.extCall sym abis sp, .extRet rr ops])) :
    Reach (openLTS L E) I W Q (.expr r₀ c kk a stk m₀, log) := by
  refine reach_extCtxM (fun M k => M = m₀ ∧ P k) μ' hc hE hro (fun M r h ⟨hM, _⟩ => hM ▸ hpl h)
    (fun M r ⟨hM, _⟩ => hM ▸ hk) (fun M r ⟨hM, _⟩ => hM ▸ hpre) (fun M r ⟨_, h'⟩ => hnd r h')
    (fun M r ⟨hM, h'⟩ => hM ▸ hsh r h') (fun M r ⟨_, h'⟩ => hpos r h') ?_ ?_
    (fun M r fpf kas fp e' ⟨_, h'⟩ => hret r fpf kas fp e' h') (fun M r ⟨hM, _⟩ => hM ▸ hIK.same rfl rfl hI)
    (fun M r e' h abis sp ⟨hM, h'⟩ => hM ▸ hIw r e' h abis sp h') (fun M r h abis ⟨hM, _⟩ => hM ▸ hP h abis) hW
    (fun M r e' e'' h' abis sp rr ops m₁ m₂ v fp ⟨hM, hr⟩ => hM ▸ h r e' e'' h' abis sp rr ops m₁ m₂ v fp hr) m₀ r₀
    ⟨rfl, hP₀⟩
  · rintro M r ⟨rfl, h'⟩
    rcases hprog r h' with ⟨r₀, x, r', hp, hb, hr⟩ | hc'
    · exact .inl ⟨r₀, x, r', _, hp, hb, hr⟩
    · exact .inr hc'
  · rintro M r ⟨rfl, h'⟩ r₀ x r' m' hp hin hr
    obtain ⟨rfl, h'', hlt⟩ := hred r h' r₀ x r' m' hp hin hr
    exact ⟨⟨rfl, h''⟩, hlt⟩
end

end VerifiedCC.Logic.VCG
