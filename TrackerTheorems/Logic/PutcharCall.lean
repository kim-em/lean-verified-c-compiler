/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Putchar
import TrackerTheorems.Logic.Open
import TrackerTheorems.Logic.Call1

/-!
# A call of `putchar`, in the open semantics

From the call `putchar(e)` ready to be made (`ready1`), every execution
makes the call (its event `extCall`), and the environment, waiting in
the call (`PutW`), idles, breaks its contract, or returns as `putchar`'s
contract allows (its event `extRet`), the call's value its result
(`reach_putchar`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C VerifiedCC.Sem TrackerTheorems.Run LeanCFrontend LeanCFrontend.Ast

/-- **A state waiting in a call of `putchar`**, the call the last event
of the trace, its result an `int` and the call the whole of its operand
(the hole). -/
def PutW (c : State × List Event) : Prop :=
  (∃ cv hist rt fp c' k a stk m, c.1 = .wait (.pending "putchar" [.mk 32 cv] hist rt (.hole fp) c' k a :: stk) m ∧
    rt.ty.nonAtomic = .int .int) ∧
    ∃ p cv sp, c.2 = p ++ [.extCall "putchar" [.mk 32 cv] sp]

/-- Integer arguments reach nothing. -/
theorem reachable_ints {m : Mem} {v : Int} {b : BlockId} (h : m.Reachable [.int v] b) : m.Reachable [] b := by
  obtain ⟨ha, hx | ⟨w, hw, hwr⟩ | hw⟩ := h
  · exact ⟨ha, .inl hx⟩
  · simp at hw; subst hw; cases hwr
  · exact ⟨ha, .inr (.inr hw)⟩

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {r : VarRef} {t : QualType}
  {lv : SrcPos} {pT : QualType} {lf : SrcPos} {e : Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType}
  {bf : BlockId} {v : Int} {fpa : Footprint} {c : ExprCont} {kk : Cont} {stk : List Frame}

/-- **A call of `putchar`** (module documentation), its argument's
footprint any: an argument with a side effect, settled at the call
(`putchar(buf[--len])`). -/
theorem reach_putcharW [E.PreTrue] {P : List Event → Prop} {W Q : State × List Event → Prop} (hW : ∀ c, PutW c → W c)
    (hE : E.contract "putchar" = Libc.putchar)
    (hnr : ¬ ∃ d ∈ L.funDecls ⟨none, "putchar"⟩, d.2.noreturn = true)
    (hc : NotAsm c)
    (hblk : ∃ blk, m.blocks bf = some blk ∧ blk.alive = true ∧ blk.kind = .function none "putchar")
    (hety : e.ty.ty = .int .int) (hsz : scalarSize L.target (.int .int) = some 4)
    (hsg : L.target.isSigned .int = true)
    (hrt : fty.ret.ty.nonAtomic = .int .int) (hna : noAbiTy L.target fty.ret.ty = false)
    (hok : ∃ h t' knr, ExtCallOK L E m a.unit "putchar" fty [e.ty.ty] [.int v] h t' knr)
    (hcl : m.EnvClosed)
    (hP : P log) (hP₁ : ∀ sp, P (log ++ [.extCall "putchar" [.mk 32 (BitVec.ofInt 32 v)] sp]))
    (hk : ∀ sp h t' knr rv ops, ExtCallOK L E m a.unit "putchar" fty [e.ty.ty] [.int v] h t' knr →
      PutcharRet (BitVec.ofInt 32 v) rv ops →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.expr (.val (.int rv.toInt) fpa.settleCall) c kk a stk (m.bindExt "putchar" h t' knr),
          log ++ [.extCall "putchar" [.mk 32 (BitVec.ofInt 32 v)] sp, .extRet (some (.mk 32 rv)) ops])) :
    Reach (openLTS L E) (fun c => P c.2) W Q (.expr (ready1 r t lv pT lf e fty gen ty bf v fpa) c kk a stk m, log) := by
  obtain ⟨blk, hb, hal, hkd⟩ := hblk
  have hta : ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m
      ((#[e].toList.map (·.ty.ty)).zip [.int v]) m [.mk 32 (BitVec.ofInt 32 v)] := by
    simp only [List.map, List.zip_cons_cons, List.zip_nil_right, hety]
    exact .cons (.int hsz) .nil
  have hxc : m.ExposeClosure [.int v] m := .done fun b blk' hr hb' => hcl b blk' (reachable_ints hr) hb'
  -- The call steps.
  have hcs : ∀ h t' knr, ExtCallOK L E m a.unit "putchar" fty [e.ty.ty] [.int v] h t' knr →
      CallStep L E log (ready1 r t lv pT lf e fty gen ty bf v fpa) c kk a stk m
        (some (.extCall "putchar" [.mk 32 (BitVec.ofInt 32 v)] 0))
        (.wait (.pending "putchar" [.mk 32 (BitVec.ofInt 32 v)] [] fty.ret (.hole [[], fpa].flatten) c kk a :: stk)
          (m.bindExt "putchar" h t' knr).pushView) := by
    intro h t' knr hx
    refine .external .here rfl noConflict_nil_pair (by simp [Mem.norm]) hb hal hkd
      hx hna ?_ (by rw [hE]; trivial) hta rfl hxc (sp := 0)
    rintro ⟨t', ht', cc, rfl⟩
    have := List.mem_of_mem_drop ht'
    simp [hety] at this
  obtain ⟨h₀, t₀, knr₀, hx₀⟩ := hok
  have hinv : ∀ l s, CallStep L E log (ready1 r t lv pT lf e fty gen ty bf v fpa) c kk a stk m l s →
      (∃ sp, l = some (.extCall "putchar" [.mk 32 (BitVec.ofInt 32 v)] sp)) ∧ ∃ h t' knr,
        ExtCallOK L E m a.unit "putchar" fty [e.ty.ty] [.int v] h t' knr ∧
        s = .wait (.pending "putchar" [.mk 32 (BitVec.ofInt 32 v)] [] fty.ret (.hole [[], fpa].flatten) c kk a :: stk)
          (m.bindExt "putchar" h t' knr).pushView := by
    intro l s hs
    cases hs with
    | internal hp hv _ hn hb' _ hk =>
      rcases ready1_plug hp with ⟨he, -⟩ | ⟨w, fp, he⟩ <;> cases he
      simp [valsOf] at hv; obtain ⟨⟨rfl, -⟩, -⟩ := hv
      simp [Mem.norm] at hn; subst hn; rw [hb] at hb'; cases hb'; rw [hkd] at hk; cases hk
    | internalVol hp hv _ hn hb' _ hk =>
      rcases ready1_plug hp with ⟨he, -⟩ | ⟨w, fp, he⟩ <;> cases he
      simp [valsOf] at hv; obtain ⟨⟨rfl, -⟩, -⟩ := hv
      simp [Mem.norm] at hn; subst hn; rw [hb] at hb'; cases hb'; rw [hkd] at hk; cases hk
    | internalVa hp hv _ hn hb' _ hk =>
      rcases ready1_plug hp with ⟨he, -⟩ | ⟨w, fp, he⟩ <;> cases he
      simp [valsOf] at hv; obtain ⟨⟨rfl, -⟩, -⟩ := hv
      simp [Mem.norm] at hn; subst hn; rw [hb] at hb'; cases hb'; rw [hkd] at hk; cases hk
    | external hp hv _ hn hb' _ hk hx _ _ _ hta' _ hxc' =>
      rcases ready1_plug hp with ⟨he, rfl⟩ | ⟨w, fp, he⟩
      · cases he
        simp [valsOf] at hv; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
        simp [Mem.norm] at hn; subst hn; rw [hb] at hb'; cases hb'; rw [hkd] at hk; cases hk
        have e₁ := toAbiList_ints (fun tv htv => by
          simp [hety] at htv; subst htv; exact ⟨⟨_, rfl⟩, _, rfl⟩) hta'
        subst e₁
        have e₂ := exposeClosure_ints (by simp) hcl hxc'; subst e₂
        simp only [List.map, List.zip_cons_cons, List.zip_nil_right, hety] at hta'
        cases hta' with
        | cons ha hn' =>
          cases hn'
          cases ha with
          | int hs' => rw [hsz] at hs'; cases hs'; exact ⟨⟨_, rfl⟩, _, _, _, hx, rfl⟩
      · cases he
  refine .step hP (by simp [openLTS]) (by simp [openLTS]) (by simp [openLTS]) (by simp [openLTS])
    (by simp [openLTS]) ⟨_, (_, _), step_of_ready1 (hcs _ _ _ hx₀), rfl⟩ fun l s hs => ?_
  obtain ⟨hs, hlog⟩ := hs
  obtain ⟨⟨sp, rfl⟩, h, t', knr, hx, hs1⟩ := hinv _ _ (step_ready1 hc ⟨_, _, hcs _ _ _ hx₀⟩ hs)
  rcases s with ⟨s, lg⟩
  simp only at hs1 hlog; subst hs1; subst hlog
  simp only [Option.toList_some]
  refine .wait (hW _ ⟨⟨_, _, _, _, _, _, _, _, _, rfl, hrt⟩, _, _, _, rfl⟩) (hP₁ sp) (by simp [openLTS])
    fun l s' hs' hn he => ?_
  obtain ⟨hs', hlog'⟩ := hs'
  rcases s' with ⟨s', lg'⟩
  simp only at hs' hlog'; subst hlog'
  rcases step_putcharWait hE hnr hs' with ⟨rfl, rfl⟩ | ⟨ev, rfl, rfl⟩ | ⟨rv, ops, m₂, v', fp, e', rfl, hr, hof, hpr, rfl⟩
  · exact absurd ⟨by simp, rfl⟩ hn
  · exact absurd (by simp [openLTS]) he
  · obtain ⟨he', rfl⟩ := plugRet_hole hpr
    cases he'
    rw [hrt] at hof
    obtain ⟨rfl, rfl⟩ := ofAbiRet_int hsg hof
    simpa using hk sp h t' knr rv ops hx hr

/-- **A call of `putchar`** whose argument only read (`reach_putcharW`). -/
theorem reach_putchar [E.PreTrue] {P : List Event → Prop} {W Q : State × List Event → Prop} (hW : ∀ c, PutW c → W c)
    (hE : E.contract "putchar" = Libc.putchar)
    (hnr : ¬ ∃ d ∈ L.funDecls ⟨none, "putchar"⟩, d.2.noreturn = true)
    (hc : NotAsm c) (_hfa : Reads fpa)
    (hblk : ∃ blk, m.blocks bf = some blk ∧ blk.alive = true ∧ blk.kind = .function none "putchar")
    (hety : e.ty.ty = .int .int) (hsz : scalarSize L.target (.int .int) = some 4)
    (hsg : L.target.isSigned .int = true)
    (hrt : fty.ret.ty.nonAtomic = .int .int) (hna : noAbiTy L.target fty.ret.ty = false)
    (hok : ∃ h t' knr, ExtCallOK L E m a.unit "putchar" fty [e.ty.ty] [.int v] h t' knr)
    (hcl : m.EnvClosed)
    (hP : P log) (hP₁ : ∀ sp, P (log ++ [.extCall "putchar" [.mk 32 (BitVec.ofInt 32 v)] sp]))
    (hk : ∀ sp h t' knr rv ops, ExtCallOK L E m a.unit "putchar" fty [e.ty.ty] [.int v] h t' knr →
      PutcharRet (BitVec.ofInt 32 v) rv ops →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.expr (.val (.int rv.toInt) fpa.settleCall) c kk a stk (m.bindExt "putchar" h t' knr),
          log ++ [.extCall "putchar" [.mk 32 (BitVec.ofInt 32 v)] sp, .extRet (some (.mk 32 rv)) ops])) :
    Reach (openLTS L E) (fun c => P c.2) W Q (.expr (ready1 r t lv pT lf e fty gen ty bf v fpa) c kk a stk m, log) :=
  reach_putcharW hW hE hnr hc hblk hety hsz hsg hrt hna hok hcl hP hP₁ hk
end

/-! ### The definition of `putchar` the calls fix -/

/-- Arguments that are not checked against exceptions are checked
against their types only. -/
theorem argsOK_vals {T : Target} {compat : CType → CType → Prop} {variadic : Bool} {as ps : List CType}
    {vs : List Val} (h : ArgsOK T compat false variadic as ps vs) :
    ∀ {vs' : List Val}, vs'.length = vs.length → ArgsOK T compat false variadic as ps vs' := by
  induction h with
  | nil => intro vs' hl; cases vs' with
    | nil => exact .nil
    | cons => simp at hl
  | extra hv => intro vs' _; exact .extra hv
  | cons hc _ ih =>
    intro vs' hl
    cases vs' with
    | nil => simp at hl
    | cons v' vs' =>
      rcases hc with hc | ⟨hc, -⟩
      · exact .cons (.inl hc) (ih (by simpa using hl))
      · cases hc

/-- **The definitions of `putchar` the calls of unit `u` through `fty`
may fix**: each is a definition (`ExtDefOK`) the call's type agrees with
(`ExtTypeOK`, for an `int` argument). -/
def PutDef (L : Linked) (E : EnvSpec) (u : Nat) (fty : FunType) (d : Nat × FunType × Bool) : Prop :=
  ExtDefOK L E "putchar" d.1 d.2.1 d.2.2 ∧ ExtTypeOK L u d.1 fty [.int .int] [.int 0] d.2.1 d.2.2

/-- **The definition of `putchar` fixed so far**, if any, is one the
calls may fix. -/
def ExtInv (L : Linked) (E : EnvSpec) (u : Nat) (fty : FunType) (m : Mem) : Prop :=
  ∀ d, m.extDefs "putchar" = some d → PutDef L E u fty d

theorem putDef_typeOK {L : Linked} {E : EnvSpec} {u : Nat} {fty : FunType} {d : Nat × FunType × Bool}
    (hpro : fty.prototyped = true) (h : PutDef L E u fty d) (x : Int) :
    ExtTypeOK L u d.1 fty [.int .int] [.int x] d.2.1 d.2.2 := by
  refine ⟨h.2.1, fun ht => ?_⟩
  have := h.2.2 ht
  simp only [hpro, Bool.not_true, Bool.false_and] at this ⊢
  exact argsOK_vals this rfl

/-- **A call of `putchar` has a definition**: the one fixed, or else
`d₀`. -/
theorem ExtInv.callOK {L : Linked} {E : EnvSpec} {u : Nat} {fty : FunType} {m : Mem} (h : ExtInv L E u fty m)
    {d₀ : Nat × FunType × Bool} (hd₀ : PutDef L E u fty d₀) (hpro : fty.prototyped = true) (x : Int) :
    ∃ h t knr, ExtCallOK L E m u "putchar" fty [.int .int] [.int x] h t knr := by
  cases hd : m.extDefs "putchar" with
  | none =>
    exact ⟨d₀.1, d₀.2.1, d₀.2.2, hd₀.1, ⟨fun d h' => (by rw [hd] at h'; cases h'), putDef_typeOK hpro hd₀ x⟩⟩
  | some d =>
    have hp := h d hd
    exact ⟨d.1, d.2.1, d.2.2, hp.1, ⟨fun d' h' => (by rw [hd] at h'; cases h'; rfl), putDef_typeOK hpro hp x⟩⟩

/-- The definition a call fixes is one the calls may fix. -/
theorem ExtInv.bindExt {L : Linked} {E : EnvSpec} {u : Nat} {fty : FunType} {m : Mem} {x : Int} {h : Nat}
    {t : FunType} {knr : Bool} (hpro : fty.prototyped = true)
    (hx : ExtCallOK L E m u "putchar" fty [.int .int] [.int x] h t knr) :
    ExtInv L E u fty (m.bindExt "putchar" h t knr) := by
  intro d hd
  simp only [Mem.bindExt, ↓reduceIte, Option.some.injEq] at hd
  subst hd
  refine ⟨hx.1, hx.2.2.1, fun ht => ?_⟩
  have := hx.2.2.2 ht
  simp only [hpro, Bool.not_true, Bool.false_and] at this ⊢
  exact argsOK_vals this rfl

theorem ExtInv.of_ext {L : Linked} {E : EnvSpec} {u : Nat} {fty : FunType} {m m' : Mem} (h : ExtInv L E u fty m)
    (he : m'.extDefs = m.extDefs) : ExtInv L E u fty m' := by
  intro d hd; rw [he] at hd; exact h d hd

end VerifiedCC.Logic
