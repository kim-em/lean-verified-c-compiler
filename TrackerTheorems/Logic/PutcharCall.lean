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
of the trace. -/
def PutW (c : State × List Event) : Prop :=
  (∃ cv hist rt e c' k a stk m, c.1 = .wait (.pending "putchar" [.mk 32 cv] hist rt e c' k a :: stk) m) ∧
    ∃ p cv, c.2 = p ++ [.extCall "putchar" [.mk 32 cv]]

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

/-- **A call of `putchar`** (module documentation). -/
theorem reach_putchar {P : List Event → Prop} {W Q : State × List Event → Prop} (hW : ∀ c, PutW c → W c)
    (hE : E.contract "putchar" = Libc.putchar)
    (hnr : ¬ ∃ d ∈ L.funDecls ⟨none, "putchar"⟩, d.2.noreturn = true)
    (hc : NotAsm c) (hfa : Reads fpa)
    (hblk : ∃ blk, m.blocks bf = some blk ∧ blk.alive = true ∧ blk.kind = .function none "putchar")
    (hety : e.ty.ty = .int .int) (hsz : scalarSize L.target (.int .int) = some 4)
    (hsg : L.target.isSigned .int = true)
    (hrt : fty.ret.ty.nonAtomic = .int .int) (hna : noAbiTy L.target fty.ret.ty = false)
    (hok : ∃ h t' knr, ExtCallOK L E m a.unit "putchar" fty [e.ty.ty] [.int v] h t' knr)
    (hcl : m.EnvClosed)
    (hP : P log) (hP₁ : P (log ++ [.extCall "putchar" [.mk 32 (BitVec.ofInt 32 v)]]))
    (hk : ∀ h t' knr rv ops, ExtCallOK L E m a.unit "putchar" fty [e.ty.ty] [.int v] h t' knr →
      PutcharRet (BitVec.ofInt 32 v) rv ops →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.expr (.val (.int rv.toInt) fpa.settleCall) c kk a stk (m.bindExt "putchar" h t' knr),
          log ++ [.extCall "putchar" [.mk 32 (BitVec.ofInt 32 v)], .extRet (some (.mk 32 rv)) ops])) :
    Reach (openLTS L E) (fun c => P c.2) W Q (.expr (ready1 r t lv pT lf e fty gen ty bf v fpa) c kk a stk m, log) := by
  obtain ⟨blk, hb, hal, hkd⟩ := hblk
  have hta : ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m
      ((#[e].toList.map (·.ty.ty)).zip [.int v]) m [.mk 32 (BitVec.ofInt 32 v)] := by
    simp only [Array.toList, List.map, List.zip_cons_cons, List.zip_nil_right, hety]
    exact .cons (.int hsz) .nil
  have hxc : m.ExposeClosure [.int v] m := .done fun b blk' hr hb' => hcl b blk' (reachable_ints hr) hb'
  -- The call steps.
  have hcs : ∀ h t' knr, ExtCallOK L E m a.unit "putchar" fty [e.ty.ty] [.int v] h t' knr →
      CallStep L E log (ready1 r t lv pT lf e fty gen ty bf v fpa) c kk a stk m
        (some (.extCall "putchar" [.mk 32 (BitVec.ofInt 32 v)]))
        (.wait (.pending "putchar" [.mk 32 (BitVec.ofInt 32 v)] [] fty.ret (.hole [[], fpa].flatten) c kk a :: stk)
          (m.bindExt "putchar" h t' knr)) := by
    intro h t' knr hx
    refine .external .here rfl (noConflict_reads (by simp; exact ⟨reads_nil, hfa⟩)) (by simp [Mem.norm]) hb hal hkd
      hx hna ?_ (by rw [hE]; trivial) hta rfl hxc
    rintro ⟨t', ht', cc, rfl⟩
    have := List.mem_of_mem_drop ht'
    simp [hety] at this
  obtain ⟨h₀, t₀, knr₀, hx₀⟩ := hok
  have hinv : ∀ l s, CallStep L E log (ready1 r t lv pT lf e fty gen ty bf v fpa) c kk a stk m l s →
      l = some (.extCall "putchar" [.mk 32 (BitVec.ofInt 32 v)]) ∧ ∃ h t' knr,
        ExtCallOK L E m a.unit "putchar" fty [e.ty.ty] [.int v] h t' knr ∧
        s = .wait (.pending "putchar" [.mk 32 (BitVec.ofInt 32 v)] [] fty.ret (.hole [[], fpa].flatten) c kk a :: stk)
          (m.bindExt "putchar" h t' knr) := by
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
        simp only [Array.toList, List.map, List.zip_cons_cons, List.zip_nil_right, hety] at hta'
        cases hta' with
        | cons ha hn' =>
          cases hn'
          cases ha with
          | int hs' => rw [hsz] at hs'; cases hs'; exact ⟨rfl, _, _, _, hx, rfl⟩
      · cases he
  refine .step hP (by simp [openLTS]) (by simp [openLTS]) (by simp [openLTS]) (by simp [openLTS])
    (by simp [openLTS]) ⟨_, (_, _), step_of_ready1 hfa (hcs _ _ _ hx₀), rfl⟩ fun l s hs => ?_
  obtain ⟨hs, hlog⟩ := hs
  obtain ⟨rfl, h, t', knr, hx, hs1⟩ := hinv _ _ (step_ready1 hc hfa ⟨_, _, hcs _ _ _ hx₀⟩ hs)
  rcases s with ⟨s, lg⟩
  simp only at hs1 hlog; subst hs1; subst hlog
  simp only [Option.toList_some]
  refine .wait (hW _ ⟨⟨_, _, _, _, _, _, _, _, _, rfl⟩, _, _, rfl⟩) hP₁ (by simp [openLTS])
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
    simpa using hk h t' knr rv ops hx hr
end

end VerifiedCC.Logic
