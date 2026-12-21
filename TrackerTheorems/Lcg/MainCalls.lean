/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Lcg.MainInv
import TrackerTheorems.Logic.PutcharCall

/-!
# The calls in `main`'s body

Each from a memory with `MInv`, back to the statement's end with `MInv`:

* a ready call of `print_uint` with the argument `v` makes the calls of
  `putchar` for `v` in decimal (`reach_puReady`, by `pu_spec`);
* a ready call of `putchar` with the code of `ch` makes the call for
  `ch` (`reach_pcReady`, by `reach_putchar`);
* the statement `print_uint((unsigned long)rand_seeded(r, s));` makes
  the call of `rand_seeded`, silently (`exec_call1CastR`, with
  `randCallee`), which leaves `next` holding the new state `y`, then the
  calls of `putchar` for `value y` in decimal (`reach_puRand`).
-/

namespace TrackerTheorems.Lcg

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

section
variable {L : Linked} {E : EnvSpec} {u bp bc br bn : Nat} {b : BlockId} {x s i : Nat} {M : Mem}
  {P : List Event → Prop} {W Q : State × List Event → Prop} {K : Cont} {log : List Event}

/-- **A ready call of `print_uint`** (module documentation). -/
theorem reach_puReady (hLp : PLink L E u bp bc) (hW : ∀ c, PutW c → W c) (hi : MInv L E u bp bc br bn b x s i M)
    {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos} {e : Ast.Expr} (he : e.ty.ty = .int .ulong) {v : Nat}
    (hv : v < 2 ^ 64) {fpa : Footprint} (hfa : Reads fpa) (hP : ∀ p, WritesPre (decimal v) p → P (log ++ p))
    (hk : ∀ evs M', Writes (decimal v) evs → MInv L E u bp bc br bn b x s i M' →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K (mA u b) [] M', log ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.expr (puReady t lv pT lf e bp (v : Int) fpa) .discard K (mA u b) [] M, log) := by
  haveI := hLp.pre
  have hP₀ : P log := by simpa using hP [] ⟨[], decimal v, [], rfl, .nil, .inl rfl⟩
  have h0 : (0 : Int) ≤ v := by omega
  have h1 : (v : Int) < 2 ^ 64 := by exact_mod_cast hv
  refine reach_ready1_internal notAsm_discard hfa (pu_callsInternal hLp hi.pb)
    ⟨_, pu_callStep hLp rfl hi.ok hi.pb he h0 h1 hfa⟩ hP₀ fun st hs => ?_
  rw [pu_callStep_inv hLp hi.pb h0 h1 hs]
  refine pu_spec hLp hW v hv M log _ hi.ok hi.ext hi.pb hP fun evs M₂ hw hk₂ hok₂ hext₂ => ?_
  exact reach_of_rule (fun h => exec_retVoid (puDecl_noreturn L) h) (hP _ (WritesPre.done hw))
    (hk evs M₂ hw (hi.keepsE hk₂ hok₂ hext₂))

/-- **A ready call of `putchar`** (module documentation). -/
theorem reach_pcReady (hLp : PLink L E u bp bc) (hW : ∀ c, PutW c → W c) (hi : MInv L E u bp bc br bn b x s i M)
    {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos} {e : Ast.Expr} (he : e.ty.ty = .int .int) {w : Int}
    {ch : Char} (hch : charArg ch = BitVec.ofInt 32 w) {fpa : Footprint} (hfa : Reads fpa)
    (hP : ∀ p, WritesPre [ch] p → P (log ++ p))
    (hk : ∀ evs M', Writes [ch] evs → MInv L E u bp bc br bn b x s i M' →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K (mA u b) [] M', log ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.expr (ready1 (.global "putchar" none) t lv pT lf e pcFty false tInt bc w fpa) .discard K (mA u b) [] M,
        log) := by
  haveI := hLp.pre
  have hT := hi.target
  obtain ⟨d₀, hd₀⟩ := hLp.d₀
  obtain ⟨-, blkc, hbc, halc, hkc⟩ := hi.pb
  have hP₀ : P log := by simpa using hP [] ⟨[], [ch], [], rfl, .nil, .inl rfl⟩
  have hok : ∃ h t' knr, ExtCallOK L E M (mA u b).unit "putchar" pcFty [e.ty.ty] [.int w] h t' knr := by
    rw [he]; exact hi.ext.callOK hd₀ rfl _
  refine reach_putchar hW hLp.contract hLp.noret notAsm_discard hfa ⟨blkc, hbc, halc, hkc⟩ he (scalar_int hT)
    (signed_int hT) rfl (by rw [hT]; rfl) hok hi.ok.envClosed hi.ok.sharedResolved hP₀ ?_ ?_
  · intro sp
    rw [← hch]
    simpa using hP _ (WritesPre.call (ch := ch) (sp := sp) .nil)
  intro sp h t' knr rv ops hx hr
  rw [← hch] at hr ⊢
  rw [he] at hx
  have hw := Writes.single (sp := sp) hr
  exact reach_of_rule (fun h' => only_discardV.exec h') (hP _ (WritesPre.done hw)) (hk _ _ hw (hi.bindExt hx))

/-- **`print_uint((unsigned long)rand_seeded(r, s));`** (module
documentation), its arguments `es` of types `int` and `unsigned int`,
of values `r` and `s` in range, given `rand_seeded`'s specification
(`RandSpec`); `y` is the state the call leaves. -/
theorem reach_puRand (hLp : PLink L E u bp bc) (hLr : RandLink L u br bn) (hrs : RandSpec L E u bn)
    (hW : ∀ c, PutW c → W c) (hi : MInv L E u bp bc br bn b x s i M) (hx : x < 2 ^ 64) {r : Int} {sd : Nat}
    (hr₀ : -2 ^ 31 ≤ r)
    (hr₁ : r < 2 ^ 31) (hsd : sd < 2 ^ 32) {y : Nat} (hy : step (seedOf r sd x) = y) {es : Array Ast.Expr}
    (hv : argVals (mX L u b) M es.toList = some [.int r, .int (sd : Int)])
    (hty : es.toList.map (·.ty.ty) = [.int .int, .int .uint])
    {rT rP puT puP : QualType} {l₁ l₂ l₃ l₄ l₅ l₆ l₇ : SrcPos}
    (hP : ∀ p, WritesPre (decimal (value y)) p → P (log ++ p))
    (hk : ∀ evs M', Writes (decimal (value y)) evs → MInv L E u bp bc br bn b y s i M' →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K (mA u b) [] M', log ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.stmt (.expr (puCall puT l₁ puP l₂ (castR es rT l₃ rP l₄ l₅ l₆) l₇)) K (mA u b) [] M, log) := by
  haveI := hLp.pre
  have hT := hi.target
  have hP₀ : P log := by simpa using hP [] ⟨[], decimal (value y), [], rfl, .nil, .inl rfl⟩
  refine only_exprS.reach hP₀ ?_
  refine Exec.reach (exec_call1CastR notAsm_discard (randCallee hLr hrs log rfl hr₀ hr₁ hsd hx hty) hi.randInv hi.ok
    (refBlock_global_m hLp.resolve) (refBlock_global_m hLr.resolve) hv rfl rfl) hP₀ ?_
  rintro _ ⟨M₁, fpa, hR, hok₁, hfa, rfl⟩
  rw [hy] at hR
  have hi₁ := hi.rand (hy ▸ step_lt _) hR hok₁
  have hvl := value_lt y
  rw [hy, convInt_ulong hT (by omega) (by omega)]
  exact reach_puReady hLp hW hi₁ rfl (by omega) hfa hP hk
end

end TrackerTheorems.Lcg
