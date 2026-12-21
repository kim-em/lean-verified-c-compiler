/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Isqrt.MainInv
import TrackerTheorems.Logic.PutcharCall
import TrackerTheorems.Logic.CallArg

/-!
# The statements of `main`'s body

What the link must give `main`'s proof (`MLink`), and, from a memory
with `MInv`, back to the statement's end with `MInv`:

* a ready call of `print_ulong` with the argument `v` makes the calls of
  `putchar` for `v` in decimal (`reach_puReady`, by `pu_spec`);
* a ready call of `putchar` with the code of `ch` makes the call for
  `ch` (`reach_pcReady`, by `reach_putchar`);
* `print_ulong(isqrt(n));` makes the call of `isqrt`, silently
  (`exec_call1Call`, with `isqrtCallee`), then the calls of `putchar`
  for `isqrtN n` in decimal (`reach_puIsqrt`);
* `putchar(n == 1000000000000UL ? '\n' : ' ');` makes the call for the
  separator (`reach_sep`);
* the assignments `n = k;` and the steps `n *= 10` and `n++` of the
  loops (`asgM`, `mulM`, `incM`: `unsigned long` arithmetic, C17
  6.2.5p9, below `2 ^ 64`, so with no wrap).
-/

namespace TrackerTheorems.Isqrt

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-- **What the proof of `main` assumes of the link and the
environment**: `print_ulong`'s and `putchar`'s (`PLink`), `isqrt`'s
(`ILink`), and the globals' blocks below `N`. -/
structure MLink (L : Linked) (E : EnvSpec) (u bp bc bi N : Nat) : Prop where
  pl : PLink L E u bp bc
  il : ILink L u bi
  globals : ∀ s b, L.resolve u s = some b → b < N

theorem MLink.lt {L : Linked} {E : EnvSpec} {u bp bc bi N : Nat} (h : MLink L E u bp bc bi N) :
    ∀ b', b' ∈ [bp, bc, bi] → b' < N := by
  intro b' hb'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
  rcases hb' with rfl | rfl | rfl
  · exact h.globals _ _ h.pl.resolve
  · exact h.globals _ _ h.pl.resolvePc
  · exact h.globals _ _ h.il.resolve

/-! ### Assignments and steps -/

section
variable {L : Linked} {E : EnvSpec} {u bp bc bi N : Nat} {b : BlockId} {n s : Nat} {M : Mem}

theorem pv_cS (hT : L.target = Target.x86_64_linux) {k : Int} (h0 : 0 ≤ k) (h1 : k < 2 ^ 31) (l₁ l₂ : SrcPos) :
    pureVal (mX L u b) M (.mk (.conv .assign (cI k l₁) false false []) tULong .rvalue l₂) = some k := by
  simp only [pureVal, intConvKind, intTy_tInt, Ast.Expr.ty, Bool.and_self, ↓reduceIte, Option.map_some]
  show some (convInt L.target .ulong k) = _
  rw [convInt_ulong hT h0 (by omega)]

/-- `x = k;` for the local `x` of index `j`. -/
theorem asgM (h : MInv L E u bp bc bi N b n s M) {x : String} {j : Nat} (hx : mNames[j]? = some x)
    (hj : j < 2) {k : Int} (h0 : 0 ≤ k) (h1 : k < 2 ^ 31) (lp : List SrcPos) :
    Asg (mX L u b) M (lvU x lp[0]!) (.mk (.conv .assign (cI k lp[1]!) false false []) tULong .rvalue lp[2]!) (b + j) 8
      false 8 k := by
  have hxm : x ∈ mNames := List.mem_of_getElem? hx
  refine ⟨⟨.local x, tULong, lp[0]!, rfl, ?_, rfl, declVol_mA hxm, access_ulong h.target⟩,
    cellAt_of_cellVal (h.cell j hj), pv_cS h.target h0 h1 _ _⟩
  show (mA u b).locals x = some (b + j)
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hx
  exact bindFrom_locals (xs := mNames) b j hj' (by decide)

/-- `n++`, `n` holding `v`. -/
theorem incM (h : MInv L E u bp bc bi N b n s M) (hv : n + 1 < 2 ^ 64) (lp : SrcPos) :
    Inc (mX L u b) M (lvU "n" lp) true (.unsigned 64) tULong b 8 false 8 (n : Int) ((n : Int) + 1) .ulong :=
  ⟨⟨.local "n", tULong, lp, rfl, mA_n u b, rfl, declVol_mA (by simp [mNames]), access_ulong h.target, rfl⟩, h.cn,
    ⟨.ulong, false, 64, rfl, rfl, by
      rw [convInt_ulong h.target (by omega) (by omega)]
      show some (wrapU 64 _) = _
      rw [wrapU_of_lt (by omega) (by omega)]⟩⟩

/-- `n *= 10`, `n` holding `v` with `10 * v < 2 ^ 64`. -/
theorem mulM (h : MInv L E u bp bc bi N b n s M) (hv : n * 10 < 2 ^ 64) (lp : List SrcPos) :
    Cpd (mX L u b) M (lvU "n" lp[0]!) (cUA 10 lp[1]! lp[2]!) .mul (.unsigned 64) tULong .usualArith .assign b 8 false
      8 (n : Int) 10 ((n * 10 : Nat) : Int) .ulong :=
  ⟨⟨.local "n", tULong, lp[0]!, rfl, mA_n u b, rfl, declVol_mA (by simp [mNames]), access_ulong h.target, rfl⟩,
    h.cn, pv_cUA h.target (by decide) (by decide) _ _, ⟨rfl, rfl⟩, ⟨.ulong, false, 64, rfl, rfl, by
      rw [convInt_ulong h.target (by omega) (by omega)]
      show some (wrapU 64 _) = _
      rw [wrapU_of_lt (by omega) (by omega)]; push_cast; rfl⟩⟩

theorem convInt_nat (hT : L.target = Target.x86_64_linux) {v : Nat} (hv : v < 2 ^ 64) :
    convInt L.target .ulong (v : Int) = (v : Int) := convInt_ulong hT (by omega) (by omega)

theorem convInt_succ (hT : L.target = Target.x86_64_linux) {v : Nat} (hv : v + 1 < 2 ^ 64) :
    convInt L.target .ulong ((v : Int) + 1) = ((v + 1 : Nat) : Int) := by
  rw [convInt_ulong hT (by omega) (by omega)]; push_cast; rfl
end

/-! ### The calls -/

section
variable {L : Linked} {E : EnvSpec} {u bp bc bi N : Nat} {b : BlockId} {n s : Nat} {M : Mem}
  {P : List Event → Prop} {W Q : State × List Event → Prop} {K : Cont} {log : List Event}

/-- **A ready call of `print_ulong`** (module documentation). -/
theorem reach_puReady (hLp : PLink L E u bp bc) (hW : ∀ c, PutW c → W c) (hi : MInv L E u bp bc bi N b n s M)
    {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos} {e : Ast.Expr} (he : e.ty.ty = .int .ulong) {v : Nat}
    (hv : v < 2 ^ 64) {fpa : Footprint} (hfa : Reads fpa) (hP : ∀ p, WritesPre (decimal v) p → P (log ++ p))
    (hk : ∀ evs M', Writes (decimal v) evs → MInv L E u bp bc bi N b n s M' →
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
theorem reach_pcReady (hLp : PLink L E u bp bc) (hW : ∀ c, PutW c → W c) (hi : MInv L E u bp bc bi N b n s M)
    {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos} {e : Ast.Expr} (he : e.ty.ty = .int .int) {w : Int}
    {ch : Char} (hch : charArg ch = BitVec.ofInt 32 w) {fpa : Footprint} (hfa : Reads fpa)
    (hP : ∀ p, WritesPre [ch] p → P (log ++ p))
    (hk : ∀ evs M', Writes [ch] evs → MInv L E u bp bc bi N b n s M' →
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
    (signed_int hT) rfl (by rw [hT]; rfl) hok hi.ok.envClosed hP₀ ?_ ?_
  · intro sp
    rw [← hch]
    simpa using hP _ (WritesPre.call (ch := ch) (sp := sp) .nil)
  intro sp h t' knr rv ops hx hr
  rw [← hch] at hr ⊢
  rw [he] at hx
  have hw := Writes.single (sp := sp) hr
  exact reach_of_rule (fun h' => only_discardV.exec h') (hP _ (WritesPre.done hw)) (hk _ _ hw (hi.bindExt hx))

/-- **`print_ulong(isqrt(n));`** (module documentation). -/
theorem reach_puIsqrt (hL : MLink L E u bp bc bi N) (hW : ∀ c, PutW c → W c)
    (hi : MInv L E u bp bc bi N b n s M) (hn : n < 2 ^ 63)
    {puT puP iT iP : QualType} {lp li : List SrcPos}
    (hP : ∀ p, WritesPre (decimal (isqrtN n)) p → P (log ++ p))
    (hk : ∀ evs M', Writes (decimal (isqrtN n)) evs → MInv L E u bp bc bi N b n s M' →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K (mA u b) [] M', log ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.stmt (.expr (puCall puT puP lp (isqrtN' iT iP li))) K (mA u b) [] M, log) := by
  have hLp := hL.pl
  haveI := hLp.pre
  have hT := hi.target
  have hP₀ : P log := by simpa using hP [] ⟨[], decimal (isqrtN n), [], rfl, .nil, .inl rfl⟩
  refine only_exprS.reach hP₀ ?_
  have hcs := isqrtCallee hL.il E log (a := mA u b) rfl hn (es := #[rdU "n" li[2]! li[3]!]) rfl
  refine Exec.reach (exec_call1Call notAsm_discard hcs (fun M' hk' _ => hi.ib.keeps hi.ok.fresh hk') hi.ok
    (refBlock_global_m hLp.resolve) (refBlock_global_m hL.il.resolve) (argVals_n hT hi.cn _ _)) hP₀ ?_
  rintro _ ⟨M₁, fpa, hk₁, hok₁, hfa, rfl⟩
  have hg : isqrtN n < 2 ^ 64 := by have := isqrtN_le n; omega
  exact reach_puReady hLp hW (hi.keeps hk₁ hok₁) rfl hg hfa hP hk

theorem sep_arg (n : Nat) :
    charArg (if n = 1000000000000 then '\n' else ' ') = BitVec.ofInt 32 (if n = 1000000000000 then 10 else 32) := by
  split <;> decide

/-- **`putchar(n == 1000000000000UL ? '\n' : ' ');`** (module
documentation). -/
theorem reach_sep (hL : MLink L E u bp bc bi N) (hW : ∀ c, PutW c → W c)
    (hi : MInv L E u bp bc bi N b n s M) {pcT pcP : QualType} {lq ls : List SrcPos}
    (hP : ∀ p, WritesPre [if n = 1000000000000 then '\n' else ' '] p → P (log ++ p))
    (hk : ∀ evs M', Writes [if n = 1000000000000 then '\n' else ' '] evs → MInv L E u bp bc bi N b n s M' →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K (mA u b) [] M', log ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.stmt (.expr (pcCall pcT pcP lq (sepE ls))) K (mA u b) [] M, log) := by
  have hLp := hL.pl
  haveI := hLp.pre
  have hT := hi.target
  have hP₀ : P log := by simpa using hP [] ⟨[], _, [], rfl, .nil, .inl rfl⟩
  refine only_exprS.reach hP₀ ?_
  have hok : CondOK (mX L u b) M (.mk (.cmp .eq (.unsigned 64) (rdU "n" ls[0]! ls[1]!) (cTop ls[2]!) false)
      tInt .rvalue ls[3]!) (cI 10 ls[4]!) (cI 32 ls[5]!) tInt ((if n = 1000000000000 then 1 else 0 : Int) != 0)
      (if n = 1000000000000 then 10 else 32) :=
    ⟨⟨_, pv_eqTop hT hi.cn ls, rfl⟩, by by_cases h : n = 1000000000000 <;> simp only [h, ↓reduceIte] <;> rfl,
      ⟨.int, rfl⟩⟩
  refine Exec.reach (exec_call1Cond notAsm_discard (refBlock_global_m hLp.resolvePc) hok _ .src) hP₀ ?_
  rintro _ ⟨fpa, hfa, rfl⟩
  exact reach_pcReady hLp hW hi rfl (sep_arg n) hfa hP hk
end

end TrackerTheorems.Isqrt
