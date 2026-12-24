/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Bytes.MainInv
import TrackerTheorems.Logic.PutcharCall
import TrackerTheorems.Logic.CallArg

/-!
# The statements of `main`'s body

From a memory with `MInv`, back to the statement's end with `MInv`:

* a ready call of `print_hex` with the argument `v` makes the calls of
  `putchar` for `hex8 v` (`reach_phReady`, by `ph_spec`);
* a ready call of `putchar` with the code of `ch` makes the call for
  `ch` (`reach_pcReady`, by `reach_putchar`);
* `print_hex(fnv1a(k));` makes the call of `fnv1a`, silently
  (`exec_call1Call`, with `fnCallee`), then the calls of `putchar` for
  `hex8 (fnv k)` (`reach_phFn`);
* `putchar(k == 7 ? '\n' : ' ');` makes the call for the separator
  (`reach_sep`);
* `k = 0` and `k++` (`asgK`, `incKM`: `unsigned long` arithmetic below
  `2 ^ 64`, C17 6.2.5p9).
-/

namespace TrackerTheorems.Bytes

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

section
variable {L : Linked} {E : EnvSpec} {u bp bc bh bf N : Nat} {b : BlockId} {x k : Nat} {M : Mem}

/-- `k = 0;`. -/
theorem asgK (hT : L.target = Target.x86_64_linux) (hc : CellAt M (b + 1) 8 8) (lp : List SrcPos) :
    Asg (mX L u b) M (lvV "k" tUL lp[0]!) (.mk (.conv .assign (cI 0 lp[1]!) false false []) tUL .rvalue lp[2]!)
      (b + 1) 8 false 8 0 :=
  ⟨⟨.local "k", tUL, lp[0]!, rfl, mA_k, rfl, declVol_mA (.inr rfl), access_tUL hT⟩, hc,
    by rw [pv_convInt (kd := .ulong) (by decide) rfl rfl rfl rfl, convInt_ulong' hT (by decide) (by decide)]⟩

/-- `k++`, `k` holding `v`. -/
theorem incKM (h : MInv L E u bp bc bh bf N b x k M) (hv : k + 1 < 2 ^ 64) (lp : List SrcPos) :
    Inc (mX L u b) M (lvV "k" tUL lp[0]!) true (.unsigned 64) tUL (b + 1) 8 false 8 (k : Int) (((k + 1 : Nat)) : Int)
      .ulong := by
  refine ⟨⟨.local "k", tUL, lp[0]!, rfl, mA_k, rfl, declVol_mA (.inr rfl), access_tUL h.target, rfl⟩, h.ck,
    ⟨.ulong, false, 64, rfl, rfl, ?_⟩⟩
  rw [convInt_ulong' h.target (by omega) (by omega)]
  show intArith .add false 64 _ _ = _
  rw [intArith_add_unsigned, Int.emod_eq_of_lt (by omega) (by omega)]
  push_cast; rfl

theorem convInt_succK (hT : L.target = Target.x86_64_linux) {v : Nat} (hv : v + 1 < 2 ^ 64) :
    convInt L.target .ulong (((v + 1 : Nat)) : Int) = ((v + 1 : Nat) : Int) :=
  convInt_ulong' hT (by omega) (by omega)
end

/-! ### The calls -/

section
variable {L : Linked} {E : EnvSpec} {u bp bc bh bf N : Nat} {b : BlockId} {x k : Nat} {M : Mem}
  {P : List Event → Prop} {W Q : State × List Event → Prop} {K : Cont} {log : List Event}

/-- **A ready call of `print_hex`** (module documentation). -/
theorem reach_phReady (hL : MLink L E u bp bc bh bf N) (hW : ∀ c, PutW c → W c)
    (hi : MInv L E u bp bc bh bf N b x k M) {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos}
    {e : Ast.Expr} (he : e.ty.ty = .int .uint) {v : Nat} (hv : v < 2 ^ 32) {fpa : Footprint} (hfa : Reads fpa)
    (hP : ∀ p, WritesPre (hex8 v) p → P (log ++ p))
    (hk : ∀ evs M', Writes (hex8 v) evs → MInv L E u bp bc bh bf N b x k M' →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K (mA u b) [] M', log ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.expr (phReady t lv pT lf e bp (v : Int) fpa) .discard K (mA u b) [] M, log) := by
  have hLp := hL.ph
  haveI := hLp.hex.pre
  have hP₀ : P log := by simpa using hP [] ⟨[], hex8 v, [], rfl, .nil, .inl rfl⟩
  refine reach_ready1_internal notAsm_discard (ph_callsInternal hLp hi.pb)
    ⟨_, ph_callStep hLp rfl hi.ok hi.pb he hv hfa⟩ hP₀ fun st hs => ?_
  rw [ph_callStep_inv hLp hi.pb hv hs]
  refine ph_spec hLp hW v hv M log _ hi.ok hi.ext hi.pb hP fun evs M₂ a' hw hfn hk₂ hok₂ hext₂ => ?_
  exact reach_of_rule (fun h => exec_retVoid (by rw [hfn]; rfl) (by rw [hfn]; exact phDecl_noreturn L) h) (hP _ (WritesPre.done hw))
    (hk evs M₂ hw (hi.keepsE hk₂ hok₂ hext₂))

/-- **A ready call of `putchar`** (module documentation). -/
theorem reach_pcReady (hL : MLink L E u bp bc bh bf N) (hW : ∀ c, PutW c → W c)
    (hi : MInv L E u bp bc bh bf N b x k M) {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos}
    {e : Ast.Expr} (he : e.ty.ty = .int .int) {w : Int} {ch : Char} (hch : charArg ch = BitVec.ofInt 32 w)
    {fpa : Footprint} (hP : ∀ p, WritesPre [ch] p → P (log ++ p))
    (hk : ∀ evs M', Writes [ch] evs → MInv L E u bp bc bh bf N b x k M' →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K (mA u b) [] M', log ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.expr (ready1 (.global "putchar" none) t lv pT lf e pcFty false tI bc w fpa) .discard K (mA u b) [] M,
        log) := by
  have hH := hL.ph.hex
  haveI := hH.pre
  have hT := hi.target
  obtain ⟨d₀, hd₀⟩ := hH.d₀
  obtain ⟨-, ⟨blkc, hbc, halc, hkc⟩, -⟩ := hi.pb
  have hP₀ : P log := by simpa using hP [] ⟨[], [ch], [], rfl, .nil, .inl rfl⟩
  have hok : ∃ h t' knr, ExtCallOK L E M (mA u b).unit "putchar" pcFty [e.ty.ty] [.int w] h t' knr := by
    rw [he]; exact hi.ext.callOK hd₀ rfl _
  refine reach_putchar hW hH.contract hH.noret notAsm_discard ⟨blkc, hbc, halc, hkc⟩ he
    (by rw [hT]; rfl) (by rw [hT]; rfl) rfl (by rw [hT]; rfl) hok hi.ok.envClosed hi.ok.sharedResolved hP₀ ?_ ?_
  · intro sp
    rw [← hch]
    simpa using hP _ (WritesPre.call (ch := ch) (sp := sp) .nil)
  intro sp h t' knr rv ops hx hr
  rw [← hch] at hr ⊢
  rw [he] at hx
  have hw := Writes.single (sp := sp) hr
  exact reach_of_rule (fun h' => only_discardV.exec h') (hP _ (WritesPre.done hw)) (hk _ _ hw (hi.recordExt hx))

/-- **`print_hex(fnv1a(k));`** (module documentation). -/
theorem reach_phFn (hL : MLink L E u bp bc bh bf N) (hW : ∀ c, PutW c → W c)
    (hi : MInv L E u bp bc bh bf N b x k M) (hk64 : k < 2 ^ 64) {pT pP fT fP : QualType}
    {lp lf lk : List SrcPos}
    (hP : ∀ p, WritesPre (hex8 (fnv k)) p → P (log ++ p))
    (hk : ∀ evs M', Writes (hex8 (fnv k)) evs → MInv L E u bp bc bh bf N b x k M' →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K (mA u b) [] M', log ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.stmt (.expr (phCall pT pP lp (fnCall fT fP lf (rdV "k" tUL lk[0]! lk[1]!)))) K (mA u b) [] M, log) := by
  haveI := hL.ph.hex.pre
  have hT := hi.target
  have hP₀ : P log := by simpa using hP [] ⟨[], hex8 (fnv k), [], rfl, .nil, .inl rfl⟩
  refine only_exprS.reach hP₀ ?_
  have hcs := fnCallee hL.fl E log (a := mA u b) rfl hk64 (es := #[rdV "k" tUL lk[0]! lk[1]!]) rfl
  have hfb : ∀ M', Keeps M M' → MemOK M' → FBlock u bf M' := fun M' hk' _ => by
    obtain ⟨blk, hb, ha, hkd⟩ := hi.fb
    exact ⟨blk, (KeepsE.of_keeps hk').blocks_of hi.ok.fresh hb, ha, hkd⟩
  refine Exec.reach (exec_call1Call notAsm_discard hcs hfb hi.ok (refBlock_global_m hL.ph.resolve)
    (refBlock_global_m hL.fl.resolve) (by simp only [argVals, argVal, pv_rdK hT hi.ck])) hP₀ ?_
  rintro _ ⟨M₁, fpa, hk₁, hok₁, hfa, rfl⟩
  exact reach_phReady hL hW (hi.keeps hk₁ hok₁) rfl (fnv_lt k) hfa hP hk

theorem sep_arg (k : Nat) :
    charArg (if k = 7 then '\n' else ' ') = BitVec.ofInt 32 (if k = 7 then 10 else 32) := by
  split <;> decide

/-- **`putchar(k == 7 ? '\n' : ' ');`** (module documentation). -/
theorem reach_sep (hL : MLink L E u bp bc bh bf N) (hW : ∀ c, PutW c → W c)
    (hi : MInv L E u bp bc bh bf N b x k M) {pcT pcP : QualType} {lq ls : List SrcPos}
    (hP : ∀ p, WritesPre [if k = 7 then '\n' else ' '] p → P (log ++ p))
    (hk : ∀ evs M', Writes [if k = 7 then '\n' else ' '] evs → MInv L E u bp bc bh bf N b x k M' →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K (mA u b) [] M', log ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.stmt (.expr (pcCall pcT pcP lq (sepE ls))) K (mA u b) [] M, log) := by
  haveI := hL.ph.hex.pre
  have hT := hi.target
  have hP₀ : P log := by simpa using hP [] ⟨[], _, [], rfl, .nil, .inl rfl⟩
  refine only_exprS.reach hP₀ ?_
  have hok : CondOK (mX L u b) M (.mk (.cmp .eq (.unsigned 64) (rdV "k" tUL ls[0]! ls[1]!) (cUA 7 ls[2]! ls[3]!)
      false) tI .rvalue ls[4]!) (cI 10 ls[5]!) (cI 32 ls[6]!) tI ((if k = 7 then 1 else 0 : Int) != 0)
      (if k = 7 then 10 else 32) :=
    ⟨⟨_, pv_eq7 hT hi.ck ls, rfl⟩, by by_cases h : k = 7 <;> simp [h] <;> rfl, ⟨.int, rfl⟩⟩
  refine Exec.reach (exec_call1Cond notAsm_discard (refBlock_global_m hL.ph.hex.resolvePc) hok _ .src) hP₀ ?_
  rintro _ ⟨fpa, -, rfl⟩
  exact reach_pcReady hL hW hi rfl (sep_arg k) hP hk
end

end TrackerTheorems.Bytes
