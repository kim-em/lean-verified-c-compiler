/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Fib.MainFacts

/-!
# `main` makes the calls of `putchar` for `output`

"Writes `s`" in this library means makes the calls of `putchar` for the
characters of `s`, in order, each answered as the contract allows
(`Common.Writes`: the character written, or `EOF`). From its entry,
every execution of `main`'s body makes the calls of `putchar` for
`output` (`fib 0`, …, `fib 38` in decimal, one per line) and reaches its
`return 0`, or the environment, in control during each call, idles
there for ever or breaks its contract (`main_spec`). Its loop runs by
induction on the iterations left (`loop_spec`); each iteration is the
call `print_ulong((unsigned long)fib(i))` (`exec_puCall`, `pu_spec`),
then `putchar('\n')`, then `i++`.
-/

namespace TrackerTheorems.Fib

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

section
variable {L : Linked} {E : EnvSpec} {u bf bp bc N : Nat} {bi : BlockId}
  {P : List Event → Prop} {W Q : State × List Event → Prop}
  {fnT pT gnT gT hnT hT' : QualType} {l lc : List SrcPos} {a b c d e f g s t : SrcPos} {K2 : Cont}

/-- The loop's statement. -/
abbrev forS (fnT pT gnT gT hnT hT' : QualType) (l lc : List SrcPos) (a b c d e f g s t : SrcPos) : Stmt :=
  .for (some (condI lc)) (some (stepI s t)) (loopBody fnT pT gnT gT hnT hT' l a b c d e f g) .expr

/-- **`main`'s loop**, from `i = j`, makes the calls of `putchar` for
the lines `j` to 38 (each answered as the contract allows), or the
environment idles or breaks its contract during one. -/
theorem loop_spec (hL : Link L u bf N) (hLp : PLink L E u bp bc) (hW : ∀ c, PutW c → W c) (log₀ : List Event)
    (hP : ∀ p, WritesPre (outL 39) p → P (log₀ ++ p))
    (hk : ∀ evs m, Writes (outL 39) evs → LInv L E u bf bp bc N bi 39 m →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null (.seq [] K2) (mainAct u bi) [] m, log₀ ++ evs)) :
    ∀ n j, j + n = 39 → ∀ m evs, LInv L E u bf bp bc N bi j m → Writes (outL j) evs →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.stmt (forS fnT pT gnT gT hnT hT' l lc a b c d e f g s t) (.seq [] K2) (mainAct u bi) [] m, log₀ ++ evs) := by
  haveI := hLp.pre
  have hT := hL.target
  obtain ⟨d₀, hd₀⟩ := hLp.d₀
  intro n
  induction n with
  | zero =>
    intro j hj m evs hi hw
    obtain rfl : j = 39 := by omega
    have hP₀ : P (log₀ ++ evs) := by simpa using hP evs (WritesPre.done hw)
    refine reach_of_rule (fun h => exec_for (pureVal_condI hT hi.cell lc) (fun h1 => by simp at h1)
      (fun _ => h)) hP₀ (hk evs m hw hi)
  | succ n ih =>
    intro j hj m evs hi hw
    have hj38 : j ≤ 38 := by omega
    obtain ⟨rest, hrest⟩ := outL_prefix (show j + 1 ≤ 39 by omega)
    rw [outL_succ j] at hrest
    -- The traces of this iteration's write in progress.
    have hPl : ∀ p, WritesPre (lineL j) p → P (log₀ ++ evs ++ p) := fun p hp => by
      rw [List.append_assoc]; refine hP _ ?_
      rw [hrest, List.append_assoc]; exact (hp.append rest).prepend hw
    have hP₀ : P (log₀ ++ evs) := by simpa using hPl [] ⟨[], lineL j, [], rfl, .nil, .inl rfl⟩
    refine reach_of_rule (fun h => exec_for (pureVal_condI hT hi.cell lc) (fun _ => h)
      (fun h0 => by simp [hj38] at h0)) hP₀ ?_
    refine reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
    refine only_exprS.reach hP₀ ?_
    refine Exec.reach (exec_puCall (gnT := gnT) (gT := gT) (a := a) (b := b) (c := c) (fnT := fnT) (pT := pT) (l := l)
      hL hLp.resolve hj38 hi.ok hi.cell hi.bi_lt hi.fb hi.hN) hP₀ ?_
    rintro _ ⟨m₁, fpa, hfa, hk₁, hok₁, rfl⟩
    have hi₁ := hi.keeps (KeepsE.of_keeps hk₁) hok₁ (hi.ext.of_ext hk₁.ext)
    have hfj : (fib j : Int) < 2 ^ 64 := fib_lt_ulong hj38
    refine reach_ready1_internal notAsm_discard (pu_callsInternal hLp hi₁.pb)
      ⟨_, pu_callStep hLp rfl hok₁ hi₁.pb rfl (by omega) hfj hfa⟩ hP₀ fun st hs => ?_
    rw [pu_callStep_inv hLp hi₁.pb (by omega) hfj hs]
    have hlj : lineL j = digits (fib j) ++ ['\n'] := rfl
    refine pu_spec hLp hW (fib j) (by exact_mod_cast hfj) m₁ (log₀ ++ evs) _ hok₁ hi₁.ext hi₁.pb
      (fun p hp => hPl p (hlj ▸ hp.append _)) fun evs₁ m₂ hw₁ hk₂ hok₂ hext₂ => ?_
    have hi₂ := hi₁.keeps hk₂ hok₂ hext₂
    have hPa : P (log₀ ++ evs ++ evs₁) := hPl _ (hlj ▸ (WritesPre.done hw₁).append _)
    refine reach_of_rule (fun h => exec_retVoid rfl (puDecl_noreturn L) h) hPa ?_
    refine reach_of_rule exec_nullSeq hPa ?_
    refine only_exprS.reach hPa ?_
    obtain ⟨-, blkc, hbc, halc, hkc⟩ := hi₂.pb
    refine Exec.reach (exec_call1 notAsm_discard (refBlock_mglobal hLp.resolvePc) (v := 10) rfl _ .src) hPa ?_
    rintro _ ⟨fpa', -, rfl⟩
    refine reach_putchar hW hLp.contract hLp.noret notAsm_discard ⟨blkc, hbc, halc, hkc⟩ rfl (scalar_int hT)
      (signed_int hT) rfl (by rw [hT]; rfl) (hi₂.ext.callOK hd₀ rfl _) hok₂.envClosed hok₂.sharedResolved hPa ?_ ?_
    · intro sp
      rw [List.append_assoc, ← charArg_nl]
      exact hPl _ (hlj ▸ WritesPre.call hw₁)
    intro sp h t' knr rv ops hx hr
    rw [← charArg_nl] at hr ⊢
    have hw' : Writes (outL (j + 1)) (evs ++ (evs₁ ++ [.extCall "putchar" [.mk 32 (charArg '\n')] sp,
        .extRet (some (.mk 32 rv)) ops])) := by
      rw [outL_succ, hlj]; exact hw.append (hw₁.append (Writes.single hr))
    have hi₃ := hi₂.recordExt hx
    have hPb : P (log₀ ++ evs ++ evs₁ ++ [.extCall "putchar" [.mk 32 (charArg '\n')] sp, .extRet (some (.mk 32 rv)) ops]) := by
      have := hPl _ (WritesPre.done (hlj ▸ hw₁.append (Writes.single (sp := sp) hr)))
      simpa only [List.append_assoc] using this
    have hj1 : -2 ^ 31 ≤ (j : Int) + 1 := by omega
    have hj2 : (j : Int) + 1 < 2 ^ 31 := by omega
    have hinc : Inc (mCtx L u bi) (m₂.recordExt "putchar" h (ExtCallOK.record hx)) (.mk (.var (.local "i")) tInt .lvalue s) true
        (.signed 32) tInt bi 4 true 4 (j : Int) ((j : Int) + 1) .int :=
      ⟨⟨.local "i", tInt, s, rfl, refBlock_i, rfl, declVol_i, access_int hT, rfl⟩, hi₃.cell,
        ⟨.int, true, 32, rfl, rfl, by
          rw [convInt_int hT (by omega) (by omega)]; exact intArith_add_signed ⟨by simp; omega, by simp; omega⟩⟩⟩
    refine reach_of_rule (fun h => only_discardV.exec (exec_nullSeqEnd (exec_nullEnd (exec_nullForIncDec hinc h))))
      hPb ?_
    rw [convInt_int hT hj1 hj2]
    have := ih (j + 1) (by omega) _ _ (hi₃.incr hj38) hw'
    simp only [List.append_assoc] at this ⊢; exact this
end

theorem exec_initNone' {L : Linked} {E : EnvSpec} {log : List Event} {x : String} {k : Cont} {a : Act}
    {stk : List Frame} {m : Mem} {b : BlockId} {lv : LocalVar} {n : Nat} (hb : a.locals x = some b)
    (hlv : a.localVar x = some lv) (hcomp : holdsComp lv.type.ty = false)
    (hn : objSize L.target (L.comps a.unit) (L.enums a.unit) lv.type.ty = some n) :
    Exec L E log (fun st => ∃ m', ResetOf m b n m' ∧ st = .stmt .null k a stk m') (.stmt (.init x #[]) k a stk m) :=
  exec_initNone hb hlv hcomp hn fun m' hr => .done ⟨m', hr, rfl⟩

section
variable {L : Linked} {E : EnvSpec} {u bf bp bc N : Nat} {P : List Event → Prop} {W Q : State × List Event → Prop}

/-- **`main` makes the calls of `putchar` for `output`** (module
documentation): from its entry in `m₀`, with the traces of those calls
in progress allowed (`P`) and every state waiting in a call of `putchar`
allowed (`W`), every execution reaches its `return 0` with the calls
made (`Writes output.toList`), or ends allowed: the environment idling
in a call, or breaking its contract. -/
theorem main_spec (hL : Link L u bf N) (hLp : PLink L E u bp bc) (hW : ∀ c, PutW c → W c) (log₀ : List Event)
    (m₀ : Mem) (hok₀ : MemOK m₀) (hext₀ : ExtInv L E u pcFty m₀) (hpb₀ : PBlocks u bp bc m₀)
    (hfb₀ : FibBlock u bf m₀) (hN₀ : N ≤ m₀.next)
    (hP : ∀ p, WritesPre output.toList p → P (log₀ ++ p))
    (hk : ∀ evs m k, Writes output.toList evs → k.scopes = [m₀.next] → LInv L E u bf bp bc N m₀.next 39 m →
      Reach (openLTS L E) (fun c => P c.2) W Q (.ret (.int 0) k (mainAct u m₀.next) [] m, log₀ ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.stmt mainBody.body (.endBlock [] .stop) (Act.start u mainDecl mainBody) [] m₀, log₀) := by
  haveI := hLp.pre
  have hT := hL.target
  rw [output_toList] at hP hk
  obtain ⟨fnT, pT, gnT, gT, hnT, hT', l, lc, a, b, c, d, e, f, g, p, q, r, s, t, u₁, w, hbody⟩ := mainBody_body
  rw [hbody]
  have hP₀ : P log₀ := by simpa using hP [] ⟨[], outL 39, [], rfl, .nil, .inl rfl⟩
  have hok₁ : MemOK (iAlloc L u m₀).1 := by
    rw [iAlloc_eq hT]; exact hok₀.alloc (by decide) (by decide)
  have hblk₁ : ∃ blk, (iAlloc L u m₀).1.blocks m₀.next = some blk ∧ blk.alive = true ∧ blk.shared = false := by
    rw [iAlloc_eq hT]; simp [Mem.alloc, Mem.update]
  refine reach_of_rule (exec_block (allocLocals_main hT hok₁.minv.consistent)) hP₀ ?_
  refine reach_of_rule exec_nullSeq hP₀ ?_
  refine Exec.reach (exec_initNone' (mainAct_locals u _) (mainAct_localVar u _) (by rw [mainLV_type]; rfl)
    (by rw [mainLV_type, hT]; rfl)) hP₀ ?_
  rintro _ ⟨m₁, hr, rfl⟩
  refine reach_of_rule exec_nullSeq hP₀ (reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_))
  have hcell₁ : CellAt m₁ m₀.next 4 4 := resetOf_cellAt hr (iAlloc_cellAt hT m₀)
  refine reach_of_rule (exec_assignStmt ⟨⟨.local "i", tInt, p, rfl, refBlock_i, rfl, declVol_i, access_int hT⟩,
    hcell₁, rfl⟩) hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  -- The loop's memory at its start.
  have hne : ∀ {b' blk}, m₀.blocks b' = some blk → b' ≠ m₀.next := fun hb e => by
    rw [e, hok₀.fresh _ (Nat.le_refl _)] at hb; cases hb
  have hblks : ∀ {b'}, b' ≠ m₀.next → (storeMem m₁ m₀.next 4 0).blocks b' = m₀.blocks b' := fun hb' => by
    rw [storeMem_blocks_ne hb', resetOf_blocks_ne hr hb', alloc_blocks_ne hb']
  have hnx : (storeMem m₁ m₀.next 4 0).next = m₀.next + 1 := by
    rw [storeMem_next, resetOf_next hr]; simp [Mem.alloc]
  obtain ⟨blk₁, hb₁, ha₁, hs₁⟩ := hblk₁
  obtain ⟨blk₂, hb₂, ha₂, hs₂⟩ := resetOf_flags hr hb₁
  have hok₂ : MemOK m₁ := hok₁.resetOf (fun blk hb => by rw [hb₁] at hb; cases hb; exact hs₁) hr
  have hi : LInv L E u bf bp bc N m₀.next 0 (storeMem m₁ m₀.next 4 0) := {
    ok := hok₂.storeMem (fun blk hb => by rw [hb₂] at hb; cases hb; rw [hs₂, hs₁]) 4 0
    ext := hext₀.of_ext (by rw [storeMem_extCalls, resetOf_extCalls hr]; rfl)
    pb := by
      obtain ⟨⟨blk, hb, ha, hk'⟩, blk', hb', ha', hk''⟩ := hpb₀
      exact ⟨⟨blk, by rw [hblks (hne hb), hb], ha, hk'⟩, blk', by rw [hblks (hne hb'), hb'], ha', hk''⟩
    fb := by
      obtain ⟨blk, hb, ha, hk'⟩ := hfb₀
      exact ⟨blk, by rw [hblks (hne hb), hb], ha, hk'⟩
    hN := by rw [hnx]; omega
    bi_lt := by rw [hnx]; bomega
    lt := by
      have hlt : ∀ {b' blk}, m₀.blocks b' = some blk → b' < m₀.next := fun hb =>
        Nat.lt_of_not_le fun h => by rw [hok₀.fresh _ h] at hb; cases hb
      obtain ⟨⟨blk, hb, -⟩, blk', hb', -⟩ := hpb₀
      obtain ⟨blk'', hb'', -⟩ := hfb₀
      exact ⟨hlt hb'', hlt hb, hlt hb'⟩
    cell := by rw [cellVal_storeMem' hcell₁]; rfl
    iblk := by
      obtain ⟨blk₃, hb₃, ha₃, hs₃⟩ := storeMem_flags hb₂ 4 0
      exact ⟨blk₃, hb₃, ha₃.trans (ha₂.trans ha₁), hs₃.trans (hs₂.trans hs₁)⟩ }
  rw [show log₀ = log₀ ++ ([] : List Event) from (List.append_nil _).symm]
  refine loop_spec (fnT := fnT) (pT := pT) (gnT := gnT) (gT := gT) (hnT := hnT) (hT' := hT') (l := l) (lc := lc)
    (a := a) (b := b) (c := c) (d := d) (e := e) (f := f) (g := g) (s := s) (t := t)
    hL hLp hW log₀ hP (fun evs m hw hi' => ?_) 39 0 rfl _ [] hi .nil
  have hPe : P (log₀ ++ evs) := by simpa using hP evs (WritesPre.done hw)
  exact reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeq (exec_ret rfl h)))) hPe
    (hk evs m _ hw (by simp [Cont.scopes]) hi')
end

end TrackerTheorems.Fib
