/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Ptrdiff.PrintFacts
import TrackerTheorems.Ptrdiff.PrintCall
import TrackerTheorems.Logic.PushedE
import TrackerTheorems.Logic.MemOK
import TrackerTheorems.Writes

/-!
# `print_long` makes the calls of `putchar` for `longText v`

`print_long`'s specification, `PrintSpec`, holds of every link and
environment with `PlLink` (`printSpecOK`). The proof is by well-founded
induction on the magnitude `n = |v|`, as fib's `pu_spec` is. From its
entry, the body tests `v < 0`; for a negative `v` it calls
`putchar('-')` and stores `-v` (`n`, which fits: `v` is not
`LONG_MIN`) in its parameter's cell. Then, with the cell holding `n`
(`PlInv`: the caller's memory with the parameter's block pushed, up to
the definitions bound, `PushedE`), it calls itself on `n / 10` if
`n ≥ 10`, which makes the calls for the decimal digits of `n / 10` (the
induction hypothesis), and calls `putchar` for `n`'s last digit. At the
end the parameter's block dies and the caller's memory is kept but for
the record of the external calls (`KeepsE.frame_keeps`: the recursive call
kept the frame).
-/

namespace TrackerTheorems.Ptrdiff

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-! ### The frame -/

/-- **The memory of `print_long`'s body**, from the caller's `m`, its
parameter's cell holding `x`: sound and with no definition of `putchar`
but one the calls fix; the parameter's block `m.next` pushed onto `m`,
up to the definitions bound; the cell holding `x`, its block live and
private. -/
structure PlInv (L : Linked) (E : EnvSpec) (u : Nat) (m : Mem) (x : Int) (M : Mem) : Prop where
  ok : MemOK M
  ext : ExtInv L E u pcFty M
  pe : PushedE m M 1
  cv : cellVal M m.next 8 true 8 = some x
  vblk : ∃ blk, M.blocks m.next = some blk ∧ blk.alive = true ∧ blk.shared = false

section
variable {L : Linked} {E : EnvSpec} {u : Nat} {m : Mem} {x : Int} {M : Mem}

theorem plEntry_eq (m : Mem) (v : Int) : plEntry L u m v = pushCell m 8 (L.declTy u plParam.var.type) v := by
  simp only [plEntry, plBody_params, pushArgs, pushVal]; rfl

/-- **The entry memory** of a call `print_long(v)`. -/
theorem PlInv.entry (hT : L.target = Target.x86_64_linux) (hok : MemOK m) (hext : ExtInv L E u pcFty m) {v : Int}
    (hv : PlArg v) : PlInv L E u m v (plEntry L u m v) := by
  have hargs : ArgsFit L.target plBody.params.toList [.int v] := by
    rw [plBody_params]; exact .int (plParam_int hT) (by simp only [Fits, ↓reduceIte]; unfold PlArg at hv; omega) .nil
  refine ⟨?_, hext.of_ext (pushArgs_pushed (dt := L.declTy u) hargs m).ext, PushedE.of_pushed (pushArgs_pushed (dt := L.declTy u) hargs m), ?_, ?_⟩
  · rw [plEntry_eq]
    exact (hok.alloc (by decide) (by decide)).storeMem (fun blk hb => by
      simp [Mem.alloc, Mem.update] at hb; rw [← hb]) 8 _
  · have := pushArgs_cell (dt := L.declTy u) hargs m 0 (by simp) rfl (n := 8) (sg := true) (plParam_int hT)
    simpa using this
  · simp [plEntry, plBody_params, pushArgs, pushVal, pushCell, storeMem, Mem.alloc, Mem.update, Mem.setBytes]

/-- The caller's blocks are as they were. -/
theorem PlInv.blocks (h : PlInv L E u m x M) (hf : VerifiedCC.Logic.Mem.Fresh m) {bp bc : Nat}
    (hb : PlBlocks u bp bc m) : PlBlocks u bp bc M := by
  have hlt : ∀ {b blk}, m.blocks b = some blk → b < m.next := fun hb =>
    Nat.lt_of_not_le fun h' => by rw [hf _ h'] at hb; cases hb
  obtain ⟨⟨blk, hb₁, ha, hk⟩, blk', hb₂, ha', hk'⟩ := hb
  exact ⟨⟨blk, by rw [h.pe.old (hlt hb₁), hb₁], ha, hk⟩, blk', by rw [h.pe.old (hlt hb₂), hb₂], ha', hk'⟩

/-- **A store to the parameter** after a call of `putchar`, whose
definition it may fix. -/
theorem PlInv.store (h : PlInv L E u m x M) {hh : Nat} {t : FunType} {knr : Bool} {x' : Int}
    (hx : ExtCallOK L E M u "putchar" pcFty [.int .int] [.int x'] hh t knr) {y : Int} (h0 : -2 ^ 63 ≤ y)
    (h1 : y < 2 ^ 63) : PlInv L E u m y (storeMem (M.recordExt "putchar" hh ⟨u, pcFty, [.int .int], [.int x']⟩) m.next 8 y) where
  ok := (h.ok.recordExt _ _ _).storeMem
    (fun blk hb => by
      obtain ⟨blk', hb', -, hs⟩ := h.vblk; change M.blocks _ = _ at hb; rw [hb'] at hb; cases hb; exact hs) _ _
  ext := (ExtInv.recordExt rfl hx).of_ext storeMem_extCalls'
  pe := (h.pe.recordExt _ _ _).store (Nat.le_refl _) _ _
  cv := by
    rw [cellVal_storeMem' (cellAt_of_cellVal (m := M.recordExt "putchar" hh ⟨u, pcFty, [.int .int], [.int x']⟩) h.cv)]
    rw [wrapInt_signed (by omega) (by omega) (by decide)]
  vblk := by
    obtain ⟨blk, hb, ha, hs⟩ := h.vblk
    obtain ⟨blk', hb', ha', hs'⟩ := storeMem_flags (m := M.recordExt "putchar" hh _) hb 8 y
    exact ⟨blk', hb', ha'.trans ha, hs'.trans hs⟩
end

/-! ### The body -/

section
variable {L : Linked} {E : EnvSpec} {u bp bc : Nat}

/-- **`print_long`'s body makes the calls of `putchar` for
`longText v`** (`PrintSpec`), given the value of `-v` (`hneg`,
`pureVal_negL`), by induction on `|v|` (module documentation). -/
theorem printSpec_of (hL : PlLink L E u bp bc)
    (hneg : ∀ {b : BlockId} {M : Mem} {x : Int}, cellVal M b 8 true 8 = some x → -2 ^ 63 < x → x < 2 ^ 63 →
      ∀ l, pureVal (plCtx L u b) M (negL l) = some (-x)) :
    PrintSpec L E u bp bc := by
  haveI := hL.pre
  have hT := hL.target
  obtain ⟨d₀, hd₀⟩ := hL.d₀
  suffices H : ∀ n : Nat, ∀ {P : List Event → Prop} {W Q : State × List Event → Prop}, (∀ c, PutW c → W c) →
      ∀ v : Int, v.natAbs = n → PlArg v → ∀ (m : Mem) (log : List Event) (stk : List Frame),
      MemOK m → ExtInv L E u pcFty m → PlBlocks u bp bc m →
      (∀ p, WritesPre (longText v) p → P (log ++ p)) →
      (∀ evs m₂ (a' : Act), Writes (longText v) evs → a'.fn = plDecl → KeepsE m m₂ → MemOK m₂ →
        ExtInv L E u pcFty m₂ → Reach (openLTS L E) (fun c => P c.2) W Q (.ret .void .stop a' stk m₂, log ++ evs)) →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.stmt plBody.body (.endBlock (List.range' m.next 1) .stop) (plAct u m.next) stk (plEntry L u m v), log) from
    by intro P W Q hW v hv; exact H _ hW v rfl hv
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro P W Q hW v hvn hv m log stk hok hext hblk hP hk
  obtain ⟨fnT, pT, gnT, gT, hnT, hT', l₀, l₁, l₂, l₃, l₄, a, b, c, p, q, r, d, e, f, g, h, i, hbody⟩ := plBody_body
  rw [hbody]
  have he := PlInv.entry (E := E) (u := u) hT hok hext hv
  have hP₀ : P log := by simpa using hP [] ⟨[], longText v, [], rfl, .nil, .inl rfl⟩
  have hn : n < 2 ^ 63 := by unfold PlArg at hv; omega
  -- The rest of the body, from `if (v >= 10)`, with `v`'s cell holding `n`.
  have tail : ∀ (pre : List Char) (M : Mem) (evs₀ : List Event), longText v = pre ++ decimal n →
      Writes pre evs₀ → PlInv L E u m n M →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.stmt (recS gnT gT l₂ l₃ d e f)
          (.seq [digS hnT hT' l₄ g h i] (.endBlock [] (.endBlock (List.range' m.next 1) .stop)))
          (plAct u m.next) stk M, log ++ evs₀) := by
    intro pre M evs₀ htext hw₀ hi
    have hnM : M.next = m.next + 1 := hi.pe.next_eq
    have hblkM := hi.blocks hok.fresh hblk
    have hPa : P (log ++ evs₀) := hP _ (htext ▸ (WritesPre.done hw₀).append _)
    have hd10 : n % 10 < 10 := Nat.mod_lt _ (by decide)
    -- The call of `putchar` for the last digit, and the end.
    have fin : ∀ init, decimal n = init ++ [(n % 10).digitChar] → ∀ M₂ evs₁, Writes (pre ++ init) evs₁ →
        KeepsE M M₂ → MemOK M₂ → ExtInv L E u pcFty M₂ →
        Reach (openLTS L E) (fun c => P c.2) W Q
          (.stmt (digS hnT hT' l₄ g h i) (.seq [] (.endBlock [] (.endBlock (List.range' m.next 1) .stop)))
            (plAct u m.next) stk M₂, log ++ evs₁) := by
      intro init hinit M₂ evs₁ hw hk₂ hok₂ hext₂
      have htext' : longText v = (pre ++ init) ++ [(n % 10).digitChar] := by
        rw [htext, hinit, List.append_assoc]
      have hPb : P (log ++ evs₁) := hP _ (htext' ▸ (WritesPre.done hw).append _)
      have hc₂ : cellVal M₂ m.next 8 true 8 = some (n : Int) := by
        rw [hk₂.cellVal (by rw [hnM]; bomega)]; exact hi.cv
      obtain ⟨-, blkc, hbc, halc, hkc⟩ := hblkM.keeps hk₂ hi.ok.fresh
      refine only_exprS.reach hPb ?_
      refine Exec.reach (exec_call1 notAsm_discard
        (show refBlock (plCtx L u m.next) (.global "putchar" none) = some bc from hL.resolvePc)
        (pureVal_digitL hT hc₂ hn l₄) _ .src) hPb ?_
      rintro _ ⟨fpa, -, rfl⟩
      refine reach_putchar hW hL.contract hL.noret notAsm_discard ⟨blkc, hbc, halc, hkc⟩ rfl (by rw [hT]; rfl)
        (by rw [hT]; rfl) rfl (by rw [hT]; rfl) (hext₂.callOK hd₀ rfl _) hok₂.envClosed hok₂.sharedResolved hPb ?_ ?_
      · intro sp
        rw [List.append_assoc, ← charArg_digit hd10]
        exact hP _ (htext' ▸ WritesPre.call hw)
      intro sp hh t' knr rv ops hx hr
      rw [← charArg_digit hd10] at hr ⊢
      have hw' : Writes (longText v) (evs₁ ++ [.extCall "putchar" [.mk 32 (charArg (n % 10).digitChar)] sp,
          .extRet (some (.mk 32 rv)) ops]) := htext' ▸ hw.append (Writes.single hr)
      rw [List.append_assoc]
      refine reach_of_rule exec_bodyEnd (hP _ (WritesPre.done hw')) ?_
      obtain ⟨blkv, hbv, hav, -⟩ := hi.vblk
      have hbv₂ : (M₂.recordExt "putchar" hh (ExtCallOK.record hx)).blocks m.next = some blkv :=
        show M₂.blocks _ = _ from hk₂.blocks_of hi.ok.fresh hbv
      exact hk _ _ (plAct u m.next) hw' rfl (KeepsE.frame_keeps hok.fresh hi.pe (hk₂.recordExt "putchar" hh (ExtCallOK.record hx)))
        ((hok₂.recordExt _ _ _).freeAll_one hbv₂ hav) ((ExtInv.recordExt rfl hx).of_ext (extCalls_freeAll _ _))
    by_cases hge : 10 ≤ n
    · refine reach_of_rule (fun h => exec_ite (pureVal_condGe hT hi.cv l₂) (fun _ => h)
        (fun h0 => by simp [show (10 : Int) ≤ n by omega] at h0)) hPa ?_
      refine only_exprS.reach hPa ?_
      refine Exec.reach (exec_call1 notAsm_discard
        (show refBlock (plCtx L u m.next) (.global "print_long" none) = some bp from hL.resolve)
        (pureVal_divL hT hi.cv hn l₃) _ .src) hPa ?_
      rintro _ ⟨fpa, hfa, rfl⟩
      have hx0 : -2 ^ 63 ≤ ((n / 10 : Nat) : Int) := by omega
      have hx1 : ((n / 10 : Nat) : Int) < 2 ^ 63 := by omega
      refine reach_ready1_internal notAsm_discard (pl_callsInternal hL hblkM)
        ⟨_, pl_callStep hL rfl hi.ok hblkM rfl hx0 hx1 hfa⟩ hPa fun s hs => ?_
      rw [pl_callStep_inv hL hblkM hx0 hx1 hs]
      have hdg := decimal_ge hge
      have htext₁ : longText ((n / 10 : Nat) : Int) = decimal (n / 10) := by
        rw [longText, signedDecimal_nonneg (by omega)]; rfl
      refine ih (n / 10) (by omega) hW _ rfl ⟨by omega, by omega⟩ M (log ++ evs₀) _ hi.ok hi.ext hblkM ?_ ?_
      · intro p hp
        rw [htext₁] at hp
        rw [List.append_assoc]
        refine hP _ ?_
        rw [htext, hdg, ← List.append_assoc]
        exact (hp.prepend hw₀).append _
      · intro evs₁ m₂ a' hw ha' hk₂ hok₂ hext₂
        rw [htext₁] at hw
        have hw₂ := hw₀.append hw
        have hPc : P (log ++ evs₀ ++ evs₁) := by
          rw [List.append_assoc]; exact hP _ (by rw [htext, hdg, ← List.append_assoc]; exact (WritesPre.done hw₂).append _)
        refine reach_of_rule (fun h => exec_retVoid (by rw [ha']; rfl) (by rw [ha']; exact plDecl_noreturn L) h) hPc ?_
        refine reach_of_rule exec_nullSeq hPc ?_
        rw [List.append_assoc]
        exact fin _ hdg m₂ (evs₀ ++ evs₁) hw₂ hk₂ hok₂ hext₂
    · refine reach_of_rule (fun h => exec_ite (pureVal_condGe hT hi.cv l₂)
        (fun h1 => by simp [show ¬ (10 : Int) ≤ n by omega] at h1) (fun _ => h)) hPa ?_
      refine reach_of_rule exec_nullSeq hPa ?_
      have hdg : decimal n = [] ++ [(n % 10).digitChar] := by
        rw [decimal_lt (by omega), Nat.mod_eq_of_lt (by omega)]; rfl
      exact fin [] hdg M evs₀ (by simpa using hw₀) (KeepsE.refl hi.ok.fresh) hi.ok hi.ext
  refine reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  by_cases hneg0 : v < 0
  · -- `putchar('-'); v = -v;`
    refine reach_of_rule (fun h => exec_ite (pureVal_condNeg hT he.cv l₀) (fun _ => h)
      (fun h0 => by simp [hneg0] at h0)) hP₀ ?_
    refine reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
    refine only_exprS.reach hP₀ ?_
    obtain ⟨-, blkc, hbc, halc, hkc⟩ := he.blocks hok.fresh hblk
    refine Exec.reach (exec_call1 (v := 45) notAsm_discard
      (show refBlock (plCtx L u m.next) (.global "putchar" none) = some bc from hL.resolvePc) rfl _ .src) hP₀ ?_
    rintro _ ⟨fpa, -, rfl⟩
    have hch : BitVec.ofInt 32 45 = charArg '-' := by decide
    have htext : longText v = ['-'] ++ decimal n := by
      rw [longText, signedDecimal_neg hneg0, hvn]; rfl
    have hPh : ∀ p, WritesPre ['-'] p → P (log ++ p) := fun p hp => hP _ (htext ▸ hp.append _)
    refine reach_putchar hW hL.contract hL.noret notAsm_discard ⟨blkc, hbc, halc, hkc⟩ rfl (by rw [hT]; rfl)
      (by rw [hT]; rfl) rfl (by rw [hT]; rfl) (he.ext.callOK hd₀ rfl _) he.ok.envClosed he.ok.sharedResolved hP₀ ?_ ?_
    · intro sp
      rw [hch]
      simpa using hPh _ (WritesPre.call (sp := sp) (ch := '-') Writes.nil)
    intro sp hh t' knr rv ops hx hr'
    rw [hch] at hr' ⊢
    have hw₁ : Writes ['-'] [.extCall "putchar" [.mk 32 (charArg '-')] sp, .extRet (some (.mk 32 rv)) ops] :=
      Writes.single hr'
    have hP₁ := hPh _ (WritesPre.done hw₁)
    have hv0 : -2 ^ 63 < v := hv.1
    have hasg : Asg (plCtx L u m.next) ((plEntry L u m v).recordExt "putchar" hh (ExtCallOK.record hx))
        (.mk (.var (.local "v")) tL .lvalue q) (negL l₁) m.next 8 true 8 (-v) :=
      ⟨⟨.local "v", tL, q, rfl, plAct_v u m.next, rfl, rfl, access_tL hT⟩,
        cellAt_of_cellVal (m := (plEntry L u m v).recordExt "putchar" hh (ExtCallOK.record hx)) he.cv,
        hneg (M := (plEntry L u m v).recordExt "putchar" hh (ExtCallOK.record hx)) he.cv hv0 hv.2 l₁⟩
    refine reach_of_rule (fun h => only_discardV.exec (exec_nullSeq (exec_assignStmt hasg
      (exec_nullSeqEnd (exec_nullEnd (exec_nullSeq h)))))) hP₁ ?_
    have e : -v = (n : Int) := by omega
    have hi := he.store hx (y := -v) (by omega) (by omega)
    rw [e] at hi ⊢
    exact tail ['-'] _ _ htext hw₁ hi
  · refine reach_of_rule (fun h => exec_ite (pureVal_condNeg hT he.cv l₀) (fun h1 => by simp [hneg0] at h1)
      (fun _ => h)) hP₀ ?_
    refine reach_of_rule exec_nullSeq hP₀ ?_
    have e : v = (n : Int) := by omega
    have htext : longText v = [] ++ decimal n := by
      rw [longText, signedDecimal_nonneg (by omega)]; simp only [List.nil_append]; congr 1; omega
    have hi : PlInv L E u m n (plEntry L u m v) := ⟨he.ok, he.ext, he.pe, he.cv.trans (by rw [e]), he.vblk⟩
    have := tail [] _ [] htext .nil hi
    rwa [List.append_nil] at this

/-- **`print_long`'s body makes the calls of `putchar` for
`longText v`** (`PrintSpec`). -/
theorem printSpec (hL : PlLink L E u bp bc) : PrintSpec L E u bp bc :=
  printSpec_of hL fun hc h0 h1 l => pureVal_negL hL.target hc h0 h1 l
end

/-- **`print_long`'s specification holds** (`PrintSpecOK`: of every link
and environment with `PlLink`). -/
theorem printSpecOK : PrintSpecOK := fun hL => printSpec hL

end TrackerTheorems.Ptrdiff
