/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Cells.PrintFacts
import TrackerTheorems.Cells.PrintCall
import TrackerTheorems.Logic.PushedE
import TrackerTheorems.Logic.MemOK
import TrackerTheorems.Writes

/-!
# `print_long` makes the calls of `putchar` for `decimal n`

`print_long`'s specification, `PrintSpec`, holds of every link and
environment with `PlLink` (`printSpecOK`). The proof is by well-founded
induction on the argument `n`, as ptrdiff's is (without its branch for a
negative argument, which cells' `print_long` does not have). With the
parameter's cell holding `n` (`PlInv`, the entry frame: the caller's
memory with the parameter's block pushed, up to the definitions bound,
`PushedE`; after the recursive call, which allocates and frees its own
block, the memory is related to it by `KeepsE` instead), the
body calls itself on `n / 10` if `n ≥ 10`, which makes the calls for the
decimal digits of `n / 10` (the induction hypothesis), and calls
`putchar` for `n`'s last digit. At the end the parameter's block dies
and the caller's memory is kept with its whole external-definition map
left out of the equality (`KeepsE`; `KeepsE.frame_keeps`: the recursive
call kept the frame); that the definitions agree with the calls is a
separate fact (`ExtInv`).
-/

namespace TrackerTheorems.Cells

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-! ### The frame -/

/-- **The memory at the entry of `print_long`'s body** (the entry frame;
after the recursive call `next` has moved past `m.next + 1`, and the
proof relates that memory to this one by `KeepsE`), from the caller's
`m`, its parameter's cell holding `x`: sound and with any definition of
`putchar` already fixed one the calls agree with; the parameter's block `m.next` pushed onto `m`,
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
    (hv0 : -2 ^ 63 ≤ v) (hv1 : v < 2 ^ 63) : PlInv L E u m v (plEntry L u m v) := by
  have hargs : ArgsFit L.target plBody.params.toList [.int v] := by
    rw [plBody_params]; exact .int (plParam_int hT) (by simp only [Fits, ↓reduceIte]; omega) .nil
  refine ⟨?_, hext.of_ext (pushArgs_pushed (dt := L.declTy u) hargs m).ext, PushedE.of_pushed (pushArgs_pushed (dt := L.declTy u) hargs m), ?_, ?_⟩
  · rw [plEntry_eq]
    exact (hok.alloc (by decide) (by decide)).storeMem (fun blk hb => by
      simp [Mem.alloc, Mem.update] at hb; rw [← hb]) 8 _
  · have := pushArgs_cell (dt := L.declTy u) hargs m 0 (by simp) rfl (n := 8) (sg := true) (plParam_int hT)
    simpa using this
  · simp [plEntry, plBody_params, pushArgs, pushVal, pushCell, storeMem, Mem.alloc, Mem.update, Mem.setBytes]

/-- The blocks of `print_long` and `putchar` (`PlBlocks`) are as they
were. -/
theorem PlInv.blocks (h : PlInv L E u m x M) (hf : VerifiedCC.Logic.Mem.Fresh m) {bp bc : Nat}
    (hb : PlBlocks u bp bc m) : PlBlocks u bp bc M := by
  have hlt : ∀ {b blk}, m.blocks b = some blk → b < m.next := fun hb =>
    Nat.lt_of_not_le fun h' => by rw [hf _ h'] at hb; cases hb
  obtain ⟨⟨blk, hb₁, ha, hk⟩, blk', hb₂, ha', hk'⟩ := hb
  exact ⟨⟨blk, by rw [h.pe.old (hlt hb₁), hb₁], ha, hk⟩, blk', by rw [h.pe.old (hlt hb₂), hb₂], ha', hk'⟩

end

/-! ### The body -/

section
variable {L : Linked} {E : EnvSpec} {u bp bc : Nat}

/-- **`print_long`'s body makes the calls of `putchar` for
`decimal n`** (`PrintSpec`), by induction on `n` (module
documentation). -/
theorem printSpec (hL : PlLink L E u bp bc) : PrintSpec L E u bp bc := by
  haveI := hL.pre
  have hT := hL.target
  obtain ⟨d₀, hd₀⟩ := hL.d₀
  intro P W Q hW n
  induction n using Nat.strongRecOn generalizing P W Q with
  | _ n ih =>
  intro hn m log stk hok hext hblk hP hk
  obtain ⟨gnT, gT, hnT, hT', l₂, l₃, l₄, d, e, f, g, h, i, hbody⟩ := plBody_body
  rw [hbody]
  have hi := PlInv.entry (E := E) (u := u) hT hok hext (v := (n : Int)) (by omega) (by omega)
  have hP₀ : P log := by simpa using hP [] ⟨[], decimal n, [], rfl, .nil, .inl rfl⟩
  have hnM : (plEntry L u m n).next = m.next + 1 := hi.pe.next_eq
  have hblkM := hi.blocks hok.fresh hblk
  have hd10 : n % 10 < 10 := Nat.mod_lt _ (by decide)
  -- The call of `putchar` for the last digit, and the end.
  have fin : ∀ init, decimal n = init ++ [(n % 10).digitChar] → ∀ M₂ evs₁, Writes init evs₁ →
      KeepsE (plEntry L u m n) M₂ → MemOK M₂ → ExtInv L E u pcFty M₂ →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.stmt (digS hnT hT' l₄ g h i) (.seq [] (.endBlock [] (.endBlock (List.range' m.next 1) .stop)))
          (plAct u m.next) stk M₂, log ++ evs₁) := by
    intro init hinit M₂ evs₁ hw hk₂ hok₂ hext₂
    have hPb : P (log ++ evs₁) := hP _ (hinit ▸ (WritesPre.done hw).append _)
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
      exact hP _ (hinit ▸ WritesPre.call hw)
    intro sp hh t' knr rv ops hx hr
    rw [← charArg_digit hd10] at hr ⊢
    have hw' : Writes (decimal n) (evs₁ ++ [.extCall "putchar" [.mk 32 (charArg (n % 10).digitChar)] sp,
        .extRet (some (.mk 32 rv)) ops]) := hinit ▸ hw.append (Writes.single hr)
    rw [List.append_assoc]
    refine reach_of_rule exec_bodyEnd (hP _ (WritesPre.done hw')) ?_
    obtain ⟨blkv, hbv, hav, -⟩ := hi.vblk
    have hbv₂ : (M₂.recordExt "putchar" hh (ExtCallOK.record hx)).blocks m.next = some blkv :=
      show M₂.blocks _ = _ from hk₂.blocks_of hi.ok.fresh hbv
    exact hk _ _ (plAct u m.next) hw' rfl (KeepsE.frame_keeps hok.fresh hi.pe (hk₂.recordExt "putchar" hh (ExtCallOK.record hx)))
      ((hok₂.recordExt _ _ _).freeAll_one hbv₂ hav) ((ExtInv.recordExt rfl hx).of_ext (extCalls_freeAll _ _))
  refine reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  by_cases hge : 10 ≤ n
  · refine reach_of_rule (fun h => exec_ite (pureVal_condGe hT hi.cv l₂) (fun _ => h)
      (fun h0 => by simp [show (10 : Int) ≤ n by omega] at h0)) hP₀ ?_
    refine only_exprS.reach hP₀ ?_
    refine Exec.reach (exec_call1 notAsm_discard
      (show refBlock (plCtx L u m.next) (.global "print_long" none) = some bp from hL.resolve)
      (pureVal_divL hT hi.cv hn l₃) _ .src) hP₀ ?_
    rintro _ ⟨fpa, hfa, rfl⟩
    have hx0 : -2 ^ 63 ≤ ((n / 10 : Nat) : Int) := by omega
    have hx1 : ((n / 10 : Nat) : Int) < 2 ^ 63 := by omega
    refine reach_ready1_internal notAsm_discard (pl_callsInternal hL hblkM)
      ⟨_, pl_callStep hL rfl hi.ok hblkM rfl hx0 hx1 hfa⟩ hP₀ fun s hs => ?_
    rw [pl_callStep_inv hL hblkM hx0 hx1 hs]
    have hdg := decimal_ge hge
    refine ih (n / 10) (by omega) hW (by omega) _ log _ hi.ok hi.ext hblkM ?_ ?_
    · intro p hp
      refine hP _ ?_
      rw [hdg]
      exact hp.append _
    · intro evs₁ m₂ a' hw ha' hk₂ hok₂ hext₂
      have hPc : P (log ++ evs₁) := hP _ (by rw [hdg]; exact (WritesPre.done hw).append _)
      refine reach_of_rule (fun h => exec_retVoid (by rw [ha']; rfl) (by rw [ha']; exact plDecl_noreturn L) h) hPc ?_
      refine reach_of_rule exec_nullSeq hPc ?_
      exact fin _ hdg m₂ evs₁ hw hk₂ hok₂ hext₂
  · refine reach_of_rule (fun h => exec_ite (pureVal_condGe hT hi.cv l₂)
      (fun h1 => by simp [show ¬ (10 : Int) ≤ n by omega] at h1) (fun _ => h)) hP₀ ?_
    refine reach_of_rule exec_nullSeq hP₀ ?_
    have hdg : decimal n = [] ++ [(n % 10).digitChar] := by
      rw [decimal_lt (by omega), Nat.mod_eq_of_lt (by omega)]; rfl
    have := fin [] hdg _ [] .nil (KeepsE.refl hi.ok.fresh) hi.ok hi.ext
    rwa [List.append_nil] at this
end

/-- **`print_long`'s specification holds** (`PrintSpecOK`: of every link
and environment with `PlLink`). -/
theorem printSpecOK : PrintSpecOK := fun hL => printSpec hL

end TrackerTheorems.Cells
