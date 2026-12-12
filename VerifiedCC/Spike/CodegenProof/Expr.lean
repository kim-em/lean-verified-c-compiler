/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof.Frame

/-!
# Codegen proof: expressions

The code `expr c d e` runs to its end with `rax` holding `evalExpr env e`,
changing only `rax`, `rcx`, the flags and the temporaries from `d` on.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

theorem get64_set_al (r : Reg64s) (v : BitVec 8) :
    ((r.set (.low .rax .W8) v).get64 .rax).extractLsb' 0 8 = v := by
  simp only [Reg64s.set, get64_set64, ite_t rfl, BitVec.replaceLow]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ite_true, Width.bits, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, ← BitVec.append_eq,
    BitVec.getLsbD_append]
  simp (disch := omega) [hi, decide_eq_true, ite_t]
  rw [BitVec.getElem_append]; split <;> first | rfl | omega

theorem scratch_set_al (r : Reg64s) (v : BitVec 8) : Scratch r (r.set (.low .rax .W8) v) := by
  simp only [Reg64s.set]; exact Scratch.set_rax _ _

theorem bool_zext (b : Bool) (P : Prop) [Decidable P] (h : b = true ↔ P) :
    (BitVec.ofNat 8 b.toNat).zeroExtend 64 = if P then 1 else 0 := by
  cases b
  · rw [ite_f (fun hp => absurd (h.mpr hp) (by simp))]; rfl
  · rw [ite_t (h.mp rfl)]; rfl

variable {I : Image} {ctl : List Ctl} {stk : Prop} {prog : Program} [l : WellFormedLayout prog]

omit l in
theorem At.get {code : List Directive} {k i : Nat} {d : Directive} (h : At prog k code)
    (hi : code[i]? = some d) : prog[k + i]? = some d := by
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  exact h i hl

theorem binop_reach (hG : Good I prog) (op : BinOp) {k : Nat} {s : MachineState} {Q : MachineState → Prop}
    (hk : At prog k (binop op)) (hpc : s.pc = prog.toExecutable.addrOf k)
    (hQ : ∀ d : MachineData, d.regs.get64 .rax = op.eval (s.data.regs.get64 .rax) (s.data.regs.get64 .rcx) →
      Scratch s.data.regs d.regs → d.dmem = s.data.dmem → d.df = s.data.df →
      Q ⟨d, prog.toExecutable.addrOf (k + (binop op).length)⟩) :
    Reach I ctl stk Q (binop op).length s := by
  by_cases hop : op ≠ .eq ∧ op ≠ .ltu
  · have : ∃ c, binop op = [c] := by cases op <;> simp [binop] at hop ⊢
    obtain ⟨c, hc⟩ := this
    have hk0 := hk.get (i := 0) (by rw [hc]; rfl)
    rw [hc]
    refine reach_binop1 hop hc hG (by simpa using hk0) hpc fun d ⟨h1, h2, h3⟩ => .done ?_
    have := hQ d (by rw [h1, get64_set64, ite_t rfl]) (h1 ▸ Scratch.set_rax _ _) h2 h3
    rwa [hc] at this
  · have hop' : op = .eq ∨ op = .ltu := by cases op <;> simp_all
    have key : ∀ (cc : CondCode) (P : Prop) [Decidable P],
        (∀ st : StatusFlags, (st.zf = true ↔ s.data.regs.get64 .rax = s.data.regs.get64 .rcx) →
          (st.cf = true ↔ (s.data.regs.get64 .rax).toNat < (s.data.regs.get64 .rcx).toNat) →
          (cc.interp st = true ↔ P)) →
        op.eval (s.data.regs.get64 .rax) (s.data.regs.get64 .rcx) = (if P then 1 else 0) →
        binop op = [i64 (.cmp (.reg Reg.rax) (.reg Reg.rcx)), i64 (w := .W8) (.setcc cc (.reg Reg.al)),
          i64 (.movzx (w' := .W8) (.reg Reg.rax) (.reg Reg.al))] →
        Reach I ctl stk Q (binop op).length s := by
      intro cc P _ hcc hev hb
      have h0 := hk.get (i := 0) (by rw [hb]; rfl)
      have h1 := hk.get (i := 1) (by rw [hb]; rfl)
      have h2 := hk.get (i := 2) (by rw [hb]; rfl)
      rw [hb]; rw [hb] at hQ
      refine reach_cmp hG (by simpa using h0) hpc fun st hz hc => ?_
      refine reach_setcc hG h1 rfl ?_
      refine reach_movzxReg hG h2 rfl (.done ?_)
      refine hQ _ ?_ ?_ rfl rfl
      · simp only [get64_set64, ite_t rfl, MachineData.setReg]
        rw [get64_set_al, hev]; exact bool_zext _ _ (hcc st hz hc)
      · exact (scratch_set_al _ _).trans (Scratch.set_rax _ _)
    rcases hop' with rfl | rfl
    · exact key .z (s.data.regs.get64 .rax = s.data.regs.get64 .rcx) (fun st hz _ => by simpa [CondCode.interp] using hz)
        rfl rfl
    · exact key .c ((s.data.regs.get64 .rax).toNat < (s.data.regs.get64 .rcx).toNat)
        (fun st _ hc => by simpa [CondCode.interp] using hc) (by simp [BinOp.eval, BitVec.lt_def]) rfl


theorem bind_ok {α β : Type} {x : Except String α} {f : α → Except String β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem pure_ok {α : Type} {a b : α} (h : (pure a : Except String α) = .ok b) : a = b := by
  cases h; rfl

theorem cast_pc {Q : MachineState → Prop} {d : MachineData} {N M : Nat} (h : N = M)
    (hq : Q ⟨d, prog.toExecutable.addrOf N⟩) : Q ⟨d, prog.toExecutable.addrOf M⟩ := h ▸ hq

/-- The expression lemma. -/
theorem expr_reach (hG : Good I prog) (c : Ctx) (env : Flat.FLocals) :
    ∀ (e : Expr) (dd k : Nat) (code : Code) (s : MachineState) (Q : MachineState → Prop),
    expr c dd e = .ok code → At prog k code → dd + exprTemps e ≤ c.fi.temps →
    Slots c env s.data → s.pc = prog.toExecutable.addrOf k →
    (∀ d : MachineData, d.regs.get64 .rax = Flat.evalExpr env e → Scratch s.data.regs d.regs → d.df = s.data.df →
      TempKeeps c dd (s.data.regs.get64 .rsp).toNat s.data.dmem d.dmem →
      Q ⟨d, prog.toExecutable.addrOf (k + code.length)⟩) →
    Reach I ctl stk Q code.length s := by
  intro e
  induction e with
  | const v =>
    intro dd k code s Q hc hk ht hs hpc hQ
    simp only [expr] at hc; cases pure_ok hc
    refine reach_movImm hG (hk.get (i := 0) rfl) hpc (.done ?_)
    refine hQ _ ?_ (Scratch.set_rax _ _) rfl (MemKeeps.refl _ _ _)
    rw [get64_set64, ite_t rfl]; rfl
  | var x =>
    intro dd k code s Q hc hk ht hs hpc hQ
    simp only [expr] at hc
    obtain ⟨off, hoff, hc⟩ := bind_ok hc; cases pure_ok hc
    obtain ⟨i, hi, rfl⟩ := varOff_ok hoff
    refine reach_load8 hG (hk.get (i := 0) rfl) hpc (hs.var i x hi) (.done ?_)
    refine hQ _ ?_ (Scratch.set_rax _ _) rfl (MemKeeps.refl _ _ _)
    rw [get64_set64, ite_t rfl, ofBytes_bytesOf]; rfl
  | binop op a b iha ihb =>
    intro dd k code s Q hc hk ht hs hpc hQ
    simp only [expr] at hc
    obtain ⟨ca, hca, hc⟩ := bind_ok hc
    obtain ⟨cb, hcb, hc⟩ := bind_ok hc
    cases pure_ok hc
    simp only [exprTemps] at ht
    have htd : dd < c.fi.temps := by omega
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hk ⊢
    obtain ⟨hka, hk⟩ := At.append.mp hk
    obtain ⟨hst, hk⟩ := At.cons.mp hk
    obtain ⟨hkb, hk⟩ := At.append.mp hk
    obtain ⟨hmv, hk⟩ := At.cons.mp hk
    obtain ⟨hld, hkop⟩ := At.cons.mp hk
    simp only [List.length_append, List.length_cons]
    have hrspS : ∀ {r r' : Reg64s}, Scratch r r' → r'.get64 .rsp = r.get64 .rsp :=
      fun h => h .rsp (by decide) (by decide)
    have hfit := hs.fit
    have hto := tempOff_eq c htd
    rw [overhead_eq] at hfit
    -- after `a`
    refine Reach.trans (Q := fun t => ∃ d₁ : MachineData, t = ⟨d₁, prog.toExecutable.addrOf (k + ca.length)⟩ ∧
        d₁.regs.get64 .rax = Flat.evalExpr env a ∧ Scratch s.data.regs d₁.regs ∧ d₁.df = s.data.df ∧
        TempKeeps c dd (s.data.regs.get64 .rsp).toNat s.data.dmem d₁.dmem)
      (iha dd k ca s _ hca hka (by omega) hs hpc fun d h1 h2 h3 h4 => ⟨d, rfl, h1, h2, h3, h4⟩) ?_
    rintro _ ⟨d₁, rfl, ha1, ha2, ha3, ha4⟩
    have hr1 := hrspS ha2
    have hr1n := congrArg BitVec.toNat hr1
    have hs1 : Slots c env d₁ := hs.keep hr1 (ha4.mono (Nat.zero_le _))
    obtain ⟨old, hold⟩ := Option.isSome_iff_exists.mp (hs1.temp dd htd)
    -- store `a` in temporary `dd`
    refine reach_store8 (R := .rax) (B := .rsp) hG hst rfl hold ?_
    have hs2 := hs1.keep (d' := { d₁ with dmem := Mem.storeInt d₁.dmem (BitVec.ofNat 64 ((d₁.regs.get64 .rsp).toNat + c.tempOff dd)) 8 (d₁.regs.get64 .rax).toInt }) rfl ((hs1.store_temp htd (d₁.regs.get64 .rax) hold).mono
      (Nat.zero_le _))
    -- after `b`
    refine Reach.trans (Q := fun t => ∃ d₃ : MachineData,
        t = ⟨d₃, prog.toExecutable.addrOf (k + ca.length + 1 + cb.length)⟩ ∧
        d₃.regs.get64 .rax = Flat.evalExpr env b ∧ Scratch d₁.regs d₃.regs ∧ d₃.df = d₁.df ∧
        TempKeeps c (dd + 1) (d₁.regs.get64 .rsp).toNat
          (Mem.storeInt d₁.dmem (BitVec.ofNat 64 ((d₁.regs.get64 .rsp).toNat + c.tempOff dd)) 8
            (d₁.regs.get64 .rax).toInt) d₃.dmem)
      (ihb (dd + 1) (k + ca.length + 1) cb _ _ hcb hkb (by omega) hs2 rfl
        fun d h1 h2 h3 h4 => ⟨d, rfl, h1, h2, h3, h4⟩) ?_
    rintro _ ⟨d₃, rfl, hb1, hb2, hb3, hb4⟩
    have hr3 := hrspS hb2
    refine reach_movReg (R := .rcx) (S := .rax) hG hmv rfl ?_
    have hrd : Flat.readBytes (byte d₃.dmem) ((d₃.regs.get64 .rsp).toNat + c.tempOff dd) 8 =
        some (Mem.bytesOf (d₁.regs.get64 .rax)) := by
      rw [hr3, hb4.readBytes_temp htd, readBytes_storeInt8 _ _ _ (by omega)]
    refine reach_load8 (R := .rax) (B := .rsp) hG hld rfl (by simpa [get64_set64] using hrd) ?_
    refine binop_reach hG op hkop rfl fun d h1 h2 h3 h4 => ?_
    refine cast_pc (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      (hQ d ?_ ?_ ?_ ?_)
    · simp only [get64_set64, ofBytes_bytesOf] at h1
      simp only [h1, Flat.evalExpr, ha1, hb1]; rfl
    · refine ha2.trans (hb2.trans ?_)
      exact (Scratch.set_rcx _ _).trans ((Scratch.set_rax _ _).trans h2)
    · rw [h4, hb3, ha3]
    · rw [h3]
      refine ha4.trans ?_
      rw [← hr1]
      exact (hs1.store_temp htd _ hold).trans (hb4.mono (Nat.le_succ _))

/-- The code of an expression starts with an instruction. -/
theorem expr_head {c : Ctx} {dd : Nat} {e : Expr} {code : Code} (h : expr c dd e = .ok code) :
    ∃ i, code[0]? = some (.instr i) := by
  induction e generalizing dd code with
  | const v => simp only [expr] at h; cases pure_ok h; exact ⟨_, rfl⟩
  | var x =>
    simp only [expr] at h
    obtain ⟨off, -, h⟩ := bind_ok h; cases pure_ok h; exact ⟨_, rfl⟩
  | binop op a b iha ihb =>
    simp only [expr] at h
    obtain ⟨ca, hca, h⟩ := bind_ok h
    obtain ⟨cb, -, h⟩ := bind_ok h
    cases pure_ok h
    obtain ⟨i, hi⟩ := iha hca
    have : 0 < ca.length := by
      cases ca with
      | nil => simp at hi
      | cons => simp
    exact ⟨i, by simp only [List.append_assoc]; rw [List.getElem?_append_left this]; exact hi⟩

omit l in
theorem expr_at {c : Ctx} {dd : Nat} {e : Expr} {code rest : Code} {j : Nat} (h : expr c dd e = .ok code)
    (hat : At prog j (code ++ rest)) : ∃ i, prog[j]? = some (.instr i) := by
  obtain ⟨i, hi⟩ := expr_head h
  have : 0 < code.length := by
    cases code with
    | nil => simp at hi
    | cons => simp
  exact ⟨i, by simpa using hat.get (i := 0) (by rw [List.getElem?_append_left this]; exact hi)⟩

theorem expr_len {c : Ctx} {dd : Nat} {e : Expr} {code : Code} (h : expr c dd e = .ok code) : 0 < code.length := by
  obtain ⟨i, hi⟩ := expr_head h
  cases code with
  | nil => simp at hi
  | cons => simp

end VerifiedCC.Spike.CodegenProof
