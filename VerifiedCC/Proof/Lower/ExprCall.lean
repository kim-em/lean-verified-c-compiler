/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprDone
import VerifiedCC.Proof.Lower.Assemble

/-!
# The expression match at a call instruction

`ExprFactsAt.call` for `exprMatchAt fl` (`exprMatch_call_of`): at a call
instruction, the expression match is `FullMAt`'s first case with the call
at the head of the code (a combined redex in between its load and its
store has an instruction other than a call next, `MidMAt.head`; so does a
volatile initialiser whose `vstore` is next, `InitVolMAt.head`; a decided
or ready condition branches next, `DecRAt`, `FullRAt`):

* the call is the head of the operand match's code: C catches up on
  the call's operands (`CallReadyAt`). This is the call-node search
  (`CallSearchAt`, a hypothesis here);
* the operand match's code has all run, and the call is the head of
  what follows. Only an expression statement's continuation can start
  with a call (`fullR_head`): C catches up, discards the value, and hands
  the same target state off to the statements at the `null` statement
  (`discard_handoff`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

variable {mem : Bool}

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

variable {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {fl : Bool}

/-- **The call-node search**: an operand match whose remaining code
starts with a call instruction has the call's operands ready in C. -/
def CallSearchAt (fl am : Bool) : Prop :=
  ∀ {vo mem : Bool} {ps us} [Profiles ps], SettingAt ⟨fl, vo, false, am, mem⟩ ps us → ∀ {E log dst f sig args K a' m' e c k a stk m P X n rest r n' tail},
    ActRAt fl ps us P a a' → X.E = (funcCtx Target.x86_64_linux P a.body).E → X.vars = funcVars a.body →
    InvAt ⟨fl, vo, false, am, mem⟩ ps (.expr e c k a stk m) → MemEq m m' →
    MRAt X.E (a'.ctx us) a'.temps m fl e n (.instr (.call dst f sig args) :: rest) r n' →
    FullRAt fl (a'.ctx us) a'.fn.sig.ret X c k r n' tail (kflat K).2 → (kflat K).1 = rest ++ tail →
    CallReadyAt ((srcL ps).enums a.unit) fl (exprMatchAt fl us) ps us E log dst f sig args K a' m' e c k a stk m

/-- `CallSearchAt` without the floats slice. -/
abbrev CallSearch := CallSearchAt false false

/-- The code before a condition's branch is not a call. -/
theorem condR_head {r n cc cv n₁} (h : CondRAt fl r n cc cv n₁) {rest : List St} {i : Instr} {tl : List St}
    (he : cc ++ rest = .instr i :: tl) (hi : Cfg.isCall i = true) : ∃ tl', rest = .instr i :: tl' := by
  cases h with
  | int | flt => exact ⟨tl, he⟩
  | ptr => simp only [List.cons_append, List.nil_append, List.cons.injEq, Lc.Stmt.instr.injEq] at he
           obtain ⟨rfl, -⟩ := he; simp [Cfg.isCall] at hi

theorem offR_head {base off n co addr n₁} (h : OffR base off n co addr n₁) {rest : List St} {i : Instr}
    {tl : List St} (he : co ++ rest = .instr i :: tl) (hi : Cfg.isCall i = true) : ∃ tl', rest = .instr i :: tl' := by
  cases h with
  | zero => exact ⟨tl, he⟩
  | pos => simp only [List.cons_append, List.nil_append, List.cons.injEq, Lc.Stmt.instr.injEq] at he
           obtain ⟨rfl, -⟩ := he; simp [Cfg.isCall] at hi

/-- **What follows a full expression's code starts with a call** only
for an expression statement (its continuation). -/
theorem fullR_head {G rt X c k r n tail B} (h : FullRAt fl G rt X c k r n tail B) {i : Instr} {tl : List St}
    (he : tail = .instr i :: tl) (hi : Cfg.isCall i = true) : c = .discard ∧ LowKAt fl X k tail B := by
  cases h with
  | discard hk => exact ⟨rfl, hk⟩
  | ite hc =>
    obtain ⟨_, h⟩ := condR_head hc (by simpa only [List.append_assoc] using he) hi; cases h
  | whileCond _ hc =>
    obtain ⟨_, h⟩ := condR_head hc he hi; cases h
  | doCond _ _ hc =>
    obtain ⟨_, h⟩ := condR_head hc he hi; cases h
  | forCond _ hc =>
    obtain ⟨_, h⟩ := condR_head hc (by simpa only [List.append_assoc] using he) hi; cases h
  | forStep => cases he
  | ret | switchCond => cases he
  | init _ _ _ ho =>
    obtain ⟨_, h⟩ := offR_head ho (by simpa only [List.append_assoc] using he) hi
    simp only [List.cons_append, List.cons.injEq, Lc.Stmt.instr.injEq] at h
    obtain ⟨rfl, -⟩ := h; unfold initInstr at hi; split at hi <;> simp [Cfg.isCall] at hi

/-- **An expression statement's code has run, its continuation calls**:
C catches up and discards the value, and the `null` statement it reaches
matches the same target state; or C goes wrong. -/
theorem discard_handoff {am : Bool} {vo : Bool} {i dst f sig args K a' stk' m' e k a stk m P X n r n'} (hS : SettingAt ⟨fl, vo, false, am, mem⟩ ps us)
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E) (hV : X.vars = funcVars a.body)
    (hi : meas (.instr (.call dst f sig args)) K ≤ i) (hstk : StkRAt (exprMatchAt fl us) ps us fl stk stk')
    (hd : DstChain a'.fn stk') (hmem : MemEq m m') (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.expr e .discard k a stk m))
    (hm : MRAt X.E (a'.ctx us) a'.temps m fl e n [] r n')
    (hk : LowKAt fl X k (cfg (.instr (.call dst f sig args)) K).1 (kflat K).2) :
    SilentBad (C.openLTS (srcL ps) E) (.expr e .discard k a stk m, log) ∨
      HandoffAt fl (exprMatchAt fl us) ps us E i (.expr e .discard k a stk m, log)
        (.stmt (.instr (.call dst f sig args)) K a' stk' m') := by
  have hcu : CU (srcL ps) a (a'.ctx us) a'.temps e m r := by
    have hAt := hA.atomR hS.lower
    rw [← hX] at hAt
    exact hinv.cu hAt hm
  rcases CU.run (E := E) (K := fun x => x) IsCtx.id (c := .discard) (kk := k) (stk := stk) (log := log) hcu with
    ⟨v, fp, -, hs⟩ | hb
  · refine .inr ⟨(.stmt .null k a stk m, log), hs.trans (cstep_plusD .discardV).star, ?_, ⟨_, _, _, _, _, rfl⟩, ?_⟩
    · exact .stmt hA hX hV (.run (n := 0) .null hk (by simp [cfg, flatS]) hmem) hi hstk hd
    · simp [CMeas, cMeas]
  · exact .inl hb

/-- **`ExprFacts.call` for the expression match**, from the call-node
search. -/
theorem exprMatch_call_of {am : Bool} {vo : Bool} (hC : CallSearchAt fl am) {ps us} [Profiles ps] (hS : SettingAt ⟨fl, vo, false, am, mem⟩ ps us)
    {E log i dst f sig args K a' stk' m' e c k a stk m}
    (hms : MSAt (exprMatchAt fl us) ps us fl i (.stmt (.instr (.call dst f sig args)) K a' stk' m') (.expr e c k a stk m))
    (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.expr e c k a stk m)) :
    CallReadyAt ((srcL ps).enums a.unit) fl (exprMatchAt fl us) ps us E log dst f sig args K a' m' e c k a stk m ∨
      HandoffAt fl (exprMatchAt fl us) ps us E i (.expr e c k a stk m, log) (.stmt (.instr (.call dst f sig args)) K a' stk' m') := by
  have hcall : Cfg.isCall (.call dst f sig args) = true := rfl
  have hcode : (cfg (.instr (.call dst f sig args)) K).1 = .instr (.call dst f sig args) :: (kflat K).1 := rfl
  cases hms with
  | memExpr _ _ _ _ hm hW _ _ _ hcode =>
    exact (hm.not_call (hW.not_call _) (by rw [← List.append_assoc]; exact (congrArg Prod.fst hcode).symm)).elim
  | memLv _ _ _ _ hcf _ hm _ _ _ _ hcode => exact (memLv_not_call hcf hm hcode).elim
  | expr hA hX hV hc hi hstk hd =>
    rcases hc with ⟨hf, hmem⟩ | hmid | hiv
    · rcases hf with ⟨n, code₀, r, n', tail, hm, hc₀, hf⟩ | ⟨v, fp, t, rfl, -, hdec⟩ |
        ⟨v, fp, r, n, cc, cv, n₁, rfl, -, hcr, hcond, hf⟩
      · rw [hcode] at hc₀
        cases code₀ with
        | nil =>
          have he : tail = .instr (.call dst f sig args) :: (kflat K).1 := by simpa using hc₀.symm
          obtain ⟨rfl, hk⟩ := fullR_head hf he hcall
          rw [he, ← hcode] at hk
          rcases discard_handoff (E := E) (log := log) hS hA hX hV hi hstk hd hmem hinv hm hk with hb | hh
          · exact .inl (.inl hb)
          · exact .inr hh
        | cons x rest =>
          simp only [List.cons_append, List.cons.injEq] at hc₀
          obtain ⟨rfl, hK⟩ := hc₀
          exact .inl (hC hS hA hX hV hinv hmem hm hf hK)
      · exfalso
        generalize hT : (cfg (.instr (.call dst f sig args)) K).1 = tl at hdec
        generalize (cfg (.instr (.call dst f sig args)) K).2 = B at hdec
        rw [hcode] at hT
        cases t <;> cases hdec <;> simp at hT
      · exfalso
        generalize hT : cc ++ (cfg (.instr (.call dst f sig args)) K).1 = tl at hf
        generalize (cfg (.instr (.call dst f sig args)) K).2 = B at hf
        rw [hcode] at hT
        cases hf with
        | discard | forStep | ret | init | switchCond => simp [IsCond] at hcond
        | ite hc' | whileCond _ hc' | doCond _ _ hc' | forCond _ hc' =>
          obtain ⟨rfl, -⟩ := condR_detD hcr hc'
          try simp only [List.append_assoc] at hT
          have := List.append_cancel_left hT
          simp [testIte] at this
    · obtain ⟨_, _, h, hn⟩ := MidMAt.head hmid
      rw [hcode] at h
      simp only [List.cons.injEq, Lc.Stmt.instr.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp [Cfg.isCall] at hn
    · obtain ⟨_, _, h, hn⟩ := hiv.head
      rw [hcode] at h
      simp only [List.cons.injEq, Lc.Stmt.instr.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp [Cfg.isCall] at hn

end VerifiedCC.Proof.Lower
