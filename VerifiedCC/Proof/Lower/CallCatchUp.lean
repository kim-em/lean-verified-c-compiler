/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprCall
import VerifiedCC.Proof.Lower.ExprDecomp

/-!
# A call head, and C catching up on its operands

* `OwnAt.callHead`: the only head (`OwnAt`) whose own code starts with a
  call instruction is a call node whose operands' code has all run.
* `MCalleeAt.catchUp`, `MArgsAt.catchUp`: C evaluates the call's code-less
  operands, in memory it leaves unchanged, to the values of the lowered
  callee and arguments (or goes wrong); the operands then match as
  values (`MCalleeAt.val`, `MRAt.val`).
* `abiTyR_of_valOk`: an argument of a slice type, lowered to its
  type, has that type at the ABI boundary.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend
variable {bf : Bool}

section
variable {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Typed.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {fl : Bool}

/-- The code of an overflow-checking builtin starts with a `set` or its store. -/
theorem setsFrom_append_head {n : Nat} {es : List AExpr} {st : St} {tail : List St} {i : Instr} {tl : List St}
    (h : Overflow.setsFrom n es ++ [st] ++ tail = .instr i :: tl) : Cfg.isCall i = false ∨ st = .instr i := by
  cases es with
  | nil => simp only [Overflow.setsFrom, List.nil_append, List.singleton_append, List.cons.injEq] at h; exact .inr h.1
  | cons e es =>
    obtain ⟨t, e⟩ := e
    simp only [Overflow.setsFrom, List.cons_append, List.cons.injEq, Lc.Stmt.instr.injEq] at h
    obtain ⟨rfl, -⟩ := h; exact .inl rfl

/-- **The head whose own code starts with a call is a call node.** -/
theorem OwnAt.callHead {h n₀ c₀ r₀ n₀'} (ho : OwnAt X G ρ m fl h n₀ c₀ r₀ n₀') {tail : List St} {i : Instr}
    {tl : List St} (he : c₀ ++ tail = .instr i :: tl) (hi : Cfg.isCall i = true) :
    ∃ fn args fty gen ty kf ks callee n₁ vs n₂ sig dst, h = .op (.call fn args fty gen) ty (kf :: ks) ∧
      i = .call dst callee { sig with vaTys := vaTysOf fty args, va := vaCallOf fty } vs ∧ c₀ = [.instr i] ∧ MCalleeAt X G ρ m fl kf n₀ [] callee n₁ ∧
      MArgsAt X G ρ m fl ks n₁ [] vs n₂ ∧ sigOf? X.P.enums X.T (Frontend.Slice.callType fty args) fl = some sig ∧ CallRes sig dst n₂ r₀ n₀' ∧
      ArgsTy X.P.enums fl args.toList vs ∧ CalleeOf X fn callee := by
  cases ho
  case call =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq, Lc.Stmt.instr.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩
  case cond hc =>
    exfalso
    cases hc
    all_goals first
      | (obtain ⟨_, h⟩ := condR_head ‹CondRAt fl _ _ _ _ _› (by simpa only [List.append_assoc] using he) hi
         simp at h)
      | simp at he
  case ptrConv hp =>
    exfalso
    cases hp
    case neg =>
      simp at he; obtain ⟨rfl, -⟩ := he; simp [Cfg.isCall] at hi
    case conv =>
      cases ‹PtrAddR _ _ _ _ _ _ _ _› <;> simp at he <;> obtain ⟨rfl, -⟩ := he <;> simp [Cfg.isCall] at hi
  case ovf hp =>
    exfalso
    cases hp <;>
    · rcases setsFrom_append_head (by simpa only [Overflow.code] using he) with h | h
      · rw [h] at hi; cases hi
      · cases h; simp [Cfg.isCall] at hi
  case copy hp =>
    exfalso
    cases hp <;> simp at he <;> obtain ⟨rfl, -⟩ := he <;> simp [Cfg.isCall] at hi
  case va hp =>
    exfalso
    cases hp <;> simp at he <;> obtain ⟨rfl, -⟩ := he <;> simp [Cfg.isCall] at hi
  case logRight =>
    exfalso
    cases ‹TruthRAt _ _ _ _› <;> simp at he <;> obtain ⟨rfl, -⟩ := he <;> simp [Cfg.isCall] at hi
  case logNot =>
    exfalso
    obtain ⟨_, h⟩ := condR_head ‹CondRAt fl _ _ _ _ _› (by simpa only [List.append_assoc] using he) hi
    simp at h
    obtain ⟨rfl, -⟩ := h; simp [Cfg.isCall] at hi
  case toBool =>
    exfalso
    obtain ⟨_, h⟩ := condR_head ‹CondRAt fl _ _ _ _ _› (by simpa only [List.append_assoc] using he) hi
    simp at h
    obtain ⟨rfl, -⟩ := h; simp [Cfg.isCall] at hi
  case fltConv =>
    exfalso
    cases ‹FltConvR _ _ _ _› <;> simp at he <;> obtain ⟨rfl, -⟩ := he <;> simp [Cfg.isCall] at hi
  case valSets =>
    exfalso
    cases ‹SetsTo _ _ _ _ _ _› <;> simp at he <;> obtain ⟨rfl, -⟩ := he <;> simp [Cfg.isCall] at hi
  all_goals
    exfalso
    first
      | (simp at he; done)
      | (simp at he
         obtain ⟨rfl, -⟩ := he; simp [Cfg.isCall] at hi)

/-- **C catches up on a code-less callee**, to its lowered value. -/
theorem MCalleeAt.catchUp {am mem : Bool} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) {m₀ : C.Mem} {fl : Bool} {vo : Bool} {kf n callee n₁}
    (h : MCalleeAt X G ρ m₀ fl kf n [] callee n₁) (hg : GRAt L a bf kf) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ kf bf) :
    (∃ v fp, RStar L a kf m (.val v fp) m ∧ Cfg.calleeVal instrSem G ρ callee = some v) ∨ Wrongs L a kf m := by
  cases h with
  | val hv _ _ => exact .inl ⟨_, _, .refl, hv⟩
  | indirect h =>
    rcases MRAt.catchUp hA hE h rfl hg ht with ⟨v, fp, hs, hv⟩ | hw
    · exact .inl ⟨v, fp, hs, hv.1⟩
    · exact .inr hw
  | src h =>
    cases h with
    | indirect _ h =>
      rcases LowRAt.catchUp hA hE h rfl (gr_src hg) (tr_src ht) with ⟨v, fp, hs, hv⟩ | hw
      · exact .inl ⟨v, fp, hs, hv.1⟩
      · exact .inr hw
    | @direct _ fn f _ ln hd hl =>
      obtain ⟨ty₁, c₁, l₁, cf, fe, rp, ty, c, l, rfl⟩ := directOf_some hd
      have hk : C.kidsOf (.conv .functionDecay (.mk (.var (.global f)) ty₁ c₁ l₁) cf fe rp) =
          some [.mk (.var (.global f)) ty₁ c₁ l₁] := rfl
      obtain ⟨-, hes, -⟩ := ge_node (gr_src hg) hk
      have hgv := hes (.mk (.var (.global f)) ty₁ c₁ l₁) (by simp)
      cases hgv with
      | node hk' => simp [C.kidsOf] at hk'
      | vm hk' => simp [C.vmKids] at hk'
      | globalVar hb =>
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hb
        refine .inl ⟨_, _, (RStar.single (RStep.red (C.Red.unfold hk))).trans
          ((RStar.single (RStep.red (C.Red.globalVar hb))).ctx (isCtx_one _ _) |>.trans
            (RStar.single (RStep.red C.Red.funDecay))), ?_⟩
        simp [Cfg.calleeVal, hA.sym _ _ hl, hb]

/-- **C catches up on code-less arguments**, left to right, to their
lowered values; they then match as values. -/
theorem MArgsAt.catchUp {bf : Bool} {am mem : Bool} {vo : Bool} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) {m₀ : C.Mem} :
    ∀ {fl ks n code vs n'}, MArgsAt X G ρ m₀ fl ks n code vs n' → code = [] → (∀ k ∈ ks, GRAt L a bf k) →
      (∀ k ∈ ks, TRAt Y ⟨fl, vo, false, am, mem⟩ k bf) →
      ∀ (nd : ExprNode) (ty : QualType) (pre : List C.RExpr),
      Wrongs L a (.op nd ty (pre ++ ks)) m ∨
        ∃ ks' ws fps, RStar L a (.op nd ty (pre ++ ks)) m (.op nd ty (pre ++ ks')) m ∧
          C.valsOf ks' = some (ws, fps) ∧ Pw (fun (v : AExpr) w => ValR G ρ w (some v)) vs ws ∧
          ∀ ρ' m', AgreeBelow n' ρ ρ' → MArgsAt X G ρ' m' fl ks' n [] vs n'
  | _, _, _, _, _, _, .nil, _, _, _, _, _, _ => .inr ⟨[], [], [], .refl, rfl, .nil, fun _ _ _ => .nil⟩
  | _, _, _, _, _, _, .cons (k := k) (ks := ks) h hs _, hc, hg, ht, nd, ty, pre => by
    obtain ⟨h1, h2⟩ := nil_of_append_nil hc
    subst h1
    obtain ⟨hn, -, hrb⟩ := MRAt.bounds h
    have hn' := (MArgsAt.bounds hs).1
    have hK := isCtx_mid nd ty pre ks
    rcases MRAt.catchUp hA hE h rfl (hg k (by simp)) (ht k (by simp)) (m := m) with ⟨w, fp, hsw, hw⟩ | hw
    · rcases MArgsAt.catchUp hA hE hs h2 (fun k hk => hg k (by simp [hk])) (fun k hk => ht k (by simp [hk])) nd ty
        (pre ++ [.val w fp]) with hw' | ⟨ks', ws, fps, hs', hv, hp, hm⟩
      · exact .inl (Wrongs.pre (hsw.ctx hK) (by simpa using hw'))
      · refine .inr ⟨.val w fp :: ks', w :: ws, fp :: fps, (hsw.ctx hK).trans (by simpa using hs'),
          by simp [C.valsOf, hv], .cons hw hp, fun ρ' m' ha => ?_⟩
        exact .cons (.val (hw.agree (ha.mono hn') hrb) hrb hn) (hm ρ' m' ha) (.inl rfl)
    · exact .inl (hw.ctx hK)

end

end VerifiedCC.Proof.Lower
