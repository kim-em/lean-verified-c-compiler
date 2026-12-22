/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprOwn

/-!
# The own code of `va_start` and `va_end`

`StepPartsAt.va`, at either flag, as `va_headsAt`. The operand's code
has run (`VaHeadAt.start`, `VaHeadAt.end_`): C catches up on the operand
(`MRAt.catchUp`), to the pointer the lowered `vaStart` or `vaEnd` goes
through. The lowered step is C's `Red.vaStart` or `Red.vaEnd`: the same
`Mem.Resolve`, block and `WritableBytes` premises (and, for `va_end`, the
same started list), the same result memory, and for `va_start` the same
variadic frame, the lowered context's being the C activation's
(`AtomR.va`, from `ActRAt.va`). The IR is x86-64 only, so the target
condition of the C rules holds (`NodeEnv.T`). If the lowered instruction
has no step, neither has C's redex once its operand has caught up to a
pointer, and that redex is in the C semantics' coverage (`RedInSlice`:
the target's `va_list` is System V's): C goes wrong. The lowered
`vaStart` is also undefined on a volatile byte of the structure
(`IR.NoVolHit`, as a store), where C's redex is undefined
(`RedUB.volVa`, by `OrdAccess.va` and `NodeEnv.volAcc`). No `pendLift` alternative of
`Red` applies, the redex having no pending operand.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend

section
variable {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Typed.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

/-- The target has System V's `va_list`, so the varargs builtins' redexes
are in the C semantics' coverage (`RedInSlice`). -/
theorem vaList_sysv (h : L.target = Target.x86_64_linux) : L.target.vaList = .sysvX86_64 := by
  rw [h]; rfl

/-- **The start of `va_start`**: C catches up on the operand, then the
lowered `vaStart` is `Red.vaStart`. -/
-- vol := false: generalised by c-2a-iii-2 M3
theorem va_startHead {fl : Bool} {nm : String} {fe : Bool} {e : Ast.Expr} {ty : QualType} {k : C.RExpr}
    {n n₁ : Nat} {p : Expr .ptr} (henv : NodeEnv X G L a (.op (.builtin .vaStart ⟨[e]⟩ nm fe) ty [k]) m)
    (hg : GR L a (.op (.builtin .vaStart ⟨[e]⟩ nm fe) ty [k]))
    (ht : TRAt Y fl false (.op (.builtin .vaStart ⟨[e]⟩ nm fe) ty [k]))
    (h : MRAt X G ρ m fl k n [] (some ⟨.ptr, p⟩) n₁) :
    HeadOKAt L a X G ρ m fl (.op (.builtin .vaStart ⟨[e]⟩ nm fe) ty [k]) n (.instr (.vaStart p)) [] none n₁ := by
  have hA := henv.atom
  have hcu := MRAt.catchUp (m := m) hA h rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hb := MRAt.bounds h
  have hvl := vaList_sysv henv.T
  refine HeadOKAt.instr rfl (fun ρ' m' hi => ?_) (fun _ hr => by cases hr) hb.1 fun hst => ?_
  · cases hi with
    | vaStart hva hp hR hbk hw _ =>
      refine CUm.op1 hcu fun v fp hv => ?_
      obtain rfl := Option.some.inj (hv.1.symm.trans hp)
      exact CUm.red (.vaStart (hA.va.symm.trans hva) hR hbk hw hvl) (.inl rfl)
  · rcases hcu with ⟨v, fp, hs, hv⟩ | hw
    · -- An undefined redex (a volatile structure, `RedUB.volVa`) goes wrong;
      -- otherwise the store hits no volatile byte (`OrdAccess.va`).
      by_cases hu : C.RedUB ⟨L, a⟩ (.op (.builtin .vaStart ⟨[e]⟩ nm fe) ty [.val v fp]) m
      · exact ⟨fun x => x, _, m, IsCtx.id, hs.ctx (isCtx_one _ _), .inl (.inr hu)⟩
      refine ⟨fun x => x, _, m, IsCtx.id, hs.ctx (isCtx_one _ _), .inl (.inl ⟨inSlice1 rfl hvl, ?_⟩)⟩
      rintro ⟨r', m', hred⟩
      cases hred with
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | vaStart hva hR hbk hw _ =>
        exact hst ⟨_, _, .vaStart (hA.va.trans hva) hv.1 hR hbk hw
          ((henv.star (hs.ctx (isCtx_one _ _))).volAcc.here (.va rfl hR (inSlice1 rfl hvl)) hu)⟩
      | builtin h' => simp [C.bitBuiltin] at h'
      | fltBuiltin hf _ => simp [C.fltBuiltinOp] at hf
    · exact hw.ctx (isCtx_one _ _)

/-- **The start of `va_end`**: C catches up on the operand, then the
lowered `vaEnd` is `Red.vaEnd`. -/
-- vol := false: generalised by c-2a-iii-2 M3
theorem va_endHead {fl : Bool} {nm : String} {fe : Bool} {e : Ast.Expr} {ty : QualType} {k : C.RExpr}
    {n n₁ : Nat} {p : Expr .ptr} (henv : NodeEnv X G L a (.op (.builtin .vaEnd ⟨[e]⟩ nm fe) ty [k]) m)
    (hg : GR L a (.op (.builtin .vaEnd ⟨[e]⟩ nm fe) ty [k]))
    (ht : TRAt Y fl false (.op (.builtin .vaEnd ⟨[e]⟩ nm fe) ty [k]))
    (h : MRAt X G ρ m fl k n [] (some ⟨.ptr, p⟩) n₁) :
    HeadOKAt L a X G ρ m fl (.op (.builtin .vaEnd ⟨[e]⟩ nm fe) ty [k]) n (.instr (.vaEnd p)) [] none n₁ := by
  have hA := henv.atom
  have hcu := MRAt.catchUp (m := m) hA h rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hb := MRAt.bounds h
  have hvl := vaList_sysv henv.T
  refine HeadOKAt.instr rfl (fun ρ' m' hi => ?_) (fun _ hr => by cases hr) hb.1 fun hst => ?_
  · cases hi with
    | vaEnd hp hR hbk hw hl =>
      refine CUm.op1 hcu fun v fp hv => ?_
      obtain rfl := Option.some.inj (hv.1.symm.trans hp)
      exact CUm.red (.vaEnd hR hbk hw hl hvl) (.inl rfl)
  · rcases hcu with ⟨v, fp, hs, hv⟩ | hw
    · refine ⟨fun x => x, _, m, IsCtx.id, hs.ctx (isCtx_one _ _), .inl (.inl ⟨inSlice1 rfl hvl, ?_⟩)⟩
      rintro ⟨r', m', hred⟩
      cases hred with
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | vaEnd hR hbk hw hl _ => exact hst ⟨_, _, .vaEnd hv.1 hR hbk hw hl⟩
      | builtin h' => simp [C.bitBuiltin] at h'
      | fltBuiltin hf _ => simp [C.fltBuiltinOp] at hf
    · exact hw.ctx (isCtx_one _ _)

end

/-- **The own code of `va_start` and `va_end`**, at either flag. -/
theorem va_headsAt (fl : Bool) : HeadStepsAt fl (fun X G ρ m => VaHeadAt X G ρ m fl) := by
  intro L a X G Y ρ m k n s rest r n' henv hg ht hh
  generalize hc : s :: rest = code at hh
  cases hh with
  | start h =>
    simp only [List.cons.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact va_startHead henv hg ht h
  | end_ h =>
    simp only [List.cons.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact va_endHead henv hg ht h

end VerifiedCC.Proof.Lower
