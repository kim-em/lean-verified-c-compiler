/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprDecomp
import VerifiedCC.Proof.Lower.MemMatch

/-!
# The decomposition of a call returned in memory

`kids_decomp`: the code still to run for the callee and the
arguments of an unfolded call (`MemMRAt.op`), when there is some, is
that of a head in one of them (`DecompAt`), as for a scalar call
(`dec_call`): C may first evaluate operands with no code, then the head
runs. The call node itself is no head here (its own code is the
`callMem`, after this code), so the typing facts are asked of the
operands only (`MemRAt.callOp`), not of the node, which `TRAt` refuses.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend

section
variable {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Typed.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {vo : Bool}
-- atom: at `am := false` until A5-4b (the atomic decomposition, `ham`)
variable {am : Bool} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) (ham : am = false)
include hA hE ham

/-- **The head of the operands of a call**, with typed operands, for any
match `Q` of the node that the operands' matches give. -/
theorem kids_decomp {fl : Bool} {nd ty kf ks n cc callee n₁ ca vs n₂} {rest : List St}
    {Q : Cfg.Temps → C.Mem → C.RExpr → List St → Prop}
    (hcal : MCalleeAt X G ρ m fl kf n cc callee n₁) (hargs : MArgsAt X G ρ m fl ks n₁ ca vs n₂)
    (hq : cc = [] ∨ ∀ k ∈ ks, IsSrc k) (hne : cc ++ ca ≠ [])
    (hmk : ∀ ρ' m' kf' ks' cc' ca', MCalleeAt X G ρ' m' fl kf' n cc' callee n₁ → MArgsAt X G ρ' m' fl ks' n₁ ca' vs n₂ →
      (cc' = [] ∨ ∀ k ∈ ks', IsSrc k) → Q ρ' m' (.op nd ty (kf' :: ks')) (cc' ++ ca' ++ rest))
    (hg : ∀ k ∈ kf :: ks, GR L a k) (ht : ∀ k ∈ kf :: ks, TRAt Y ⟨fl, vo, false, am, true⟩ k) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, true⟩ (.op nd ty (kf :: ks)) n (cc ++ ca ++ rest) Q := by
  by_cases h0 : cc = []
  · subst h0
    have h1 : ca ≠ [] := by simpa using hne
    have d := MArgsAt.decomp hA hE ham hargs (nd := nd) (ty := ty) (pre := [kf])
      (Q := fun ρ' m' e c => Q ρ' m' e (c ++ rest)) h1
      (fun k hk => hg k (by simp [hk])) (fun k hk => ht k (by simp [hk])) fun ρ' m' ks' c h ag => by
        simpa using hmk ρ' m' kf ks' [] c (MCalleeAt.done hcal ag) h (.inl rfl)
    have := DecompAt.lift IsCtx.id (MCalleeAt.bounds hcal).1 d (rest := rest) (Q := Q)
      fun _ _ _ _ hp _ => hp
    simpa using this
  · have hsrc := hq.resolve_left h0
    have hK : IsCtx (fun x => C.RExpr.op nd ty (x :: ks)) := by simpa using isCtx_mid nd ty [] ks
    have := DecompAt.lift hK (Nat.le_refl _)
      (MCalleeAt.decomp hA hE ham hcal h0 (hg kf (by simp)) (ht kf (by simp))) (rest := ca ++ rest)
      (Q := Q) fun ρ' m' e c h _ => by
        simpa using hmk ρ' m' e ks c ca h (hargs.src_any hsrc) (.inr hsrc)
    simpa using this

end

end VerifiedCC.Proof.Lower
