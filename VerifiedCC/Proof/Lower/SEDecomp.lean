/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprDecomp
import VerifiedCC.Proof.Lower.SEStep

/-!
# The decomposition of the postlude of a statement expression

The postlude state of a statement expression at statement position
(`SEPost`) is not typed as a source expression (its statement expression
is no `Typed` node), so `MRAt.decomp` does not apply to it. Its lowered
code is at most that of its `.void` value, whose decomposition does not
need the node's typing (`sePost_decomp`).

Owner: gnu-ext.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend

section
variable {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Typed.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {vo : Bool}
-- atom: generalised by A5-4b (`ham`, as `MRAt.decomp`)
variable {am : Bool} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) (ham : am = false)
include hA hE ham

theorem sePost_decomp {fl e n code r n'} (hp : SEPost e) (hm : MRAt X G ρ m fl e n code r n') (hc : code ≠ []) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am⟩ e n code (MRPAt X G fl n r n') := by
  cases hp with
  | conv =>
    cases hm
    all_goals try simp_all
    rename_i h
    exact dec_pass (isCtx_one _ _) (Nat.le_refl _) hc (fun h0 => MRAt.decomp (am := false) hA hE rfl h h0 .val .val)
      fun _ _ _ _ h _ => .toVoid h
  | comma =>
    cases hm
    all_goals try simp_all
    rename_i hn hb
    exact (DecompAt.lift (IsCtx.seqd _ _ _) hn (MRAt.decomp (am := false) hA hE rfl hb hc .val .val) (rest := [])
      fun _ _ _ _ h _ => by simpa using MRAt.commaRight hn h).code (by simp)

end

end VerifiedCC.Proof.Lower
