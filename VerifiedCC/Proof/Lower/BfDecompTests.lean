/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprDecomp

/-!
# The catch-up and the decomposition at `bf := true`

Bit-fields, PR BF-4b-ii: `LowRAt.catchUp`, `MRAt.catchUp`,
`LowRAt.decomp` and `MRAt.decomp` apply to typing facts at `bf := true`,
where `Typed` types the bit-field accesses (a regression that pins any of
them back to `bf := false` fails here); a bit-field access whose
designator's code has run is its own head (`OwnAt.bfload`), and the match
of an access has no typing at `bf := false` (`not_tr_bfKid`).
-/

namespace VerifiedCC.Proof.Lower.BfDecompTests

open LeanCFrontend VerifiedCC.IR VerifiedCC.Frontend VerifiedCC.Compile.Lower VerifiedCC.Proof.Lower
open VerifiedCC.Proof.Progress

variable {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Typed.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

example {F : Progress.Flags} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) {e n code r n'}
    (h : LowRAt X F.fl e n code r n') (hc : code = []) (hg : GE L a e) (ht : SrcTAt Y F e true) :
    CU L a G ρ (.src e) m r :=
  LowRAt.catchUp hA hE h hc hg ht

example {F : Progress.Flags} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) {k n code r n'}
    (h : MRAt X G ρ m F.fl k n code r n') (hc : code = []) (hg : GR L a k) (ht : TRAt Y F k true) :
    CU L a G ρ k m r :=
  MRAt.catchUp hA hE h hc hg ht

example {fl vo am : Bool} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) {e n code r n'}
    (h : LowRAt X fl e n code r n') (hc : code ≠ []) (hg : GE L a e) (ht : SrcTAt Y ⟨fl, vo, false, am⟩ e true) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am⟩ (.src e) n code (MRPAt X G fl n r n') true :=
  LowRAt.decomp hA hE h hc hg ht

example {fl vo am : Bool} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) {k n code r n'}
    (h : MRAt X G ρ m fl k n code r n') (hc : code ≠ []) (hg : GR L a k) (ht : TRAt Y ⟨fl, vo, false, am⟩ k true) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am⟩ k n code (MRPAt X G fl n r n') true :=
  MRAt.decomp hA hE h hc hg ht

/-- A bit-field load whose designator's code has run is its own head. -/
example {fl vo am : Bool} {e cf fe rp ty x c' i bty k n p n₁ bo sz w s}
    (hl : MLAt X G ρ m fl k n [] p n₁) (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bo, sz, w, s))
    (hg : GR L a (.op (.conv .lvalue e cf fe rp) ty [.op (.bitField x c' i) bty [k]]))
    (ht : TRAt Y ⟨fl, vo, false, am⟩ (.op (.conv .lvalue e cf fe rp) ty [.op (.bitField x c' i) bty [k]]) true) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am⟩ (.op (.conv .lvalue e cf fe rp) ty [.op (.bitField x c' i) bty [k]]) n
      [.instr (.bfload (⟨n₁⟩ : Temp (.int w s)) p bo sz)] (MRPAt X G fl n (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1)) true := by
  simpa using dec_bfload (Y := Y) (vo := vo) (am := am) (bf := true) hl hb (fun h => absurd rfl h) hg ht

/-- The match of a bit-field access has no typing at `bf := false`. -/
example {fl vo am : Bool} {e cf fe rp ty x c' i bty k}
    (ht : TRAt Y ⟨fl, vo, false, am⟩ (.op (.conv .lvalue e cf fe rp) ty [.op (.bitField x c' i) bty [k]])) : False :=
  not_tr_bfKid ht

end VerifiedCC.Proof.Lower.BfDecompTests
