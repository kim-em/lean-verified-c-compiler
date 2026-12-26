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
them back to `bf := false` fails here); the accesses' heads and
mid-states have the lowering's code, results and temporaries (`OwnAt`
and `MRAt` fixtures); a bit-field designator is typed at `bf := true`; and the match of an access has no typing at
`bf := false` (`not_tr_bfKid`). The decomposition's bit-field cases are
reached only once `GR` admits bit-field nodes (BF-4b-ii-b), whose tests
exercise them at `bf := true`.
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

example {F : Progress.Flags} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) {e n code p n'}
    (h : LowLAt X F.fl e n code p n') (hc : code = []) (hg : GE L a e) (ht : SrcTAt Y F e true) :
    CUL L a G ρ (.src e) m p :=
  LowLAt.catchUp hA hE h hc hg ht

example {F : Progress.Flags} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) {k n code p n'}
    (h : MLAt X G ρ m F.fl k n code p n') (hc : code = []) (hg : GR L a k) (ht : TRAt Y F k true) :
    CUL L a G ρ k m p :=
  MLAt.catchUp hA hE h hc hg ht

example {fl vo am mem : Bool} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) {e n code r n'}
    (h : LowRAt X fl e n code r n') (hc : code ≠ []) (hg : GE L a e) (ht : SrcTAt Y ⟨fl, vo, false, am, mem⟩ e true) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.src e) n code (MRPAt X G fl n r n') true :=
  LowRAt.decomp hA hE h hc hg ht

example {fl vo am mem : Bool} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) {k n code r n'}
    (h : MRAt X G ρ m fl k n code r n') (hc : code ≠ []) (hg : GR L a k) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ k true) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ k n code (MRPAt X G fl n r n') true :=
  MRAt.decomp hA hE h hc hg ht

/-! The bit-field accesses' heads (`OwnAt`) and mid-states (`MRAt`), by
their shapes: the code, result and next temporary each pins (as
`LowRAt.bfload` ..). The
decomposition reaching these heads at `bf := true` is exercised in
BF-4b-ii-b, once `GR` admits bit-field nodes (`NodeOK` has none yet). -/

/-- A bit-field load whose designator's code has run: its one `bfload`,
into the next temporary. -/
example {fl : Bool} {cf fe rp ty x c' i bty c₀ l₀ k n p n₁ bo sz w s}
    (hl : MLAt X G ρ m fl k n [] p n₁) (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bo, sz, w, s)) :
    MRAt X G ρ m fl (.op (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty [.op (.bitField x c' i) bty [k]]) n
      [.instr (.bfload (⟨n₁⟩ : Temp (.int w s)) p bo sz)] (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1) :=
  by simpa using MRAt.bfload (ty := ty) (cf := cf) (fe := fe) (rp := rp) (c₀ := c₀) (l₀ := l₀) hl hb

/-- A store to a bit-field, the designator's code pending: its code,
the right operand's, the store and the read-back into `n₂`. -/
example {fl : Bool} {rv ty x c' i bty c₀ l₀ kl kr n cl p n₁ cr n₂ bo sz w s} {v : Expr (.int w s)}
    (hl : MLAt X G ρ m fl kl n cl p n₁) (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bo, sz, w, s))
    (hr : MRAt X G ρ m fl kr n₁ cr (some ⟨.int w s, v⟩) n₂) (hq : Seq2 cl kr) :
    MRAt X G ρ m fl (.op (.assign (.mk (.bitField x c' i) bty c₀ l₀) rv) ty [.op (.bitField x c' i) bty [kl], kr]) n
      (cl ++ cr ++ [.instr (.bfstore p v bo sz false), .instr (.bfload (⟨n₂⟩ : Temp (.int w s)) p bo sz)])
      (some ⟨.int w s, .temp ⟨n₂⟩⟩) (n₂ + 1) :=
  .bfassign hl hb hr hq

/-- A compound assignment to a bit-field whose operands' code has run:
the result is the read-back `n₂ + 4`, the next temporary `n₂ + 5`. -/
example {fl : Bool} {op k rv ct tc fc fe ty x c' i bty c₀ l₀ kl kr n p n₁ vr n₂ bo sz w s wc sc er}
    (hl : MLAt X G ρ m fl kl n [] p n₁) (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bo, sz, w, s))
    (hr : MRAt X G ρ m fl kr n₁ [] (some vr) n₂) (h₂ : styOf? X.P.enums X.T ct.ty fl = some (.int wc sc))
    (hk : KindR k (.int wc sc)) (har : ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩) :
    OwnAt X G ρ m fl (.op (.compoundAssign op k (.mk (.bitField x c' i) bty c₀ l₀) rv ct tc fc fe) ty
        [.op (.bitField x c' i) bty [kl], kr]) n
      [.instr (.bfload (⟨n₂⟩ : Temp (.int w s)) p bo sz),
        .instr (.set (⟨n₂ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₂⟩ : Temp (.int w s))))),
        .instr (.set (⟨n₂ + 2⟩ : Temp (.int wc sc)) er),
        .instr (.set (⟨n₂ + 3⟩ : Temp (.int w s)) (.conv (.temp (⟨n₂ + 2⟩ : Temp (.int wc sc))))),
        .instr (.bfstore p (.temp (⟨n₂ + 3⟩ : Temp (.int w s))) bo sz false),
        .instr (.bfload (⟨n₂ + 4⟩ : Temp (.int w s)) p bo sz)]
      (some ⟨.int w s, .temp ⟨n₂ + 4⟩⟩) (n₂ + 5) :=
  .bfcompound hl hb hr h₂ hk har

/-- Prefix `++` of a bit-field: load, convert, add one, convert back,
store, read back; the result is the read-back `n₁ + 4`. -/
example {fl : Bool} {k ct fe ty x c' i bty c₀ l₀ kl n p n₁ bo sz w s wc sc}
    (hl : MLAt X G ρ m fl kl n [] p n₁) (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bo, sz, w, s))
    (h₂ : styOf? X.P.enums X.T ct.ty fl = some (.int wc sc)) (hk : KindR k (.int wc sc)) :
    OwnAt X G ρ m fl (.op (.incDec true true (.mk (.bitField x c' i) bty c₀ l₀) k ct fe) ty [.op (.bitField x c' i) bty [kl]]) n
      [.instr (.bfload (⟨n₁⟩ : Temp (.int w s)) p bo sz),
        .instr (.set (⟨n₁ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₁⟩ : Temp (.int w s))))),
        .instr (.set (⟨n₁ + 2⟩ : Temp (.int wc sc)) (.bin .add (.temp ⟨n₁ + 1⟩) (constOf wc sc 1))),
        .instr (.set (⟨n₁ + 3⟩ : Temp (.int w s)) (.conv (.temp (⟨n₁ + 2⟩ : Temp (.int wc sc))))),
        .instr (.bfstore p (.temp (⟨n₁ + 3⟩ : Temp (.int w s))) bo sz false),
        .instr (.bfload (⟨n₁ + 4⟩ : Temp (.int w s)) p bo sz)]
      (some ⟨.int w s, .temp ⟨n₁ + 4⟩⟩) (n₁ + 5) := by
  simpa using OwnAt.bfincDec (pre := true) (inc := true) hl hb h₂ hk

/-- Postfix `++` of a bit-field: the same six statements (the store of
the incremented value), the result the first load `n₁`. -/
example {fl : Bool} {k ct fe ty x c' i bty c₀ l₀ kl n p n₁ bo sz w s wc sc}
    (hl : MLAt X G ρ m fl kl n [] p n₁) (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bo, sz, w, s))
    (h₂ : styOf? X.P.enums X.T ct.ty fl = some (.int wc sc)) (hk : KindR k (.int wc sc)) :
    OwnAt X G ρ m fl (.op (.incDec false true (.mk (.bitField x c' i) bty c₀ l₀) k ct fe) ty [.op (.bitField x c' i) bty [kl]]) n
      [.instr (.bfload (⟨n₁⟩ : Temp (.int w s)) p bo sz),
        .instr (.set (⟨n₁ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₁⟩ : Temp (.int w s))))),
        .instr (.set (⟨n₁ + 2⟩ : Temp (.int wc sc)) (.bin .add (.temp ⟨n₁ + 1⟩) (constOf wc sc 1))),
        .instr (.set (⟨n₁ + 3⟩ : Temp (.int w s)) (.conv (.temp (⟨n₁ + 2⟩ : Temp (.int wc sc))))),
        .instr (.bfstore p (.temp (⟨n₁ + 3⟩ : Temp (.int w s))) bo sz false),
        .instr (.bfload (⟨n₁ + 4⟩ : Temp (.int w s)) p bo sz)]
      (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 5) := by
  simpa using OwnAt.bfincDec (pre := false) (inc := true) hl hb h₂ hk

/-- `++` with the designator's code pending: that code comes first. -/
example {fl pre : Bool} {k ct fe ty x c' i bty c₀ l₀ kl n cl p n₁ bo sz w s wc sc}
    (hl : MLAt X G ρ m fl kl n cl p n₁) (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bo, sz, w, s))
    (h₂ : styOf? X.P.enums X.T ct.ty fl = some (.int wc sc)) (hk : KindR k (.int wc sc)) :
    MRAt X G ρ m fl (.op (.incDec pre true (.mk (.bitField x c' i) bty c₀ l₀) k ct fe) ty [.op (.bitField x c' i) bty [kl]]) n
      (cl ++ [.instr (.bfload (⟨n₁⟩ : Temp (.int w s)) p bo sz),
        .instr (.set (⟨n₁ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₁⟩ : Temp (.int w s))))),
        .instr (.set (⟨n₁ + 2⟩ : Temp (.int wc sc)) (.bin .add (.temp ⟨n₁ + 1⟩) (constOf wc sc 1))),
        .instr (.set (⟨n₁ + 3⟩ : Temp (.int w s)) (.conv (.temp (⟨n₁ + 2⟩ : Temp (.int wc sc))))),
        .instr (.bfstore p (.temp (⟨n₁ + 3⟩ : Temp (.int w s))) bo sz false),
        .instr (.bfload (⟨n₁ + 4⟩ : Temp (.int w s)) p bo sz)])
      (some (if pre then ⟨.int w s, .temp ⟨n₁ + 4⟩⟩ else ⟨.int w s, .temp ⟨n₁⟩⟩)) (n₁ + 5) := by
  simpa using MRAt.bfincDec (pre := pre) (inc := true) hl hb h₂ hk

/-- A bit-field load whose designator's code has run, as a head: its one
`bfload` into `n₁`, the next temporary `n₁ + 1`. -/
example {fl : Bool} {cf fe rp ty x c' i bty c₀ l₀ k n p n₁ bo sz w s}
    (hl : MLAt X G ρ m fl k n [] p n₁) (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bo, sz, w, s)) :
    OwnAt X G ρ m fl (.op (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty [.op (.bitField x c' i) bty [k]]) n
      [.instr (.bfload (⟨n₁⟩ : Temp (.int w s)) p bo sz)] (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1) :=
  .bfload hl hb

/-- A store to a bit-field whose operands' code has run, as a head: the
store of the right operand's value `v`, then the read-back into `n₂`,
which is the result (not `v`). -/
example {fl : Bool} {rv ty x c' i bty c₀ l₀ kl kr n p n₁ n₂ bo sz w s} {v : Expr (.int w s)}
    (hl : MLAt X G ρ m fl kl n [] p n₁) (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bo, sz, w, s))
    (hr : MRAt X G ρ m fl kr n₁ [] (some ⟨.int w s, v⟩) n₂) :
    OwnAt X G ρ m fl (.op (.assign (.mk (.bitField x c' i) bty c₀ l₀) rv) ty [.op (.bitField x c' i) bty [kl], kr]) n
      [.instr (.bfstore p v bo sz false), .instr (.bfload (⟨n₂⟩ : Temp (.int w s)) p bo sz)]
      (some ⟨.int w s, .temp ⟨n₂⟩⟩) (n₂ + 1) :=
  .bfassign hl hb hr

/-- A compound assignment to a bit-field with its operands' code
pending: the designator's code, then the right operand's, then the six
statements. -/
example {fl : Bool} {op k rv ct tc fc fe ty x c' i bty c₀ l₀ kl kr n cl p n₁ cr vr n₂ bo sz w s wc sc er}
    (hl : MLAt X G ρ m fl kl n cl p n₁) (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bo, sz, w, s))
    (hr : MRAt X G ρ m fl kr n₁ cr (some vr) n₂) (hq : Seq2 cl kr) (h₂ : styOf? X.P.enums X.T ct.ty fl = some (.int wc sc))
    (hk : KindR k (.int wc sc)) (har : ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩) :
    MRAt X G ρ m fl (.op (.compoundAssign op k (.mk (.bitField x c' i) bty c₀ l₀) rv ct tc fc fe) ty [.op (.bitField x c' i) bty [kl], kr]) n
      (cl ++ cr ++ [.instr (.bfload (⟨n₂⟩ : Temp (.int w s)) p bo sz),
        .instr (.set (⟨n₂ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₂⟩ : Temp (.int w s))))),
        .instr (.set (⟨n₂ + 2⟩ : Temp (.int wc sc)) er),
        .instr (.set (⟨n₂ + 3⟩ : Temp (.int w s)) (.conv (.temp (⟨n₂ + 2⟩ : Temp (.int wc sc))))),
        .instr (.bfstore p (.temp (⟨n₂ + 3⟩ : Temp (.int w s))) bo sz false),
        .instr (.bfload (⟨n₂ + 4⟩ : Temp (.int w s)) p bo sz)])
      (some ⟨.int w s, .temp ⟨n₂ + 4⟩⟩) (n₂ + 5) :=
  .bfcompound hl hb hr hq h₂ hk har

/-- A bit-field designator typed by `Typed.bfLvalue` is typed at
`bf := true`, and so is it unfolded (`SrcTAt`'s fifth case). -/
example {fl vo am mem : Bool} {x c' i bty c₀ l₀}
    (h : Typed.bfLvalue Y (.mk (.bitField x c' i) bty c₀ l₀) fl false vo am = true) :
    TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.bitField x c' i) bty [.src x]) true :=
  tr_unfoldBf (srcT_lv (.inr h))

/-- The match of a bit-field access has no typing at `bf := false`
(a negative test: its premise is meant to be unsatisfiable). -/
example {fl vo am mem : Bool} {e cf fe rp ty x c' i bty k}
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.conv .lvalue e cf fe rp) ty [.op (.bitField x c' i) bty [k]])) : False :=
  not_tr_bfKid ht

end VerifiedCC.Proof.Lower.BfDecompTests
