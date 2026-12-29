/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprDecomp
import VerifiedCC.Proof.Progress.BfProgressTests

/-!
# The catch-up and the decomposition at `bf := true`

Bit-fields, PR BF-4b-ii: `LowRAt.catchUp`, `MRAt.catchUp`,
`LowRAt.decomp` and `MRAt.decomp` apply to typing facts at `bf := true`,
where `Typed` types the bit-field accesses (a regression that pins any of
them back to `bf := false` fails here); the accesses' heads and
mid-states have the lowering's code, results and temporaries (`OwnAt`
and `MRAt` fixtures); a bit-field designator is typed at `bf := true`; and the match of an access has no typing at
`bf := false` (`not_tr_bfKid`).

BF-4b-ii-b-2: the catch-up and the decomposition take the expression
invariant at the same `bf` as the typing (`GEAt`, `GRAt`). The catch-up
applies to code-free operands at that index; the four accesses always
have code, so its bit-field cases are still dismissed. The
decomposition's bit-field cases are reached at `bf := true`: the
examples below apply `LowRAt.decomp` (from source) and `MRAt.decomp`
(generic over the operands' code, which may be empty) to each access, concluding `DecompAt` with the
access's code, result and next temporary, over generic premises; the
`OwnAt` fixtures pin the heads themselves. The invariant these cases
ask holds of the fixtures of `VerifiedCC.Proof.Progress.BfProgressTests`
(the load of `s.a`, unfolded by `gr_unfoldBf`), and fails of the
unfolded load at `bf := false`. A concrete decomposition (a lowered
fixture with an operand's code pending, and the head it selects) is
left to BF-4b-iii.
-/

namespace VerifiedCC.Proof.Lower.BfDecompTests

open LeanCFrontend VerifiedCC.IR VerifiedCC.Frontend VerifiedCC.Compile.Lower VerifiedCC.Proof.Lower
open VerifiedCC.Proof.Progress

variable {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Typed.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

example {F : Progress.Flags} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) {e n code r n'}
    (h : LowRAt X F.fl e n code r n') (hc : code = []) (hg : GEAt L a true e) (ht : SrcTAt Y F e true) :
    CU L a G ρ (.src e) m r :=
  LowRAt.catchUp hA hE h hc hg ht

example {F : Progress.Flags} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) {k n code r n'}
    (h : MRAt X G ρ m F.fl k n code r n') (hc : code = []) (hg : GRAt L a true k) (ht : TRAt Y F k true) :
    CU L a G ρ k m r :=
  MRAt.catchUp hA hE h hc hg ht

example {F : Progress.Flags} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) {e n code p n'}
    (h : LowLAt X F.fl e n code p n') (hc : code = []) (hg : GEAt L a true e) (ht : SrcTAt Y F e true) :
    CUL L a G ρ (.src e) m p :=
  LowLAt.catchUp hA hE h hc hg ht

example {F : Progress.Flags} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) {k n code p n'}
    (h : MLAt X G ρ m F.fl k n code p n') (hc : code = []) (hg : GRAt L a true k) (ht : TRAt Y F k true) :
    CUL L a G ρ k m p :=
  MLAt.catchUp hA hE h hc hg ht

example {fl vo am mem : Bool} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) {e n code r n'}
    (h : LowRAt X fl e n code r n') (hc : code ≠ []) (hg : GEAt L a true e) (ht : SrcTAt Y ⟨fl, vo, false, am, mem⟩ e true) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.src e) n code (MRPAt X G fl n r n') true :=
  LowRAt.decomp hA hE h hc hg ht

example {fl vo am mem : Bool} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) {k n code r n'}
    (h : MRAt X G ρ m fl k n code r n') (hc : code ≠ []) (hg : GRAt L a true k) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ k true) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ k n code (MRPAt X G fl n r n') true :=
  MRAt.decomp hA hE h hc hg ht

example {fl vo am mem : Bool} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) {e n code p n'}
    (h : LowLAt X fl e n code p n') (hc : code ≠ []) (hg : GEAt L a true e) (ht : SrcTAt Y ⟨fl, vo, false, am, mem⟩ e true) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.src e) n code (MLPAt X G fl n p n') true :=
  LowLAt.decomp hA hE h hc hg ht

example {fl vo am mem : Bool} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) {k n code p n'}
    (h : MLAt X G ρ m fl k n code p n') (hc : code ≠ []) (hg : GRAt L a true k) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ k true) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ k n code (MLPAt X G fl n p n') true :=
  MLAt.decomp hA hE h hc hg ht

/-! The bit-field accesses' heads (`OwnAt`) and mid-states (`MRAt`), by
their shapes: the code, result and next temporary each pins (as
`LowRAt.bfload` ..). The decomposition examples at the end of this file
conclude `DecompAt` with these codes at `bf := true`. -/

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
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.conv .lvalue e cf fe rp) ty [.op (.bitField x c' i) bty [k]]) false) : False :=
  not_tr_bfKid ht

/-! ### The decomposition's bit-field cases at `bf := true` (BF-4b-ii-b-2)

Each access decomposes through its operands' pending code (the
designator's, then an assignment's right operand's) and is itself the
head once that code has run (`MRAt.decomp`'s `bfload` .. cases); from
source, C first unfolds the access and its designator (`LowRAt.decomp`'s
cases, through `gr_unfoldBf` and `tr_unfoldBf`). -/

section Reached
variable {fl vo am mem : Bool} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums)
include hA hE

/-- A bit-field load, from source. -/
example {cf fe rp ty c l x c' i bty c₀ l₀ n code p n₁ bo sz w s}
    (hl : LowLAt X fl x n code p n₁) (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bo, sz, w, s))
    (hg : GEAt L a true (.mk (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty c l))
    (ht : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty c l) true) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.src (.mk (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty c l)) n
      (code ++ [.instr (.bfload (⟨n₁⟩ : Temp (.int w s)) p bo sz)]) (MRPAt X G fl n (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1)) true :=
  LowRAt.decomp hA hE (.bfload hl hb) (by simp) hg ht

/-- A store to a bit-field, from source. -/
example {rv ty c l x c' i bty c₀ l₀ n cl p n₁ cr n₂ bo sz w s} {v : Expr (.int w s)}
    (hl : LowLAt X fl x n cl p n₁) (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bo, sz, w, s))
    (hr : LowRAt X fl rv n₁ cr (some ⟨.int w s, v⟩) n₂)
    (hg : GEAt L a true (.mk (.assign (.mk (.bitField x c' i) bty c₀ l₀) rv) ty c l))
    (ht : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.assign (.mk (.bitField x c' i) bty c₀ l₀) rv) ty c l) true) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.src (.mk (.assign (.mk (.bitField x c' i) bty c₀ l₀) rv) ty c l)) n
      (cl ++ cr ++ [.instr (.bfstore p v bo sz false), .instr (.bfload (⟨n₂⟩ : Temp (.int w s)) p bo sz)])
      (MRPAt X G fl n (some ⟨.int w s, .temp ⟨n₂⟩⟩) (n₂ + 1)) true :=
  LowRAt.decomp hA hE (.bfassign hl hb hr) (by simp) hg ht

/-- A compound assignment to a bit-field, from source. -/
example {op k rv ct tc fc fe ty c l x c' i bty c₀ l₀ n cl p n₁ cr vr n₂ bo sz w s wc sc er}
    (hl : LowLAt X fl x n cl p n₁) (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bo, sz, w, s))
    (hr : LowRAt X fl rv n₁ cr (some vr) n₂) (h₂ : styOf? X.P.enums X.T ct.ty fl = some (.int wc sc))
    (hk : KindR k (.int wc sc)) (har : ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩)
    (hg : GEAt L a true (.mk (.compoundAssign op k (.mk (.bitField x c' i) bty c₀ l₀) rv ct tc fc fe) ty c l))
    (ht : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.compoundAssign op k (.mk (.bitField x c' i) bty c₀ l₀) rv ct tc fc fe) ty c l) true) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.src (.mk (.compoundAssign op k (.mk (.bitField x c' i) bty c₀ l₀) rv ct tc fc fe) ty c l)) n
      (cl ++ cr ++ [.instr (.bfload (⟨n₂⟩ : Temp (.int w s)) p bo sz),
        .instr (.set (⟨n₂ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₂⟩ : Temp (.int w s))))),
        .instr (.set (⟨n₂ + 2⟩ : Temp (.int wc sc)) er),
        .instr (.set (⟨n₂ + 3⟩ : Temp (.int w s)) (.conv (.temp (⟨n₂ + 2⟩ : Temp (.int wc sc))))),
        .instr (.bfstore p (.temp (⟨n₂ + 3⟩ : Temp (.int w s))) bo sz false),
        .instr (.bfload (⟨n₂ + 4⟩ : Temp (.int w s)) p bo sz)])
      (MRPAt X G fl n (some ⟨.int w s, .temp ⟨n₂ + 4⟩⟩) (n₂ + 5)) true :=
  LowRAt.decomp hA hE (.bfcompound hl hb hr h₂ hk har) (by simp) hg ht

/-- `++`/`--` of a bit-field, prefix or postfix, from source. -/
example {pre inc k ct fe ty c l x c' i bty c₀ l₀ n cl p n₁ bo sz w s wc sc}
    (hl : LowLAt X fl x n cl p n₁) (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bo, sz, w, s))
    (h₂ : styOf? X.P.enums X.T ct.ty fl = some (.int wc sc)) (hk : KindR k (.int wc sc))
    (hg : GEAt L a true (.mk (.incDec pre inc (.mk (.bitField x c' i) bty c₀ l₀) k ct fe) ty c l))
    (ht : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.incDec pre inc (.mk (.bitField x c' i) bty c₀ l₀) k ct fe) ty c l) true) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.src (.mk (.incDec pre inc (.mk (.bitField x c' i) bty c₀ l₀) k ct fe) ty c l)) n
      (cl ++ [.instr (.bfload (⟨n₁⟩ : Temp (.int w s)) p bo sz),
        .instr (.set (⟨n₁ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₁⟩ : Temp (.int w s))))),
        .instr (.set (⟨n₁ + 2⟩ : Temp (.int wc sc))
          (.bin (if inc then .add else .sub) (.temp ⟨n₁ + 1⟩) (constOf wc sc 1))),
        .instr (.set (⟨n₁ + 3⟩ : Temp (.int w s)) (.conv (.temp (⟨n₁ + 2⟩ : Temp (.int wc sc))))),
        .instr (.bfstore p (.temp (⟨n₁ + 3⟩ : Temp (.int w s))) bo sz false),
        .instr (.bfload (⟨n₁ + 4⟩ : Temp (.int w s)) p bo sz)])
      (MRPAt X G fl n (some (if pre then ⟨.int w s, .temp ⟨n₁ + 4⟩⟩ else ⟨.int w s, .temp ⟨n₁⟩⟩)) (n₁ + 5)) true :=
  LowRAt.decomp hA hE (.bfincDec hl hb h₂ hk) (by simp) hg ht

/-- A store to a bit-field after its operands' code (generic, possibly empty; the
designator's, then the right operand's): that code, then the store and
the read-back. -/
example {rv ty x c' i bty c₀ l₀ kl kr n cl p n₁ cr n₂ bo sz w s} {v : Expr (.int w s)}
    (hl : MLAt X G ρ m fl kl n cl p n₁) (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bo, sz, w, s))
    (hr : MRAt X G ρ m fl kr n₁ cr (some ⟨.int w s, v⟩) n₂) (hq : Seq2 cl kr)
    (hg : GRAt L a true (.op (.assign (.mk (.bitField x c' i) bty c₀ l₀) rv) ty [.op (.bitField x c' i) bty [kl], kr]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.assign (.mk (.bitField x c' i) bty c₀ l₀) rv) ty [.op (.bitField x c' i) bty [kl], kr]) true) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.assign (.mk (.bitField x c' i) bty c₀ l₀) rv) ty [.op (.bitField x c' i) bty [kl], kr]) n
      (cl ++ cr ++ [.instr (.bfstore p v bo sz false), .instr (.bfload (⟨n₂⟩ : Temp (.int w s)) p bo sz)])
      (MRPAt X G fl n (some ⟨.int w s, .temp ⟨n₂⟩⟩) (n₂ + 1)) true :=
  MRAt.decomp hA hE (.bfassign hl hb hr hq) (by simp) hg ht

/-- A bit-field load after its designator's code (generic, possibly empty): the code, then
the `bfload` head. -/
example {cf fe rp ty x c' i bty c₀ l₀ k n cl p n₁ bo sz w s}
    (hl : MLAt X G ρ m fl k n cl p n₁) (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bo, sz, w, s))
    (hg : GRAt L a true (.op (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty [.op (.bitField x c' i) bty [k]]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty [.op (.bitField x c' i) bty [k]]) true) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty [.op (.bitField x c' i) bty [k]]) n
      (cl ++ [.instr (.bfload (⟨n₁⟩ : Temp (.int w s)) p bo sz)]) (MRPAt X G fl n (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1)) true :=
  MRAt.decomp hA hE (.bfload hl hb) (by simp) hg ht

/-- A compound assignment to a bit-field after its operands' code
(generic, possibly empty). -/
example {op k rv ct tc fc fe ty x c' i bty c₀ l₀ kl kr n cl p n₁ cr vr n₂ bo sz w s wc sc er}
    (hl : MLAt X G ρ m fl kl n cl p n₁) (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bo, sz, w, s))
    (hr : MRAt X G ρ m fl kr n₁ cr (some vr) n₂) (hq : Seq2 cl kr) (h₂ : styOf? X.P.enums X.T ct.ty fl = some (.int wc sc))
    (hk : KindR k (.int wc sc)) (har : ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩)
    (hg : GRAt L a true (.op (.compoundAssign op k (.mk (.bitField x c' i) bty c₀ l₀) rv ct tc fc fe) ty [.op (.bitField x c' i) bty [kl], kr]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.compoundAssign op k (.mk (.bitField x c' i) bty c₀ l₀) rv ct tc fc fe) ty [.op (.bitField x c' i) bty [kl], kr]) true) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.compoundAssign op k (.mk (.bitField x c' i) bty c₀ l₀) rv ct tc fc fe) ty [.op (.bitField x c' i) bty [kl], kr]) n
      (cl ++ cr ++ [.instr (.bfload (⟨n₂⟩ : Temp (.int w s)) p bo sz),
        .instr (.set (⟨n₂ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₂⟩ : Temp (.int w s))))),
        .instr (.set (⟨n₂ + 2⟩ : Temp (.int wc sc)) er),
        .instr (.set (⟨n₂ + 3⟩ : Temp (.int w s)) (.conv (.temp (⟨n₂ + 2⟩ : Temp (.int wc sc))))),
        .instr (.bfstore p (.temp (⟨n₂ + 3⟩ : Temp (.int w s))) bo sz false),
        .instr (.bfload (⟨n₂ + 4⟩ : Temp (.int w s)) p bo sz)])
      (MRPAt X G fl n (some ⟨.int w s, .temp ⟨n₂ + 4⟩⟩) (n₂ + 5)) true :=
  MRAt.decomp hA hE (.bfcompound hl hb hr hq h₂ hk har) (by simp) hg ht

/-- `++`/`--` of a bit-field after its designator's code (generic, possibly empty). -/
example {pre inc k ct fe ty x c' i bty c₀ l₀ kl n cl p n₁ bo sz w s wc sc}
    (hl : MLAt X G ρ m fl kl n cl p n₁) (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bo, sz, w, s))
    (h₂ : styOf? X.P.enums X.T ct.ty fl = some (.int wc sc)) (hk : KindR k (.int wc sc))
    (hg : GRAt L a true (.op (.incDec pre inc (.mk (.bitField x c' i) bty c₀ l₀) k ct fe) ty [.op (.bitField x c' i) bty [kl]]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.incDec pre inc (.mk (.bitField x c' i) bty c₀ l₀) k ct fe) ty [.op (.bitField x c' i) bty [kl]]) true) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.incDec pre inc (.mk (.bitField x c' i) bty c₀ l₀) k ct fe) ty [.op (.bitField x c' i) bty [kl]]) n
      (cl ++ [.instr (.bfload (⟨n₁⟩ : Temp (.int w s)) p bo sz),
        .instr (.set (⟨n₁ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₁⟩ : Temp (.int w s))))),
        .instr (.set (⟨n₁ + 2⟩ : Temp (.int wc sc))
          (.bin (if inc then .add else .sub) (.temp ⟨n₁ + 1⟩) (constOf wc sc 1))),
        .instr (.set (⟨n₁ + 3⟩ : Temp (.int w s)) (.conv (.temp (⟨n₁ + 2⟩ : Temp (.int wc sc))))),
        .instr (.bfstore p (.temp (⟨n₁ + 3⟩ : Temp (.int w s))) bo sz false),
        .instr (.bfload (⟨n₁ + 4⟩ : Temp (.int w s)) p bo sz)])
      (MRPAt X G fl n (some (if pre then ⟨.int w s, .temp ⟨n₁ + 4⟩⟩ else ⟨.int w s, .temp ⟨n₁⟩⟩)) (n₁ + 5)) true :=
  MRAt.decomp hA hE (.bfincDec hl hb h₂ hk) (by simp) hg ht

end Reached

/-! The invariant these cases ask holds of concrete expressions
(`BfProgressTests`, whose `s` is a `struct S1` with `int a:3`): the
load of `s.a` from source (`ge_ldE`), and unfolded, the shape of
`MRAt.decomp`'s `bfload` case (`e1`, `e2`). -/

section Fixtures
open VerifiedCC.Proof.Progress.BfProgressTests
open VerifiedCC.C.SemTests (intTy)
open VerifiedCC.C.SemTestsBitfields (sE bfL)

/-- The load of `s.a` from source, the premise of `LowRAt.decomp`. -/
example : GEAt VerifiedCC.C.SemTestsBitfields.X.L aS true ldE := ge_ldE

/-- The load unfolded, then its designator (`gr_unfoldBf`, the step
`LowRAt.decomp`'s `bfload` case takes): the designator's operand `s`
pending. -/
example (m₀ : C.Mem) : GRAt VerifiedCC.C.SemTestsBitfields.X.L aS true
    (.op ld intTy [.op (.bitField sE 0 0) intTy [.src sE]]) :=
  gr_unfoldBf m₀ (isCtx_one _ _) e0_gr rfl

/-- With `s` evaluated: the designator settled, `MRAt.decomp`'s `bfload`
head (`OwnAt.bfload`). -/
example : GRAt VerifiedCC.C.SemTestsBitfields.X.L aS true (.op ld intTy [bfL 0 0 intTy (.blk 0 0 .whole)]) := e2_gr

/-- At `bf := false` the unfolded load has no invariant (a negative
test: the bit-field cases are reached only at `bf := true`). -/
example : ¬ GR VerifiedCC.C.SemTestsBitfields.X.L aS (.op ld intTy [.op (.bitField sE 0 0) intTy [.src sE]]) := by
  intro h
  cases gr_kid' h (List.Mem.head _) with
  | op hn => exact not_nodeOK_bitField hn
  | bfd h => cases h

end Fixtures

end VerifiedCC.Proof.Lower.BfDecompTests
