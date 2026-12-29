/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.AtomPins
import VerifiedCC.Proof.Lower.BfPins
import VerifiedCC.Proof.Lower.ExprExt

/-!
# Finding the node the next lowered statement belongs to

The first statement of the code still to run for a matched operand
belongs to one node of the operand, its *head* (`Own`): the node whose
operands' code has all run, so that the statement is the node's own
(its instruction, the truth value and `ite` of `&&`, `||`, `?:`, the
offset of pointer arithmetic, …). `MRAt.decomp` finds it: C reaches, by
redex steps that keep the memory (unfolding source operands, and
evaluating the first operand of a comma), an expression `K h` with the
head `h` at an evaluable position `K`, or goes wrong on the way
(`Decomp`); and the match is a context around the head's
(`MCtx`): any match of the head's temporaries, in temporaries that agree
below them and in any memory, gives one of the whole expression.

All of it is indexed by the flag of the lowering (`OwnAt`, `OwnLAt`,
`DecompAt`, `MCtxAt`; `Own`, `Decomp`, … are the instances without it),
and `MRAt.decomp` holds at either flag. With the floats slice's, the
floating nodes' own instructions are heads too (`OwnAt.fltConv`, `fneg`,
`farith`, `fcmp`, and the load of `fcompound` and `fincDec`). A floating
condition of `!`, `(_Bool)`, `&&`, `||` or `?:` adds no statement of its
own: `CondRAt.flt` gives the expression `ftruth x`, which the head's
`set` or `ite` evaluates directly.

For bit-fields (docs/design/BITFIELDS.md, BF-4b-ii) the decomposition
holds at any `bf` (`DecompAt`'s trailing flag, that of its heads'
`TRAt`). A bit-field access is a head once the lowered code of its
designator, and of an assignment's right operand, has run (`OwnAt.bfload`,
`bfassign`, `bfcompound`, `bfincDec`); its own code is matched to the one
C step that performs the access once C's operands have caught up
(`Red.bfLoad` ..; C evaluates the operands unsequenced, and can go wrong
on the designator before the right operand runs, a `Wrongs` outcome).
Before that, C unfolds the access and then its bit-field designator
(`gr_unfoldBf`, `tr_unfoldBf`). The expression invariant is taken at the
same `bf` (`GRAt`, `GEAt`; BF-4b-ii-b-2), which at `bf := true` admits
the accesses' bit-field designators, so these cases are reached there.
`BfDecompTests` applies the decomposition to each access at
`bf := true` over generic premises, and shows the invariant on a
concrete load of `s.a`; a concrete decomposition is BF-4b-iii's.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend

/-- The result of a call node's lowered `call`, whose operands' code
ends at `n₂`: none for a `void` call, else the temporary `n₂` of the
call's lowered result type. -/
def CallRes (sig : Sig) (dst : Option ATemp) (n₂ : Nat) (r : Option AExpr) (n' : Nat) : Prop :=
  (sig.ret = none ∧ dst = none ∧ r = none ∧ n' = n₂) ∨
    ∃ t, sig.ret = some t ∧ dst = some ⟨t, ⟨n₂⟩⟩ ∧ r = some ⟨t, .temp ⟨n₂⟩⟩ ∧ n' = n₂ + 1

section
variable (X : ECtx) (G : Cfg.Ctx) (ρ : Cfg.Temps) (m : C.Mem)

/-- **The head nodes**: the operands' code has run, and the code still
to run starts with the node's own statements. -/
inductive OwnAt : Bool → C.RExpr → Nat → List St → Option AExpr → Nat → Prop
  | cond {fl k n c r n'} : CondHeadAt X G ρ m fl k n c r n' → OwnAt fl k n c r n'
  | ptrConv {fl k n c r n'} : PtrConvHeadAt X G ρ m fl k n c r n' → OwnAt fl k n c r n'
  | ovf {fl k n c r n'} : OvfHeadAt X G ρ m fl k n c r n' → OwnAt fl k n c r n'
  | copy {fl k n c r n'} : CopyHeadAt X G ρ m fl k n c r n' → OwnAt fl k n c r n'
  | va {fl k n c r n'} : VaHeadAt X G ρ m fl k n c r n' → OwnAt fl k n c r n'
  | valSet {fl v fp n t x n'} {e : Expr t} : e.eval G ρ = some v → TyOK t v → n ≤ x → x < n' →
      OwnAt fl (.val v fp) n [.instr (.set (⟨x⟩ : Temp t) e)] (some ⟨t, .temp ⟨x⟩⟩) n'
  | load {fl e ty k n a n₁ t al cf fe rp} : MLAt X G ρ m fl k n [] a n₁ → styOf? X.P.enums X.T ty.ty fl = some t →
      C.alignOf X.T X.P.enums e.ty.ty = some al → e.ty.quals.volatile = false →
      (convKind X e cf = .entry → ∃ s, a = .slot s) →
      OwnAt fl (.op (.conv .lvalue e cf fe rp) ty [k]) n [.instr (.load (⟨n₁⟩ : Temp t) a al (convKind X e cf))] (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1)
  | ptrToInt {fl e ty k n p n₁ w s cf fe rp} : MRAt X G ρ m fl k n [] (some ⟨.ptr, p⟩) n₁ → styOf? X.P.enums X.T ty.ty fl = some (.int w s) →
      OwnAt fl (.op (.conv .pointerToInt e cf fe rp) ty [k]) n [.instr (.ptrToInt (⟨n₁⟩ : Temp (.int w s)) p)]
        (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1)
  | intToPtr {fl e ty k n w s v n₁ cf fe rp} : MRAt X G ρ m fl k n [] (some ⟨.int w s, v⟩) n₁ →
      OwnAt fl (.op (.conv .intToPointer e cf fe rp) ty [k]) n [.instr (.intToPtr ⟨n₁⟩ v)] (some ⟨.ptr, .temp ⟨n₁⟩⟩) (n₁ + 1)
  | convInt {fl ck e ty k n w s v n₁ w' s' cf fe rp} :
      (ck = .intPromotion ∨ ck = .usualArith ∨ ck = .defaultArgPromotion ∨ ck = .assign ∨ ck = .cast) →
      MRAt X G ρ m fl k n [] (some ⟨.int w s, v⟩) n₁ → styOf? X.P.enums X.T ty.ty fl = some (.int w' s') →
      OwnAt fl (.op (.conv ck e cf fe rp) ty [k]) n [.instr (.set (⟨n₁⟩ : Temp (.int w' s')) (.conv v))]
        (some ⟨.int w' s', .temp ⟨n₁⟩⟩) (n₁ + 1)
  | unary {fl op ak e ty k n w s v n₁} : MRAt X G ρ m fl k n [] (some ⟨.int w s, v⟩) n₁ → KindR ak (.int w s) →
      OwnAt fl (.op (.unary op ak e) ty [k]) n
        [.instr (.set (⟨n₁⟩ : Temp (.int w s)) (.un (match op with | .neg => .neg | .bitNot => .not) v))]
        (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1)
  | builtin {fl b e ty k n w s v n₁ r nm fe} : MRAt X G ρ m fl k n [] (some ⟨.int w s, v⟩) n₁ → BitOps.bitExpr? b v = some r →
      OwnAt fl (.op (.builtin b ⟨[e]⟩ nm fe) ty [k]) n [.instr (.set (⟨n₁⟩ : Temp r.1) r.2)]
        (some ⟨r.1, .temp ⟨n₁⟩⟩) (n₁ + 1)
  /-- `__builtin_trap()`, unfolded: its own code is the `trap`. -/
  | trap {fl ty n nm fe} : OwnAt fl (.op (.builtin .trap ⟨[]⟩ nm fe) ty []) n [.trap] none n
  | logNot {fl e ty k n v n₁ cc cv n₂} : MRAt X G ρ m fl k n [] (some v) n₁ → CondRAt fl v n₁ cc cv n₂ →
      OwnAt fl (.op (.logNot e) ty [k]) n (cc ++ [.instr (.set (⟨n₂⟩ : Temp .cint) (.lnot cv.2.2))])
        (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | logNotReady {fl e ty w fp n cv n₂} : Ready G ρ m w cv → n ≤ n₂ →
      OwnAt fl (.op (.logNot e) ty [.val w fp]) n [.instr (.set (⟨n₂⟩ : Temp .cint) (.lnot cv.2.2))]
        (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | toBool {fl e ty k n v n₁ cc cv n₂ cf fe rp} : MRAt X G ρ m fl k n [] (some v) n₁ → CondRAt fl v n₁ cc cv n₂ →
      OwnAt fl (.op (.conv .toBool e cf fe rp) ty [k]) n (cc ++ [.instr (.set (⟨n₂⟩ : Temp (.int .b8 false)) (.conv (.cmp .ne cv.2.2 (constOf _ _ 0))))])
        (some ⟨.int .b8 false, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | toBoolReady {fl e ty w fp n cv n₂ cf fe rp} : Ready G ρ m w cv → n ≤ n₂ →
      OwnAt fl (.op (.conv .toBool e cf fe rp) ty [.val w fp]) n [.instr (.set (⟨n₂⟩ : Temp (.int .b8 false)) (.conv (.cmp .ne cv.2.2 (constOf _ _ 0))))]
        (some ⟨.int .b8 false, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | arith {fl op ak x y ty ka kb n va n₁ vb n₂ r fe} : MRAt X G ρ m fl ka n [] (some va) n₁ → MRAt X G ρ m fl kb n₁ [] (some vb) n₂ →
      KindR ak va.1 → ArithR op va vb r →
      OwnAt fl (.op (.arith op ak x y fe) ty [ka, kb]) n [.instr (.set (⟨n₂⟩ : Temp r.1) r.2)] (some ⟨r.1, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | cmpPtr {fl op x y ty ka kb n pa n₁ pb n₂ fe} : MRAt X G ρ m fl ka n [] (some ⟨.ptr, pa⟩) n₁ →
      MRAt X G ρ m fl kb n₁ [] (some ⟨.ptr, pb⟩) n₂ →
      OwnAt fl (.op (.cmp op .pointer x y fe) ty [ka, kb]) n [.instr (.ptrCmp ⟨n₂⟩ (cmpOf op) pa pb)]
        (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | cmpInt {fl op ck x y ty ka kb n w s ea n₁ eb n₂ fe} : ck ≠ .pointer →
      MRAt X G ρ m fl ka n [] (some ⟨.int w s, ea⟩) n₁ → MRAt X G ρ m fl kb n₁ [] (some ⟨.int w s, eb⟩) n₂ →
      OwnAt fl (.op (.cmp op ck x y fe) ty [ka, kb]) n [.instr (.set (⟨n₂⟩ : Temp .cint) (.cmp (cmpOf op) ea eb))]
        (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | ptrAddLast {fl p i sz sub ty q f₁ j f₂ n n₀ vp o x n₃} : vp.eval G ρ = some (.ptr q) → n ≤ n₀ →
      ReadsBelow n₀ vp → (Expr.temp (⟨o⟩ : Temp .offset)).eval G ρ = some (.int (if sub then -j else j)) →
      n₀ ≤ n₃ → WritesIn n₀ n₃ [.instr (.ptrAdd ⟨x⟩ vp (.temp ⟨o⟩) sz none)] → ReadsBelow n₃ (.temp (⟨x⟩ : Temp .ptr)) →
      OwnAt fl (.op (.ptrAdd p i sz sub) ty [.val (.ptr q) f₁, .val (.int j) f₂]) n
        [.instr (.ptrAdd ⟨x⟩ vp (.temp ⟨o⟩) sz none)] (some ⟨.ptr, .temp ⟨x⟩⟩) n₃
  | ptrDiff {fl x y sz ty ka kb n pa n₁ pb n₂} : MRAt X G ρ m fl ka n [] (some ⟨.ptr, pa⟩) n₁ →
      MRAt X G ρ m fl kb n₁ [] (some ⟨.ptr, pb⟩) n₂ → styOf? X.P.enums X.T ty.ty fl = some .offset →
      OwnAt fl (.op (.ptrDiff x y sz) ty [ka, kb]) n [.instr (.ptrDiff ⟨n₂⟩ pa pb sz)] (some ⟨.offset, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | logRight {fl nd ty fp kb n n₂ vb n₃ sb} : ((∃ x y, nd = .logAnd x y) ∨ ∃ x y, nd = .logOr x y) → n ≤ n₂ →
      MRAt X G ρ m fl kb (n₂ + 1) [] (some vb) n₃ → TruthRAt ⟨n₂⟩ fl vb sb →
      OwnAt fl (.seqd nd ty fp kb) n [sb] (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃
  | condValRight {fl cnd x y ty fp kb n n₂ t n₅ eb n₃ n₄} : ty.ty ≠ .void → n ≤ n₂ → n₂ < n₅ → n₃ ≤ n₄ →
      MRAt X G ρ m fl kb n₅ [] (some ⟨t, eb⟩) n₃ →
      OwnAt fl (.seqd (.cond cnd x y) ty fp kb) n [.instr (.set (⟨n₂⟩ : Temp t) eb)] (some ⟨t, .temp ⟨n₂⟩⟩) n₄
  | assign {fl lv rv ty kl kr n a n₁ t v n₂ al} : MLAt X G ρ m fl kl n [] a n₁ → styOf? X.P.enums X.T lv.ty.ty fl = some t →
      MRAt X G ρ m fl kr n₁ [] (some ⟨t, v⟩) n₂ → C.alignOf X.T X.P.enums lv.ty.ty = some al → lv.ty.quals.volatile = false →
      OwnAt fl (.op (.assign lv rv) ty [kl, kr]) n [.instr (.store a v al)] (some ⟨t, v⟩) n₂
  /-- A read through a volatile lvalue, its designator's code run: its own
  statement is the `vload` (`C.VolStep.load`). -/
  | vload {fl e ty k n a n₁ t al cf fe rp} : MLAt X G ρ m fl k n [] a n₁ → styOf? X.P.enums X.T ty.ty fl = some t →
      C.alignOf X.T X.P.enums e.ty.ty = some al → e.ty.quals.volatile = true → volOk t (readKind X.T X.P.enums e.ty) = true →
      OwnAt fl (.op (.conv .lvalue e cf fe rp) ty [k]) n [.instr (.vload (⟨n₁⟩ : Temp t) a al (readKind X.T X.P.enums e.ty))]
        (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1)
  /-- A simple assignment to a volatile lvalue, its operands' code run: its
  own statement is the `vstore` (`C.VolStep.store`). -/
  | vstore {fl lv rv ty kl kr n a n₁ t v n₂ al} : MLAt X G ρ m fl kl n [] a n₁ → styOf? X.P.enums X.T lv.ty.ty fl = some t →
      MRAt X G ρ m fl kr n₁ [] (some ⟨t, v⟩) n₂ → C.alignOf X.T X.P.enums lv.ty.ty = some al → lv.ty.quals.volatile = true →
      volOk t (readKind X.T X.P.enums lv.ty) = true →
      OwnAt fl (.op (.assign lv rv) ty [kl, kr]) n [.instr (.vstore a v al)] (some ⟨t, v⟩) n₂
  -- Milestone 9 (docs/design/ATOMICS.md, A5-4b): the atomic operations,
  -- their operands' code run; the own statements are `LowRAt`'s.
  /-- An atomic load (`MRAt.aload`): its `aload`. -/
  | aload {fl obj o ty k n a n₁ t al lk} : MLAt X G ρ m fl k n [] a n₁ →
      atomAcc X.T X.P.enums obj.ty fl = some (t, al, lk) → o.isLoadOrder = true →
      OwnAt fl (.op (.atomicLoad obj o false) ty [k]) n [.instr (.aload (⟨n₁⟩ : Temp t) a al o lk)]
        (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1)
  /-- An atomic store (`MRAt.astore`): its `astore`. -/
  | astore {fl obj val o ty kl kr n a n₁ t al lk v n₂} : MLAt X G ρ m fl kl n [] a n₁ →
      atomAcc X.T X.P.enums obj.ty fl = some (t, al, lk) → o.isStoreOrder = true →
      MRAt X G ρ m fl kr n₁ [] (some ⟨t, v⟩) n₂ →
      OwnAt fl (.op (.atomicStore obj val o false) ty [kl, kr]) n [.instr (.astore a v al o)] (storeRes ty ⟨t, v⟩) n₂
  /-- An atomic exchange (`MRAt.axchg`): its `armw xchg`. -/
  | axchg {fl obj val o ty kl kr n a n₁ t al lk v n₂} : MLAt X G ρ m fl kl n [] a n₁ →
      atomAcc X.T X.P.enums obj.ty fl = some (t, al, lk) → MRAt X G ρ m fl kr n₁ [] (some ⟨t, v⟩) n₂ →
      OwnAt fl (.op (.atomicExchange obj val o false) ty [kl, kr]) n
        [.instr (.armw .xchg (⟨n₂⟩ : Temp t) a v al o lk)] (some ⟨t, .temp ⟨n₂⟩⟩) (n₂ + 1)
  /-- A fetch-then-operate read-modify-write (`MRAt.armwOld`): the
  operand's conversion and the `armw`. -/
  | armwOld {fl op k ct tc fc obj val o ty kl kr n a n₁ wv sv ev n₂ w s al lk rop wc sc} :
      atomAcc X.T X.P.enums obj.ty fl = some (.int w s, al, lk) → armwOf op = some rop →
      styOf? X.P.enums X.T ct.ty fl = some (.int wc sc) → isBoolQ (QualType.mk obj.ty.ty.nonAtomic {} none) = false →
      w.n ≤ wc.n → KindR k (.int wc sc) →
      MLAt X G ρ m fl kl n [] a n₁ → MRAt X G ρ m fl kr n₁ [] (some ⟨.int wv sv, ev⟩) n₂ →
      OwnAt fl (.op (.atomicRMW (.arith op k ct tc fc false) obj val true o) ty [kl, kr]) n
        [.instr (.set (⟨n₂⟩ : Temp (.int w s)) (.conv ev)),
          .instr (.armw rop (⟨n₂ + 1⟩ : Temp (.int w s)) a (.temp ⟨n₂⟩) al o lk)]
        (some ⟨.int w s, .temp ⟨n₂ + 1⟩⟩) (n₂ + 2)
  /-- An operate-then-fetch read-modify-write (`MRAt.armwNew`): as
  `armwOld`, then the new value's three `set`s. -/
  | armwNew {fl op k ct tc fc obj val o ty kl kr n a n₁ wv sv ev n₂ w s al lk rop wc sc er} :
      atomAcc X.T X.P.enums obj.ty fl = some (.int w s, al, lk) → armwOf op = some rop →
      styOf? X.P.enums X.T ct.ty fl = some (.int wc sc) → isBoolQ (QualType.mk obj.ty.ty.nonAtomic {} none) = false →
      w.n ≤ wc.n → KindR k (.int wc sc) →
      MLAt X G ρ m fl kl n [] a n₁ → MRAt X G ρ m fl kr n₁ [] (some ⟨.int wv sv, ev⟩) n₂ →
      ArithR op ⟨.int wc sc, .temp ⟨n₂ + 2⟩⟩ ⟨.int wv sv, ev⟩ ⟨.int wc sc, er⟩ →
      OwnAt fl (.op (.atomicRMW (.arith op k ct tc fc false) obj val false o) ty [kl, kr]) n
        [.instr (.set (⟨n₂⟩ : Temp (.int w s)) (.conv ev)),
          .instr (.armw rop (⟨n₂ + 1⟩ : Temp (.int w s)) a (.temp ⟨n₂⟩) al o lk),
          .instr (.set (⟨n₂ + 2⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₂ + 1⟩ : Temp (.int w s))))),
          .instr (.set (⟨n₂ + 3⟩ : Temp (.int wc sc)) er),
          .instr (.set (⟨n₂ + 4⟩ : Temp (.int w s)) (.conv (.temp (⟨n₂ + 3⟩ : Temp (.int wc sc)))))]
        (some ⟨.int w s, .temp ⟨n₂ + 4⟩⟩) (n₂ + 5)
  /-- `atomic_thread_fence` (`MRAt.afence`): its `afence`. -/
  | afence {fl o ty n} : OwnAt fl (.op (.atomicFence o) ty []) n [.instr (.afence o)] none n
  /-- `atomic_signal_fence` (`MRAt.asfence`): its `asfence`. -/
  | asfence {fl o ty n} : OwnAt fl (.op (.atomicSignalFence o) ty []) n [.instr (.asfence o)] none n
  /-- A read-modify-write on values, its operand converted
  (`MRAt.armwOldArm`, `armwNewArm`): its `armw`, and for the new value the
  `set`s after it. -/
  | armwOldArm {fl op k ct tc fc obj val o ty q f₁ yb f₂ n pa n₂ w s al lk rop wc sc} :
      atomAcc X.T X.P.enums obj.ty fl = some (.int w s, al, lk) → armwOf op = some rop →
      styOf? X.P.enums X.T ct.ty fl = some (.int wc sc) → isBoolQ (QualType.mk obj.ty.ty.nonAtomic {} none) = false →
      w.n ≤ wc.n → KindR k (.int wc sc) →
      pa.eval G ρ = some (.ptr q) → ReadsBelow n₂ pa → n ≤ n₂ →
      (Expr.temp (⟨n₂⟩ : Temp (.int w s))).eval G ρ = some (.int (convTo w s yb)) →
      OwnAt fl (.op (.atomicRMW (.arith op k ct tc fc false) obj val true o) ty [.loc q f₁, .val (.int yb) f₂]) n
        [.instr (.armw rop (⟨n₂ + 1⟩ : Temp (.int w s)) pa (.temp ⟨n₂⟩) al o lk)]
        (some ⟨.int w s, .temp ⟨n₂ + 1⟩⟩) (n₂ + 2)
  | armwNewArm {fl op k ct tc fc obj val o ty q f₁ yb f₂ n pa n₂ w s al lk rop wc sc wv sv ev er} :
      atomAcc X.T X.P.enums obj.ty fl = some (.int w s, al, lk) → armwOf op = some rop →
      styOf? X.P.enums X.T ct.ty fl = some (.int wc sc) → isBoolQ (QualType.mk obj.ty.ty.nonAtomic {} none) = false →
      w.n ≤ wc.n → KindR k (.int wc sc) →
      pa.eval G ρ = some (.ptr q) → ReadsBelow n₂ pa → n ≤ n₂ →
      (Expr.temp (⟨n₂⟩ : Temp (.int w s))).eval G ρ = some (.int (convTo w s yb)) →
      (ev : Expr (.int wv sv)).eval G ρ = some (.int yb) → ReadsBelow n₂ ev →
      ArithR op ⟨.int wc sc, .temp ⟨n₂ + 2⟩⟩ ⟨.int wv sv, ev⟩ ⟨.int wc sc, er⟩ →
      OwnAt fl (.op (.atomicRMW (.arith op k ct tc fc false) obj val false o) ty [.loc q f₁, .val (.int yb) f₂]) n
        [.instr (.armw rop (⟨n₂ + 1⟩ : Temp (.int w s)) pa (.temp ⟨n₂⟩) al o lk),
          .instr (.set (⟨n₂ + 2⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₂ + 1⟩ : Temp (.int w s))))),
          .instr (.set (⟨n₂ + 3⟩ : Temp (.int wc sc)) er),
          .instr (.set (⟨n₂ + 4⟩ : Temp (.int w s)) (.conv (.temp (⟨n₂ + 3⟩ : Temp (.int wc sc)))))]
        (some ⟨.int w s, .temp ⟨n₂ + 4⟩⟩) (n₂ + 5)
  /-- A value whose `set`s are still to run (`MRAt.valSets`). -/
  | valSets {fl v fp n code t x n'} : SetsTo G ρ code t x v → TyOK t v → WritesIn n n' code → x < n' → n ≤ n' →
      OwnAt fl (.val v fp) n code (some ⟨t, .temp ⟨x⟩⟩) n'
  /-- A value whose read-back is still to run, its result in temporary `y`
  (`MRAt.valBfRead`). -/
  | valBfRead {fl v fp n x y n' a bf sz w s} :
      (∀ ρ' m', InstrStep G ρ (.bfload (⟨x⟩ : Temp (.int w s)) a bf sz) m ρ' m' →
        m' = m ∧ (Expr.temp (⟨y⟩ : Temp (.int w s))).eval G ρ' = some v) →
      (∃ ρ' m', InstrStep G ρ (.bfload (⟨x⟩ : Temp (.int w s)) a bf sz) m ρ' m') →
      TyOK (.int w s) v → n ≤ x → x < n' → y < n' →
      OwnAt fl (.val v fp) n [.instr (.bfload (⟨x⟩ : Temp (.int w s)) a bf sz)] (some ⟨.int w s, .temp ⟨y⟩⟩) n'
  | compound {fl op ak lv rv ct tc fc ty kl kr n a n₁ vr n₂ wl sl wc sc al er fe} :
      MLAt X G ρ m fl kl n [] a n₁ → MRAt X G ρ m fl kr n₁ [] (some vr) n₂ → styOf? X.P.enums X.T lv.ty.ty fl = some (.int wl sl) →
      styOf? X.P.enums X.T ct.ty fl = some (.int wc sc) → C.alignOf X.T X.P.enums lv.ty.ty = some al → KindR ak (.int wc sc) →
      ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩ →
      OwnAt fl (.op (.compoundAssign op ak lv rv ct tc fc fe) ty [kl, kr]) n
        (.instr (.load (⟨n₂⟩ : Temp (.int wl sl)) a al (readKind X.T X.P.enums lv.ty)) :: compSets n₂ a al (wl := wl) (sl := sl) er)
        (some ⟨.int wl sl, .temp ⟨n₂ + 3⟩⟩) (n₂ + 4)
  | ptrCompound {fl lv i sz sub ty kl ki n a n₁ vi n₂ al cx x n₃} :
      MLAt X G ρ m fl kl n [] a n₁ → MRAt X G ρ m fl ki n₁ [] (some vi) n₂ → C.alignOf X.T X.P.enums lv.ty.ty = some al →
      PtrAddR (.temp ⟨n₂⟩) sz vi sub (n₂ + 1) cx x n₃ → ValOkAt X.P.enums true i.ty (some vi) →
      OwnAt fl (.op (.ptrCompoundAssign lv i sz sub) ty [kl, ki]) n
        (.instr (.load (⟨n₂⟩ : Temp .ptr) a al .char) :: (cx ++ [.instr (.store a x al)])) (some ⟨.ptr, x⟩) n₃
  | incDec {fl pre inc lv ak ct ty kl n a n₁ wl sl wc sc al fe} :
      MLAt X G ρ m fl kl n [] a n₁ → styOf? X.P.enums X.T lv.ty.ty fl = some (.int wl sl) → styOf? X.P.enums X.T ct.ty fl = some (.int wc sc) →
      C.alignOf X.T X.P.enums lv.ty.ty = some al → KindR ak (.int wc sc) →
      OwnAt fl (.op (.incDec pre inc lv ak ct fe) ty [kl]) n
        (.instr (.load (⟨n₁⟩ : Temp (.int wl sl)) a al (readKind X.T X.P.enums lv.ty)) :: compSets n₁ a al (wl := wl) (sl := sl) (incEr inc n₁ wc sc))
        (some (if pre then ⟨.int wl sl, .temp ⟨n₁ + 3⟩⟩ else ⟨.int wl sl, .temp ⟨n₁⟩⟩)) (n₁ + 4)
  | ptrIncDec {fl pre inc lv sz ty kl n a n₁ al} :
      MLAt X G ρ m fl kl n [] a n₁ → C.alignOf X.T X.P.enums lv.ty.ty = some al →
      OwnAt fl (.op (.ptrIncDec pre inc lv sz) ty [kl]) n
        [.instr (.load (⟨n₁⟩ : Temp .ptr) a al .char),
          .instr (.ptrAdd ⟨n₁ + 1⟩ (.temp ⟨n₁⟩) (constOf .b64 true (if inc then 1 else -1)) sz none),
          .instr (.store a (.temp (⟨n₁ + 1⟩ : Temp .ptr)) al)]
        (some ⟨.ptr, .temp (if pre then ⟨n₁ + 1⟩ else ⟨n₁⟩)⟩) (n₁ + 2)
  /-- A call, its operands' code all run: its own statement is the call,
whose result goes to the temporary `n₂` after the operands'
(`CallRes`); the arguments' lowered values are of their types. -/
  | call {fl fn args fty gen ty kf ks n callee n₁ vs n₂ sig dst r n'} : MCalleeAt X G ρ m fl kf n [] callee n₁ →
      MArgsAt X G ρ m fl ks n₁ [] vs n₂ → sigOf? X.P.enums X.T (Frontend.Slice.callType fty args) fl = some sig → CallRes sig dst n₂ r n' →
      ArgsTy X.P.enums fl args.toList vs → CalleeOf X fn callee →
      OwnAt fl (.op (.call fn args fty gen) ty (kf :: ks)) n [.instr (.call dst callee { sig with vaTys := vaTysOf fty args, va := vaCallOf fty } vs)] r n'
  -- The floats slice (`fl = true`; `MRAt`'s floating constructors, their
  -- operands' code all run).
  /-- A conversion involving a floating type: its `FltConvR` statement. -/
  | fltConv {ck e ty k n v n₁ t st cf fe rp} :
      (ck = .intPromotion ∨ ck = .usualArith ∨ ck = .defaultArgPromotion ∨ ck = .assign ∨ ck = .cast) →
      MRAt X G ρ m true k n [] (some v) n₁ → styOf? X.P.enums X.T ty.ty true = some t → ty.ty ≠ .int .bool →
      FltConvR v t n₁ st → ValOkAt X.P.enums true e.ty (some v) ∧ FltOk X.P.enums e.ty (some v) →
      OwnAt true (.op (.conv ck e cf fe rp) ty [k]) n [st] (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1)
  | fneg {ak e ty k n f x n₁} : MRAt X G ρ m true k n [] (some ⟨.flt f, x⟩) n₁ → C.arithFltOf X.T ak = some f →
      OwnAt true (.op (.unary .neg ak e) ty [k]) n [.instr (.set (⟨n₁⟩ : Temp (.flt f)) (.fneg x))]
        (some ⟨.flt f, .temp ⟨n₁⟩⟩) (n₁ + 1)
  | farith {op ak a b ty ka kb n f ea n₁ eb n₂ o fe} : MRAt X G ρ m true ka n [] (some ⟨.flt f, ea⟩) n₁ →
      MRAt X G ρ m true kb n₁ [] (some ⟨.flt f, eb⟩) n₂ → C.arithFltOf X.T ak = some f → fbinOf op = some o →
      OwnAt true (.op (.arith op ak a b fe) ty [ka, kb]) n [.instr (.farith ⟨n₂⟩ o ea eb)]
        (some ⟨.flt f, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | fcmp {op ck a b ty ka kb n f ea n₁ eb n₂ fe} : ck ≠ .pointer →
      MRAt X G ρ m true ka n [] (some ⟨.flt f, ea⟩) n₁ → MRAt X G ρ m true kb n₁ [] (some ⟨.flt f, eb⟩) n₂ →
      C.cmpFltOf X.T ck = some f →
      OwnAt true (.op (.cmp op ck a b fe) ty [ka, kb]) n [.instr (.set (⟨n₂⟩ : Temp .cint) (.fcmp (cmpOf op) ea eb))]
        (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)
  /-- Compound assignment computed in a floating type: the load, the
  conversion to the computation type, `farith`, the conversion back, the
  store. -/
  | fcompound {op ak lv rv ct tc fc ty kl kr n a n₁ f er n₂ tl al o y z fe} :
      MLAt X G ρ m true kl n [] a n₁ → MRAt X G ρ m true kr n₁ [] (some ⟨.flt f, er⟩) n₂ →
      styOf? X.P.enums X.T lv.ty.ty true = some tl → styOf? X.P.enums X.T ct.ty true = some (.flt f) → lv.ty.ty ≠ .int .bool →
      C.alignOf X.T X.P.enums lv.ty.ty = some al → C.arithFltOf X.T ak = some f → fbinOf op = some o →
      FltConvR ⟨tl, .temp ⟨n₂⟩⟩ (.flt f) (n₂ + 1) y → FltConvR ⟨.flt f, .temp ⟨n₂ + 2⟩⟩ tl (n₂ + 3) z →
      OwnAt true (.op (.compoundAssign op ak lv rv ct tc fc fe) ty [kl, kr]) n
        [.instr (.load (⟨n₂⟩ : Temp tl) a al (readKind X.T X.P.enums lv.ty)), y,
          .instr (.farith ⟨n₂ + 2⟩ o (.temp (⟨n₂ + 1⟩ : Temp (.flt f))) er), z,
          .instr (.store a (.temp (⟨n₂ + 3⟩ : Temp tl)) al)]
        (some ⟨tl, .temp ⟨n₂ + 3⟩⟩) (n₂ + 4)
  /-- `++`/`--` of a floating object: the load, `farith` with `1.0`, the
  store. -/
  | fincDec {pre inc lv ak ct ty kl n a n₁ f al fe} :
      MLAt X G ρ m true kl n [] a n₁ → styOf? X.P.enums X.T lv.ty.ty true = some (.flt f) →
      styOf? X.P.enums X.T ct.ty true = some (.flt f) → C.alignOf X.T X.P.enums lv.ty.ty = some al → C.arithFltOf X.T ak = some f →
      OwnAt true (.op (.incDec pre inc lv ak ct fe) ty [kl]) n
        [.instr (.load (⟨n₁⟩ : Temp (.flt f)) a al (readKind X.T X.P.enums lv.ty)),
          .instr (.farith ⟨n₁ + 1⟩ (if inc then .add else .sub) (.temp ⟨n₁⟩) (fltOneE f)),
          .instr (.store a (.temp (⟨n₁ + 1⟩ : Temp (.flt f))) al)]
        (some (if pre then ⟨.flt f, .temp ⟨n₁ + 1⟩⟩ else ⟨.flt f, .temp ⟨n₁⟩⟩)) (n₁ + 2)
  /-- The lvalue conversion of a bit-field whose designator's code has
  run: the whole access is the head (one C step, `Red.bfLoad`). -/
  | bfload {fl cf fe rp ty x c' i bty c₀ l₀ k n a n₁ bf sz w s} : MLAt X G ρ m fl k n [] a n₁ →
      bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bf, sz, w, s) →
      OwnAt fl (.op (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty [.op (.bitField x c' i) bty [k]]) n
        [.instr (.bfload (⟨n₁⟩ : Temp (.int w s)) a bf sz)] (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1)
  /-- A store to a bit-field whose operands' code has run
  (`Red.bfAssign`, `bfAssignIndet`): the store and the read back. -/
  | bfassign {fl rv ty x c' i bty c₀ l₀ kl kr n a n₁ n₂ bf sz w s} {v : Expr (.int w s)} : MLAt X G ρ m fl kl n [] a n₁ →
      bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bf, sz, w, s) →
      MRAt X G ρ m fl kr n₁ [] (some ⟨.int w s, v⟩) n₂ →
      OwnAt fl (.op (.assign (.mk (.bitField x c' i) bty c₀ l₀) rv) ty [.op (.bitField x c' i) bty [kl], kr]) n
        [.instr (.bfstore a v bf sz false), .instr (.bfload (⟨n₂⟩ : Temp (.int w s)) a bf sz)]
        (some ⟨.int w s, .temp ⟨n₂⟩⟩) (n₂ + 1)
  /-- A compound assignment to a bit-field whose operands' code has run
  (`Red.bfCompound`): its six statements. -/
  | bfcompound {fl op k rv ct tc fc fe ty x c' i bty c₀ l₀ kl kr n a n₁ vr n₂ bf sz w s wc sc er} :
      MLAt X G ρ m fl kl n [] a n₁ → bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bf, sz, w, s) →
      MRAt X G ρ m fl kr n₁ [] (some vr) n₂ → styOf? X.P.enums X.T ct.ty fl = some (.int wc sc) → KindR k (.int wc sc) →
      ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩ →
      OwnAt fl (.op (.compoundAssign op k (.mk (.bitField x c' i) bty c₀ l₀) rv ct tc fc fe) ty [.op (.bitField x c' i) bty [kl], kr]) n
        [.instr (.bfload (⟨n₂⟩ : Temp (.int w s)) a bf sz),
          .instr (.set (⟨n₂ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₂⟩ : Temp (.int w s))))),
          .instr (.set (⟨n₂ + 2⟩ : Temp (.int wc sc)) er),
          .instr (.set (⟨n₂ + 3⟩ : Temp (.int w s)) (.conv (.temp (⟨n₂ + 2⟩ : Temp (.int wc sc))))),
          .instr (.bfstore a (.temp (⟨n₂ + 3⟩ : Temp (.int w s))) bf sz false),
          .instr (.bfload (⟨n₂ + 4⟩ : Temp (.int w s)) a bf sz)]
        (some ⟨.int w s, .temp ⟨n₂ + 4⟩⟩) (n₂ + 5)
  /-- `++`/`--` of a bit-field whose designator's code has run
  (`Red.bfIncDec`): its six statements. -/
  | bfincDec {fl pre inc k ct fe ty x c' i bty c₀ l₀ kl n a n₁ bf sz w s wc sc} :
      MLAt X G ρ m fl kl n [] a n₁ → bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bf, sz, w, s) →
      styOf? X.P.enums X.T ct.ty fl = some (.int wc sc) → KindR k (.int wc sc) →
      OwnAt fl (.op (.incDec pre inc (.mk (.bitField x c' i) bty c₀ l₀) k ct fe) ty [.op (.bitField x c' i) bty [kl]]) n
        [.instr (.bfload (⟨n₁⟩ : Temp (.int w s)) a bf sz),
          .instr (.set (⟨n₁ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₁⟩ : Temp (.int w s))))),
          .instr (.set (⟨n₁ + 2⟩ : Temp (.int wc sc))
            (.bin (if inc then .add else .sub) (.temp ⟨n₁ + 1⟩) (constOf wc sc 1))),
          .instr (.set (⟨n₁ + 3⟩ : Temp (.int w s)) (.conv (.temp (⟨n₁ + 2⟩ : Temp (.int wc sc))))),
          .instr (.bfstore a (.temp (⟨n₁ + 3⟩ : Temp (.int w s))) bf sz false),
          .instr (.bfload (⟨n₁ + 4⟩ : Temp (.int w s)) a bf sz)]
        (some (if pre then ⟨.int w s, .temp ⟨n₁ + 4⟩⟩ else ⟨.int w s, .temp ⟨n₁⟩⟩)) (n₁ + 5)

/-- **The head designators**: a member whose object's code has run; its
own statement is the `ptrAdd` of the member's offset (C's `Red.member`). -/
inductive OwnLAt (fl : Bool) : C.RExpr → Nat → List St → Expr .ptr → Nat → Prop
  | member {e c i ty k n p n₁ mb} : MLAt X G ρ m fl k n [] p n₁ → C.memberOf X.P.composites c i = some mb →
      OwnLAt fl (.op (.member e c i) ty [k]) n [.instr (.ptrAdd ⟨n₁⟩ p (constOf .b64 true mb.offset) 1
        (memberWhole X.P.composites c))]
        (.temp ⟨n₁⟩) (n₁ + 1)

end

/-- `OwnAt` without the flag. -/
abbrev Own (X : ECtx) (G : Cfg.Ctx) (ρ : Cfg.Temps) (m : C.Mem) := OwnAt X G ρ m false
/-- `OwnLAt` without the flag. -/
abbrev OwnL (X : ECtx) (G : Cfg.Ctx) (ρ : Cfg.Temps) (m : C.Mem) := OwnLAt X G ρ m false

section
variable {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Typed.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {vo : Bool}
  {fl bf : Bool}

variable (X G ρ) in
/-- **A context of the match**: a match of the head's temporaries (from
`n₀`, of result `r₀`, ending at `n₀'`), in temporaries that agree with
`ρ` below `n₀` and in any memory, gives `P` of the whole expression. -/
def MCtxAt (fl : Bool) (K : C.RExpr → C.RExpr) (n₀ : Nat) (r₀ : Option AExpr) (n₀' : Nat)
    (P : Cfg.Temps → C.Mem → C.RExpr → List St → Prop) : Prop :=
  ∀ ρ' m' k' c', MRAt X G ρ' m' fl k' n₀ c' r₀ n₀' → AgreeBelow n₀ ρ ρ' → P ρ' m' (K k') c'

variable (X G ρ) in
/-- A context of the match around a head designator (`OwnL`), as
`MCtx` is around a head operand. -/
def MCtxLAt (fl : Bool) (K : C.RExpr → C.RExpr) (n₀ : Nat) (p₀ : Expr .ptr) (n₀' : Nat)
    (P : Cfg.Temps → C.Mem → C.RExpr → List St → Prop) : Prop :=
  ∀ ρ' m' k' c', MLAt X G ρ' m' fl k' n₀ c' p₀ n₀' → AgreeBelow n₀ ρ ρ' → P ρ' m' (K k') c'

variable (L a X G Y ρ m) in
/-- **The decomposition at the head**: C goes wrong, or reaches by redex
steps keeping the memory `K h`, `h` the head (from temporary `n₀ ≥ lo`),
the code `c₀` it owns followed by `tail`, and the rest a context; the
head is an operand (`Own`) or a designator (`OwnL`). -/
def DecompAt (F : Progress.Flags) (k : C.RExpr) (lo : Nat) (code : List St) (P : Cfg.Temps → C.Mem → C.RExpr → List St → Prop)
    (bf : Bool) : Prop :=
  Wrongs L a k m ∨ (∃ K h n₀ c₀ r₀ n₀' tail, IsCtx K ∧ RStar L a k m (K h) m ∧ code = c₀ ++ tail ∧ lo ≤ n₀ ∧
    OwnAt X G ρ m F.fl h n₀ c₀ r₀ n₀' ∧ GRAt L a bf h ∧ TRAt Y F h bf ∧ MCtxAt X G ρ F.fl K n₀ r₀ n₀' (fun ρ' m' e c => P ρ' m' e (c ++ tail))) ∨
    ∃ K h n₀ c₀ p₀ n₀' tail, IsCtx K ∧ RStar L a k m (K h) m ∧ code = c₀ ++ tail ∧ lo ≤ n₀ ∧
    OwnLAt X G ρ m F.fl h n₀ c₀ p₀ n₀' ∧ GRAt L a bf h ∧ TRAt Y F h bf ∧ MCtxLAt X G ρ F.fl K n₀ p₀ n₀' (fun ρ' m' e c => P ρ' m' e (c ++ tail))

variable (X G) in
/-- The match of an operand. -/
abbrev MRPAt (fl : Bool) (n : Nat) (r : Option AExpr) (n' : Nat) : Cfg.Temps → C.Mem → C.RExpr → List St → Prop :=
  fun ρ' m' e c => MRAt X G ρ' m' fl e n c r n'

variable (X G) in
/-- The match of a designator. -/
abbrev MLPAt (fl : Bool) (n : Nat) (p : Expr .ptr) (n' : Nat) : Cfg.Temps → C.Mem → C.RExpr → List St → Prop :=
  fun ρ' m' e c => MLAt X G ρ' m' fl e n c p n'

variable (X G ρ) in
/-- `MCtxAt` without the flag. -/
abbrev MCtx := MCtxAt X G ρ false
variable (X G ρ) in
/-- `MCtxLAt` without the flag. -/
abbrev MCtxL := MCtxLAt X G ρ false
variable (L a X G Y ρ m) in
/-- `DecompAt` without the flag. -/
abbrev Decomp (k : C.RExpr) (lo : Nat) (code : List St) (P : Cfg.Temps → C.Mem → C.RExpr → List St → Prop) : Prop :=
  DecompAt L a X G Y ρ m ⟨false, false, false, false, false⟩ k lo code P false
variable (X G) in
/-- `MRPAt` without the flag. -/
abbrev MRP := MRPAt X G false
variable (X G) in
/-- `MLPAt` without the flag. -/
abbrev MLP := MLPAt X G false

theorem DecompAt.lift {F : Progress.Flags} {K₁ : C.RExpr → C.RExpr} (hK : IsCtx K₁) {k : C.RExpr} {lo lo' : Nat} {code rest : List St}
    {P Q : Cfg.Temps → C.Mem → C.RExpr → List St → Prop} (hlo : lo' ≤ lo) (h : DecompAt L a X G Y ρ m F k lo code P bf)
    (hf : ∀ ρ' m' e c, P ρ' m' e c → AgreeBelow lo ρ ρ' → Q ρ' m' (K₁ e) (c ++ rest)) :
    DecompAt L a X G Y ρ m F (K₁ k) lo' (code ++ rest) Q bf := by
  rcases h with hw | ⟨K, h, n₀, c₀, r₀, n₀', tail, hK', hs, rfl, hn, ho, hg, ht, hc⟩ |
    ⟨K, h, n₀, c₀, p₀, n₀', tail, hK', hs, rfl, hn, ho, hg, ht, hc⟩
  · exact .inl (hw.ctx hK)
  · refine .inr (.inl ⟨fun x => K₁ (K x), h, n₀, c₀, r₀, n₀', tail ++ rest, hK.comp hK', hs.ctx hK, by simp, by omega,
      ho, hg, ht, fun ρ' m' k' c' hk ha => ?_⟩)
    have := hf _ _ _ _ (hc ρ' m' k' c' hk ha) (ha.mono hn)
    simpa using this
  · refine .inr (.inr ⟨fun x => K₁ (K x), h, n₀, c₀, p₀, n₀', tail ++ rest, hK.comp hK', hs.ctx hK, by simp, by omega,
      ho, hg, ht, fun ρ' m' k' c' hk ha => ?_⟩)
    have := hf _ _ _ _ (hc ρ' m' k' c' hk ha) (ha.mono hn)
    simpa using this

theorem DecompAt.pre {F : Progress.Flags} {k k₁ : C.RExpr} {lo : Nat} {code : List St} {P : Cfg.Temps → C.Mem → C.RExpr → List St → Prop}
    (hs : RStar L a k m k₁ m) (h : DecompAt L a X G Y ρ m F k₁ lo code P bf) : DecompAt L a X G Y ρ m F k lo code P bf := by
  rcases h with hw | ⟨K, h, n₀, c₀, r₀, n₀', tail, hK, hs', hc, hn, ho, hg, ht, hm⟩ |
    ⟨K, h, n₀, c₀, p₀, n₀', tail, hK, hs', hc, hn, ho, hg, ht, hm⟩
  · exact .inl (hw.pre hs)
  · exact .inr (.inl ⟨K, h, n₀, c₀, r₀, n₀', tail, hK, hs.trans hs', hc, hn, ho, hg, ht, hm⟩)
  · exact .inr (.inr ⟨K, h, n₀, c₀, p₀, n₀', tail, hK, hs.trans hs', hc, hn, ho, hg, ht, hm⟩)

/-- A head is its own decomposition. -/
theorem DecompAt.own {F : Progress.Flags} {h : C.RExpr} {n : Nat} {c : List St} {r : Option AExpr} {n' : Nat}
    (ho : OwnAt X G ρ m F.fl h n c r n') (hg : GRAt L a bf h) (ht : TRAt Y F h bf) : DecompAt L a X G Y ρ m F h n c (MRPAt X G F.fl n r n') bf :=
  .inr (.inl ⟨fun x => x, h, n, c, r, n', [], IsCtx.id, .refl, by simp, Nat.le_refl _, ho, hg, ht,
    fun _ _ _ _ hk _ => by simpa using hk⟩)

/-- A value with lowered code (`MRAt.valSet`) is its own decomposition,
at any flags (`sePost_decomp`'s operand). -/
theorem MRAt.decomp_val {F : Progress.Flags} {v fp} {n : Nat} {c : List St} {r : Option AExpr} {n' : Nat}
    (hm : MRAt X G ρ m F.fl (.val v fp) n c r n') (hc : c ≠ []) (hg : GRAt L a bf (.val v fp))
    (ht : TRAt Y F (.val v fp) bf) : DecompAt L a X G Y ρ m F (.val v fp) n c (MRPAt X G F.fl n r n') bf := by
  obtain ⟨_, _, _, _⟩ := F
  cases hm with
  | val => exact absurd rfl hc
  | valSet hv hty hx hx' => exact DecompAt.own (.valSet hv hty hx hx') hg ht
  | valSets hs hty hw hx hn => exact DecompAt.own (.valSets hs hty hw hx hn) hg ht
  | valBfRead h₁ h₂ h₃ h₄ h₅ h₆ => exact DecompAt.own (.valBfRead h₁ h₂ h₃ h₄ h₅ h₆) hg ht

/-- A head designator is its own decomposition. -/
theorem DecompAt.ownL {F : Progress.Flags} {h : C.RExpr} {n : Nat} {c : List St} {p : Expr .ptr} {n' : Nat}
    (ho : OwnLAt X G ρ m F.fl h n c p n') (hg : GRAt L a bf h) (ht : TRAt Y F h bf) : DecompAt L a X G Y ρ m F h n c (MLPAt X G F.fl n p n') bf :=
  .inr (.inr ⟨fun x => x, h, n, c, p, n', [], IsCtx.id, .refl, by simp, Nat.le_refl _, ho, hg, ht,
    fun _ _ _ _ hk _ => by simpa using hk⟩)

theorem DecompAt.code {F : Progress.Flags} {k : C.RExpr} {lo : Nat} {code code' : List St} {P} (he : code = code')
    (h : DecompAt L a X G Y ρ m F k lo code P bf) : DecompAt L a X G Y ρ m F k lo code' P bf := he ▸ h

/-- A pass-through node, with no code of its own. -/
theorem dec_pass {F : Progress.Flags} {K₁ : C.RExpr → C.RExpr} (hK : IsCtx K₁) {k : C.RExpr} {lo lo' : Nat} {c : List St}
    {P Q : Cfg.Temps → C.Mem → C.RExpr → List St → Prop} (hlo : lo' ≤ lo) (hc : c ≠ [])
    (d : c ≠ [] → DecompAt L a X G Y ρ m F k lo c P bf)
    (hf : ∀ ρ' m' e c, P ρ' m' e c → AgreeBelow lo ρ ρ' → Q ρ' m' (K₁ e) c) :
    DecompAt L a X G Y ρ m F (K₁ k) lo' c Q bf :=
  (DecompAt.lift hK hlo (d hc) (rest := []) fun ρ' m' e c' h ha => by simpa using hf ρ' m' e c' h ha).code (by simp)

/-- A node with one operand and code of its own after the operand's. -/
theorem dec_one {F : Progress.Flags} {K₁ : C.RExpr → C.RExpr} (hK : IsCtx K₁) {k : C.RExpr} {lo lo' : Nat} {c own : List St}
    {P Q : Cfg.Temps → C.Mem → C.RExpr → List St → Prop} (hlo : lo' ≤ lo)
    (d : c ≠ [] → DecompAt L a X G Y ρ m F k lo c P bf)
    (hf : ∀ ρ' m' e c', P ρ' m' e c' → AgreeBelow lo ρ ρ' → Q ρ' m' (K₁ e) (c' ++ own))
    (hb : c = [] → DecompAt L a X G Y ρ m F (K₁ k) lo' own Q bf) :
    DecompAt L a X G Y ρ m F (K₁ k) lo' (c ++ own) Q bf := by
  by_cases h0 : c = []
  · subst h0; simpa using hb rfl
  · exact DecompAt.lift hK hlo (d h0) hf

/-- A node with two operands, left to right, and code of its own after
theirs. -/
theorem dec_two {F : Progress.Flags} {nd : ExprNode} {ty : QualType} {ka kb : C.RExpr} {la lb lo : Nat} {ca cb own : List St}
    {Pa Pb Q : Cfg.Temps → C.Mem → C.RExpr → List St → Prop} (hla : lo ≤ la) (hlb : lo ≤ lb) (hs : Seq2 ca kb)
    (da : ca ≠ [] → DecompAt L a X G Y ρ m F ka la ca Pa bf) (db : cb ≠ [] → DecompAt L a X G Y ρ m F kb lb cb Pb bf)
    (hfa : ∀ ρ' m' e c, IsSrc kb → Pa ρ' m' e c → AgreeBelow la ρ ρ' → Q ρ' m' (.op nd ty [e, kb]) (c ++ (cb ++ own)))
    (hfb : ∀ ρ' m' e c, ca = [] → Pb ρ' m' e c → AgreeBelow lb ρ ρ' → Q ρ' m' (.op nd ty [ka, e]) (c ++ own))
    (hb : ca = [] → cb = [] → DecompAt L a X G Y ρ m F (.op nd ty [ka, kb]) lo own Q bf) :
    DecompAt L a X G Y ρ m F (.op nd ty [ka, kb]) lo (ca ++ cb ++ own) Q bf := by
  by_cases h0 : ca = []
  · subst h0
    by_cases h1 : cb = []
    · subst h1; simpa using hb rfl rfl
    · simpa using DecompAt.lift (isCtx_two_right nd ty ka) hlb (db h1) (hfb · · · · rfl)
  · have hsrc : IsSrc kb := hs.resolve_left h0
    simpa using DecompAt.lift (isCtx_two_left nd ty kb) hla (da h0) (hfa · · · · hsrc)

/-! ### Operands not yet evaluated -/

theorem MRAt.src_any {fl : Bool} {ρ' : Cfg.Temps} {m' : C.Mem} {k : C.RExpr} {n : Nat} {c : List St} {r : Option AExpr} {n' : Nat}
    (h : MRAt X G ρ m fl k n c r n') (hk : IsSrc k) : MRAt X G ρ' m' fl k n c r n' := by
  obtain ⟨e, rfl⟩ := hk
  cases h with
  | src h => exact .src h

theorem MCalleeAt.src_any {fl : Bool} {ρ' : Cfg.Temps} {m' : C.Mem} {k : C.RExpr} {n : Nat} {c : List St} {f : Callee} {n' : Nat}
    (h : MCalleeAt X G ρ m fl k n c f n') (hk : IsSrc k) : MCalleeAt X G ρ' m' fl k n c f n' := by
  obtain ⟨e, rfl⟩ := hk
  cases h with
  | src h => exact .src h
  | indirect h => exact .indirect (h.src_any ⟨e, rfl⟩)

theorem MArgsAt.src_any {fl : Bool} {ρ' : Cfg.Temps} {m' : C.Mem} :
    ∀ {ks : List C.RExpr} {n : Nat} {c : List St} {vs : List AExpr} {n' : Nat},
      MArgsAt X G ρ m fl ks n c vs n' → (∀ k ∈ ks, IsSrc k) → MArgsAt X G ρ' m' fl ks n c vs n'
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons h hs hc, hk =>
    .cons (h.src_any (hk _ (by simp))) (MArgsAt.src_any hs fun k hk' => hk k (by simp [hk'])) hc

end



open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend

section
variable {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Typed.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {vo : Bool}
  {fl bf : Bool}

theorem MCalleeAt.done {fl : Bool} {ρ' : Cfg.Temps} {m' : C.Mem} {k : C.RExpr} {n : Nat} {f : Callee} {n' : Nat}
    (h : MCalleeAt X G ρ m fl k n [] f n') (ha : AgreeBelow n' ρ ρ') : MCalleeAt X G ρ' m' fl k n [] f n' := by
  cases h with
  | src h => exact .src h
  | val hv hr hn => exact .val (by rw [← calleeVal_agree ha hr]; exact hv) hr hn
  | indirect h => exact .indirect (MRAt.done h rfl ha)

theorem gr_kid {n ty kids k} (hg : GRAt L a bf (.op n ty kids)) (hk : k ∈ kids) : GRAt L a bf k := gr_kid' hg hk
theorem tr_kid {am mem : Bool} {vo : Bool} {n ty kids k} (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op n ty kids) bf) (hk : k ∈ kids) : TRAt Y ⟨fl, vo, false, am, mem⟩ k bf := (tr_op ht).2 k hk

variable (X G) in
/-- The match of a callee. -/
abbrev MCPAt (fl : Bool) (n : Nat) (f : Callee) (n' : Nat) : Cfg.Temps → C.Mem → C.RExpr → List St → Prop :=
  fun ρ' m' e c => MCalleeAt X G ρ' m' fl e n c f n'

variable (X G) in
/-- `MCPAt` without the flag. -/
abbrev MCP := MCPAt X G false

theorem DecompAt.map {F : Progress.Flags} {k : C.RExpr} {lo : Nat} {code : List St} {P Q : Cfg.Temps → C.Mem → C.RExpr → List St → Prop}
    (h : DecompAt L a X G Y ρ m F k lo code P bf) (hf : ∀ ρ' m' e c, P ρ' m' e c → AgreeBelow lo ρ ρ' → Q ρ' m' e c) :
    DecompAt L a X G Y ρ m F k lo code Q bf :=
  (DecompAt.lift IsCtx.id (Nat.le_refl _) h (rest := []) fun ρ' m' e c hp ha => by simpa using hf ρ' m' e c hp ha).code
    (by simp)

theorem isCtx_mid (n : ExprNode) (ty : QualType) (pre post : List C.RExpr) :
    IsCtx (fun x => C.RExpr.op n ty (pre ++ x :: post)) := by
  have := IsCtx.kid n ty (kids := pre ++ C.RExpr.hole [] :: post) (i := pre.length) (by simp)
  simpa [List.set_append_right] using this

/-! ### The nodes -/

section Nodes
variable {lo : Nat}

theorem dec_load {am mem : Bool} {cf fe : Bool} {rp} {e ty k n cl p n₁ t al} (hl : MLAt X G ρ m fl k n cl p n₁) (hs : styOf? X.P.enums X.T ty.ty fl = some t)
    (hal : C.alignOf X.T X.P.enums e.ty.ty = some al) (hv : e.ty.quals.volatile = false)
    (hen : convKind X e cf = .entry → ∃ s, p = .slot s)
    (d : cl ≠ [] → GRAt L a bf k → TRAt Y ⟨fl, vo, false, am, mem⟩ k bf → DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ k n cl (MLPAt X G fl n p n₁) bf)
    (hg : GRAt L a bf (.op (.conv .lvalue e cf fe rp) ty [k])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.conv .lvalue e cf fe rp) ty [k]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.conv .lvalue e cf fe rp) ty [k]) n (cl ++ [.instr (.load (⟨n₁⟩ : Temp t) p al (convKind X e cf))])
      (MRPAt X G fl n (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1)) bf :=
  dec_one (isCtx_one _ _) (Nat.le_refl _) (fun h => d h (gr_kid hg (by simp)) (tr_kid ht (by simp)))
    (fun _ _ _ _ h _ => MRAt.load h hs hal hv hen) (fun h0 => by subst h0; exact DecompAt.own (.load hl hs hal hv hen) hg ht)

/-- A read through a volatile lvalue: as `dec_load`, with the `vload` head. -/
theorem dec_vload {am mem : Bool} {cf fe : Bool} {rp} {e ty k n cl p n₁ t al} (hl : MLAt X G ρ m fl k n cl p n₁)
    (hs : styOf? X.P.enums X.T ty.ty fl = some t) (hal : C.alignOf X.T X.P.enums e.ty.ty = some al) (hv : e.ty.quals.volatile = true)
    (hk : volOk t (readKind X.T X.P.enums e.ty) = true)
    (d : cl ≠ [] → GRAt L a bf k → TRAt Y ⟨fl, vo, false, am, mem⟩ k bf → DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ k n cl (MLPAt X G fl n p n₁) bf)
    (hg : GRAt L a bf (.op (.conv .lvalue e cf fe rp) ty [k])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.conv .lvalue e cf fe rp) ty [k]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.conv .lvalue e cf fe rp) ty [k]) n (cl ++ [.instr (.vload (⟨n₁⟩ : Temp t) p al (readKind X.T X.P.enums e.ty))])
      (MRPAt X G fl n (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1)) bf :=
  dec_one (isCtx_one _ _) (Nat.le_refl _) (fun h => d h (gr_kid hg (by simp)) (tr_kid ht (by simp)))
    (fun _ _ _ _ h _ => MRAt.vload h hs hal hv hk)
    (fun h0 => by subst h0; exact DecompAt.own (.vload hl hs hal hv hk) hg ht)

theorem dec_passL {am mem : Bool} {vo : Bool} {nd ty k n cl p n₁ r} (hc : cl ≠ [])
    (d : cl ≠ [] → GRAt L a bf k → TRAt Y ⟨fl, vo, false, am, mem⟩ k bf → DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ k n cl (MLPAt X G fl n p n₁) bf)
    (hf : ∀ ρ' m' e c, MLAt X G ρ' m' fl e n c p n₁ → MRAt X G ρ' m' fl (.op nd ty [e]) n c r n₁)
    (hg : GRAt L a bf (.op nd ty [k])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op nd ty [k]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op nd ty [k]) n cl (MRPAt X G fl n r n₁) bf :=
  dec_pass (isCtx_one _ _) (Nat.le_refl _) hc (fun h => d h (gr_kid hg (by simp)) (tr_kid ht (by simp)))
    fun ρ' m' e c h _ => hf ρ' m' e c h

theorem dec_passR {am mem : Bool} {vo : Bool} {nd ty k n cl r₁ n₁ r} (hc : cl ≠ [])
    (d : cl ≠ [] → GRAt L a bf k → TRAt Y ⟨fl, vo, false, am, mem⟩ k bf → DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ k n cl (MRPAt X G fl n r₁ n₁) bf)
    (hf : ∀ ρ' m' e c, MRAt X G ρ' m' fl e n c r₁ n₁ → MRAt X G ρ' m' fl (.op nd ty [e]) n c r n₁)
    (hg : GRAt L a bf (.op nd ty [k])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op nd ty [k]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op nd ty [k]) n cl (MRPAt X G fl n r n₁) bf :=
  dec_pass (isCtx_one _ _) (Nat.le_refl _) hc (fun h => d h (gr_kid hg (by simp)) (tr_kid ht (by simp)))
    fun ρ' m' e c h _ => hf ρ' m' e c h

/-- One operand, then the node's own code. -/
theorem dec_oneR {am mem : Bool} {nd ty k n cl r₁ n₁ own r n'}
    (d : cl ≠ [] → GRAt L a bf k → TRAt Y ⟨fl, vo, false, am, mem⟩ k bf → DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ k n cl (MRPAt X G fl n r₁ n₁) bf)
    (hf : ∀ ρ' m' e c, MRAt X G ρ' m' fl e n c r₁ n₁ → MRAt X G ρ' m' fl (.op nd ty [e]) n (c ++ own) r n')
    (hb : cl = [] → OwnAt X G ρ m fl (.op nd ty [k]) n own r n')
    (hg : GRAt L a bf (.op nd ty [k])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op nd ty [k]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op nd ty [k]) n (cl ++ own) (MRPAt X G fl n r n') bf :=
  dec_one (isCtx_one _ _) (Nat.le_refl _) (fun h => d h (gr_kid hg (by simp)) (tr_kid ht (by simp)))
    (fun ρ' m' e c h _ => hf ρ' m' e c h) (fun h0 => DecompAt.own (hb h0) hg ht)

theorem dec_oneL {am mem : Bool} {nd ty k n cl p n₁ own r n'}
    (d : cl ≠ [] → GRAt L a bf k → TRAt Y ⟨fl, vo, false, am, mem⟩ k bf → DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ k n cl (MLPAt X G fl n p n₁) bf)
    (hf : ∀ ρ' m' e c, MLAt X G ρ' m' fl e n c p n₁ → MRAt X G ρ' m' fl (.op nd ty [e]) n (c ++ own) r n')
    (hb : cl = [] → OwnAt X G ρ m fl (.op nd ty [k]) n own r n')
    (hg : GRAt L a bf (.op nd ty [k])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op nd ty [k]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op nd ty [k]) n (cl ++ own) (MRPAt X G fl n r n') bf :=
  dec_one (isCtx_one _ _) (Nat.le_refl _) (fun h => d h (gr_kid hg (by simp)) (tr_kid ht (by simp)))
    (fun ρ' m' e c h _ => hf ρ' m' e c h) (fun h0 => DecompAt.own (hb h0) hg ht)

/-- Two operands (each a value or a designator), then the node's own
code. -/
theorem dec_twoG {am mem : Bool} {nd ty ka kb n ca cb n₁ own r n'} {Pa Pb : Cfg.Temps → C.Mem → C.RExpr → List St → Prop}
    (hs : Seq2 ca kb) (hb₁ : n ≤ n₁)
    (da : ca ≠ [] → GRAt L a bf ka → TRAt Y ⟨fl, vo, false, am, mem⟩ ka bf → DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ ka n ca Pa bf)
    (db : cb ≠ [] → GRAt L a bf kb → TRAt Y ⟨fl, vo, false, am, mem⟩ kb bf → DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kb n₁ cb Pb bf)
    (hfa : ∀ ρ' m' e c, IsSrc kb → Pa ρ' m' e c → AgreeBelow n ρ ρ' →
      MRAt X G ρ' m' fl (.op nd ty [e, kb]) n (c ++ cb ++ own) r n')
    (hfb : ∀ ρ' m' e c, ca = [] → Pb ρ' m' e c → AgreeBelow n₁ ρ ρ' →
      MRAt X G ρ' m' fl (.op nd ty [ka, e]) n (c ++ own) r n')
    (hb : ca = [] → cb = [] → OwnAt X G ρ m fl (.op nd ty [ka, kb]) n own r n')
    (hg : GRAt L a bf (.op nd ty [ka, kb])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op nd ty [ka, kb]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op nd ty [ka, kb]) n (ca ++ cb ++ own) (MRPAt X G fl n r n') bf :=
  dec_two (Nat.le_refl _) hb₁ hs (fun h => da h (gr_kid hg (by simp)) (tr_kid ht (by simp)))
    (fun h => db h (gr_kid hg (by simp)) (tr_kid ht (by simp)))
    (fun ρ' m' e c hk hp ha => by simpa using hfa ρ' m' e c hk hp ha) hfb
    (fun h0 h1 => DecompAt.own (hb h0 h1) hg ht)

end Nodes

variable (L a X G Y ρ m) in
/-- A decomposition of an operand with code, at the flags `F`. -/
abbrev DRAt (F : Progress.Flags) (k : C.RExpr) (n : Nat) (c : List St) (r : Option AExpr) (n' : Nat) (bf : Bool) : Prop :=
  c ≠ [] → GRAt L a bf k → TRAt Y F k bf → DecompAt L a X G Y ρ m F k n c (MRPAt X G F.fl n r n') bf

variable (L a X G Y ρ m) in
abbrev DLAt (F : Progress.Flags) (k : C.RExpr) (n : Nat) (c : List St) (p : Expr .ptr) (n' : Nat) (bf : Bool) : Prop :=
  c ≠ [] → GRAt L a bf k → TRAt Y F k bf → DecompAt L a X G Y ρ m F k n c (MLPAt X G F.fl n p n') bf

variable (L a X G Y ρ m) in
abbrev DCAt (F : Progress.Flags) (k : C.RExpr) (n : Nat) (c : List St) (f : Callee) (n' : Nat) (bf : Bool) : Prop :=
  c ≠ [] → GRAt L a bf k → TRAt Y F k bf → DecompAt L a X G Y ρ m F k n c (MCPAt X G F.fl n f n') bf

section Nodes2

theorem dec_toVoid {am mem : Bool} {cf fe : Bool} {rp} {e ty k n c r₁ n₁} (h : MRAt X G ρ m fl k n c r₁ n₁) (d : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ k n c r₁ n₁ bf) (hc : c ≠ [])
    (hg : GRAt L a bf (.op (.conv .toVoid e cf fe rp) ty [k])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.conv .toVoid e cf fe rp) ty [k]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.conv .toVoid e cf fe rp) ty [k]) n c (MRPAt X G fl n none n₁) bf :=
  dec_passR hc d (fun _ _ _ _ h => .toVoid h) hg ht

theorem dec_nullPtr {am mem : Bool} {cf fe : Bool} {rp} {e ty k n c r₁ n₁} (h : MRAt X G ρ m fl k n c r₁ n₁) (hp : ∀ p, r₁ ≠ some ⟨.ptr, p⟩)
    (d : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ k n c r₁ n₁ bf) (hc : c ≠ [])
    (hg : GRAt L a bf (.op (.conv .nullToPointer e cf fe rp) ty [k])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.conv .nullToPointer e cf fe rp) ty [k]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.conv .nullToPointer e cf fe rp) ty [k]) n c (MRPAt X G fl n (some ⟨.ptr, .null⟩) n₁) bf :=
  dec_passR hc d (fun _ _ _ _ h => .nullPtr h hp) hg ht

theorem dec_ptrToInt {am mem : Bool} {cf fe : Bool} {rp} {e ty k n c p n₁ w s} (h : MRAt X G ρ m fl k n c (some ⟨.ptr, p⟩) n₁)
    (hs : styOf? X.P.enums X.T ty.ty fl = some (.int w s)) (d : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ k n c (some ⟨.ptr, p⟩) n₁ bf)
    (hg : GRAt L a bf (.op (.conv .pointerToInt e cf fe rp) ty [k])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.conv .pointerToInt e cf fe rp) ty [k]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.conv .pointerToInt e cf fe rp) ty [k]) n (c ++ [.instr (.ptrToInt (⟨n₁⟩ : Temp (.int w s)) p)])
      (MRPAt X G fl n (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1)) bf :=
  dec_oneR d (fun _ _ _ _ h => .ptrToInt h hs) (fun h0 => by subst h0; exact .ptrToInt h hs) hg ht

theorem dec_intToPtr {am mem : Bool} {cf fe : Bool} {rp} {e ty k n c w s v n₁} (h : MRAt X G ρ m fl k n c (some ⟨.int w s, v⟩) n₁)
    (d : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ k n c (some ⟨.int w s, v⟩) n₁ bf)
    (hg : GRAt L a bf (.op (.conv .intToPointer e cf fe rp) ty [k])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.conv .intToPointer e cf fe rp) ty [k]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.conv .intToPointer e cf fe rp) ty [k]) n (c ++ [.instr (.intToPtr ⟨n₁⟩ v)])
      (MRPAt X G fl n (some ⟨.ptr, .temp ⟨n₁⟩⟩) (n₁ + 1)) bf :=
  dec_oneR d (fun _ _ _ _ h => .intToPtr h) (fun h0 => by subst h0; exact .intToPtr h) hg ht

theorem dec_convInt {am mem : Bool} {cf fe : Bool} {rp} {ck e ty k n c w s v n₁ w' s'}
    (hck : ck = .intPromotion ∨ ck = .usualArith ∨ ck = .defaultArgPromotion ∨ ck = .assign ∨ ck = .cast)
    (h : MRAt X G ρ m fl k n c (some ⟨.int w s, v⟩) n₁) (hs : styOf? X.P.enums X.T ty.ty fl = some (.int w' s'))
    (d : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ k n c (some ⟨.int w s, v⟩) n₁ bf)
    (hg : GRAt L a bf (.op (.conv ck e cf fe rp) ty [k])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.conv ck e cf fe rp) ty [k]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.conv ck e cf fe rp) ty [k]) n (c ++ [.instr (.set (⟨n₁⟩ : Temp (.int w' s')) (.conv v))])
      (MRPAt X G fl n (some ⟨.int w' s', .temp ⟨n₁⟩⟩) (n₁ + 1)) bf :=
  dec_oneR d (fun _ _ _ _ h => .convInt hck h hs) (fun h0 => by subst h0; exact .convInt hck h hs) hg ht

theorem dec_unary {am mem : Bool} {op ak e ty k n c w s v n₁} (h : MRAt X G ρ m fl k n c (some ⟨.int w s, v⟩) n₁)
    (hk : KindR ak (.int w s)) (d : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ k n c (some ⟨.int w s, v⟩) n₁ bf)
    (hg : GRAt L a bf (.op (.unary op ak e) ty [k])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.unary op ak e) ty [k]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.unary op ak e) ty [k]) n
      (c ++ [.instr (.set (⟨n₁⟩ : Temp (.int w s)) (.un (match (generalizing := false) op with | .neg => .neg | .bitNot => .not) v))])
      (MRPAt X G fl n (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1)) bf :=
  dec_oneR d (fun _ _ _ _ h => .unary h hk) (fun h0 => by subst h0; exact .unary h hk) hg ht

theorem dec_builtin {am mem : Bool} {nm : String} {fe : Bool} {b e ty k n c w s v n₁ r} (h : MRAt X G ρ m fl k n c (some ⟨.int w s, v⟩) n₁)
    (hb : BitOps.bitExpr? b v = some r) (d : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ k n c (some ⟨.int w s, v⟩) n₁ bf)
    (hg : GRAt L a bf (.op (.builtin b ⟨[e]⟩ nm fe) ty [k])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.builtin b ⟨[e]⟩ nm fe) ty [k]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.builtin b ⟨[e]⟩ nm fe) ty [k]) n (c ++ [.instr (.set (⟨n₁⟩ : Temp r.1) r.2)])
      (MRPAt X G fl n (some ⟨r.1, .temp ⟨n₁⟩⟩) (n₁ + 1)) bf :=
  dec_oneR d (fun _ _ _ _ h => .builtin h hb) (fun h0 => by subst h0; exact .builtin h hb) hg ht

theorem dec_vaStart {am mem : Bool} {nm : String} {fe : Bool} {e ty k n c p n₁} (h : MRAt X G ρ m fl k n c (some ⟨.ptr, p⟩) n₁)
    (d : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ k n c (some ⟨.ptr, p⟩) n₁ bf)
    (hg : GRAt L a bf (.op (.builtin .vaStart ⟨[e]⟩ nm fe) ty [k])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.builtin .vaStart ⟨[e]⟩ nm fe) ty [k]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.builtin .vaStart ⟨[e]⟩ nm fe) ty [k]) n (c ++ [.instr (.vaStart p)])
      (MRPAt X G fl n none n₁) bf :=
  dec_oneR d (fun _ _ _ _ h => .vaStart h) (fun h0 => by subst h0; exact .va (.start h)) hg ht

theorem dec_vaArg {am mem : Bool} {e ty k n c p n₁ t} (hs : styOf? X.P.enums X.T ty.ty fl = some t) (hok : vaArgTyOk (C.vaTy X.P.enums ty.ty) = true)
    (h : MRAt X G ρ m fl k n c (some ⟨.ptr, p⟩) n₁)
    (d : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ k n c (some ⟨.ptr, p⟩) n₁ bf)
    (hg : GRAt L a bf (.op (.vaArg e) ty [k])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.vaArg e) ty [k]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.vaArg e) ty [k]) n (c ++ [.instr (.vaArg (⟨n₁⟩ : Temp t) p (isFnPtr ty.ty))])
      (MRPAt X G fl n (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1)) bf :=
  dec_oneR d (fun _ _ _ _ h => .vaArg hs hok h) (fun h0 => by subst h0; exact .va (.arg hs hok h)) hg ht

theorem dec_vaEnd {am mem : Bool} {nm : String} {fe : Bool} {e ty k n c p n₁} (h : MRAt X G ρ m fl k n c (some ⟨.ptr, p⟩) n₁)
    (d : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ k n c (some ⟨.ptr, p⟩) n₁ bf)
    (hg : GRAt L a bf (.op (.builtin .vaEnd ⟨[e]⟩ nm fe) ty [k])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.builtin .vaEnd ⟨[e]⟩ nm fe) ty [k]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.builtin .vaEnd ⟨[e]⟩ nm fe) ty [k]) n (c ++ [.instr (.vaEnd p)])
      (MRPAt X G fl n none n₁) bf :=
  dec_oneR d (fun _ _ _ _ h => .vaEnd h) (fun h0 => by subst h0; exact .va (.end_ h)) hg ht

theorem dec_logNot {am mem : Bool} {e ty k n c v n₁ cc cv n₂} (h : MRAt X G ρ m fl k n c (some v) n₁) (hc : CondRAt fl v n₁ cc cv n₂)
    (d : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ k n c (some v) n₁ bf)
    (hg : GRAt L a bf (.op (.logNot e) ty [k])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.logNot e) ty [k]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.logNot e) ty [k]) n (c ++ cc ++ [.instr (.set (⟨n₂⟩ : Temp .cint) (.lnot cv.2.2))])
      (MRPAt X G fl n (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)) bf :=
  (dec_oneR (own := cc ++ [.instr (.set (⟨n₂⟩ : Temp .cint) (.lnot cv.2.2))]) d
    (fun _ _ _ _ h => by simpa using MRAt.logNot h hc) (fun h0 => by subst h0; exact .logNot h hc) hg ht).code (by simp)

theorem dec_toBool {am mem : Bool} {cf fe : Bool} {rp} {e ty k n c v n₁ cc cv n₂} (h : MRAt X G ρ m fl k n c (some v) n₁) (hc : CondRAt fl v n₁ cc cv n₂)
    (d : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ k n c (some v) n₁ bf)
    (hg : GRAt L a bf (.op (.conv .toBool e cf fe rp) ty [k])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.conv .toBool e cf fe rp) ty [k]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.conv .toBool e cf fe rp) ty [k]) n (c ++ cc ++ [.instr (.set (⟨n₂⟩ : Temp (.int .b8 false)) (.conv (.cmp .ne cv.2.2 (constOf _ _ 0))))])
      (MRPAt X G fl n (some ⟨.int .b8 false, .temp ⟨n₂⟩⟩) (n₂ + 1)) bf :=
  (dec_oneR (own := cc ++ [.instr (.set (⟨n₂⟩ : Temp (.int .b8 false)) (.conv (.cmp .ne cv.2.2 (constOf _ _ 0))))]) d
    (fun _ _ _ _ h => by simpa using MRAt.toBool h hc) (fun h0 => by subst h0; exact .toBool h hc) hg ht).code (by simp)

theorem dec_arith {am mem : Bool} {fe : Bool} {op ak x y ty ka kb n ca va n₁ cb vb n₂ r} (ha : MRAt X G ρ m fl ka n ca (some va) n₁)
    (hb : MRAt X G ρ m fl kb n₁ cb (some vb) n₂) (hs : Seq2 ca kb) (hk : KindR ak va.1) (har : ArithR op va vb r)
    (da : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ ka n ca (some va) n₁ bf) (db : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kb n₁ cb (some vb) n₂ bf)
    (hg : GRAt L a bf (.op (.arith op ak x y fe) ty [ka, kb])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.arith op ak x y fe) ty [ka, kb]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.arith op ak x y fe) ty [ka, kb]) n (ca ++ cb ++ [.instr (.set (⟨n₂⟩ : Temp r.1) r.2)])
      (MRPAt X G fl n (some ⟨r.1, .temp ⟨n₂⟩⟩) (n₂ + 1)) bf :=
  dec_twoG hs (MRAt.bounds ha).1 da db (fun _ _ _ _ hsrc h _ => .arith h (hb.src_any hsrc) (.inr hsrc) hk har)
    (fun _ _ _ _ h0 h hag => by subst h0; simpa using MRAt.arith (MRAt.done ha rfl hag) h (.inl rfl) hk har)
    (fun h0 h1 => by subst h0 h1; exact .arith ha hb hk har) hg ht

theorem dec_cmpPtr {am mem : Bool} {fe : Bool} {op x y ty ka kb n ca pa n₁ cb pb n₂} (ha : MRAt X G ρ m fl ka n ca (some ⟨.ptr, pa⟩) n₁)
    (hb : MRAt X G ρ m fl kb n₁ cb (some ⟨.ptr, pb⟩) n₂) (hs : Seq2 ca kb)
    (da : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ ka n ca (some ⟨.ptr, pa⟩) n₁ bf) (db : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kb n₁ cb (some ⟨.ptr, pb⟩) n₂ bf)
    (hg : GRAt L a bf (.op (.cmp op .pointer x y fe) ty [ka, kb])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.cmp op .pointer x y fe) ty [ka, kb]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.cmp op .pointer x y fe) ty [ka, kb]) n
      (ca ++ cb ++ [.instr (.ptrCmp ⟨n₂⟩ (cmpOf op) pa pb)]) (MRPAt X G fl n (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)) bf :=
  dec_twoG hs (MRAt.bounds ha).1 da db (fun _ _ _ _ hsrc h _ => .cmpPtr h (hb.src_any hsrc) (.inr hsrc))
    (fun _ _ _ _ h0 h hag => by subst h0; simpa using MRAt.cmpPtr (MRAt.done ha rfl hag) h (.inl rfl))
    (fun h0 h1 => by subst h0 h1; exact .cmpPtr ha hb) hg ht

theorem dec_cmpInt {am mem : Bool} {fe : Bool} {op ck x y ty ka kb n ca w s ea n₁ cb eb n₂} (hck : ck ≠ .pointer)
    (ha : MRAt X G ρ m fl ka n ca (some ⟨.int w s, ea⟩) n₁)
    (hb : MRAt X G ρ m fl kb n₁ cb (some ⟨.int w s, eb⟩) n₂) (hs : Seq2 ca kb)
    (da : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ ka n ca (some ⟨.int w s, ea⟩) n₁ bf) (db : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kb n₁ cb (some ⟨.int w s, eb⟩) n₂ bf)
    (hg : GRAt L a bf (.op (.cmp op ck x y fe) ty [ka, kb])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.cmp op ck x y fe) ty [ka, kb]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.cmp op ck x y fe) ty [ka, kb]) n
      (ca ++ cb ++ [.instr (.set (⟨n₂⟩ : Temp .cint) (.cmp (cmpOf op) ea eb))])
      (MRPAt X G fl n (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)) bf :=
  dec_twoG hs (MRAt.bounds ha).1 da db (fun _ _ _ _ hsrc h _ => .cmpInt hck h (hb.src_any hsrc) (.inr hsrc))
    (fun _ _ _ _ h0 h hag => by subst h0; simpa using MRAt.cmpInt hck (MRAt.done ha rfl hag) h (.inl rfl))
    (fun h0 h1 => by subst h0 h1; exact .cmpInt hck ha hb) hg ht

theorem dec_ptrAdd {am mem : Bool} {p i sz sub ty kp ki n cp vp n₁ ci vi n₂ cx x n₃} (ha : MRAt X G ρ m fl kp n cp (some ⟨.ptr, vp⟩) n₁)
    (hb : MRAt X G ρ m fl ki n₁ ci (some vi) n₂) (hs : Seq2 cp ki) (hx : PtrAddR vp sz vi sub n₂ cx x n₃)
    (hvi : ValOkAt X.P.enums true i.ty (some vi)) (da : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kp n cp (some ⟨.ptr, vp⟩) n₁ bf) (db : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ ki n₁ ci (some vi) n₂ bf)
    (hg : GRAt L a bf (.op (.ptrAdd p i sz sub) ty [kp, ki])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.ptrAdd p i sz sub) ty [kp, ki]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.ptrAdd p i sz sub) ty [kp, ki]) n (cp ++ ci ++ cx) (MRPAt X G fl n (some ⟨.ptr, x⟩) n₃) bf :=
  dec_twoG hs (MRAt.bounds ha).1 da db (fun _ _ _ _ hsrc h _ => .ptrAdd h (hb.src_any hsrc) (.inr hsrc) hx hvi)
    (fun _ _ _ _ h0 h hag => by subst h0; simpa using MRAt.ptrAdd (MRAt.done ha rfl hag) h (.inl rfl) hx hvi)
    (fun h0 h1 => by subst h0 h1; exact .ptrConv (.conv ha hb hx hvi)) hg ht

theorem dec_ptrDiff {am mem : Bool} {x y sz ty ka kb n ca pa n₁ cb pb n₂} (ha : MRAt X G ρ m fl ka n ca (some ⟨.ptr, pa⟩) n₁)
    (hb : MRAt X G ρ m fl kb n₁ cb (some ⟨.ptr, pb⟩) n₂) (hs : Seq2 ca kb) (hty : styOf? X.P.enums X.T ty.ty fl = some .offset)
    (da : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ ka n ca (some ⟨.ptr, pa⟩) n₁ bf) (db : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kb n₁ cb (some ⟨.ptr, pb⟩) n₂ bf)
    (hg : GRAt L a bf (.op (.ptrDiff x y sz) ty [ka, kb])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.ptrDiff x y sz) ty [ka, kb]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.ptrDiff x y sz) ty [ka, kb]) n (ca ++ cb ++ [.instr (.ptrDiff ⟨n₂⟩ pa pb sz)])
      (MRPAt X G fl n (some ⟨.offset, .temp ⟨n₂⟩⟩) (n₂ + 1)) bf :=
  dec_twoG hs (MRAt.bounds ha).1 da db (fun _ _ _ _ hsrc h _ => .ptrDiff h (hb.src_any hsrc) (.inr hsrc) hty)
    (fun _ _ _ _ h0 h hag => by subst h0; simpa using MRAt.ptrDiff (MRAt.done ha rfl hag) h (.inl rfl) hty)
    (fun h0 h1 => by subst h0 h1; exact .ptrDiff ha hb hty) hg ht

theorem dec_assign {am mem : Bool} {lv rv ty kl kr n cl p n₁ t cr v n₂ al} (hl : MLAt X G ρ m fl kl n cl p n₁)
    (hs : styOf? X.P.enums X.T lv.ty.ty fl = some t) (hr : MRAt X G ρ m fl kr n₁ cr (some ⟨t, v⟩) n₂) (hq : Seq2 cl kr)
    (hal : C.alignOf X.T X.P.enums lv.ty.ty = some al) (hv : lv.ty.quals.volatile = false)
    (da : DLAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kl n cl p n₁ bf) (db : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kr n₁ cr (some ⟨t, v⟩) n₂ bf)
    (hg : GRAt L a bf (.op (.assign lv rv) ty [kl, kr])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.assign lv rv) ty [kl, kr]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.assign lv rv) ty [kl, kr]) n (cl ++ cr ++ [.instr (.store p v al)])
      (MRPAt X G fl n (some ⟨t, v⟩) n₂) bf :=
  dec_twoG hq (MLAt.bounds hl).1 da db (fun _ _ _ _ hsrc h _ => .assign h hs (hr.src_any hsrc) (.inr hsrc) hal hv)
    (fun _ _ _ _ h0 h hag => by subst h0; simpa using MRAt.assign (MLAt.done hl rfl hag) hs h (.inl rfl) hal hv)
    (fun h0 h1 => by subst h0 h1; exact .assign hl hs hr hal hv) hg ht

/-- A simple assignment to a volatile lvalue: as `dec_assign`, with the
`vstore` head. -/
theorem dec_vassign {am mem : Bool} {lv rv ty kl kr n cl p n₁ t cr v n₂ al} (hl : MLAt X G ρ m fl kl n cl p n₁)
    (hs : styOf? X.P.enums X.T lv.ty.ty fl = some t) (hr : MRAt X G ρ m fl kr n₁ cr (some ⟨t, v⟩) n₂) (hq : Seq2 cl kr)
    (hal : C.alignOf X.T X.P.enums lv.ty.ty = some al) (hv : lv.ty.quals.volatile = true) (hk : volOk t (readKind X.T X.P.enums lv.ty) = true)
    (da : DLAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kl n cl p n₁ bf) (db : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kr n₁ cr (some ⟨t, v⟩) n₂ bf)
    (hg : GRAt L a bf (.op (.assign lv rv) ty [kl, kr])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.assign lv rv) ty [kl, kr]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.assign lv rv) ty [kl, kr]) n (cl ++ cr ++ [.instr (.vstore p v al)])
      (MRPAt X G fl n (some ⟨t, v⟩) n₂) bf :=
  dec_twoG hq (MLAt.bounds hl).1 da db (fun _ _ _ _ hsrc h _ => .vassign h hs (hr.src_any hsrc) (.inr hsrc) hal hv hk)
    (fun _ _ _ _ h0 h hag => by subst h0; simpa using MRAt.vassign (MLAt.done hl rfl hag) hs h (.inl rfl) hal hv hk)
    (fun h0 h1 => by subst h0 h1; exact .vstore hl hs hr hal hv hk) hg ht

/-! The atomic operations (docs/design/ATOMICS.md, A5-4b): as the
volatile load and simple assignment, with the atomic heads. -/

/-- An atomic load: as `dec_vload`, with the `aload` head. -/
theorem dec_aload {am mem : Bool} {obj o ty k n cl p n₁ t al lk} (hl : MLAt X G ρ m fl k n cl p n₁)
    (hA : atomAcc X.T X.P.enums obj.ty fl = some (t, al, lk)) (ho : o.isLoadOrder = true)
    (d : DLAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ k n cl p n₁ bf)
    (hg : GRAt L a bf (.op (.atomicLoad obj o false) ty [k])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.atomicLoad obj o false) ty [k]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.atomicLoad obj o false) ty [k]) n
      (cl ++ [.instr (.aload (⟨n₁⟩ : Temp t) p al o lk)]) (MRPAt X G fl n (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1)) bf :=
  dec_oneL d (fun _ _ _ _ h => MRAt.aload h hA ho) (fun h0 => by subst h0; exact .aload hl hA ho) hg ht

/-- An atomic store: as `dec_vassign`, with the `astore` head. -/
theorem dec_astore {am mem : Bool} {obj val o ty kl kr n cl p n₁ t al lk cr v n₂} (hl : MLAt X G ρ m fl kl n cl p n₁)
    (hA : atomAcc X.T X.P.enums obj.ty fl = some (t, al, lk)) (ho : o.isStoreOrder = true)
    (hr : MRAt X G ρ m fl kr n₁ cr (some ⟨t, v⟩) n₂) (hq : Seq2 cl kr)
    (da : DLAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kl n cl p n₁ bf) (db : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kr n₁ cr (some ⟨t, v⟩) n₂ bf)
    (hg : GRAt L a bf (.op (.atomicStore obj val o false) ty [kl, kr]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.atomicStore obj val o false) ty [kl, kr]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.atomicStore obj val o false) ty [kl, kr]) n
      (cl ++ cr ++ [.instr (.astore p v al o)]) (MRPAt X G fl n (storeRes ty ⟨t, v⟩) n₂) bf :=
  dec_twoG hq (MLAt.bounds hl).1 da db (fun _ _ _ _ hsrc h _ => .astore h hA ho (hr.src_any hsrc) (.inr hsrc))
    (fun _ _ _ _ h0 h hag => by subst h0; simpa using MRAt.astore (MLAt.done hl rfl hag) hA ho h (.inl rfl))
    (fun h0 h1 => by subst h0 h1; exact .astore hl hA ho hr) hg ht

/-- An atomic exchange, with the `armw xchg` head. -/
theorem dec_axchg {am mem : Bool} {obj val o ty kl kr n cl p n₁ t al lk cr v n₂} (hl : MLAt X G ρ m fl kl n cl p n₁)
    (hA : atomAcc X.T X.P.enums obj.ty fl = some (t, al, lk))
    (hr : MRAt X G ρ m fl kr n₁ cr (some ⟨t, v⟩) n₂) (hq : Seq2 cl kr)
    (da : DLAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kl n cl p n₁ bf) (db : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kr n₁ cr (some ⟨t, v⟩) n₂ bf)
    (hg : GRAt L a bf (.op (.atomicExchange obj val o false) ty [kl, kr]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.atomicExchange obj val o false) ty [kl, kr]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.atomicExchange obj val o false) ty [kl, kr]) n
      (cl ++ cr ++ [.instr (.armw .xchg (⟨n₂⟩ : Temp t) p v al o lk)]) (MRPAt X G fl n (some ⟨t, .temp ⟨n₂⟩⟩) (n₂ + 1)) bf :=
  dec_twoG hq (MLAt.bounds hl).1 da db (fun _ _ _ _ hsrc h _ => .axchg h hA (hr.src_any hsrc) (.inr hsrc))
    (fun _ _ _ _ h0 h hag => by subst h0; simpa using MRAt.axchg (MLAt.done hl rfl hag) hA h (.inl rfl))
    (fun h0 h1 => by subst h0 h1; exact .axchg hl hA hr) hg ht

/-- A fetch-then-operate read-modify-write, with the head of its
operand's conversion and `armw`. -/
theorem dec_armwOld {am mem : Bool} {op k ct tc fc obj val o ty kl kr n cl p n₁ cr wv sv ev n₂ w s al lk rop wc sc}
    (hA : atomAcc X.T X.P.enums obj.ty fl = some (.int w s, al, lk)) (hop : armwOf op = some rop)
    (hct : styOf? X.P.enums X.T ct.ty fl = some (.int wc sc)) (hb : isBoolQ (QualType.mk obj.ty.ty.nonAtomic {} none) = false)
    (hwc : w.n ≤ wc.n) (hk : KindR k (.int wc sc))
    (hl : MLAt X G ρ m fl kl n cl p n₁) (hr : MRAt X G ρ m fl kr n₁ cr (some ⟨.int wv sv, ev⟩) n₂) (hq : Seq2 cl kr)
    (da : DLAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kl n cl p n₁ bf)
    (db : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kr n₁ cr (some ⟨.int wv sv, ev⟩) n₂ bf)
    (hg : GRAt L a bf (.op (.atomicRMW (.arith op k ct tc fc false) obj val true o) ty [kl, kr]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.atomicRMW (.arith op k ct tc fc false) obj val true o) ty [kl, kr]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.atomicRMW (.arith op k ct tc fc false) obj val true o) ty [kl, kr]) n
      (cl ++ cr ++ [.instr (.set (⟨n₂⟩ : Temp (.int w s)) (.conv ev)),
        .instr (.armw rop (⟨n₂ + 1⟩ : Temp (.int w s)) p (.temp ⟨n₂⟩) al o lk)])
      (MRPAt X G fl n (some ⟨.int w s, .temp ⟨n₂ + 1⟩⟩) (n₂ + 2)) bf :=
  dec_twoG hq (MLAt.bounds hl).1 da db
    (fun _ _ _ _ hsrc h _ => .armwOld hA hop hct hb hwc hk h (hr.src_any hsrc) (.inr hsrc))
    (fun _ _ _ _ h0 h hag => by subst h0; simpa using MRAt.armwOld hA hop hct hb hwc hk (MLAt.done hl rfl hag) h (.inl rfl))
    (fun h0 h1 => by subst h0 h1; exact .armwOld hA hop hct hb hwc hk hl hr) hg ht

/-- An operate-then-fetch read-modify-write: as `dec_armwOld`, with the
new value's `set`s. -/
theorem dec_armwNew {am mem : Bool} {op k ct tc fc obj val o ty kl kr n cl p n₁ cr wv sv ev n₂ w s al lk rop wc sc er}
    (hA : atomAcc X.T X.P.enums obj.ty fl = some (.int w s, al, lk)) (hop : armwOf op = some rop)
    (hct : styOf? X.P.enums X.T ct.ty fl = some (.int wc sc)) (hb : isBoolQ (QualType.mk obj.ty.ty.nonAtomic {} none) = false)
    (hwc : w.n ≤ wc.n) (hk : KindR k (.int wc sc))
    (hl : MLAt X G ρ m fl kl n cl p n₁) (hr : MRAt X G ρ m fl kr n₁ cr (some ⟨.int wv sv, ev⟩) n₂) (hq : Seq2 cl kr)
    (har : ArithR op ⟨.int wc sc, .temp ⟨n₂ + 2⟩⟩ ⟨.int wv sv, ev⟩ ⟨.int wc sc, er⟩)
    (da : DLAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kl n cl p n₁ bf)
    (db : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kr n₁ cr (some ⟨.int wv sv, ev⟩) n₂ bf)
    (hg : GRAt L a bf (.op (.atomicRMW (.arith op k ct tc fc false) obj val false o) ty [kl, kr]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.atomicRMW (.arith op k ct tc fc false) obj val false o) ty [kl, kr]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.atomicRMW (.arith op k ct tc fc false) obj val false o) ty [kl, kr]) n
      (cl ++ cr ++ [.instr (.set (⟨n₂⟩ : Temp (.int w s)) (.conv ev)),
        .instr (.armw rop (⟨n₂ + 1⟩ : Temp (.int w s)) p (.temp ⟨n₂⟩) al o lk),
        .instr (.set (⟨n₂ + 2⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₂ + 1⟩ : Temp (.int w s))))),
        .instr (.set (⟨n₂ + 3⟩ : Temp (.int wc sc)) er),
        .instr (.set (⟨n₂ + 4⟩ : Temp (.int w s)) (.conv (.temp (⟨n₂ + 3⟩ : Temp (.int wc sc)))))])
      (MRPAt X G fl n (some ⟨.int w s, .temp ⟨n₂ + 4⟩⟩) (n₂ + 5)) bf :=
  dec_twoG hq (MLAt.bounds hl).1 da db
    (fun _ _ _ _ hsrc h _ => .armwNew hA hop hct hb hwc hk h (hr.src_any hsrc) (.inr hsrc) har)
    (fun _ _ _ _ h0 h hag => by subst h0; simpa using MRAt.armwNew hA hop hct hb hwc hk (MLAt.done hl rfl hag) h (.inl rfl) har)
    (fun h0 h1 => by subst h0 h1; exact .armwNew hA hop hct hb hwc hk hl hr har) hg ht

theorem dec_compound {am mem : Bool} {fe : Bool} {op ak lv rv ct tc fc ty kl kr n cl p n₁ cr vr n₂ wl sl wc sc al er}
    (hl : MLAt X G ρ m fl kl n cl p n₁) (hr : MRAt X G ρ m fl kr n₁ cr (some vr) n₂) (hq : Seq2 cl kr)
    (h₁ : styOf? X.P.enums X.T lv.ty.ty fl = some (.int wl sl)) (h₂ : styOf? X.P.enums X.T ct.ty fl = some (.int wc sc))
    (hal : C.alignOf X.T X.P.enums lv.ty.ty = some al) (hk : KindR ak (.int wc sc))
    (har : ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩)
    (da : DLAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kl n cl p n₁ bf) (db : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kr n₁ cr (some vr) n₂ bf)
    (hg : GRAt L a bf (.op (.compoundAssign op ak lv rv ct tc fc fe) ty [kl, kr]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.compoundAssign op ak lv rv ct tc fc fe) ty [kl, kr]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.compoundAssign op ak lv rv ct tc fc fe) ty [kl, kr]) n
      (cl ++ cr ++ [.instr (.load (⟨n₂⟩ : Temp (.int wl sl)) p al (readKind X.T X.P.enums lv.ty)),
          .instr (.set (⟨n₂ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₂⟩ : Temp (.int wl sl))))),
          .instr (.set (⟨n₂ + 2⟩ : Temp (.int wc sc)) er),
          .instr (.set (⟨n₂ + 3⟩ : Temp (.int wl sl)) (.conv (.temp (⟨n₂ + 2⟩ : Temp (.int wc sc))))),
          .instr (.store p (.temp (⟨n₂ + 3⟩ : Temp (.int wl sl))) al)])
      (MRPAt X G fl n (some ⟨.int wl sl, .temp ⟨n₂ + 3⟩⟩) (n₂ + 4)) bf :=
  dec_twoG hq (MLAt.bounds hl).1 da db
    (fun _ _ _ _ hsrc h _ => .compound h (hr.src_any hsrc) (.inr hsrc) h₁ h₂ hal hk har)
    (fun _ _ _ _ h0 h hag => by subst h0; simpa using MRAt.compound (MLAt.done hl rfl hag) h (.inl rfl) h₁ h₂ hal hk har)
    (fun h0 h1 => by subst h0 h1; exact .compound hl hr h₁ h₂ hal hk har) hg ht

/-- The index of a typed `p += i` is an `int` operand of `Typed`. -/
theorem ptrCompound_idx {am mem : Bool} {Y : Typed.Ctx} {lv i : Ast.Expr} {sz sub ty c l}
    (h : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.ptrCompoundAssign lv i sz sub) ty c l) bf) : Typed.expr Y i fl false vo am bf = true ∧ Typed.isIntTy Y.P.enums i vo = true := by
  rcases h with h | h | h | h | h
  · cases fl <;>
      simp only [Typed.expr, Typed.fltNode, Typed.node', Bool.and_eq_true, Bool.false_eq_true, ite_false] at h <;>
      exact ⟨h.1.1.1.1.2, h.1.1.1.2⟩
  · simp [Typed.lvalue] at h
  · simp [Typed.callee] at h
  · simp [AggSrcT] at h
  · simp [Typed.bfLvalue] at h

/-- The element size of a typed `p += i` is positive. -/
theorem ptrCompound_sz {am mem : Bool} {vo : Bool} {Y : Typed.Ctx} {lv i : Ast.Expr} {sz sub ty c l}
    (h : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.ptrCompoundAssign lv i sz sub) ty c l) bf) : 0 < sz := by
  rcases h with h | h | h | h | h
  · cases fl <;> simp only [Typed.expr, Typed.fltNode, Typed.node', Bool.and_eq_true, decide_eq_true_eq,
      Bool.false_eq_true, ite_false] at h <;> exact h.1.2
  · simp [Typed.lvalue] at h
  · simp [Typed.callee] at h
  · simp [AggSrcT] at h
  · simp [Typed.bfLvalue] at h

/-- The lowered index of a typed `p += i` has the lowered type of its
slice type (`lowR_valOkAt`; `lowR_valOkTAt` with the flag), for
`MRAt.ptrCompound`. -/
theorem ptrCompound_idx_valOk {am mem : Bool} {X : ECtx} (hT : X.T = Target.x86_64_linux) {Y : Typed.Ctx} (hE : X.P.enums = Y.P.enums) {lv i : Ast.Expr}
    {sz sub ty c l n code vi n'} : ∀ {fl : Bool}, LowRAt X fl i n code (some vi) n' →
      SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.ptrCompoundAssign lv i sz sub) ty c l) bf → ValOkAt Y.P.enums true i.ty (some vi)
  | false, hb, h => (lowR_valOkAt hT hE i hb (ptrCompound_idx h).1).toTrue (intTyAt_of (ptrCompound_idx h).2).choose_spec
  | true, hb, h => (lowR_valOkTAt hT hE i hb (ptrCompound_idx h).1).1.toTrue (intTyAt_of (ptrCompound_idx h).2).choose_spec

theorem dec_ptrCompound {am mem : Bool} {lv i sz sub ty kl ki n cl p n₁ ci vi n₂ al cx x n₃}
    (hl : MLAt X G ρ m fl kl n cl p n₁) (hr : MRAt X G ρ m fl ki n₁ ci (some vi) n₂) (hq : Seq2 cl ki)
    (hal : C.alignOf X.T X.P.enums lv.ty.ty = some al) (hx : PtrAddR (.temp ⟨n₂⟩) sz vi sub (n₂ + 1) cx x n₃)
    (hvi : ValOkAt X.P.enums true i.ty (some vi)) (da : DLAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kl n cl p n₁ bf) (db : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ ki n₁ ci (some vi) n₂ bf)
    (hg : GRAt L a bf (.op (.ptrCompoundAssign lv i sz sub) ty [kl, ki]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.ptrCompoundAssign lv i sz sub) ty [kl, ki]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.ptrCompoundAssign lv i sz sub) ty [kl, ki]) n
      (cl ++ ci ++ [.instr (.load (⟨n₂⟩ : Temp .ptr) p al .char)] ++ cx ++ [.instr (.store p x al)])
      (MRPAt X G fl n (some ⟨.ptr, x⟩) n₃) bf :=
  (dec_twoG (own := .instr (.load (⟨n₂⟩ : Temp .ptr) p al .char) :: (cx ++ [.instr (.store p x al)])) hq (MLAt.bounds hl).1 da db
    (fun _ _ _ _ hsrc h _ => by simpa using MRAt.ptrCompound h (hr.src_any hsrc) (.inr hsrc) hal hx hvi)
    (fun _ _ _ _ h0 h hag => by subst h0; simpa using MRAt.ptrCompound (MLAt.done hl rfl hag) h (.inl rfl) hal hx hvi)
    (fun h0 h1 => by subst h0 h1; exact .ptrCompound hl hr hal hx hvi) hg ht).code (by simp)

theorem dec_incDec {am mem : Bool} {fe : Bool} {pre inc lv ak ct ty kl n cl p n₁ wl sl wc sc al} (hl : MLAt X G ρ m fl kl n cl p n₁)
    (h₁ : styOf? X.P.enums X.T lv.ty.ty fl = some (.int wl sl)) (h₂ : styOf? X.P.enums X.T ct.ty fl = some (.int wc sc))
    (hal : C.alignOf X.T X.P.enums lv.ty.ty = some al) (hk : KindR ak (.int wc sc)) (d : DLAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kl n cl p n₁ bf)
    (hg : GRAt L a bf (.op (.incDec pre inc lv ak ct fe) ty [kl])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.incDec pre inc lv ak ct fe) ty [kl]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.incDec pre inc lv ak ct fe) ty [kl]) n
      (cl ++ [.instr (.load (⟨n₁⟩ : Temp (.int wl sl)) p al (readKind X.T X.P.enums lv.ty)),
          .instr (.set (⟨n₁ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₁⟩ : Temp (.int wl sl))))),
          .instr (.set (⟨n₁ + 2⟩ : Temp (.int wc sc))
            (.bin (if inc then .add else .sub) (.temp ⟨n₁ + 1⟩) (constOf wc sc 1))),
          .instr (.set (⟨n₁ + 3⟩ : Temp (.int wl sl)) (.conv (.temp (⟨n₁ + 2⟩ : Temp (.int wc sc))))),
          .instr (.store p (.temp (⟨n₁ + 3⟩ : Temp (.int wl sl))) al)])
      (MRPAt X G fl n (some (if pre then ⟨.int wl sl, .temp ⟨n₁ + 3⟩⟩ else ⟨.int wl sl, .temp ⟨n₁⟩⟩)) (n₁ + 4)) bf :=
  dec_oneL d (fun _ _ _ _ h => .incDec h h₁ h₂ hal hk) (fun h0 => by subst h0; exact .incDec hl h₁ h₂ hal hk) hg ht

theorem dec_ptrIncDec {am mem : Bool} {pre inc lv sz ty kl n cl p n₁ al} (hl : MLAt X G ρ m fl kl n cl p n₁)
    (hal : C.alignOf X.T X.P.enums lv.ty.ty = some al) (d : DLAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kl n cl p n₁ bf)
    (hg : GRAt L a bf (.op (.ptrIncDec pre inc lv sz) ty [kl])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.ptrIncDec pre inc lv sz) ty [kl]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.ptrIncDec pre inc lv sz) ty [kl]) n
      (cl ++ [.instr (.load (⟨n₁⟩ : Temp .ptr) p al .char),
          .instr (.ptrAdd ⟨n₁ + 1⟩ (.temp ⟨n₁⟩) (constOf .b64 true (if inc then 1 else -1)) sz none),
          .instr (.store p (.temp (⟨n₁ + 1⟩ : Temp .ptr)) al)])
      (MRPAt X G fl n (some ⟨.ptr, .temp (if pre then ⟨n₁ + 1⟩ else ⟨n₁⟩)⟩) (n₁ + 2)) bf :=
  dec_oneL d (fun _ _ _ _ h => .ptrIncDec h hal) (fun h0 => by subst h0; exact .ptrIncDec hl hal) hg ht

theorem dec_logAnd {am mem : Bool} {x y ty ka n ca va n₁ cc cv n₂ cb vb n₃ sb} (ha : MRAt X G ρ m fl ka n ca (some va) n₁)
    (hc : CondRAt fl va n₁ cc cv n₂) (hy : LowRAt X fl y (n₂ + 1) cb (some vb) n₃) (hsb : TruthRAt ⟨n₂⟩ fl vb sb)
    (d : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ ka n ca (some va) n₁ bf)
    (hg : GRAt L a bf (.op (.logAnd x y) ty [ka])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.logAnd x y) ty [ka]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.logAnd x y) ty [ka]) n
      (ca ++ cc ++ [.ite cv.2.2 (seqList (cb ++ [sb])) (.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 0)))])
      (MRPAt X G fl n (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃) bf :=
  (dec_oneR (own := cc ++ [.ite cv.2.2 (seqList (cb ++ [sb])) (.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 0)))])
    d (fun _ _ _ _ h => by simpa using MRAt.logAnd h hc hy hsb)
    (fun h0 => by subst h0; exact .cond (.logAnd ha hc hy hsb)) hg ht).code (by simp)

theorem dec_logOr {am mem : Bool} {x y ty ka n ca va n₁ cc cv n₂ cb vb n₃ sb} (ha : MRAt X G ρ m fl ka n ca (some va) n₁)
    (hc : CondRAt fl va n₁ cc cv n₂) (hy : LowRAt X fl y (n₂ + 1) cb (some vb) n₃) (hsb : TruthRAt ⟨n₂⟩ fl vb sb)
    (d : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ ka n ca (some va) n₁ bf)
    (hg : GRAt L a bf (.op (.logOr x y) ty [ka])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.logOr x y) ty [ka]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.logOr x y) ty [ka]) n
      (ca ++ cc ++ [.ite cv.2.2 (.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 1))) (seqList (cb ++ [sb]))])
      (MRPAt X G fl n (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃) bf :=
  (dec_oneR (own := cc ++ [.ite cv.2.2 (.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 1))) (seqList (cb ++ [sb]))])
    d (fun _ _ _ _ h => by simpa using MRAt.logOr h hc hy hsb)
    (fun h0 => by subst h0; exact .cond (.logOr ha hc hy hsb)) hg ht).code (by simp)

theorem dec_condVoid {am mem : Bool} {cnd x y ty kc n cc vc n₁ ct cv n₂ ca ra n₃ cb rb n₄} (hv : ty.ty = .void)
    (hk : MRAt X G ρ m fl kc n cc (some vc) n₁) (hc : CondRAt fl vc n₁ ct cv n₂) (hx : LowRAt X fl x n₂ ca ra n₃)
    (hy : LowRAt X fl y n₃ cb rb n₄) (d : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kc n cc (some vc) n₁ bf)
    (hg : GRAt L a bf (.op (.cond cnd x y) ty [kc])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.cond cnd x y) ty [kc]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.cond cnd x y) ty [kc]) n (cc ++ ct ++ [.ite cv.2.2 (seqList ca) (seqList cb)])
      (MRPAt X G fl n none n₄) bf :=
  (dec_oneR (own := ct ++ [.ite cv.2.2 (seqList ca) (seqList cb)])
    d (fun _ _ _ _ h => by simpa using MRAt.condVoid hv h hc hx hy)
    (fun h0 => by subst h0; exact .cond (.condVoid hv hk hc hx hy)) hg ht).code (by simp)

theorem dec_condVal {am mem : Bool} {cnd x y ty kc n cc vc n₁ ct cv n₂ t ca ea n₃ cb eb n₄} (hv : ty.ty ≠ .void)
    (hk : MRAt X G ρ m fl kc n cc (some vc) n₁) (hc : CondRAt fl vc n₁ ct cv n₂) (hs : styOf? X.P.enums X.T ty.ty fl = some t)
    (hx : LowRAt X fl x (n₂ + 1) ca (some ⟨t, ea⟩) n₃) (hy : LowRAt X fl y n₃ cb (some ⟨t, eb⟩) n₄)
    (d : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kc n cc (some vc) n₁ bf)
    (hg : GRAt L a bf (.op (.cond cnd x y) ty [kc])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.cond cnd x y) ty [kc]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.cond cnd x y) ty [kc]) n
      (cc ++ ct ++ [.ite cv.2.2 (seqList (ca ++ [.instr (.set (⟨n₂⟩ : Temp t) ea)]))
          (seqList (cb ++ [.instr (.set (⟨n₂⟩ : Temp t) eb)]))])
      (MRPAt X G fl n (some ⟨t, .temp ⟨n₂⟩⟩) n₄) bf :=
  (dec_oneR (own := ct ++ [.ite cv.2.2 (seqList (ca ++ [.instr (.set (⟨n₂⟩ : Temp t) ea)]))
          (seqList (cb ++ [.instr (.set (⟨n₂⟩ : Temp t) eb)]))])
    d (fun _ _ _ _ h => by simpa using MRAt.condVal hv h hc hs hx hy)
    (fun h0 => by subst h0; exact .cond (.condVal hv hk hc hs hx hy)) hg ht).code (by simp)

/-! #### The floats slice's nodes -/

theorem dec_fltConv {am mem : Bool} {cf fe : Bool} {rp} {ck e ty k n c v n₁ t st}
    (hck : ck = .intPromotion ∨ ck = .usualArith ∨ ck = .defaultArgPromotion ∨ ck = .assign ∨ ck = .cast)
    (h : MRAt X G ρ m true k n c (some v) n₁) (hs : styOf? X.P.enums X.T ty.ty true = some t) (hb : ty.ty ≠ .int .bool)
    (hst : FltConvR v t n₁ st) (hv : ValOkAt X.P.enums true e.ty (some v) ∧ FltOk X.P.enums e.ty (some v)) (d : DRAt L a X G Y ρ m ⟨true, vo, false, am, mem⟩ k n c (some v) n₁ bf)
    (hg : GRAt L a bf (.op (.conv ck e cf fe rp) ty [k])) (ht : TRAt Y ⟨true, vo, false, am, mem⟩ (.op (.conv ck e cf fe rp) ty [k]) bf) :
    DecompAt L a X G Y ρ m ⟨true, vo, false, am, mem⟩ (.op (.conv ck e cf fe rp) ty [k]) n (c ++ [st])
      (MRPAt X G true n (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1)) bf :=
  dec_oneR d (fun _ _ _ _ h => .fltConv hck h hs hb hst hv) (fun h0 => by subst h0; exact .fltConv hck h hs hb hst hv) hg ht

theorem dec_fneg {am mem : Bool} {ak e ty k n c f x n₁} (h : MRAt X G ρ m true k n c (some ⟨.flt f, x⟩) n₁)
    (hk : C.arithFltOf X.T ak = some f) (d : DRAt L a X G Y ρ m ⟨true, vo, false, am, mem⟩ k n c (some ⟨.flt f, x⟩) n₁ bf)
    (hg : GRAt L a bf (.op (.unary .neg ak e) ty [k])) (ht : TRAt Y ⟨true, vo, false, am, mem⟩ (.op (.unary .neg ak e) ty [k]) bf) :
    DecompAt L a X G Y ρ m ⟨true, vo, false, am, mem⟩ (.op (.unary .neg ak e) ty [k]) n
      (c ++ [.instr (.set (⟨n₁⟩ : Temp (.flt f)) (.fneg x))]) (MRPAt X G true n (some ⟨.flt f, .temp ⟨n₁⟩⟩) (n₁ + 1)) bf :=
  dec_oneR d (fun _ _ _ _ h => .fneg h hk) (fun h0 => by subst h0; exact .fneg h hk) hg ht

theorem dec_farith {am mem : Bool} {fe : Bool} {op ak x y ty ka kb n ca f ea n₁ cb eb n₂ o}
    (ha : MRAt X G ρ m true ka n ca (some ⟨.flt f, ea⟩) n₁) (hb : MRAt X G ρ m true kb n₁ cb (some ⟨.flt f, eb⟩) n₂)
    (hs : Seq2 ca kb) (hk : C.arithFltOf X.T ak = some f) (ho : fbinOf op = some o)
    (da : DRAt L a X G Y ρ m ⟨true, vo, false, am, mem⟩ ka n ca (some ⟨.flt f, ea⟩) n₁ bf)
    (db : DRAt L a X G Y ρ m ⟨true, vo, false, am, mem⟩ kb n₁ cb (some ⟨.flt f, eb⟩) n₂ bf)
    (hg : GRAt L a bf (.op (.arith op ak x y fe) ty [ka, kb])) (ht : TRAt Y ⟨true, vo, false, am, mem⟩ (.op (.arith op ak x y fe) ty [ka, kb]) bf) :
    DecompAt L a X G Y ρ m ⟨true, vo, false, am, mem⟩ (.op (.arith op ak x y fe) ty [ka, kb]) n (ca ++ cb ++ [.instr (.farith ⟨n₂⟩ o ea eb)])
      (MRPAt X G true n (some ⟨.flt f, .temp ⟨n₂⟩⟩) (n₂ + 1)) bf :=
  dec_twoG hs (MRAt.bounds ha).1 da db (fun _ _ _ _ hsrc h _ => .farith h (hb.src_any hsrc) (.inr hsrc) hk ho)
    (fun _ _ _ _ h0 h hag => by subst h0; simpa using MRAt.farith (MRAt.done ha rfl hag) h (.inl rfl) hk ho)
    (fun h0 h1 => by subst h0 h1; exact .farith ha hb hk ho) hg ht

theorem dec_fcmp {am mem : Bool} {fe : Bool} {op ck x y ty ka kb n ca f ea n₁ cb eb n₂} (hck : ck ≠ .pointer)
    (ha : MRAt X G ρ m true ka n ca (some ⟨.flt f, ea⟩) n₁) (hb : MRAt X G ρ m true kb n₁ cb (some ⟨.flt f, eb⟩) n₂)
    (hs : Seq2 ca kb) (hk : C.cmpFltOf X.T ck = some f)
    (da : DRAt L a X G Y ρ m ⟨true, vo, false, am, mem⟩ ka n ca (some ⟨.flt f, ea⟩) n₁ bf)
    (db : DRAt L a X G Y ρ m ⟨true, vo, false, am, mem⟩ kb n₁ cb (some ⟨.flt f, eb⟩) n₂ bf)
    (hg : GRAt L a bf (.op (.cmp op ck x y fe) ty [ka, kb])) (ht : TRAt Y ⟨true, vo, false, am, mem⟩ (.op (.cmp op ck x y fe) ty [ka, kb]) bf) :
    DecompAt L a X G Y ρ m ⟨true, vo, false, am, mem⟩ (.op (.cmp op ck x y fe) ty [ka, kb]) n
      (ca ++ cb ++ [.instr (.set (⟨n₂⟩ : Temp .cint) (.fcmp (cmpOf op) ea eb))])
      (MRPAt X G true n (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)) bf :=
  dec_twoG hs (MRAt.bounds ha).1 da db (fun _ _ _ _ hsrc h _ => .fcmp hck h (hb.src_any hsrc) (.inr hsrc) hk)
    (fun _ _ _ _ h0 h hag => by subst h0; simpa using MRAt.fcmp hck (MRAt.done ha rfl hag) h (.inl rfl) hk)
    (fun h0 h1 => by subst h0 h1; exact .fcmp hck ha hb hk) hg ht

theorem dec_fcompound {am mem : Bool} {fe : Bool} {op ak lv rv ct tc fc ty kl kr n cl p n₁ cr f er n₂ tl al o y z}
    (hl : MLAt X G ρ m true kl n cl p n₁) (hr : MRAt X G ρ m true kr n₁ cr (some ⟨.flt f, er⟩) n₂) (hq : Seq2 cl kr)
    (h₁ : styOf? X.P.enums X.T lv.ty.ty true = some tl) (h₂ : styOf? X.P.enums X.T ct.ty true = some (.flt f))
    (hb : lv.ty.ty ≠ .int .bool) (hal : C.alignOf X.T X.P.enums lv.ty.ty = some al) (hk : C.arithFltOf X.T ak = some f)
    (ho : fbinOf op = some o) (hy : FltConvR ⟨tl, .temp ⟨n₂⟩⟩ (.flt f) (n₂ + 1) y)
    (hz : FltConvR ⟨.flt f, .temp ⟨n₂ + 2⟩⟩ tl (n₂ + 3) z)
    (da : DLAt L a X G Y ρ m ⟨true, vo, false, am, mem⟩ kl n cl p n₁ bf) (db : DRAt L a X G Y ρ m ⟨true, vo, false, am, mem⟩ kr n₁ cr (some ⟨.flt f, er⟩) n₂ bf)
    (hg : GRAt L a bf (.op (.compoundAssign op ak lv rv ct tc fc fe) ty [kl, kr]))
    (ht : TRAt Y ⟨true, vo, false, am, mem⟩ (.op (.compoundAssign op ak lv rv ct tc fc fe) ty [kl, kr]) bf) :
    DecompAt L a X G Y ρ m ⟨true, vo, false, am, mem⟩ (.op (.compoundAssign op ak lv rv ct tc fc fe) ty [kl, kr]) n
      (cl ++ cr ++ [.instr (.load (⟨n₂⟩ : Temp tl) p al (readKind X.T X.P.enums lv.ty)), y,
          .instr (.farith ⟨n₂ + 2⟩ o (.temp (⟨n₂ + 1⟩ : Temp (.flt f))) er), z,
          .instr (.store p (.temp (⟨n₂ + 3⟩ : Temp tl)) al)])
      (MRPAt X G true n (some ⟨tl, .temp ⟨n₂ + 3⟩⟩) (n₂ + 4)) bf :=
  dec_twoG hq (MLAt.bounds hl).1 da db
    (fun _ _ _ _ hsrc h _ => .fcompound h (hr.src_any hsrc) (.inr hsrc) h₁ h₂ hb hal hk ho hy hz)
    (fun _ _ _ _ h0 h hag => by
      subst h0; simpa using MRAt.fcompound (MLAt.done hl rfl hag) h (.inl rfl) h₁ h₂ hb hal hk ho hy hz)
    (fun h0 h1 => by subst h0 h1; exact .fcompound hl hr h₁ h₂ hb hal hk ho hy hz) hg ht

theorem dec_fincDec {am mem : Bool} {fe : Bool} {pre inc lv ak ct ty kl n cl p n₁ f al} (hl : MLAt X G ρ m true kl n cl p n₁)
    (h₁ : styOf? X.P.enums X.T lv.ty.ty true = some (.flt f)) (h₂ : styOf? X.P.enums X.T ct.ty true = some (.flt f))
    (hal : C.alignOf X.T X.P.enums lv.ty.ty = some al) (hk : C.arithFltOf X.T ak = some f)
    (d : DLAt L a X G Y ρ m ⟨true, vo, false, am, mem⟩ kl n cl p n₁ bf)
    (hg : GRAt L a bf (.op (.incDec pre inc lv ak ct fe) ty [kl])) (ht : TRAt Y ⟨true, vo, false, am, mem⟩ (.op (.incDec pre inc lv ak ct fe) ty [kl]) bf) :
    DecompAt L a X G Y ρ m ⟨true, vo, false, am, mem⟩ (.op (.incDec pre inc lv ak ct fe) ty [kl]) n
      (cl ++ [.instr (.load (⟨n₁⟩ : Temp (.flt f)) p al (readKind X.T X.P.enums lv.ty)),
          .instr (.farith ⟨n₁ + 1⟩ (if inc then .add else .sub) (.temp ⟨n₁⟩) (fltOneE f)),
          .instr (.store p (.temp (⟨n₁ + 1⟩ : Temp (.flt f))) al)])
      (MRPAt X G true n (some (if pre then ⟨.flt f, .temp ⟨n₁ + 1⟩⟩ else ⟨.flt f, .temp ⟨n₁⟩⟩)) (n₁ + 2)) bf :=
  dec_oneL d (fun _ _ _ _ h => .fincDec h h₁ h₂ hal hk) (fun h0 => by subst h0; exact .fincDec hl h₁ h₂ hal hk) hg ht

/-! #### The bit-field accesses (BF-4b-ii)

An access's designator operand is under its bit-field node
(`.op (.bitField x c i) bty [k]`), which has no code or head of its own:
the designator's code runs first (then, for an assignment, the right
operand's), and the whole access is the head. -/

/-- One designator operand under a bit-field node, then the enclosing
access's own code. -/
theorem dec_oneBf {am mem : Bool} {nd ty x c' i bty k n cl p n₁ own r n'}
    (d : DLAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ k n cl p n₁ bf)
    (hf : ∀ ρ' m' e c, MLAt X G ρ' m' fl e n c p n₁ → MRAt X G ρ' m' fl (.op nd ty [.op (.bitField x c' i) bty [e]]) n (c ++ own) r n')
    (hb : cl = [] → OwnAt X G ρ m fl (.op nd ty [.op (.bitField x c' i) bty [k]]) n own r n')
    (hg : GRAt L a bf (.op nd ty [.op (.bitField x c' i) bty [k]])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op nd ty [.op (.bitField x c' i) bty [k]]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op nd ty [.op (.bitField x c' i) bty [k]]) n (cl ++ own) (MRPAt X G fl n r n') bf :=
  have hgb : GRAt L a bf (.op (.bitField x c' i) bty [k]) := gr_kid hg (by simp)
  have htb : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.bitField x c' i) bty [k]) bf := tr_kid ht (by simp)
  dec_one (K₁ := fun k => .op nd ty [.op (.bitField x c' i) bty [k]]) ((isCtx_one _ _).comp (isCtx_one _ _)) (Nat.le_refl _)
    (fun h => d h (gr_kid hgb (by simp)) (tr_kid htb (by simp)))
    (fun ρ' m' e c h _ => hf ρ' m' e c h) (fun h0 => DecompAt.own (hb h0) hg ht)

/-- A designator operand under a bit-field node and a value operand,
left to right, then the enclosing access's own code. -/
theorem dec_twoBf {am mem : Bool} {nd ty x c' i bty kl kr n cl p n₁ cr r₁ n₂ own r n'}
    (hs : Seq2 cl kr) (hb₁ : n ≤ n₁)
    (dl : DLAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kl n cl p n₁ bf) (dr : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kr n₁ cr r₁ n₂ bf)
    (hfa : ∀ ρ' m' e c, IsSrc kr → MLAt X G ρ' m' fl e n c p n₁ →
      MRAt X G ρ' m' fl (.op nd ty [.op (.bitField x c' i) bty [e], kr]) n (c ++ cr ++ own) r n')
    (hfb : ∀ ρ' m' e c, cl = [] → MRAt X G ρ' m' fl e n₁ c r₁ n₂ → AgreeBelow n₁ ρ ρ' →
      MRAt X G ρ' m' fl (.op nd ty [.op (.bitField x c' i) bty [kl], e]) n (c ++ own) r n')
    (hb : cl = [] → cr = [] → OwnAt X G ρ m fl (.op nd ty [.op (.bitField x c' i) bty [kl], kr]) n own r n')
    (hg : GRAt L a bf (.op nd ty [.op (.bitField x c' i) bty [kl], kr]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op nd ty [.op (.bitField x c' i) bty [kl], kr]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op nd ty [.op (.bitField x c' i) bty [kl], kr]) n (cl ++ cr ++ own)
      (MRPAt X G fl n r n') bf :=
  have hgb : GRAt L a bf (.op (.bitField x c' i) bty [kl]) := gr_kid hg (by simp)
  have htb : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.bitField x c' i) bty [kl]) bf := tr_kid ht (by simp)
  dec_two (Pa := fun ρ' m' e c => ∃ k', e = .op (.bitField x c' i) bty [k'] ∧ MLAt X G ρ' m' fl k' n c p n₁)
    (Nat.le_refl _) hb₁ hs
    (fun h => (DecompAt.lift (isCtx_one _ _) (Nat.le_refl _) (dl h (gr_kid hgb (by simp)) (tr_kid htb (by simp)))
      (rest := []) fun _ _ e _ h _ => ⟨e, rfl, by simpa using h⟩).code (by simp))
    (fun h => dr h (gr_kid hg (by simp)) (tr_kid ht (by simp)))
    (fun ρ' m' _ c hk ⟨k', he, hp⟩ _ => by subst he; simpa using hfa ρ' m' k' c hk hp) hfb
    (fun h0 h1 => DecompAt.own (hb h0 h1) hg ht)

theorem dec_bfload {am mem : Bool} {cf fe rp ty x c' i bty c₀ l₀ k n cl p n₁ bo sz w s} (hl : MLAt X G ρ m fl k n cl p n₁)
    (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bo, sz, w, s))
    (d : DLAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ k n cl p n₁ bf)
    (hg : GRAt L a bf (.op (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty [.op (.bitField x c' i) bty [k]]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty [.op (.bitField x c' i) bty [k]]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty [.op (.bitField x c' i) bty [k]]) n
      (cl ++ [.instr (.bfload (⟨n₁⟩ : Temp (.int w s)) p bo sz)]) (MRPAt X G fl n (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1)) bf :=
  dec_oneBf d (fun _ _ _ _ h => .bfload h hb) (fun h0 => by subst h0; exact .bfload hl hb) hg ht

theorem dec_bfassign {am mem : Bool} {rv ty x c' i bty c₀ l₀ kl kr n cl p n₁ cr n₂ bo sz w s} {v : Expr (.int w s)}
    (hl : MLAt X G ρ m fl kl n cl p n₁) (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bo, sz, w, s))
    (hr : MRAt X G ρ m fl kr n₁ cr (some ⟨.int w s, v⟩) n₂) (hq : Seq2 cl kr)
    (dl : DLAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kl n cl p n₁ bf)
    (dr : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kr n₁ cr (some ⟨.int w s, v⟩) n₂ bf)
    (hg : GRAt L a bf (.op (.assign (.mk (.bitField x c' i) bty c₀ l₀) rv) ty [.op (.bitField x c' i) bty [kl], kr]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.assign (.mk (.bitField x c' i) bty c₀ l₀) rv) ty [.op (.bitField x c' i) bty [kl], kr]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.assign (.mk (.bitField x c' i) bty c₀ l₀) rv) ty [.op (.bitField x c' i) bty [kl], kr]) n
      (cl ++ cr ++ [.instr (.bfstore p v bo sz false), .instr (.bfload (⟨n₂⟩ : Temp (.int w s)) p bo sz)])
      (MRPAt X G fl n (some ⟨.int w s, .temp ⟨n₂⟩⟩) (n₂ + 1)) bf :=
  dec_twoBf hq (MLAt.bounds hl).1 dl dr
    (fun _ _ _ _ hsrc h => .bfassign h hb (hr.src_any hsrc) (.inr hsrc))
    (fun _ _ _ _ h0 h hag => by subst h0; simpa using MRAt.bfassign (MLAt.done hl rfl hag) hb h (.inl rfl))
    (fun h0 h1 => by subst h0 h1; exact .bfassign hl hb hr) hg ht

theorem dec_bfcompound {am mem : Bool} {op k rv ct tc fc fe ty x c' i bty c₀ l₀ kl kr n cl p n₁ cr vr n₂ bo sz w s wc sc er}
    (hl : MLAt X G ρ m fl kl n cl p n₁) (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bo, sz, w, s))
    (hr : MRAt X G ρ m fl kr n₁ cr (some vr) n₂) (hq : Seq2 cl kr) (h₂ : styOf? X.P.enums X.T ct.ty fl = some (.int wc sc))
    (hk : KindR k (.int wc sc)) (har : ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩)
    (dl : DLAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kl n cl p n₁ bf) (dr : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kr n₁ cr (some vr) n₂ bf)
    (hg : GRAt L a bf (.op (.compoundAssign op k (.mk (.bitField x c' i) bty c₀ l₀) rv ct tc fc fe) ty [.op (.bitField x c' i) bty [kl], kr]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.compoundAssign op k (.mk (.bitField x c' i) bty c₀ l₀) rv ct tc fc fe) ty [.op (.bitField x c' i) bty [kl], kr]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.compoundAssign op k (.mk (.bitField x c' i) bty c₀ l₀) rv ct tc fc fe) ty [.op (.bitField x c' i) bty [kl], kr]) n
      (cl ++ cr ++ [.instr (.bfload (⟨n₂⟩ : Temp (.int w s)) p bo sz),
          .instr (.set (⟨n₂ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₂⟩ : Temp (.int w s))))),
          .instr (.set (⟨n₂ + 2⟩ : Temp (.int wc sc)) er),
          .instr (.set (⟨n₂ + 3⟩ : Temp (.int w s)) (.conv (.temp (⟨n₂ + 2⟩ : Temp (.int wc sc))))),
          .instr (.bfstore p (.temp (⟨n₂ + 3⟩ : Temp (.int w s))) bo sz false),
          .instr (.bfload (⟨n₂ + 4⟩ : Temp (.int w s)) p bo sz)])
      (MRPAt X G fl n (some ⟨.int w s, .temp ⟨n₂ + 4⟩⟩) (n₂ + 5)) bf :=
  dec_twoBf hq (MLAt.bounds hl).1 dl dr
    (fun _ _ _ _ hsrc h => .bfcompound h hb (hr.src_any hsrc) (.inr hsrc) h₂ hk har)
    (fun _ _ _ _ h0 h hag => by subst h0; simpa using MRAt.bfcompound (MLAt.done hl rfl hag) hb h (.inl rfl) h₂ hk har)
    (fun h0 h1 => by subst h0 h1; exact .bfcompound hl hb hr h₂ hk har) hg ht

theorem dec_bfincDec {am mem : Bool} {pre inc k ct fe ty x c' i bty c₀ l₀ kl n cl p n₁ bo sz w s wc sc}
    (hl : MLAt X G ρ m fl kl n cl p n₁) (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bo, sz, w, s))
    (h₂ : styOf? X.P.enums X.T ct.ty fl = some (.int wc sc)) (hk : KindR k (.int wc sc))
    (d : DLAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kl n cl p n₁ bf)
    (hg : GRAt L a bf (.op (.incDec pre inc (.mk (.bitField x c' i) bty c₀ l₀) k ct fe) ty [.op (.bitField x c' i) bty [kl]]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.incDec pre inc (.mk (.bitField x c' i) bty c₀ l₀) k ct fe) ty [.op (.bitField x c' i) bty [kl]]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.incDec pre inc (.mk (.bitField x c' i) bty c₀ l₀) k ct fe) ty [.op (.bitField x c' i) bty [kl]]) n
      (cl ++ [.instr (.bfload (⟨n₁⟩ : Temp (.int w s)) p bo sz),
          .instr (.set (⟨n₁ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₁⟩ : Temp (.int w s))))),
          .instr (.set (⟨n₁ + 2⟩ : Temp (.int wc sc))
            (.bin (if inc then .add else .sub) (.temp ⟨n₁ + 1⟩) (constOf wc sc 1))),
          .instr (.set (⟨n₁ + 3⟩ : Temp (.int w s)) (.conv (.temp (⟨n₁ + 2⟩ : Temp (.int wc sc))))),
          .instr (.bfstore p (.temp (⟨n₁ + 3⟩ : Temp (.int w s))) bo sz false),
          .instr (.bfload (⟨n₁ + 4⟩ : Temp (.int w s)) p bo sz)])
      (MRPAt X G fl n (some (if pre then ⟨.int w s, .temp ⟨n₁ + 4⟩⟩ else ⟨.int w s, .temp ⟨n₁⟩⟩)) (n₁ + 5)) bf :=
  dec_oneBf d (fun _ _ _ _ h => .bfincDec h hb h₂ hk) (fun h0 => by subst h0; exact .bfincDec hl hb h₂ hk) hg ht

/-- **A bit-field designator operand of a node, unfolded** (`C.kidsOf
(.bitField x c i) = some [x]`), in the context `K` of its node: a redex
step that keeps the memory, the node's invariant (`GRAt`) kept; at
`bf := true` the designator unfolded is `GRAt.bfd`. -/
theorem gr_unfoldBf (m₀ : C.Mem) {K : C.RExpr → C.RExpr} (hK : IsCtx K) {x c' i bty c₀ l₀}
    (hg : GRAt L a bf (K (.src (.mk (.bitField x c' i) bty c₀ l₀)))) (hro : (K (.src (.mk (.bitField x c' i) bty c₀ l₀))).rmwOpen = false) :
    GRAt L a bf (K (.op (.bitField x c' i) bty [.src x])) := by
  obtain ⟨h1, h2⟩ := plug_GR (hK _ (.op (.bitField x c' i) bty [.src x])) hg
  exact h2 (red_GR (m := m₀) (m' := m₀) (C.Red.unfold (es := [x]) rfl) h1) (fun h => by cases h with | src h => cases h)
    (fun _ => by simp [NotLv]) rfl (.inl hro) (fun _ _ => trivial)

/-- The typing of a bit-field designator (at `bf := true`, `SrcTAt`'s
fifth case, `Typed.bfLvalue`; its structure or union designator `x` is a
`Typed.lvalue`), unfolded. -/
theorem tr_unfoldBf {am mem : Bool} {x c' i bty c₀ l₀} (h : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.bitField x c' i) bty c₀ l₀) bf) :
    TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.bitField x c' i) bty [.src x]) bf :=
  .op ⟨c₀, l₀, h⟩ fun k hk => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; subst hk; exact .src (srcT_kids h rfl x (by simp))

/-- A comma: its first operand's code, then C evaluates the operand and
takes `commaL`, and the second operand runs. -/
theorem dec_comma {am mem : Bool} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) {x y ty ka n ca ra n₁ cb rb n₂} (ha : MRAt X G ρ m fl ka n ca ra n₁)
    (hy : LowRAt X fl y n₁ cb rb n₂) (hc : ca ++ cb ≠ []) (d : DRAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ ka n ca ra n₁ bf)
    (dy : cb ≠ [] → GRAt L a bf (.src y) → TRAt Y ⟨fl, vo, false, am, mem⟩ (.src y) bf → DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.src y) n₁ cb (MRPAt X G fl n₁ rb n₂) bf)
    (hg : GRAt L a bf (.op (.comma x y) ty [ka])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.comma x y) ty [ka]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.comma x y) ty [ka]) n (ca ++ cb) (MRPAt X G fl n rb n₂) bf := by
  by_cases h0 : ca = []
  · subst h0
    have h1 : cb ≠ [] := by simpa using hc
    have hn := (MRAt.bounds ha).1
    rcases MRAt.catchUp (m := m) hA hE ha rfl (gr_kid hg (by simp)) (tr_kid ht (by simp)) with ⟨v, fp, hs, -⟩ | hw
    · obtain ⟨⟨c, l, hst⟩, -⟩ := tr_op ht
      have hgy : GRAt L a bf (.src y) := .src ((gr_op hg).2.1 y (by simp [seqRest]))
      have hty : TRAt Y ⟨fl, vo, false, am, mem⟩ (.src y) bf := .src (srcT_seqRest hst y (by simp [seqRest]))
      refine DecompAt.pre ((hs.ctx (isCtx_one _ _)).trans (.single (RStep.red (C.Red.commaL (k := .val v fp) rfl)))) ?_
      have := DecompAt.lift (IsCtx.seqd (.comma x y) ty fp.settle) hn (dy h1 hgy hty) (rest := [])
        (Q := MRPAt X G fl n rb n₂) fun _ _ _ _ h _ => by simpa using MRAt.commaRight hn h
      simpa using this
    · exact .inl (hw.ctx (isCtx_one _ _))
  · exact DecompAt.lift (isCtx_one _ _) (Nat.le_refl _) (d h0 (gr_kid hg (by simp)) (tr_kid ht (by simp)))
      fun _ _ _ _ h _ => MRAt.comma h hy

theorem DecompAt.lo {F : Progress.Flags} {k : C.RExpr} {lo lo' : Nat} {code : List St} {P} (hlo : lo' ≤ lo)
    (h : DecompAt L a X G Y ρ m F k lo code P bf) : DecompAt L a X G Y ρ m F k lo' code P bf :=
  (DecompAt.lift IsCtx.id hlo h (rest := []) (Q := P) fun _ _ _ _ hp _ => by simpa using hp).code (by simp)

/-- A call: the callee's code, the arguments', then the call. -/
theorem dec_call {am mem : Bool} {nd ty kf ks n cc callee n₁ ca vs n₂ s r n'} (hcal : MCalleeAt X G ρ m fl kf n cc callee n₁)
    (hargs : MArgsAt X G ρ m fl ks n₁ ca vs n₂) (hq : cc = [] ∨ ∀ k ∈ ks, IsSrc k)
    (hmk : ∀ ρ' m' kf' ks' cc' ca', MCalleeAt X G ρ' m' fl kf' n cc' callee n₁ → MArgsAt X G ρ' m' fl ks' n₁ ca' vs n₂ →
      (cc' = [] ∨ ∀ k ∈ ks', IsSrc k) → MRAt X G ρ' m' fl (.op nd ty (kf' :: ks')) n (cc' ++ ca' ++ [s]) r n')
    (hown : cc = [] → ca = [] → OwnAt X G ρ m fl (.op nd ty (kf :: ks)) n [s] r n')
    (df : DCAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kf n cc callee n₁ bf)
    (dargs : cc = [] → ca ≠ [] →
      (∀ ρ' m' ks' c, MArgsAt X G ρ' m' fl ks' n₁ c vs n₂ → AgreeBelow n₁ ρ ρ' →
        MRAt X G ρ' m' fl (.op nd ty ([kf] ++ ks')) n (c ++ [s]) r n') →
      DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op nd ty ([kf] ++ ks)) n₁ ca (fun ρ' m' e c => MRAt X G ρ' m' fl e n (c ++ [s]) r n') bf)
    (hg : GRAt L a bf (.op nd ty (kf :: ks))) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op nd ty (kf :: ks)) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op nd ty (kf :: ks)) n (cc ++ ca ++ [s]) (MRPAt X G fl n r n') bf := by
  by_cases h0 : cc = []
  · subst h0
    by_cases h1 : ca = []
    · subst h1; simpa using DecompAt.own (hown rfl rfl) hg ht
    · have d := dargs rfl h1 fun ρ' m' ks' c h ag => by
        simpa using hmk ρ' m' kf ks' [] c (MCalleeAt.done hcal ag) h (.inl rfl)
      have := DecompAt.lift IsCtx.id (MCalleeAt.bounds hcal).1 d (rest := [s]) (Q := MRPAt X G fl n r n')
        fun _ _ _ _ hp _ => hp
      simpa using this
  · have hsrc := hq.resolve_left h0
    have hK : IsCtx (fun x => C.RExpr.op nd ty (x :: ks)) := by simpa using isCtx_mid nd ty [] ks
    have := DecompAt.lift hK (Nat.le_refl _) (df h0 (gr_kid hg (by simp)) (tr_kid ht (by simp))) (rest := ca ++ [s])
      (Q := MRPAt X G fl n r n') fun ρ' m' e c h _ => by
        simpa using hmk ρ' m' e ks c ca h (hargs.src_any hsrc) (.inr hsrc)
    simpa using this

/-- An overflow-checking builtin: the operands' code, then its own. -/
theorem dec_ovf {am mem : Bool} {nm : String} {fe : Bool} {o x₁ x₂ x₃ ty ks n ca wa sa ea wb sb eb ep n₁ k pq wk sk al es}
    (hk : C.ovfTarget [x₁, x₂, x₃] = some (k, pq))
    (hargs : MArgsAt X G ρ m fl ks n ca [⟨.int wa sa, ea⟩, ⟨.int wb sb, eb⟩, ⟨.ptr, ep⟩] n₁)
    (hs : styOf? X.P.enums X.T pq.ty fl = some (.int wk sk)) (hal : C.alignOf X.T X.P.enums pq.ty = some al)
    (hes : Overflow.sets o ea eb wk sk n₁ = some es)
    (dargs : ca ≠ [] →
      (∀ ρ' m' ks' c, MArgsAt X G ρ' m' fl ks' n c [⟨.int wa sa, ea⟩, ⟨.int wb sb, eb⟩, ⟨.ptr, ep⟩] n₁ →
        AgreeBelow n ρ ρ' →
        MRAt X G ρ' m' fl (.op (.builtin (.overflow o) ⟨[x₁, x₂, x₃]⟩ nm fe) ty ([] ++ ks')) n
          (c ++ Overflow.code n₁ es wk sk (Overflow.rkOff o) ep al)
          (some ⟨.int .b8 false, .temp ⟨n₁ + es.length - 1⟩⟩) (n₁ + es.length)) →
      DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.builtin (.overflow o) ⟨[x₁, x₂, x₃]⟩ nm fe) ty ([] ++ ks)) n ca
        (fun ρ' m' e c => MRAt X G ρ' m' fl e n (c ++ Overflow.code n₁ es wk sk (Overflow.rkOff o) ep al)
          (some ⟨.int .b8 false, .temp ⟨n₁ + es.length - 1⟩⟩) (n₁ + es.length)) bf)
    (hg : GRAt L a bf (.op (.builtin (.overflow o) ⟨[x₁, x₂, x₃]⟩ nm fe) ty ks))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.builtin (.overflow o) ⟨[x₁, x₂, x₃]⟩ nm fe) ty ks) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.builtin (.overflow o) ⟨[x₁, x₂, x₃]⟩ nm fe) ty ks) n
      (ca ++ Overflow.code n₁ es wk sk (Overflow.rkOff o) ep al)
      (MRPAt X G fl n (some ⟨.int .b8 false, .temp ⟨n₁ + es.length - 1⟩⟩) (n₁ + es.length)) bf := by
  by_cases h0 : ca = []
  · subst h0; simpa using DecompAt.own (.ovf (.start hk hargs hs hal hes)) hg ht
  · have d := dargs h0 fun ρ' m' ks' c h _ => by simpa using MRAt.overflow hk h hs hal hes
    have := DecompAt.lift IsCtx.id (Nat.le_refl _) d (rest := Overflow.code n₁ es wk sk (Overflow.rkOff o) ep al)
      (Q := MRPAt X G fl n (some ⟨.int .b8 false, .temp ⟨n₁ + es.length - 1⟩⟩) (n₁ + es.length))
      fun _ _ _ _ hp _ => hp
    simpa using this

/-- `__builtin_memcpy`: the operands' code, then the `copy`. -/
theorem dec_copy {am mem : Bool} {d s k ty ks n ca pd ps v n₁ nm fe} (hv : Frontend.Slice.memcpyLen? X.P.enums k = some v)
    (hargs : MArgsAt X G ρ m fl ks n ca [⟨.ptr, pd⟩, ⟨.ptr, ps⟩, ⟨.int .b64 false, constOf .b64 false v⟩] n₁)
    (dargs : ca ≠ [] →
      (∀ ρ' m' ks' c, MArgsAt X G ρ' m' fl ks' n c [⟨.ptr, pd⟩, ⟨.ptr, ps⟩, ⟨.int .b64 false, constOf .b64 false v⟩] n₁ →
        AgreeBelow n ρ ρ' →
        MRAt X G ρ' m' fl (.op (.builtin .memcpy ⟨[d, s, k]⟩ nm fe) ty ([] ++ ks')) n
          (c ++ [.instr (.copy pd ps (BitVec.ofInt 64 v).toNat [])]) (some ⟨.ptr, pd⟩) n₁) →
      DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.builtin .memcpy ⟨[d, s, k]⟩ nm fe) ty ([] ++ ks)) n ca
        (fun ρ' m' e c => MRAt X G ρ' m' fl e n (c ++ [.instr (.copy pd ps (BitVec.ofInt 64 v).toNat [])])
          (some ⟨.ptr, pd⟩) n₁) bf)
    (hg : GRAt L a bf (.op (.builtin .memcpy ⟨[d, s, k]⟩ nm fe) ty ks))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.builtin .memcpy ⟨[d, s, k]⟩ nm fe) ty ks) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.builtin .memcpy ⟨[d, s, k]⟩ nm fe) ty ks) n
      (ca ++ [.instr (.copy pd ps (BitVec.ofInt 64 v).toNat [])]) (MRPAt X G fl n (some ⟨.ptr, pd⟩) n₁) bf := by
  by_cases h0 : ca = []
  · subst h0; simpa using DecompAt.own (.copy (.start hv hargs)) hg ht
  · have d := dargs h0 fun ρ' m' ks' c h _ => by simpa using MRAt.memcpy hv h
    have := DecompAt.lift IsCtx.id (Nat.le_refl _) d (rest := [.instr (.copy pd ps (BitVec.ofInt 64 v).toNat [])])
      (Q := MRPAt X G fl n (some ⟨.ptr, pd⟩) n₁) fun _ _ _ _ hp _ => hp
    simpa using this

/-- `__builtin_va_copy`: the operands' code, then the `vaCopy`. -/
theorem dec_vaCopy {am mem : Bool} {d s ty ks n ca pd ps n₁ nm fe}
    (hargs : MArgsAt X G ρ m fl ks n ca [⟨.ptr, pd⟩, ⟨.ptr, ps⟩] n₁)
    (dargs : ca ≠ [] →
      (∀ ρ' m' ks' c, MArgsAt X G ρ' m' fl ks' n c [⟨.ptr, pd⟩, ⟨.ptr, ps⟩] n₁ →
        AgreeBelow n ρ ρ' →
        MRAt X G ρ' m' fl (.op (.builtin .vaCopy ⟨[d, s]⟩ nm fe) ty ([] ++ ks')) n
          (c ++ [.instr (.vaCopy pd ps)]) none n₁) →
      DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.builtin .vaCopy ⟨[d, s]⟩ nm fe) ty ([] ++ ks)) n ca
        (fun ρ' m' e c => MRAt X G ρ' m' fl e n (c ++ [.instr (.vaCopy pd ps)]) none n₁) bf)
    (hg : GRAt L a bf (.op (.builtin .vaCopy ⟨[d, s]⟩ nm fe) ty ks))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.builtin .vaCopy ⟨[d, s]⟩ nm fe) ty ks) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.builtin .vaCopy ⟨[d, s]⟩ nm fe) ty ks) n
      (ca ++ [.instr (.vaCopy pd ps)]) (MRPAt X G fl n none n₁) bf := by
  by_cases h0 : ca = []
  · subst h0; simpa using DecompAt.own (.va (.copy hargs)) hg ht
  · have d := dargs h0 fun ρ' m' ks' c h _ => by simpa using MRAt.vaCopy h
    have := DecompAt.lift IsCtx.id (Nat.le_refl _) d (rest := [.instr (.vaCopy pd ps)])
      (Q := MRPAt X G fl n none n₁) fun _ _ _ _ hp _ => hp
    simpa using this

/-- A structure assignment whose right operand is unfolded
(`MRAt.assignAggOp`): the right designator's code, then the `copy`. -/
theorem dec_assignAggOp {am mem : Bool} {lv e cf fe rp rty c' l' ty kl ke n p n₁ ce q n₂ k sz} (hk : lv.ty.ty = .composite k)
    (hl : MLAt X G ρ m fl kl n [] p n₁) (he : MLAt X G ρ m fl ke n₁ ce q n₂)
    (hz : AggCopy X k sz) (db : DLAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ ke n₁ ce q n₂ bf)
    (hg : GRAt L a bf (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty [kl, .op (.conv .lvalue e cf fe rp) rty [ke]]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty [kl, .op (.conv .lvalue e cf fe rp) rty [ke]]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty [kl, .op (.conv .lvalue e cf fe rp) rty [ke]])
      n (ce ++ [.instr (.copy p q sz (Compile.aggPad X.T X.P.composites X.P.enums k sz))]) (MRPAt X G fl n none n₂) bf := by
  by_cases h0 : ce = []
  · subst h0; simpa using DecompAt.own (.copy (.aggOp hk hl he hz)) hg ht
  · have hK : IsCtx (fun x => C.RExpr.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty
        [kl, .op (.conv .lvalue e cf fe rp) rty [x]]) := (isCtx_two_right _ _ kl).comp (isCtx_one _ _)
    have hgk : GRAt L a bf ke := gr_kid (gr_kid (k := .op (.conv .lvalue e cf fe rp) rty [ke]) hg (by simp)) (by simp)
    have htk : TRAt Y ⟨fl, vo, false, am, mem⟩ ke bf := tr_kid (tr_kid (k := .op (.conv .lvalue e cf fe rp) rty [ke]) ht (by simp)) (by simp)
    exact DecompAt.lift hK (MLAt.bounds hl).1 (db h0 hgk htk) fun ρ' m' e' c h hag =>
      .assignAggOp hk (MLAt.done hl rfl hag) h hz

/-- A structure assignment with its right operand unfolded
(`Red.unfold` of the lvalue conversion) is in the domain and typed. -/
theorem assignAgg_unfold {am mem : Bool} {lv e cf fe rp rty c' l' ty kl}
    (hg : GRAt L a bf (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty [kl, .src (.mk (.conv .lvalue e cf fe rp) rty c' l')]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty [kl, .src (.mk (.conv .lvalue e cf fe rp) rty c' l')]) bf) :
    GRAt L a bf (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty [kl, .op (.conv .lvalue e cf fe rp) rty [.src e]]) ∧
      TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty [kl, .op (.conv .lvalue e cf fe rp) rty [.src e]]) bf := by
  have hkid : C.kidsOf (.conv .lvalue e cf fe rp) = some [e] := rfl
  have hgr : GEAt L a bf (.mk (.conv .lvalue e cf fe rp) rty c' l') := gr_src (gr_kid hg (by simp))
  have htr : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.conv .lvalue e cf fe rp) rty c' l') bf := tr_src (tr_kid ht (by simp))
  have hg' : GRAt L a bf (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty
      [kl, .op (.conv .lvalue e cf fe rp) rty [.src e]]) := by
    cases hg with
    | op h1 h2 h3 _ h5 _ _ _ h9 =>
      have hu : C.Red ⟨L, a⟩ (.src (.mk (.conv .lvalue e cf fe rp) rty c' l')) C.Mem.empty (.op (.conv .lvalue e cf fe rp) rty [.src e]) C.Mem.empty :=
        .unfold hkid
      refine .op h1 h2 (fun x hx => ?_) (fun _ _ h => by cases h)
        (fun hv => by simpa using VolKids.set (i := 1) (h5 hv) rfl (red_isLv hu) (red_notLv hu))
        (hbk := fun hb => ⟨by simpa using BfKids.set (i := 1) (h9 hb).1 rfl (fun h => by simp [IsBfD] at h) (red_notLv hu),
          (h9 hb).2⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact h3 _ (by simp)
      · exact red_GR hu (.src hgr)
  have ht' : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty
      [kl, .op (.conv .lvalue e cf fe rp) rty [.src e]]) bf := by
    refine .op (tr_op ht).1 fun x hx => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact tr_kid ht (by simp)
    · exact .op ⟨c', l', htr⟩ fun y hy => by simp at hy; subst hy; exact .src (srcT_kids htr hkid e (by simp))
  exact ⟨hg', ht'⟩

/-- **A structure assignment** (`MRAt.assignAgg`): the left designator's
code; then C unfolds the right operand's lvalue conversion
(`Red.unfold`), and the right designator's code; then the `copy`. -/
theorem dec_assignAgg {am mem : Bool} {lv e cf fe rp rty c' l' ty kl n cl p n₁ ce q n₂ k sz} (hk : lv.ty.ty = .composite k)
    (hl : MLAt X G ρ m fl kl n cl p n₁) (he : LowLAt X fl e n₁ ce q n₂)
    (hz : AggCopy X k sz) (da : DLAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ kl n cl p n₁ bf)
    (de : ce ≠ [] → GEAt L a bf e → SrcTAt Y ⟨fl, vo, false, am, mem⟩ e bf → DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.src e) n₁ ce (MLPAt X G fl n₁ q n₂) bf)
    (hg : GRAt L a bf (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty [kl, .src (.mk (.conv .lvalue e cf fe rp) rty c' l')]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty [kl, .src (.mk (.conv .lvalue e cf fe rp) rty c' l')]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty [kl, .src (.mk (.conv .lvalue e cf fe rp) rty c' l')])
      n (cl ++ ce ++ [.instr (.copy p q sz (Compile.aggPad X.T X.P.composites X.P.enums k sz))]) (MRPAt X G fl n none n₂) bf := by
  by_cases h0 : cl = []
  · subst h0
    have hkid : C.kidsOf (.conv .lvalue e cf fe rp) = some [e] := rfl
    obtain ⟨hg', ht'⟩ := assignAgg_unfold hg ht
    refine DecompAt.pre ((RStar.single (RStep.red (C.Red.unfold hkid))).ctx (isCtx_two_right _ _ kl)) ?_
    simpa using dec_assignAggOp hk hl (.src he) hz
      (fun h1 h2 h3 => de h1 (gr_src h2) (tr_src h3)) hg' ht'
  · exact (DecompAt.lift (isCtx_two_left _ _ _) (Nat.le_refl _) (da h0 (gr_kid hg (by simp)) (tr_kid ht (by simp)))
      (rest := ce ++ [.instr (.copy p q sz (Compile.aggPad X.T X.P.composites X.P.enums k sz))]) fun ρ' m' e' c h _ => by
        simpa using MRAt.assignAgg (cf := cf) (fe := fe) (rty := rty) (c' := c') (l' := l') (ty := ty) hk h he hz).code
      (by simp)

/-- A builtin the lowering computes unfolds to its operand. -/
theorem kidsOf_bitExpr {nm : String} {fe : Bool} {b : Builtin} {e : Ast.Expr} {w : Bits} {s : Bool} {v : Expr (.int w s)} {r : AExpr}
    (hb : BitOps.bitExpr? b v = some r) : C.kidsOf (.builtin b ⟨[e]⟩ nm fe) = some [e] := by
  obtain ⟨-, -, hw⟩ := Proof.Lower.BitOps.bitExpr?_ty hb
  cases b <;> simp [BitOps.widthOf] at hw <;> simp [C.kidsOf, C.builtinKids, C.bitWidthOk] <;> omega

theorem dec_unfold {am mem : Bool} {vo : Bool} {nd ty c l es lo code P} (hk : C.kidsOf nd = some es) (hg : GEAt L a bf (.mk nd ty c l))
    (ht : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk nd ty c l) bf)
    (d : GRAt L a bf (.op nd ty (es.map .src)) → TRAt Y ⟨fl, vo, false, am, mem⟩ (.op nd ty (es.map .src)) bf →
      DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op nd ty (es.map .src)) lo code P bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.src (.mk nd ty c l)) lo code P bf := by
  refine DecompAt.pre (.single (RStep.red (C.Red.unfold hk))) (d (red_GR (m := m) (m' := m) (C.Red.unfold hk) (.src hg))
    (.op ⟨c, l, ht⟩ fun k hk' => ?_))
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk'; exact .src (srcT_kids ht hk e he)

theorem argList_typed {am : Bool} {Y : Typed.Ctx} :
    ∀ {fl : Bool} {es : List Ast.Expr} {qs}, Typed.argList Y es qs fl false vo am bf = true → ∀ e ∈ es, Typed.expr Y e fl false vo am bf = true
  | _, [], _, _ => by simp
  | false, e :: es, q :: qs, h => by
    simp only [Typed.argList, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1.1.1
    · exact argList_typed h.2 x hx
  | true, e :: es, q :: qs, h => by
    simp only [Typed.argList, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1.1.1
    · exact argList_typed h.2 x hx
  | false, _ :: _, [], h | true, _ :: _, [], h => by simp [Typed.argList] at h

/-- The arguments of a typed call have slice types at the flag `vol`,
or floating types (`ValOkAt.toTrue'`). -/
theorem argList_valTy {am : Bool} {Y : Typed.Ctx} :
    ∀ {fl : Bool} {es : List Ast.Expr} {qs}, Typed.argList Y es qs fl false vo am bf = true →
      ∀ e ∈ es, ((∃ τ, Slice.QualType.sliceAt? Y.P.enums vo e.ty = some τ) ∨ ∃ k, e.ty.ty = .float k)
  | _, [], _, _ => by simp
  | false, e :: es, q :: qs, h => by
    simp only [Typed.argList, Bool.and_eq_true, beq_iff_eq] at h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · have hs : (Typed.tyOf Y.P.enums x vo).isSome = true := by rw [h.1.1.2]; exact h.1.2
      rw [tyOf_eq] at hs; exact .inl (Option.isSome_iff_exists.mp hs)
    · exact argList_valTy h.2 x hx
  | true, e :: es, q :: qs, h => by
    simp only [Typed.argList, Bool.and_eq_true, Bool.or_eq_true, Typed.sameVal, beq_iff_eq] at h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · obtain ⟨⟨⟨-, hsv, hfv⟩, ha | hb⟩, -⟩ := h
      · left; rw [← hsv] at ha; cases vo <;> exact Option.isSome_iff_exists.mp ha
      · right
        have hfv' : Slice.QualType.flt? x.ty = Slice.QualType.flt? q := by simpa [fltKind_beq] using hfv
        rw [← hfv'] at hb; obtain ⟨fk, hfk⟩ := Option.isSome_iff_exists.mp hb; exact ⟨fk, flt?_ty hfk⟩
    · exact argList_valTy h.2 x hx
  | false, _ :: _, [], h | true, _ :: _, [], h => by simp [Typed.argList] at h

/-- The arguments of a typed call are typed. -/
theorem call_args_typed {am mem : Bool} {Y : Typed.Ctx} {fn args fty gen ty c l} (h : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.call fn args fty gen) ty c l) bf) :
    ∀ e ∈ args.toList, Typed.expr Y e fl false vo am bf = true ∧ ((∃ τ, Slice.QualType.sliceAt? Y.P.enums vo e.ty = some τ) ∨ ∃ k, e.ty.ty = .float k) := by
  rcases h with h | h | h | h | h
  · cases fl <;>
      simp only [Typed.expr, Typed.fltNode, Typed.node', Bool.and_eq_true, Bool.false_eq_true, ite_false] at h <;>
      exact fun e he => ⟨argList_typed h.1.2 e he, argList_valTy h.1.2 e he⟩
  · simp [Typed.lvalue] at h
  · simp [Typed.callee] at h
  · simp [AggSrcT] at h
  · simp [Typed.bfLvalue] at h

/-- **The lowered arguments of a typed call are of their types.** -/
theorem lowArgs_valOk {am : Bool} {X : ECtx} (hT : X.T = Target.x86_64_linux) {Y : Typed.Ctx} (hE : X.P.enums = Y.P.enums) :
    ∀ {es n c vs n'}, LowArgs X es n c vs n' → (∀ e ∈ es, Typed.expr Y e false false vo am bf = true ∧ ((∃ τ, Slice.QualType.sliceAt? Y.P.enums vo e.ty = some τ) ∨ ∃ k, e.ty.ty = .float k)) →
      Pw (fun (e : Ast.Expr) (v : AExpr) => ValOkAt Y.P.enums true e.ty (some v)) es vs
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons (e := e) h hs, ht =>
    .cons ((lowR_valOkAt hT hE e h (ht e (by simp)).1).toTrue' (ht e (by simp)).2)
      (lowArgs_valOk hT hE hs fun x hx => ht x (by simp [hx]))

/-- **The lowered arguments of a typed call are of their types**, with
the flag: of their slice types or their floating types. -/
theorem lowArgs_valOkT {am : Bool} {X : ECtx} (hT : X.T = Target.x86_64_linux) {Y : Typed.Ctx} (hE : X.P.enums = Y.P.enums) :
    ∀ {es n c vs n'}, LowArgsAt X true es n c vs n' → (∀ e ∈ es, Typed.expr Y e true false vo am bf = true ∧ ((∃ τ, Slice.QualType.sliceAt? Y.P.enums vo e.ty = some τ) ∨ ∃ k, e.ty.ty = .float k)) →
      Pw (fun (e : Ast.Expr) (v : AExpr) => ValOkAt Y.P.enums true e.ty (some v) ∧ FltOk Y.P.enums e.ty (some v)) es vs
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons (e := e) h hs, ht =>
    .cons (let hv := lowR_valOkTAt hT hE e h (ht e (by simp)).1; ⟨hv.1.toTrue' (ht e (by simp)).2, hv.2⟩) (lowArgs_valOkT hT hE hs fun x hx => ht x (by simp [hx]))

/-- **The lowered arguments of a typed call are of their types** at the
flag (`ArgsTy`). -/
theorem lowArgs_argsTy {am : Bool} {X : ECtx} (hT : X.T = Target.x86_64_linux) {Y : Typed.Ctx} (hE : X.P.enums = Y.P.enums) {es n c vs n'} :
    ∀ {fl : Bool}, LowArgsAt X fl es n c vs n' → (∀ e ∈ es, Typed.expr Y e fl false vo am bf = true ∧ ((∃ τ, Slice.QualType.sliceAt? Y.P.enums vo e.ty = some τ) ∨ ∃ k, e.ty.ty = .float k)) → ArgsTy X.P.enums fl es vs
  | false, h, ht => by rw [hE]; exact lowArgs_valOk hT hE h ht
  | true, h, ht => by rw [hE]; exact lowArgs_valOkT hT hE h ht

theorem LowArgs.toM {fl : Bool} {ρ' : Cfg.Temps} {m' : C.Mem} :
    ∀ {es n c vs n'}, LowArgsAt X fl es n c vs n' → MArgsAt X G ρ' m' fl (es.map .src) n c vs n'
  | _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, .cons h hs => .cons (.src h) (LowArgs.toM hs) (.inr fun k hk => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hk; exact ⟨e, rfl⟩)

theorem all_src (es : List Ast.Expr) : ∀ k ∈ es.map C.RExpr.src, IsSrc k := fun k hk => by
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hk; exact ⟨e, rfl⟩

/-! ### Source operands -/

section
variable {am mem bf : Bool} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums)
include hA hE

-- The match on `LowRAt` at either flag (its floating constructors at `true`)
-- takes several times the default heartbeats.
set_option maxHeartbeats 1600000 in
mutual
theorem LowRAt.decomp : ∀ {fl e n code r n'}, LowRAt X fl e n code r n' → code ≠ [] → GEAt L a bf e → SrcTAt Y ⟨fl, vo, false, am, mem⟩ e bf →
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.src e) n code (MRPAt X G fl n r n') bf
  | _, _, _, _, _, _, .intConst _, hc, _, _ => absurd rfl hc
  | _, _, _, _, _, _, .sizeofType _, hc, _, _ | _, _, _, _, _, _, .alignofType _, hc, _, _ => absurd rfl hc
  | _, _, _, _, _, _, .vlaSizeof .., _, _, ht | _, _, _, _, _, _, .vmPtrAdd .., _, _, ht
  | _, _, _, _, _, _, .vmPtrDiff .., _, _, ht | _, _, _, _, _, _, .vmPtrCompound .., _, _, ht
  | _, _, _, _, _, _, .vmPtrIncDec .., _, _, ht => (not_srcT_vm rfl ht).elim
  | _, _, _, _, _, _, .vlaBoundExpr .., _, _, ht => (not_srcT_vlaBound ht).elim
  | _, _, _, _, _, _, .vload hl hs hal hv hk, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_vload (.src hl) hs hal hv hk (fun h1 h2 h3 => LowLAt.decomp hl h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .vassign hl hs hr hal hv hk, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_vassign (.src hl) hs (.src hr) (.inr ⟨_, rfl⟩) hal hv hk (fun h1 h2 h3 => LowLAt.decomp hl h1 (gr_src h2) (tr_src h3))
      (fun h1 h2 h3 => LowRAt.decomp hr h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .vcompound _ _ _ _ _ _ _ hw, _, hg, _ | _, _, _, _, _, _, .vptrCompound _ _ _ _ hw _, _, hg, _
  | _, _, _, _, _, _, .vincDec _ _ _ _ _ hw, _, hg, _ | _, _, _, _, _, _, .vptrIncDec _ _ hw _, _, hg, _ =>
    (ge_not_volRMWNode hg hw).elim
  | _, _, _, _, _, _, .load hl hs hal hv hen, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_load (.src hl) hs hal hv hen (fun h1 h2 h3 => LowLAt.decomp hl h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .arrayDecay hl, hc, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_passL hc (fun h1 h2 h3 => LowLAt.decomp hl h1 (gr_src h2) (tr_src h3)) (fun _ _ _ _ h => .arrayDecay h) gg tt
  | _, _, _, _, _, _, .funDecay hl, hc, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_passL hc (fun h1 h2 h3 => LowLAt.decomp hl h1 (gr_src h2) (tr_src h3)) (fun _ _ _ _ h => .funDecay h) gg tt
  | _, _, _, _, _, _, .addrOf hl, hc, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_passL hc (fun h1 h2 h3 => LowLAt.decomp hl h1 (gr_src h2) (tr_src h3)) (fun _ _ _ _ h => .addrOf h) gg tt
  | _, _, _, _, _, _, .toVoid h, hc, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_toVoid (.src h) (fun h1 h2 h3 => LowRAt.decomp h h1 (gr_src h2) (tr_src h3)) hc gg tt
  | _, _, _, _, _, _, .nullPtr h hp, hc, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_nullPtr (.src h) hp (fun h1 h2 h3 => LowRAt.decomp h h1 (gr_src h2) (tr_src h3)) hc gg tt
  | _, _, _, _, _, _, .nullKeep h, hc, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_passR hc (fun h1 h2 h3 => LowRAt.decomp h h1 (gr_src h2) (tr_src h3)) (fun _ _ _ _ h => .nullKeep h) gg tt
  | _, _, _, _, _, _, .ptrPtr h, hc, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_passR hc (fun h1 h2 h3 => LowRAt.decomp h h1 (gr_src h2) (tr_src h3)) (fun _ _ _ _ h => .ptrPtr h) gg tt
  | _, _, _, _, _, _, .convPtr hk h hs, hc, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_passR hc (fun h1 h2 h3 => LowRAt.decomp h h1 (gr_src h2) (tr_src h3)) (fun _ _ _ _ h => .convPtr hk h hs) gg tt
  | _, _, _, _, _, _, .ptrToInt h hs, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_ptrToInt (.src h) hs (fun h1 h2 h3 => LowRAt.decomp h h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .intToPtr h, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_intToPtr (.src h) (fun h1 h2 h3 => LowRAt.decomp h h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .convInt hk h hs, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_convInt hk (.src h) hs (fun h1 h2 h3 => LowRAt.decomp h h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .unary h hk, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_unary (.src h) hk (fun h1 h2 h3 => LowRAt.decomp h h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .builtin h hb, _, hg, ht => dec_unfold (kidsOf_bitExpr hb) hg ht fun gg tt =>
    dec_builtin (.src h) hb (fun h1 h2 h3 => LowRAt.decomp h h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .vaStart h, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_vaStart (.src h) (fun h1 h2 h3 => LowRAt.decomp h h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .vaEnd h, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_vaEnd (.src h) (fun h1 h2 h3 => LowRAt.decomp h h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .vaArg hs hok h, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_vaArg hs hok (.src h) (fun h1 h2 h3 => LowRAt.decomp h h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .unreachable, hc, _, _ => absurd rfl hc
  | _, _, _, _, _, _, .trap, _, hg, ht => dec_unfold rfl hg ht fun gg tt => DecompAt.own .trap gg tt
  | _, _, _, _, _, _, .logNot h hc', _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_logNot (.src h) hc' (fun h1 h2 h3 => LowRAt.decomp h h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .toBool h hc', _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_toBool (.src h) hc' (fun h1 h2 h3 => LowRAt.decomp h h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .arith ha hb hk har, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_arith (.src ha) (.src hb) (.inr ⟨_, rfl⟩) hk har (fun h1 h2 h3 => LowRAt.decomp ha h1 (gr_src h2) (tr_src h3))
      (fun h1 h2 h3 => LowRAt.decomp hb h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .cmpPtr ha hb, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_cmpPtr (.src ha) (.src hb) (.inr ⟨_, rfl⟩) (fun h1 h2 h3 => LowRAt.decomp ha h1 (gr_src h2) (tr_src h3))
      (fun h1 h2 h3 => LowRAt.decomp hb h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .cmpInt hk ha hb, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_cmpInt hk (.src ha) (.src hb) (.inr ⟨_, rfl⟩) (fun h1 h2 h3 => LowRAt.decomp ha h1 (gr_src h2) (tr_src h3))
      (fun h1 h2 h3 => LowRAt.decomp hb h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .ptrAdd ha hb hx, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_ptrAdd (.src ha) (.src hb) (.inr ⟨_, rfl⟩) hx (hE ▸ ptrAdd_idx_valOk hA.T hE hb ht) (fun h1 h2 h3 => LowRAt.decomp ha h1 (gr_src h2) (tr_src h3))
      (fun h1 h2 h3 => LowRAt.decomp hb h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .ptrDiff ha hb hs, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_ptrDiff (.src ha) (.src hb) (.inr ⟨_, rfl⟩) hs (fun h1 h2 h3 => LowRAt.decomp ha h1 (gr_src h2) (tr_src h3))
      (fun h1 h2 h3 => LowRAt.decomp hb h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .logAnd ha hc' hy hsb, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_logAnd (.src ha) hc' hy hsb (fun h1 h2 h3 => LowRAt.decomp ha h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .logOr ha hc' hy hsb, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_logOr (.src ha) hc' hy hsb (fun h1 h2 h3 => LowRAt.decomp ha h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .condVoid hv hk hc' hx hy, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_condVoid hv (.src hk) hc' hx hy (fun h1 h2 h3 => LowRAt.decomp hk h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .condVal hv hk hc' hs hx hy, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_condVal hv (.src hk) hc' hs hx hy (fun h1 h2 h3 => LowRAt.decomp hk h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .comma ha hb, hc, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_comma hA hE (.src ha) hb hc (fun h1 h2 h3 => LowRAt.decomp ha h1 (gr_src h2) (tr_src h3))
      (fun h1 h2 h3 => LowRAt.decomp hb h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .assign hl hs hr hal hv, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_assign (.src hl) hs (.src hr) (.inr ⟨_, rfl⟩) hal hv (fun h1 h2 h3 => LowLAt.decomp hl h1 (gr_src h2) (tr_src h3))
      (fun h1 h2 h3 => LowRAt.decomp hr h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .compound hl hr h₁ h₂ hal hk har, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_compound (.src hl) (.src hr) (.inr ⟨_, rfl⟩) h₁ h₂ hal hk har
      (fun h1 h2 h3 => LowLAt.decomp hl h1 (gr_src h2) (tr_src h3))
      (fun h1 h2 h3 => LowRAt.decomp hr h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .ptrCompound hl hr hal hx, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_ptrCompound (.src hl) (.src hr) (.inr ⟨_, rfl⟩) hal hx (hE ▸ ptrCompound_idx_valOk hA.T hE hr ht)
      (fun h1 h2 h3 => LowLAt.decomp hl h1 (gr_src h2) (tr_src h3))
      (fun h1 h2 h3 => LowRAt.decomp hr h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .incDec hl h₁ h₂ hal hk, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_incDec (.src hl) h₁ h₂ hal hk (fun h1 h2 h3 => LowLAt.decomp hl h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .ptrIncDec hl hal, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_ptrIncDec (.src hl) hal (fun h1 h2 h3 => LowLAt.decomp hl h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .overflow hk hargs hs hal hes, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_ovf hk (LowArgs.toM hargs) hs hal hes
      (fun h1 hf => LowArgsAt.decomp hargs (pre := []) h1
        (fun e he => gr_src (gr_kid gg (by simp_all))) (fun e he => tr_src (tr_kid tt (by simp_all))) hf) gg tt
  | _, _, _, _, _, _, .assignAgg hrv hk hl he hz, _, hg, ht => by
    subst hrv
    exact dec_unfold rfl hg ht fun gg tt =>
      dec_assignAgg hk (.src hl) he hz (fun h1 h2 h3 => LowLAt.decomp hl h1 (gr_src h2) (tr_src h3))
        (fun h1 h2 h3 => LowLAt.decomp he h1 h2 h3) gg tt
  | _, _, _, _, _, _, .memcpy hv hargs, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_copy hv (LowArgs.toM hargs)
      (fun h1 hf => LowArgsAt.decomp hargs (pre := []) h1
        (fun e he => gr_src (gr_kid gg (by simp_all))) (fun e he => tr_src (tr_kid tt (by simp_all))) hf) gg tt
  | _, _, _, _, _, _, .vaCopy hargs, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_vaCopy (LowArgs.toM hargs)
      (fun h1 hf => LowArgsAt.decomp hargs (pre := []) h1
        (fun e he => gr_src (gr_kid gg (by simp_all))) (fun e he => tr_src (tr_kid tt (by simp_all))) hf) gg tt
  | _, _, _, _, _, _, .fconst32 _, hc, _, _ | _, _, _, _, _, _, .fconst64 _, hc, _, _ => absurd rfl hc
  | _, _, _, _, _, _, .fltConv hk h hs hb hst, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_fltConv hk (.src h) hs hb hst (let hv := fltConv_valOk hA.T hE hk h ht; ⟨hE ▸ hv.1, hv.2⟩) (fun h1 h2 h3 => LowRAt.decomp h h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .fneg h hk, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_fneg (.src h) hk (fun h1 h2 h3 => LowRAt.decomp h h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .farith ha hb hk ho, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_farith (.src ha) (.src hb) (.inr ⟨_, rfl⟩) hk ho (fun h1 h2 h3 => LowRAt.decomp ha h1 (gr_src h2) (tr_src h3))
      (fun h1 h2 h3 => LowRAt.decomp hb h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .fcmp hck ha hb hk, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_fcmp hck (.src ha) (.src hb) (.inr ⟨_, rfl⟩) hk (fun h1 h2 h3 => LowRAt.decomp ha h1 (gr_src h2) (tr_src h3))
      (fun h1 h2 h3 => LowRAt.decomp hb h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .fcompound hl hr h₁ h₂ hb hal hk ho hy hz, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_fcompound (.src hl) (.src hr) (.inr ⟨_, rfl⟩) h₁ h₂ hb hal hk ho hy hz
      (fun h1 h2 h3 => LowLAt.decomp hl h1 (gr_src h2) (tr_src h3))
      (fun h1 h2 h3 => LowRAt.decomp hr h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .fincDec hl h₁ h₂ hal hk, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_fincDec (.src hl) h₁ h₂ hal hk (fun h1 h2 h3 => LowLAt.decomp hl h1 (gr_src h2) (tr_src h3)) gg tt
  -- The bit-field accesses: C unfolds the access, then its bit-field
  -- designator (`gr_unfoldBf`, `tr_unfoldBf`).
  | _, _, _, _, _, _, .bfload hl hb, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    DecompAt.pre (.single ((RStep.red (C.Red.unfold (es := [_]) rfl)).ctx (isCtx_one _ _)))
      (dec_bfload (.src hl) hb (fun h1 h2 h3 => LowLAt.decomp hl h1 (gr_src h2) (tr_src h3))
        (gr_unfoldBf m (isCtx_one _ _) gg (by simp [C.RExpr.rmwOpen, C.rmwOpenList, C.heldRead]))
        (.op (tr_op tt).1 fun k hk => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; subst hk
          exact tr_unfoldBf (tr_src (tr_kid tt (List.Mem.head _)))))
  | _, _, _, _, _, _, .bfincDec hl hb h₂ hk, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    DecompAt.pre (.single ((RStep.red (C.Red.unfold (es := [_]) rfl)).ctx (isCtx_one _ _)))
      (dec_bfincDec (.src hl) hb h₂ hk (fun h1 h2 h3 => LowLAt.decomp hl h1 (gr_src h2) (tr_src h3))
        (gr_unfoldBf m (isCtx_one _ _) gg (by simp [C.RExpr.rmwOpen, C.rmwOpenList, C.heldRead]))
        (.op (tr_op tt).1 fun k hk => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; subst hk
          exact tr_unfoldBf (tr_src (tr_kid tt (List.Mem.head _)))))
  | _, _, _, _, _, _, .bfassign hl hb hr, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    DecompAt.pre (.single ((RStep.red (C.Red.unfold (es := [_]) rfl)).ctx (isCtx_two_left _ _ _)))
      (dec_bfassign (.src hl) hb (.src hr) (.inr ⟨_, rfl⟩) (fun h1 h2 h3 => LowLAt.decomp hl h1 (gr_src h2) (tr_src h3))
        (fun h1 h2 h3 => LowRAt.decomp hr h1 (gr_src h2) (tr_src h3))
        (gr_unfoldBf m (isCtx_two_left _ _ _) gg (by simp [C.RExpr.rmwOpen, C.rmwOpenList, C.heldRead]))
        (.op (tr_op tt).1 fun k hk => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl
          · exact tr_unfoldBf (tr_src (tr_kid tt (List.Mem.head _)))
          · exact tr_kid tt (by simp)))
  | _, _, _, _, _, _, .bfcompound hl hb hr h₂ hk har, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    DecompAt.pre (.single ((RStep.red (C.Red.unfold (es := [_]) rfl)).ctx (isCtx_two_left _ _ _)))
      (dec_bfcompound (.src hl) hb (.src hr) (.inr ⟨_, rfl⟩) h₂ hk har
        (fun h1 h2 h3 => LowLAt.decomp hl h1 (gr_src h2) (tr_src h3))
        (fun h1 h2 h3 => LowRAt.decomp hr h1 (gr_src h2) (tr_src h3))
        (gr_unfoldBf m (isCtx_two_left _ _ _) gg (by simp [C.RExpr.rmwOpen, C.rmwOpenList, C.heldRead]))
        (.op (tr_op tt).1 fun k hk => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl
          · exact tr_unfoldBf (tr_src (tr_kid tt (List.Mem.head _)))
          · exact tr_kid tt (by simp)))
  | _, _, _, _, _, _, .aload hl hA' ho, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_aload (.src hl) hA' ho (fun h1 h2 h3 => LowLAt.decomp hl h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .astore hl hA' ho hr, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_astore (.src hl) hA' ho (.src hr) (.inr ⟨_, rfl⟩) (fun h1 h2 h3 => LowLAt.decomp hl h1 (gr_src h2) (tr_src h3))
      (fun h1 h2 h3 => LowRAt.decomp hr h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .axchg hl hA' hr, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_axchg (.src hl) hA' (.src hr) (.inr ⟨_, rfl⟩) (fun h1 h2 h3 => LowLAt.decomp hl h1 (gr_src h2) (tr_src h3))
      (fun h1 h2 h3 => LowRAt.decomp hr h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .armwOld hA' hop hct hb hwc hk hl hr, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_armwOld hA' hop hct hb hwc hk (.src hl) (.src hr) (.inr ⟨_, rfl⟩)
      (fun h1 h2 h3 => LowLAt.decomp hl h1 (gr_src h2) (tr_src h3))
      (fun h1 h2 h3 => LowRAt.decomp hr h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .armwNew hA' hop hct hb hwc hk hl hr har, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_armwNew hA' hop hct hb hwc hk (.src hl) (.src hr) (.inr ⟨_, rfl⟩) har
      (fun h1 h2 h3 => LowLAt.decomp hl h1 (gr_src h2) (tr_src h3))
      (fun h1 h2 h3 => LowRAt.decomp hr h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, .afence, _, hg, ht => dec_unfold rfl hg ht fun gg tt => DecompAt.own .afence gg tt
  | _, _, _, _, _, _, .asfence, _, hg, ht => dec_unfold rfl hg ht fun gg tt => DecompAt.own .asfence gg tt
  | _, _, _, _, _, _, .callVoid (fn := fn) hcal hargs hsig hret, _, hg, ht =>
    have hco := calleeOf_of hcal
    have hvo := lowArgs_argsTy hA.T hE hargs (call_args_typed ht)
    dec_unfold rfl hg ht fun gg tt =>
    dec_call (.src hcal) (LowArgs.toM hargs) (.inr (all_src _))
      (fun _ _ _ _ _ _ h₁ h₂ h₃ => .callVoid h₁ h₂ h₃ hsig hret hvo hco)
      (fun h0 h1 => by subst h0 h1; exact .call (.src hcal) (LowArgs.toM hargs) hsig (.inl ⟨hret, rfl, rfl, rfl⟩) hvo hco)
      (fun h1 h2 h3 => CalleeRAt.decomp hcal h1 (gr_src h2) (tr_src h3))
      (fun _ h1 hf => LowArgsAt.decomp hargs (pre := [.src fn]) h1
        (fun e he => gr_src (gr_kid gg (by simp_all))) (fun e he => tr_src (tr_kid tt (by simp_all))) hf) gg tt
  | _, _, _, _, _, _, .callVal (fn := fn) hcal hargs hsig hret, _, hg, ht =>
    have hco := calleeOf_of hcal
    have hvo := lowArgs_argsTy hA.T hE hargs (call_args_typed ht)
    dec_unfold rfl hg ht fun gg tt =>
    dec_call (.src hcal) (LowArgs.toM hargs) (.inr (all_src _))
      (fun _ _ _ _ _ _ h₁ h₂ h₃ => .callVal h₁ h₂ h₃ hsig hret hvo hco)
      (fun h0 h1 => by subst h0 h1; exact .call (.src hcal) (LowArgs.toM hargs) hsig (.inr ⟨_, hret, rfl, rfl, rfl⟩) hvo hco)
      (fun h1 h2 h3 => CalleeRAt.decomp hcal h1 (gr_src h2) (tr_src h3))
      (fun _ h1 hf => LowArgsAt.decomp hargs (pre := [.src fn]) h1
        (fun e he => gr_src (gr_kid gg (by simp_all))) (fun e he => tr_src (tr_kid tt (by simp_all))) hf) gg tt

theorem LowLAt.decomp : ∀ {fl e n code p n'}, LowLAt X fl e n code p n' → code ≠ [] → GEAt L a bf e → SrcTAt Y ⟨fl, vo, false, am, mem⟩ e bf →
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.src e) n code (MLPAt X G fl n p n') bf
  | _, _, _, _, _, _, .local _, hc, _, _ => absurd rfl hc
  | _, _, _, _, _, _, .global _, hc, _, _ => absurd rfl hc
  | _, _, _, _, _, _, .str _ _, hc, _, _ => absurd rfl hc
  | _, _, _, _, _, _, .deref h, hc, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_pass (isCtx_one _ _) (Nat.le_refl _) hc
      (fun h1 => LowRAt.decomp h h1 (gr_src (gr_kid gg (by simp))) (tr_src (tr_kid tt (by simp))))
      fun _ _ _ _ h _ => MLAt.deref h
  | _, _, _, _, _, _, .member h hmb, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_one (isCtx_one _ _) (Nat.le_refl _)
      (fun h1 => LowLAt.decomp h h1 (gr_src (gr_kid gg (by simp))) (tr_src (tr_kid tt (by simp))))
      (fun _ _ _ _ h' _ => MLAt.member h' hmb)
      (fun h0 => by subst h0; exact DecompAt.ownL (.member (.src h) hmb) gg tt)

theorem CalleeRAt.decomp : ∀ {fl e n code f n'}, CalleeRAt X fl e n code f n' → code ≠ [] → GEAt L a bf e → SrcTAt Y ⟨fl, vo, false, am, mem⟩ e bf →
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.src e) n code (MCPAt X G fl n f n') bf
  | _, _, _, _, _, _, .direct _ _, hc, _, _ => absurd rfl hc
  | _, _, _, _, _, _, .indirect _ h, hc, hg, ht => (LowRAt.decomp h hc hg ht).map fun _ _ _ _ h _ => .indirect h

theorem LowArgsAt.decomp : ∀ {fl es n code vs n'}, LowArgsAt X fl es n code vs n' → ∀ {nd ty pre}
    {Q : Cfg.Temps → C.Mem → C.RExpr → List St → Prop}, code ≠ [] → (∀ e ∈ es, GEAt L a bf e) → (∀ e ∈ es, SrcTAt Y ⟨fl, vo, false, am, mem⟩ e bf) →
    (∀ ρ' m' ks' c, MArgsAt X G ρ' m' fl ks' n c vs n' → AgreeBelow n ρ ρ' → Q ρ' m' (.op nd ty (pre ++ ks')) c) →
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op nd ty (pre ++ es.map .src)) n code Q bf
  | _, _, _, _, _, _, .nil, _, _, _, _, hc, _, _, _ => absurd rfl hc
  | _, _, _, _, _, _, .cons (e := e) (es := es) (c := c0) h hs, nd, ty, pre, _, hc, hg, ht, hf => by
    by_cases h0 : c0 = []
    case pos =>
      subst h0
      have hn := (lowR_temps h).1
      have := LowArgsAt.decomp hs (nd := nd) (ty := ty) (pre := pre ++ [.src e]) (by simpa using hc)
        (fun e' he => hg e' (by simp [he])) (fun e' he => ht e' (by simp [he])) fun ρ' m' ks' c h' ag => by
          simpa using hf ρ' m' (.src e :: ks') c (.cons (.src h) h' (.inl rfl)) (ag.mono hn)
      simpa using this.lo hn
    case neg =>
      exact DecompAt.lift (isCtx_mid nd ty pre (es.map .src)) (Nat.le_refl _)
        (LowRAt.decomp h h0 (hg e (by simp)) (ht e (by simp))) fun ρ' m' e' c h' ag =>
          hf ρ' m' (e' :: es.map .src) _ (.cons h' (LowArgs.toM hs) (.inr (all_src _))) ag
end

end

/-- A sequenced node (`.seqd`): the running operand's code, then the
node's own. -/
theorem dec_seqd {am mem : Bool} {nd ty fp k lo n c own r n'} {P : Cfg.Temps → C.Mem → C.RExpr → List St → Prop} (hn : n ≤ lo)
    (d : c ≠ [] → GRAt L a bf k → TRAt Y ⟨fl, vo, false, am, mem⟩ k bf → DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ k lo c P bf)
    (hf : ∀ ρ' m' e c', P ρ' m' e c' → MRAt X G ρ' m' fl (.seqd nd ty fp e) n (c' ++ own) r n')
    (hb : c = [] → OwnAt X G ρ m fl (.seqd nd ty fp k) n own r n') (hc : c ++ own ≠ [])
    (hg : GRAt L a bf (.seqd nd ty fp k)) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.seqd nd ty fp k) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.seqd nd ty fp k) n (c ++ own) (MRPAt X G fl n r n') bf := by
  by_cases h0 : c = []
  · subst h0; simpa using DecompAt.own (hb rfl) hg ht
  · exact DecompAt.lift (IsCtx.seqd nd ty fp) hn (d h0 (gr_seqd hg) (tr_seqd ht)) fun ρ' m' e c' h _ => hf ρ' m' e c' h

theorem dec_ptrAddTail {am mem : Bool} {p i sz sub ty q f₁ j f₂ n n₀ vp code x n₃} (hv : vp.eval G ρ = some (.ptr q))
    (h₀ : n ≤ n₀) (hr : ReadsBelow n₀ vp) (hpt : PtrTail G ρ vp sz j sub code x) (hn : n₀ ≤ n₃)
    (hw : WritesIn n₀ n₃ code)
    (hrb : ReadsBelow n₃ x) (hg : GRAt L a bf (.op (.ptrAdd p i sz sub) ty [.val (.ptr q) f₁, .val (.int j) f₂]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.ptrAdd p i sz sub) ty [.val (.ptr q) f₁, .val (.int j) f₂]) bf) :
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op (.ptrAdd p i sz sub) ty [.val (.ptr q) f₁, .val (.int j) f₂]) n code
      (MRPAt X G fl n (some ⟨.ptr, x⟩) n₃) bf := by
  cases hpt with
  | last ho => exact DecompAt.own (.ptrAddLast hv h₀ hr ho hn hw hrb) hg ht
  | neg hsub ho hf => exact DecompAt.own (.ptrConv (.neg hv h₀ hr hsub ho hf hn hw hrb)) hg ht

section
variable {am mem bf : Bool} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums)
include hA hE

-- The match on `MRAt` at either flag takes several times the default
-- heartbeats.
set_option maxHeartbeats 1600000 in
mutual
theorem MRAt.decomp : ∀ {fl k n code r n'}, MRAt X G ρ m fl k n code r n' → code ≠ [] → GRAt L a bf k → TRAt Y ⟨fl, vo, false, am, mem⟩ k bf →
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ k n code (MRPAt X G fl n r n') bf
  | _, _, _, _, _, _, .src h, hc, hg, ht => LowRAt.decomp hA hE h hc (gr_src hg) (tr_src ht)
  | _, _, _, _, _, _, .val _ _ _, hc, _, _ => absurd rfl hc
  | _, _, _, _, _, _, .valSet hv hty hx hx', _, hg, ht => DecompAt.own (.valSet hv hty hx hx') hg ht
  | _, _, _, _, _, _, .load hl hs hal hv hen, _, hg, ht =>
    dec_load hl hs hal hv hen (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3) hg ht
  | _, _, _, _, _, _, .vload hl hs hal hv hk, _, hg, ht =>
    dec_vload hl hs hal hv hk (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3) hg ht
  | _, _, _, _, _, _, .arrayDecay hl, hc, hg, ht =>
    dec_passL hc (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3) (fun _ _ _ _ h => .arrayDecay h) hg ht
  | _, _, _, _, _, _, .funDecay hl, hc, hg, ht =>
    dec_passL hc (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3) (fun _ _ _ _ h => .funDecay h) hg ht
  | _, _, _, _, _, _, .addrOf hl, hc, hg, ht =>
    dec_passL hc (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3) (fun _ _ _ _ h => .addrOf h) hg ht
  | _, _, _, _, _, _, .toVoid h, hc, hg, ht => dec_toVoid h (fun h1 h2 h3 => MRAt.decomp h h1 h2 h3) hc hg ht
  | _, _, _, _, _, _, .nullPtr h hp, hc, hg, ht => dec_nullPtr h hp (fun h1 h2 h3 => MRAt.decomp h h1 h2 h3) hc hg ht
  | _, _, _, _, _, _, .nullKeep h, hc, hg, ht =>
    dec_passR hc (fun h1 h2 h3 => MRAt.decomp h h1 h2 h3) (fun _ _ _ _ h => .nullKeep h) hg ht
  | _, _, _, _, _, _, .ptrPtr h, hc, hg, ht =>
    dec_passR hc (fun h1 h2 h3 => MRAt.decomp h h1 h2 h3) (fun _ _ _ _ h => .ptrPtr h) hg ht
  | _, _, _, _, _, _, .convPtr hk h hs, hc, hg, ht =>
    dec_passR hc (fun h1 h2 h3 => MRAt.decomp h h1 h2 h3) (fun _ _ _ _ h => .convPtr hk h hs) hg ht
  | _, _, _, _, _, _, .ptrToInt h hs, _, hg, ht => dec_ptrToInt h hs (fun h1 h2 h3 => MRAt.decomp h h1 h2 h3) hg ht
  | _, _, _, _, _, _, .intToPtr h, _, hg, ht => dec_intToPtr h (fun h1 h2 h3 => MRAt.decomp h h1 h2 h3) hg ht
  | _, _, _, _, _, _, .convInt hk h hs, _, hg, ht => dec_convInt hk h hs (fun h1 h2 h3 => MRAt.decomp h h1 h2 h3) hg ht
  | _, _, _, _, _, _, .unary h hk, _, hg, ht => dec_unary h hk (fun h1 h2 h3 => MRAt.decomp h h1 h2 h3) hg ht
  | _, _, _, _, _, _, .builtin h hb, _, hg, ht => dec_builtin h hb (fun h1 h2 h3 => MRAt.decomp h h1 h2 h3) hg ht
  | _, _, _, _, _, _, .vaStart h, _, hg, ht => dec_vaStart h (fun h1 h2 h3 => MRAt.decomp h h1 h2 h3) hg ht
  | _, _, _, _, _, _, .vaEnd h, _, hg, ht => dec_vaEnd h (fun h1 h2 h3 => MRAt.decomp h h1 h2 h3) hg ht
  | _, _, _, _, _, _, .vaArg hs hok h, _, hg, ht => dec_vaArg hs hok h (fun h1 h2 h3 => MRAt.decomp h h1 h2 h3) hg ht
  | _, _, _, _, _, _, .logNot h hc', _, hg, ht => dec_logNot h hc' (fun h1 h2 h3 => MRAt.decomp h h1 h2 h3) hg ht
  | _, _, _, _, _, _, .logNotReady hr hn, _, hg, ht => DecompAt.own (.logNotReady hr hn) hg ht
  | _, _, _, _, _, _, .toBool h hc', _, hg, ht => dec_toBool h hc' (fun h1 h2 h3 => MRAt.decomp h h1 h2 h3) hg ht
  | _, _, _, _, _, _, .toBoolReady hr hn, _, hg, ht => DecompAt.own (.toBoolReady hr hn) hg ht
  | _, _, _, _, _, _, .trap, _, hg, ht => DecompAt.own .trap hg ht
  | _, _, _, _, _, _, .arith ha hb hs hk har, _, hg, ht =>
    dec_arith ha hb hs hk har (fun h1 h2 h3 => MRAt.decomp ha h1 h2 h3) (fun h1 h2 h3 => MRAt.decomp hb h1 h2 h3) hg ht
  | _, _, _, _, _, _, .cmpPtr ha hb hs, _, hg, ht =>
    dec_cmpPtr ha hb hs (fun h1 h2 h3 => MRAt.decomp ha h1 h2 h3) (fun h1 h2 h3 => MRAt.decomp hb h1 h2 h3) hg ht
  | _, _, _, _, _, _, .cmpInt hk ha hb hs, _, hg, ht =>
    dec_cmpInt hk ha hb hs (fun h1 h2 h3 => MRAt.decomp ha h1 h2 h3) (fun h1 h2 h3 => MRAt.decomp hb h1 h2 h3) hg ht
  | _, _, _, _, _, _, .ptrAdd ha hb hs hx hvi, _, hg, ht =>
    dec_ptrAdd ha hb hs hx hvi (fun h1 h2 h3 => MRAt.decomp ha h1 h2 h3) (fun h1 h2 h3 => MRAt.decomp hb h1 h2 h3) hg ht
  | _, _, _, _, _, _, .ptrAddTail hv h₀ hr hpt hn hw hrb, _, hg, ht => dec_ptrAddTail hv h₀ hr hpt hn hw hrb hg ht
  | _, _, _, _, _, _, .ptrDiff ha hb hs hty, _, hg, ht =>
    dec_ptrDiff ha hb hs hty (fun h1 h2 h3 => MRAt.decomp ha h1 h2 h3) (fun h1 h2 h3 => MRAt.decomp hb h1 h2 h3) hg ht
  | _, _, _, _, _, _, .logAnd ha hc' hy hsb, _, hg, ht =>
    dec_logAnd ha hc' hy hsb (fun h1 h2 h3 => MRAt.decomp ha h1 h2 h3) hg ht
  | _, _, _, _, _, _, .logAndReady hr hn hy hsb, _, hg, ht => DecompAt.own (.cond (.logAndReady hr hn hy hsb)) hg ht
  | _, _, _, _, _, _, .logOr ha hc' hy hsb, _, hg, ht =>
    dec_logOr ha hc' hy hsb (fun h1 h2 h3 => MRAt.decomp ha h1 h2 h3) hg ht
  | _, _, _, _, _, _, .logOrReady hr hn hy hsb, _, hg, ht => DecompAt.own (.cond (.logOrReady hr hn hy hsb)) hg ht
  | _, _, _, _, _, _, .logRight hnd hn hb hsb, hc, hg, ht =>
    dec_seqd (by omega) (fun h1 h2 h3 => MRAt.decomp hb h1 h2 h3) (fun _ _ _ _ h => .logRight hnd hn h hsb)
      (fun h0 => by subst h0; exact .logRight hnd hn hb hsb) hc hg ht
  | _, _, _, _, _, _, .condVoid hv hk hc' hx hy, _, hg, ht =>
    dec_condVoid hv hk hc' hx hy (fun h1 h2 h3 => MRAt.decomp hk h1 h2 h3) hg ht
  | _, _, _, _, _, _, .condVoidReady hv hr hn hx hy, _, hg, ht =>
    DecompAt.own (.cond (.condVoidReady hv hr hn hx hy)) hg ht
  | _, _, _, _, _, _, .condVoidRight hv hn hn' hb, hc, hg, ht =>
    (dec_seqd (own := []) hn (fun h1 h2 h3 => MRAt.decomp hb h1 h2 h3)
      (fun _ _ _ _ h => by simpa using MRAt.condVoidRight hv hn hn' h)
      (fun h0 => absurd h0 hc) (by simpa using hc) hg ht).code (by simp)
  | _, _, _, _, _, _, .condVal hv hk hc' hs hx hy, _, hg, ht =>
    dec_condVal hv hk hc' hs hx hy (fun h1 h2 h3 => MRAt.decomp hk h1 h2 h3) hg ht
  | _, _, _, _, _, _, .condValReady hv hr hn hs hx hy, _, hg, ht =>
    DecompAt.own (.cond (.condValReady hv hr hn hs hx hy)) hg ht
  | _, _, _, _, _, _, .condValRight hv hn hn5 hn3 hb, hc, hg, ht =>
    dec_seqd (by omega) (fun h1 h2 h3 => MRAt.decomp hb h1 h2 h3) (fun _ _ _ _ h => .condValRight hv hn hn5 hn3 h)
      (fun h0 => by subst h0; exact .condValRight hv hn hn5 hn3 hb) hc hg ht
  | _, _, _, _, _, _, .comma ha hy, hc, hg, ht =>
    dec_comma hA hE ha hy hc (fun h1 h2 h3 => MRAt.decomp ha h1 h2 h3)
      (fun h1 h2 h3 => LowRAt.decomp hA hE hy h1 (gr_src h2) (tr_src h3)) hg ht
  | _, _, _, _, _, _, .commaRight hn hb, hc, hg, ht =>
    (dec_seqd (own := []) hn (fun h1 h2 h3 => MRAt.decomp hb h1 h2 h3)
      (fun _ _ _ _ h => by simpa using MRAt.commaRight hn h)
      (fun h0 => absurd h0 hc) (by simpa using hc) hg ht).code (by simp)
  | _, _, _, _, _, _, .assign hl hs hr hq hal hv, _, hg, ht =>
    dec_assign hl hs hr hq hal hv (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3) (fun h1 h2 h3 => MRAt.decomp hr h1 h2 h3) hg ht
  | _, _, _, _, _, _, .vassign hl hs hr hq hal hv hk, _, hg, ht =>
    dec_vassign hl hs hr hq hal hv hk (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3) (fun h1 h2 h3 => MRAt.decomp hr h1 h2 h3) hg ht
  | _, _, _, _, _, _, .aload hl hA' ho, _, hg, ht => dec_aload hl hA' ho (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3) hg ht
  | _, _, _, _, _, _, .astore hl hA' ho hr hq, _, hg, ht =>
    dec_astore hl hA' ho hr hq (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3) (fun h1 h2 h3 => MRAt.decomp hr h1 h2 h3) hg ht
  | _, _, _, _, _, _, .axchg hl hA' hr hq, _, hg, ht =>
    dec_axchg hl hA' hr hq (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3) (fun h1 h2 h3 => MRAt.decomp hr h1 h2 h3) hg ht
  | _, _, _, _, _, _, .armwOld hA' hop hct hb hwc hk hl hr hq, _, hg, ht =>
    dec_armwOld hA' hop hct hb hwc hk hl hr hq (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3)
      (fun h1 h2 h3 => MRAt.decomp hr h1 h2 h3) hg ht
  | _, _, _, _, _, _, .armwNew hA' hop hct hb hwc hk hl hr hq har, _, hg, ht =>
    dec_armwNew hA' hop hct hb hwc hk hl hr hq har (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3)
      (fun h1 h2 h3 => MRAt.decomp hr h1 h2 h3) hg ht
  | _, _, _, _, _, _, .afence, _, hg, ht => DecompAt.own .afence hg ht
  | _, _, _, _, _, _, .asfence, _, hg, ht => DecompAt.own .asfence hg ht
  | _, _, _, _, _, _, .armwOldArm hA' hop hct hb hwc hk hp hrp hn h₂, _, hg, ht =>
    DecompAt.own (.armwOldArm hA' hop hct hb hwc hk hp hrp hn h₂) hg ht
  | _, _, _, _, _, _, .armwNewArm hA' hop hct hb hwc hk hp hrp hn h₂ hev hre har, _, hg, ht =>
    DecompAt.own (.armwNewArm hA' hop hct hb hwc hk hp hrp hn h₂ hev hre har) hg ht
  | _, _, _, _, _, _, .valSets hs hty hw hx hn, _, hg, ht => DecompAt.own (.valSets hs hty hw hx hn) hg ht
  | _, _, _, _, _, _, .valBfRead h₁ h₂ h₃ h₄ h₅ h₆, _, hg, ht => DecompAt.own (.valBfRead h₁ h₂ h₃ h₄ h₅ h₆) hg ht
  | _, _, _, _, _, _, .compound hl hr hq h₁ h₂ hal hk har, _, hg, ht =>
    dec_compound hl hr hq h₁ h₂ hal hk har (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3)
      (fun h1 h2 h3 => MRAt.decomp hr h1 h2 h3) hg ht
  | _, _, _, _, _, _, .ptrCompound hl hr hq hal hx hvi, _, hg, ht =>
    dec_ptrCompound hl hr hq hal hx hvi (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3)
      (fun h1 h2 h3 => MRAt.decomp hr h1 h2 h3) hg ht
  | _, _, _, _, _, _, .incDec hl h₁ h₂ hal hk, _, hg, ht =>
    dec_incDec hl h₁ h₂ hal hk (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3) hg ht
  | _, _, _, _, _, _, .ptrIncDec hl hal, _, hg, ht =>
    dec_ptrIncDec hl hal (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3) hg ht
  | _, _, _, _, _, _, .overflow hk hargs hs hal hes, _, hg, ht =>
    dec_ovf hk hargs hs hal hes
      (fun h1 hf => MArgsAt.decomp hargs (pre := []) h1
        (fun k hk => gr_kid hg (by simp [hk])) (fun k hk => tr_kid ht (by simp [hk])) hf) hg ht
  | _, _, _, _, _, _, .ovfTail hk hs hal hot, _, hg, ht => DecompAt.own (.ovf (.tail hk hs hal hot)) hg ht
  | _, _, _, _, _, _, .assignAgg hk hl he hz, _, hg, ht =>
    dec_assignAgg hk hl he hz (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3) (fun h1 h2 h3 => LowLAt.decomp hA hE he h1 h2 h3) hg ht
  | _, _, _, _, _, _, .assignAggOp hk hl he hz, _, hg, ht =>
    dec_assignAggOp hk hl he hz (fun h1 h2 h3 => MLAt.decomp he h1 h2 h3) hg ht
  | _, _, _, _, _, _, .memcpy hv hargs, _, hg, ht =>
    dec_copy hv hargs
      (fun h1 hf => MArgsAt.decomp hargs (pre := []) h1
        (fun k hk => gr_kid hg (by simp [hk])) (fun k hk => tr_kid ht (by simp [hk])) hf) hg ht
  | _, _, _, _, _, _, .vaCopy hargs, _, hg, ht =>
    dec_vaCopy hargs
      (fun h1 hf => MArgsAt.decomp hargs (pre := []) h1
        (fun k hk => gr_kid hg (by simp [hk])) (fun k hk => tr_kid ht (by simp [hk])) hf) hg ht
  | _, _, _, _, _, _, .fltConv hk h hs hb hst hv, _, hg, ht =>
    dec_fltConv hk h hs hb hst hv (fun h1 h2 h3 => MRAt.decomp h h1 h2 h3) hg ht
  | _, _, _, _, _, _, .fneg h hk, _, hg, ht => dec_fneg h hk (fun h1 h2 h3 => MRAt.decomp h h1 h2 h3) hg ht
  | _, _, _, _, _, _, .farith ha hb hs hk ho, _, hg, ht =>
    dec_farith ha hb hs hk ho (fun h1 h2 h3 => MRAt.decomp ha h1 h2 h3) (fun h1 h2 h3 => MRAt.decomp hb h1 h2 h3) hg ht
  | _, _, _, _, _, _, .fcmp hck ha hb hs hk, _, hg, ht =>
    dec_fcmp hck ha hb hs hk (fun h1 h2 h3 => MRAt.decomp ha h1 h2 h3) (fun h1 h2 h3 => MRAt.decomp hb h1 h2 h3) hg ht
  | _, _, _, _, _, _, .fcompound hl hr hq h₁ h₂ hb hal hk ho hy hz, _, hg, ht =>
    dec_fcompound hl hr hq h₁ h₂ hb hal hk ho hy hz (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3)
      (fun h1 h2 h3 => MRAt.decomp hr h1 h2 h3) hg ht
  | _, _, _, _, _, _, .fincDec hl h₁ h₂ hal hk, _, hg, ht =>
    dec_fincDec hl h₁ h₂ hal hk (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3) hg ht
  | _, _, _, _, _, _, .bfload hl hb, _, hg, ht =>
    dec_bfload hl hb (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3) hg ht
  | _, _, _, _, _, _, .bfassign hl hb hr hq, _, hg, ht =>
    dec_bfassign hl hb hr hq (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3) (fun h1 h2 h3 => MRAt.decomp hr h1 h2 h3) hg ht
  | _, _, _, _, _, _, .bfcompound hl hb hr hq h₂ hk har, _, hg, ht =>
    dec_bfcompound hl hb hr hq h₂ hk har (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3) (fun h1 h2 h3 => MRAt.decomp hr h1 h2 h3) hg ht
  | _, _, _, _, _, _, .bfincDec hl hb h₂ hk, _, hg, ht =>
    dec_bfincDec hl hb h₂ hk (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3) hg ht
  | _, _, _, _, _, _, .callVoid (kf := kf) hcal hargs hq hsig hret hvo hco, _, hg, ht =>
    dec_call hcal hargs hq (fun _ _ _ _ _ _ h₁ h₂ h₃ => .callVoid h₁ h₂ h₃ hsig hret hvo hco)
      (fun h0 h1 => by subst h0 h1; exact .call hcal hargs hsig (.inl ⟨hret, rfl, rfl, rfl⟩) hvo hco)
      (fun h1 h2 h3 => MCalleeAt.decomp hcal h1 h2 h3)
      (fun _ h1 hf => MArgsAt.decomp hargs (pre := [kf]) h1
        (fun k hk => gr_kid hg (by simp [hk])) (fun k hk => tr_kid ht (by simp [hk])) hf) hg ht
  | _, _, _, _, _, _, .callVal (kf := kf) hcal hargs hq hsig hret hvo hco, _, hg, ht =>
    dec_call hcal hargs hq (fun _ _ _ _ _ _ h₁ h₂ h₃ => .callVal h₁ h₂ h₃ hsig hret hvo hco)
      (fun h0 h1 => by subst h0 h1; exact .call hcal hargs hsig (.inr ⟨_, hret, rfl, rfl, rfl⟩) hvo hco)
      (fun h1 h2 h3 => MCalleeAt.decomp hcal h1 h2 h3)
      (fun _ h1 hf => MArgsAt.decomp hargs (pre := [kf]) h1
        (fun k hk => gr_kid hg (by simp [hk])) (fun k hk => tr_kid ht (by simp [hk])) hf) hg ht
  -- At `vla := false` no variably modified node is typed (`not_srcT_vm`).
  | _, _, _, _, _, _, .vlaSizeof .., _, _, ht | _, _, _, _, _, _, .vmPtrAdd .., _, _, ht
  | _, _, _, _, _, _, .vmPtrAddSz .., _, _, ht | _, _, _, _, _, _, .vmPtrDiff .., _, _, ht
  | _, _, _, _, _, _, .vmPtrDiffSz .., _, _, ht | _, _, _, _, _, _, .vmPtrCompound .., _, _, ht
  | _, _, _, _, _, _, .vmPtrCompoundSz .., _, _, ht | _, _, _, _, _, _, .vmPtrIncDec .., _, _, ht
  | _, _, _, _, _, _, .vmPtrIncDecSz .., _, _, ht => by
    obtain ⟨⟨_, _, h⟩, -⟩ := tr_op ht
    exact (not_srcT_vm rfl h).elim
  | _, _, _, _, _, _, .vlaBound .., _, _, ht => by
    obtain ⟨⟨_, _, h⟩, -⟩ := tr_op ht
    exact (not_srcT_vlaBound h).elim
  | _, _, _, _, _, _, .vlaBoundRight .., _, _, ht => by
    cases ht with
    | seqd hn _ => obtain ⟨_, _, h⟩ := hn; exact (not_srcT_vlaBound h).elim

theorem MLAt.decomp : ∀ {fl k n code p n'}, MLAt X G ρ m fl k n code p n' → code ≠ [] → GRAt L a bf k → TRAt Y ⟨fl, vo, false, am, mem⟩ k bf →
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ k n code (MLPAt X G fl n p n') bf
  | _, _, _, _, _, _, .src h, hc, hg, ht => LowLAt.decomp hA hE h hc (gr_src hg) (tr_src ht)
  | _, _, _, _, _, _, .loc _ _ _, hc, _, _ => absurd rfl hc
  | _, _, _, _, _, _, .deref h, hc, hg, ht =>
    dec_pass (isCtx_one _ _) (Nat.le_refl _) hc
      (fun h1 => MRAt.decomp h h1 (gr_kid hg (by simp)) (tr_kid ht (by simp))) fun _ _ _ _ h _ => MLAt.deref h
  | _, _, _, _, _, _, .member h hmb, _, hg, ht =>
    dec_one (isCtx_one _ _) (Nat.le_refl _)
      (fun h1 => MLAt.decomp h h1 (gr_kid hg (by simp)) (tr_kid ht (by simp)))
      (fun _ _ _ _ h' _ => MLAt.member h' hmb)
      (fun h0 => by subst h0; exact DecompAt.ownL (.member h hmb) hg ht)

theorem MCalleeAt.decomp : ∀ {fl k n code f n'}, MCalleeAt X G ρ m fl k n code f n' → code ≠ [] → GRAt L a bf k → TRAt Y ⟨fl, vo, false, am, mem⟩ k bf →
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ k n code (MCPAt X G fl n f n') bf
  | _, _, _, _, _, _, .src h, hc, hg, ht => CalleeRAt.decomp hA hE h hc (gr_src hg) (tr_src ht)
  | _, _, _, _, _, _, .val _ _ _, hc, _, _ => absurd rfl hc
  | _, _, _, _, _, _, .indirect h, hc, hg, ht => (MRAt.decomp h hc hg ht).map fun _ _ _ _ h _ => .indirect h

theorem MArgsAt.decomp : ∀ {fl ks n code vs n'}, MArgsAt X G ρ m fl ks n code vs n' → ∀ {nd ty pre}
    {Q : Cfg.Temps → C.Mem → C.RExpr → List St → Prop}, code ≠ [] → (∀ k ∈ ks, GRAt L a bf k) → (∀ k ∈ ks, TRAt Y ⟨fl, vo, false, am, mem⟩ k bf) →
    (∀ ρ' m' ks' c, MArgsAt X G ρ' m' fl ks' n c vs n' → AgreeBelow n ρ ρ' → Q ρ' m' (.op nd ty (pre ++ ks')) c) →
    DecompAt L a X G Y ρ m ⟨fl, vo, false, am, mem⟩ (.op nd ty (pre ++ ks)) n code Q bf
  | _, _, _, _, _, _, .nil, _, _, _, _, hc, _, _, _ => absurd rfl hc
  | _, _, _, _, _, _, .cons (k := k) (ks := ks) (c := c0) h hs hq, nd, ty, pre, _, hc, hg, ht, hf => by
    by_cases h0 : c0 = []
    case pos =>
      subst h0
      have hn := (MRAt.bounds h).1
      have := MArgsAt.decomp hs (nd := nd) (ty := ty) (pre := pre ++ [k]) (by simpa using hc)
        (fun k' hk => hg k' (by simp [hk])) (fun k' hk => ht k' (by simp [hk])) fun ρ' m' ks' c h' ag => by
          simpa using hf ρ' m' (k :: ks') c (.cons (MRAt.done h rfl ag) h' (.inl rfl)) (ag.mono hn)
      simpa using this.lo hn
    case neg =>
      exact DecompAt.lift (isCtx_mid nd ty pre ks) (Nat.le_refl _)
        (MRAt.decomp h h0 (hg k (by simp)) (ht k (by simp))) fun ρ' m' e' c h' ag =>
          hf ρ' m' (e' :: ks) _ (.cons h' (hs.src_any (hq.resolve_left h0)) (.inr (hq.resolve_left h0))) ag
end

end

end Nodes2

end

end VerifiedCC.Proof.Lower
