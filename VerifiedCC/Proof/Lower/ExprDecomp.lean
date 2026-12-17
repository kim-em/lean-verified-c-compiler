/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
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

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open CFrontend CFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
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
inductive Own : C.RExpr → Nat → List St → Option AExpr → Nat → Prop
  | cond {k n c r n'} : CondHead X G ρ m k n c r n' → Own k n c r n'
  | ptrConv {k n c r n'} : PtrConvHead X G ρ m k n c r n' → Own k n c r n'
  | ovf {k n c r n'} : OvfHead X G ρ m k n c r n' → Own k n c r n'
  | copy {k n c r n'} : CopyHead X G ρ m k n c r n' → Own k n c r n'
  | valSet {v fp n t x n'} {e : Expr t} : e.eval G ρ = some v → TyOK t v → n ≤ x → x < n' →
      Own (.val v fp) n [.instr (.set (⟨x⟩ : Temp t) e)] (some ⟨t, .temp ⟨x⟩⟩) n'
  | load {e ty k n a n₁ t al cf fe} : ML X G ρ m k n [] a n₁ → styOf? X.T ty.ty = some t →
      C.alignOf X.T e.ty.ty = some al →
      Own (.op (.conv .lvalue e cf fe) ty [k]) n [.instr (.load (⟨n₁⟩ : Temp t) a al)] (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1)
  | ptrToInt {e ty k n p n₁ w s cf fe} : MR X G ρ m k n [] (some ⟨.ptr, p⟩) n₁ → styOf? X.T ty.ty = some (.int w s) →
      Own (.op (.conv .pointerToInt e cf fe) ty [k]) n [.instr (.ptrToInt (⟨n₁⟩ : Temp (.int w s)) p)]
        (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1)
  | intToPtr {e ty k n w s v n₁ cf fe} : MR X G ρ m k n [] (some ⟨.int w s, v⟩) n₁ →
      Own (.op (.conv .intToPointer e cf fe) ty [k]) n [.instr (.intToPtr ⟨n₁⟩ v)] (some ⟨.ptr, .temp ⟨n₁⟩⟩) (n₁ + 1)
  | convInt {ck e ty k n w s v n₁ w' s' cf fe} :
      (ck = .intPromotion ∨ ck = .usualArith ∨ ck = .defaultArgPromotion ∨ ck = .assign ∨ ck = .cast) →
      MR X G ρ m k n [] (some ⟨.int w s, v⟩) n₁ → styOf? X.T ty.ty = some (.int w' s') →
      Own (.op (.conv ck e cf fe) ty [k]) n [.instr (.set (⟨n₁⟩ : Temp (.int w' s')) (.conv v))]
        (some ⟨.int w' s', .temp ⟨n₁⟩⟩) (n₁ + 1)
  | unary {op ak e ty k n w s v n₁} : MR X G ρ m k n [] (some ⟨.int w s, v⟩) n₁ → KindR ak (.int w s) →
      Own (.op (.unary op ak e) ty [k]) n
        [.instr (.set (⟨n₁⟩ : Temp (.int w s)) (.un (match op with | .neg => .neg | .bitNot => .not) v))]
        (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1)
  | builtin {b e ty k n w s v n₁ r nm fe} : MR X G ρ m k n [] (some ⟨.int w s, v⟩) n₁ → BitOps.bitExpr? b v = some r →
      Own (.op (.builtin b ⟨[e]⟩ nm fe) ty [k]) n [.instr (.set (⟨n₁⟩ : Temp r.1) r.2)]
        (some ⟨r.1, .temp ⟨n₁⟩⟩) (n₁ + 1)
  /-- `__builtin_trap()`, unfolded: its own code is the `trap`. -/
  | trap {ty n nm fe} : Own (.op (.builtin .trap ⟨[]⟩ nm fe) ty []) n [.trap] none n
  | logNot {e ty k n v n₁ cc cv n₂} : MR X G ρ m k n [] (some v) n₁ → CondR v n₁ cc cv n₂ →
      Own (.op (.logNot e) ty [k]) n (cc ++ [.instr (.set (⟨n₂⟩ : Temp .cint) (.lnot cv.2.2))])
        (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | logNotReady {e ty w fp n cv n₂} : Ready G ρ m w cv → n ≤ n₂ →
      Own (.op (.logNot e) ty [.val w fp]) n [.instr (.set (⟨n₂⟩ : Temp .cint) (.lnot cv.2.2))]
        (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | toBool {e ty k n v n₁ cc cv n₂ cf fe} : MR X G ρ m k n [] (some v) n₁ → CondR v n₁ cc cv n₂ →
      Own (.op (.conv .toBool e cf fe) ty [k]) n (cc ++ [.instr (.set (⟨n₂⟩ : Temp (.int .b8 false)) (.conv (.cmp .ne cv.2.2 (constOf _ _ 0))))])
        (some ⟨.int .b8 false, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | toBoolReady {e ty w fp n cv n₂ cf fe} : Ready G ρ m w cv → n ≤ n₂ →
      Own (.op (.conv .toBool e cf fe) ty [.val w fp]) n [.instr (.set (⟨n₂⟩ : Temp (.int .b8 false)) (.conv (.cmp .ne cv.2.2 (constOf _ _ 0))))]
        (some ⟨.int .b8 false, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | arith {op ak x y ty ka kb n va n₁ vb n₂ r fe} : MR X G ρ m ka n [] (some va) n₁ → MR X G ρ m kb n₁ [] (some vb) n₂ →
      KindR ak va.1 → ArithR op va vb r →
      Own (.op (.arith op ak x y fe) ty [ka, kb]) n [.instr (.set (⟨n₂⟩ : Temp r.1) r.2)] (some ⟨r.1, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | cmpPtr {op x y ty ka kb n pa n₁ pb n₂ fe} : MR X G ρ m ka n [] (some ⟨.ptr, pa⟩) n₁ →
      MR X G ρ m kb n₁ [] (some ⟨.ptr, pb⟩) n₂ →
      Own (.op (.cmp op .pointer x y fe) ty [ka, kb]) n [.instr (.ptrCmp ⟨n₂⟩ (cmpOf op) pa pb)]
        (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | cmpInt {op ck x y ty ka kb n w s ea n₁ eb n₂ fe} : ck ≠ .pointer →
      MR X G ρ m ka n [] (some ⟨.int w s, ea⟩) n₁ → MR X G ρ m kb n₁ [] (some ⟨.int w s, eb⟩) n₂ →
      Own (.op (.cmp op ck x y fe) ty [ka, kb]) n [.instr (.set (⟨n₂⟩ : Temp .cint) (.cmp (cmpOf op) ea eb))]
        (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | ptrAddLast {p i sz sub ty q f₁ j f₂ n n₀ vp o x n₃} : vp.eval G ρ = some (.ptr q) → n ≤ n₀ →
      ReadsBelow n₀ vp → (Expr.temp (⟨o⟩ : Temp .offset)).eval G ρ = some (.int (if sub then -j else j)) →
      n₀ ≤ n₃ → WritesIn n₀ n₃ [.instr (.ptrAdd ⟨x⟩ vp (.temp ⟨o⟩) sz none)] → ReadsBelow n₃ (.temp (⟨x⟩ : Temp .ptr)) →
      Own (.op (.ptrAdd p i sz sub) ty [.val (.ptr q) f₁, .val (.int j) f₂]) n
        [.instr (.ptrAdd ⟨x⟩ vp (.temp ⟨o⟩) sz none)] (some ⟨.ptr, .temp ⟨x⟩⟩) n₃
  | ptrDiff {x y sz ty ka kb n pa n₁ pb n₂} : MR X G ρ m ka n [] (some ⟨.ptr, pa⟩) n₁ →
      MR X G ρ m kb n₁ [] (some ⟨.ptr, pb⟩) n₂ → styOf? X.T ty.ty = some .offset →
      Own (.op (.ptrDiff x y sz) ty [ka, kb]) n [.instr (.ptrDiff ⟨n₂⟩ pa pb sz)] (some ⟨.offset, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | logRight {nd ty fp kb n n₂ vb n₃ sb} : ((∃ x y, nd = .logAnd x y) ∨ ∃ x y, nd = .logOr x y) → n ≤ n₂ →
      MR X G ρ m kb (n₂ + 1) [] (some vb) n₃ → TruthR ⟨n₂⟩ vb sb →
      Own (.seqd nd ty fp kb) n [sb] (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃
  | condValRight {cnd x y ty fp kb n n₂ t n₅ eb n₃ n₄} : ty.ty ≠ .void → n ≤ n₂ → n₂ < n₅ → n₃ ≤ n₄ →
      MR X G ρ m kb n₅ [] (some ⟨t, eb⟩) n₃ →
      Own (.seqd (.cond cnd x y) ty fp kb) n [.instr (.set (⟨n₂⟩ : Temp t) eb)] (some ⟨t, .temp ⟨n₂⟩⟩) n₄
  | assign {lv rv ty kl kr n a n₁ t v n₂ al} : ML X G ρ m kl n [] a n₁ → styOf? X.T lv.ty.ty = some t →
      MR X G ρ m kr n₁ [] (some ⟨t, v⟩) n₂ → C.alignOf X.T lv.ty.ty = some al →
      Own (.op (.assign lv rv) ty [kl, kr]) n [.instr (.store a v al)] (some ⟨t, v⟩) n₂
  | compound {op ak lv rv ct tc fc ty kl kr n a n₁ vr n₂ wl sl wc sc al er fe} :
      ML X G ρ m kl n [] a n₁ → MR X G ρ m kr n₁ [] (some vr) n₂ → styOf? X.T lv.ty.ty = some (.int wl sl) →
      styOf? X.T ct.ty = some (.int wc sc) → C.alignOf X.T lv.ty.ty = some al → KindR ak (.int wc sc) →
      ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩ →
      Own (.op (.compoundAssign op ak lv rv ct tc fc fe) ty [kl, kr]) n
        (.instr (.load (⟨n₂⟩ : Temp (.int wl sl)) a al) :: compSets n₂ a al (wl := wl) (sl := sl) er)
        (some ⟨.int wl sl, .temp ⟨n₂ + 3⟩⟩) (n₂ + 4)
  | ptrCompound {lv i sz sub ty kl ki n a n₁ vi n₂ al cx x n₃} :
      ML X G ρ m kl n [] a n₁ → MR X G ρ m ki n₁ [] (some vi) n₂ → C.alignOf X.T lv.ty.ty = some al →
      PtrAddR (.temp ⟨n₂⟩) sz vi sub (n₂ + 1) cx x n₃ → ValOk i.ty (some vi) →
      Own (.op (.ptrCompoundAssign lv i sz sub) ty [kl, ki]) n
        (.instr (.load (⟨n₂⟩ : Temp .ptr) a al) :: (cx ++ [.instr (.store a x al)])) (some ⟨.ptr, x⟩) n₃
  | incDec {pre inc lv ak ct ty kl n a n₁ wl sl wc sc al fe} :
      ML X G ρ m kl n [] a n₁ → styOf? X.T lv.ty.ty = some (.int wl sl) → styOf? X.T ct.ty = some (.int wc sc) →
      C.alignOf X.T lv.ty.ty = some al → KindR ak (.int wc sc) →
      Own (.op (.incDec pre inc lv ak ct fe) ty [kl]) n
        (.instr (.load (⟨n₁⟩ : Temp (.int wl sl)) a al) :: compSets n₁ a al (wl := wl) (sl := sl) (incEr inc n₁ wc sc))
        (some (if pre then ⟨.int wl sl, .temp ⟨n₁ + 3⟩⟩ else ⟨.int wl sl, .temp ⟨n₁⟩⟩)) (n₁ + 4)
  | ptrIncDec {pre inc lv sz ty kl n a n₁ al} :
      ML X G ρ m kl n [] a n₁ → C.alignOf X.T lv.ty.ty = some al →
      Own (.op (.ptrIncDec pre inc lv sz) ty [kl]) n
        [.instr (.load (⟨n₁⟩ : Temp .ptr) a al),
          .instr (.ptrAdd ⟨n₁ + 1⟩ (.temp ⟨n₁⟩) (constOf .b64 true (if inc then 1 else -1)) sz none),
          .instr (.store a (.temp (⟨n₁ + 1⟩ : Temp .ptr)) al)]
        (some ⟨.ptr, .temp (if pre then ⟨n₁ + 1⟩ else ⟨n₁⟩)⟩) (n₁ + 2)
  /-- A call, its operands' code all run: its own statement is the call,
whose result goes to the temporary `n₂` after the operands'
(`CallRes`); the arguments' lowered values are of their types. -/
  | call {fn args fty ty kf ks n callee n₁ vs n₂ sig dst r n'} : MCallee X G ρ m kf n [] callee n₁ →
      MArgs X G ρ m ks n₁ [] vs n₂ → sigOf? X.T fty = some sig → CallRes sig dst n₂ r n' →
      Pw (fun (e : Ast.Expr) (v : AExpr) => ValOk e.ty (some v)) args.toList vs →
      Own (.op (.call fn args fty) ty (kf :: ks)) n [.instr (.call dst callee sig vs)] r n'

/-- **The head designators**: a member whose object's code has run; its
own statement is the `ptrAdd` of the member's offset (C's `Red.member`). -/
inductive OwnL : C.RExpr → Nat → List St → Expr .ptr → Nat → Prop
  | member {e c i ty k n p n₁ mb} : ML X G ρ m k n [] p n₁ → C.memberOf X.P.composites c i = some mb →
      OwnL (.op (.member e c i) ty [k]) n [.instr (.ptrAdd ⟨n₁⟩ p (constOf .b64 true mb.offset) 1
        (memberWhole X.P.composites c))]
        (.temp ⟨n₁⟩) (n₁ + 1)

end

section
variable {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Typed.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

variable (X G ρ) in
/-- **A context of the match**: a match of the head's temporaries (from
`n₀`, of result `r₀`, ending at `n₀'`), in temporaries that agree with
`ρ` below `n₀` and in any memory, gives `P` of the whole expression. -/
def MCtx (K : C.RExpr → C.RExpr) (n₀ : Nat) (r₀ : Option AExpr) (n₀' : Nat)
    (P : Cfg.Temps → C.Mem → C.RExpr → List St → Prop) : Prop :=
  ∀ ρ' m' k' c', MR X G ρ' m' k' n₀ c' r₀ n₀' → AgreeBelow n₀ ρ ρ' → P ρ' m' (K k') c'

variable (X G ρ) in
/-- A context of the match around a head designator (`OwnL`), as
`MCtx` is around a head operand. -/
def MCtxL (K : C.RExpr → C.RExpr) (n₀ : Nat) (p₀ : Expr .ptr) (n₀' : Nat)
    (P : Cfg.Temps → C.Mem → C.RExpr → List St → Prop) : Prop :=
  ∀ ρ' m' k' c', ML X G ρ' m' k' n₀ c' p₀ n₀' → AgreeBelow n₀ ρ ρ' → P ρ' m' (K k') c'

variable (L a X G Y ρ m) in
/-- **The decomposition at the head**: C goes wrong, or reaches by redex
steps keeping the memory `K h`, `h` the head (from temporary `n₀ ≥ lo`),
the code `c₀` it owns followed by `tail`, and the rest a context; the
head is an operand (`Own`) or a designator (`OwnL`). -/
def Decomp (k : C.RExpr) (lo : Nat) (code : List St) (P : Cfg.Temps → C.Mem → C.RExpr → List St → Prop) : Prop :=
  Wrongs L a k m ∨ (∃ K h n₀ c₀ r₀ n₀' tail, IsCtx K ∧ RStar L a k m (K h) m ∧ code = c₀ ++ tail ∧ lo ≤ n₀ ∧
    Own X G ρ m h n₀ c₀ r₀ n₀' ∧ GR L a h ∧ TR Y h ∧ MCtx X G ρ K n₀ r₀ n₀' (fun ρ' m' e c => P ρ' m' e (c ++ tail))) ∨
    ∃ K h n₀ c₀ p₀ n₀' tail, IsCtx K ∧ RStar L a k m (K h) m ∧ code = c₀ ++ tail ∧ lo ≤ n₀ ∧
    OwnL X G ρ m h n₀ c₀ p₀ n₀' ∧ GR L a h ∧ TR Y h ∧ MCtxL X G ρ K n₀ p₀ n₀' (fun ρ' m' e c => P ρ' m' e (c ++ tail))

variable (X G) in
/-- The match of an operand. -/
abbrev MRP (n : Nat) (r : Option AExpr) (n' : Nat) : Cfg.Temps → C.Mem → C.RExpr → List St → Prop :=
  fun ρ' m' e c => MR X G ρ' m' e n c r n'

variable (X G) in
/-- The match of a designator. -/
abbrev MLP (n : Nat) (p : Expr .ptr) (n' : Nat) : Cfg.Temps → C.Mem → C.RExpr → List St → Prop :=
  fun ρ' m' e c => ML X G ρ' m' e n c p n'

theorem Decomp.lift {K₁ : C.RExpr → C.RExpr} (hK : IsCtx K₁) {k : C.RExpr} {lo lo' : Nat} {code rest : List St}
    {P Q : Cfg.Temps → C.Mem → C.RExpr → List St → Prop} (hlo : lo' ≤ lo) (h : Decomp L a X G Y ρ m k lo code P)
    (hf : ∀ ρ' m' e c, P ρ' m' e c → AgreeBelow lo ρ ρ' → Q ρ' m' (K₁ e) (c ++ rest)) :
    Decomp L a X G Y ρ m (K₁ k) lo' (code ++ rest) Q := by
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

theorem Decomp.pre {k k₁ : C.RExpr} {lo : Nat} {code : List St} {P : Cfg.Temps → C.Mem → C.RExpr → List St → Prop}
    (hs : RStar L a k m k₁ m) (h : Decomp L a X G Y ρ m k₁ lo code P) : Decomp L a X G Y ρ m k lo code P := by
  rcases h with hw | ⟨K, h, n₀, c₀, r₀, n₀', tail, hK, hs', hc, hn, ho, hg, ht, hm⟩ |
    ⟨K, h, n₀, c₀, p₀, n₀', tail, hK, hs', hc, hn, ho, hg, ht, hm⟩
  · exact .inl (hw.pre hs)
  · exact .inr (.inl ⟨K, h, n₀, c₀, r₀, n₀', tail, hK, hs.trans hs', hc, hn, ho, hg, ht, hm⟩)
  · exact .inr (.inr ⟨K, h, n₀, c₀, p₀, n₀', tail, hK, hs.trans hs', hc, hn, ho, hg, ht, hm⟩)

/-- A head is its own decomposition. -/
theorem Decomp.own {h : C.RExpr} {n : Nat} {c : List St} {r : Option AExpr} {n' : Nat}
    (ho : Own X G ρ m h n c r n') (hg : GR L a h) (ht : TR Y h) : Decomp L a X G Y ρ m h n c (MRP X G n r n') :=
  .inr (.inl ⟨fun x => x, h, n, c, r, n', [], IsCtx.id, .refl, by simp, Nat.le_refl _, ho, hg, ht,
    fun _ _ _ _ hk _ => by simpa using hk⟩)

/-- A head designator is its own decomposition. -/
theorem Decomp.ownL {h : C.RExpr} {n : Nat} {c : List St} {p : Expr .ptr} {n' : Nat}
    (ho : OwnL X G ρ m h n c p n') (hg : GR L a h) (ht : TR Y h) : Decomp L a X G Y ρ m h n c (MLP X G n p n') :=
  .inr (.inr ⟨fun x => x, h, n, c, p, n', [], IsCtx.id, .refl, by simp, Nat.le_refl _, ho, hg, ht,
    fun _ _ _ _ hk _ => by simpa using hk⟩)

theorem Decomp.code {k : C.RExpr} {lo : Nat} {code code' : List St} {P} (he : code = code')
    (h : Decomp L a X G Y ρ m k lo code P) : Decomp L a X G Y ρ m k lo code' P := he ▸ h

/-- A pass-through node, with no code of its own. -/
theorem dec_pass {K₁ : C.RExpr → C.RExpr} (hK : IsCtx K₁) {k : C.RExpr} {lo lo' : Nat} {c : List St}
    {P Q : Cfg.Temps → C.Mem → C.RExpr → List St → Prop} (hlo : lo' ≤ lo) (hc : c ≠ [])
    (d : c ≠ [] → Decomp L a X G Y ρ m k lo c P)
    (hf : ∀ ρ' m' e c, P ρ' m' e c → AgreeBelow lo ρ ρ' → Q ρ' m' (K₁ e) c) :
    Decomp L a X G Y ρ m (K₁ k) lo' c Q :=
  (Decomp.lift hK hlo (d hc) (rest := []) fun ρ' m' e c' h ha => by simpa using hf ρ' m' e c' h ha).code (by simp)

/-- A node with one operand and code of its own after the operand's. -/
theorem dec_one {K₁ : C.RExpr → C.RExpr} (hK : IsCtx K₁) {k : C.RExpr} {lo lo' : Nat} {c own : List St}
    {P Q : Cfg.Temps → C.Mem → C.RExpr → List St → Prop} (hlo : lo' ≤ lo)
    (d : c ≠ [] → Decomp L a X G Y ρ m k lo c P)
    (hf : ∀ ρ' m' e c', P ρ' m' e c' → AgreeBelow lo ρ ρ' → Q ρ' m' (K₁ e) (c' ++ own))
    (hb : c = [] → Decomp L a X G Y ρ m (K₁ k) lo' own Q) :
    Decomp L a X G Y ρ m (K₁ k) lo' (c ++ own) Q := by
  by_cases h0 : c = []
  · subst h0; simpa using hb rfl
  · exact Decomp.lift hK hlo (d h0) hf

/-- A node with two operands, left to right, and code of its own after
theirs. -/
theorem dec_two {nd : ExprNode} {ty : QualType} {ka kb : C.RExpr} {la lb lo : Nat} {ca cb own : List St}
    {Pa Pb Q : Cfg.Temps → C.Mem → C.RExpr → List St → Prop} (hla : lo ≤ la) (hlb : lo ≤ lb) (hs : Seq2 ca kb)
    (da : ca ≠ [] → Decomp L a X G Y ρ m ka la ca Pa) (db : cb ≠ [] → Decomp L a X G Y ρ m kb lb cb Pb)
    (hfa : ∀ ρ' m' e c, IsSrc kb → Pa ρ' m' e c → AgreeBelow la ρ ρ' → Q ρ' m' (.op nd ty [e, kb]) (c ++ (cb ++ own)))
    (hfb : ∀ ρ' m' e c, ca = [] → Pb ρ' m' e c → AgreeBelow lb ρ ρ' → Q ρ' m' (.op nd ty [ka, e]) (c ++ own))
    (hb : ca = [] → cb = [] → Decomp L a X G Y ρ m (.op nd ty [ka, kb]) lo own Q) :
    Decomp L a X G Y ρ m (.op nd ty [ka, kb]) lo (ca ++ cb ++ own) Q := by
  by_cases h0 : ca = []
  · subst h0
    by_cases h1 : cb = []
    · subst h1; simpa using hb rfl rfl
    · simpa using Decomp.lift (isCtx_two_right nd ty ka) hlb (db h1) (hfb · · · · rfl)
  · have hsrc : IsSrc kb := hs.resolve_left h0
    simpa using Decomp.lift (isCtx_two_left nd ty kb) hla (da h0) (hfa · · · · hsrc)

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



open CFrontend CFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend

section
variable {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Typed.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

theorem MCalleeAt.done {fl : Bool} {ρ' : Cfg.Temps} {m' : C.Mem} {k : C.RExpr} {n : Nat} {f : Callee} {n' : Nat}
    (h : MCalleeAt X G ρ m fl k n [] f n') (ha : AgreeBelow n' ρ ρ') : MCalleeAt X G ρ' m' fl k n [] f n' := by
  cases h with
  | src h => exact .src h
  | val hv hr hn => exact .val (by rw [← calleeVal_agree ha hr]; exact hv) hr hn
  | indirect h => exact .indirect (MRAt.done h rfl ha)

theorem gr_kid {n ty kids k} (hg : GR L a (.op n ty kids)) (hk : k ∈ kids) : GR L a k := (gr_op hg).2.2 k hk
theorem tr_kid {n ty kids k} (ht : TR Y (.op n ty kids)) (hk : k ∈ kids) : TR Y k := (tr_op ht).2 k hk

variable (X G) in
/-- The match of a callee. -/
abbrev MCP (n : Nat) (f : Callee) (n' : Nat) : Cfg.Temps → C.Mem → C.RExpr → List St → Prop :=
  fun ρ' m' e c => MCallee X G ρ' m' e n c f n'

theorem Decomp.map {k : C.RExpr} {lo : Nat} {code : List St} {P Q : Cfg.Temps → C.Mem → C.RExpr → List St → Prop}
    (h : Decomp L a X G Y ρ m k lo code P) (hf : ∀ ρ' m' e c, P ρ' m' e c → AgreeBelow lo ρ ρ' → Q ρ' m' e c) :
    Decomp L a X G Y ρ m k lo code Q :=
  (Decomp.lift IsCtx.id (Nat.le_refl _) h (rest := []) fun ρ' m' e c hp ha => by simpa using hf ρ' m' e c hp ha).code
    (by simp)

theorem isCtx_mid (n : ExprNode) (ty : QualType) (pre post : List C.RExpr) :
    IsCtx (fun x => C.RExpr.op n ty (pre ++ x :: post)) := by
  have := IsCtx.kid n ty (kids := pre ++ C.RExpr.hole [] :: post) (i := pre.length) (by simp)
  simpa [List.set_append_right] using this

/-! ### The nodes -/

section Nodes
variable {lo : Nat}

theorem dec_load {cf fe : Bool} {e ty k n cl p n₁ t al} (hl : ML X G ρ m k n cl p n₁) (hs : styOf? X.T ty.ty = some t)
    (hal : C.alignOf X.T e.ty.ty = some al) (d : cl ≠ [] → GR L a k → TR Y k → Decomp L a X G Y ρ m k n cl (MLP X G n p n₁))
    (hg : GR L a (.op (.conv .lvalue e cf fe) ty [k])) (ht : TR Y (.op (.conv .lvalue e cf fe) ty [k])) :
    Decomp L a X G Y ρ m (.op (.conv .lvalue e cf fe) ty [k]) n (cl ++ [.instr (.load (⟨n₁⟩ : Temp t) p al)])
      (MRP X G n (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1)) :=
  dec_one (isCtx_one _ _) (Nat.le_refl _) (fun h => d h (gr_kid hg (by simp)) (tr_kid ht (by simp)))
    (fun _ _ _ _ h _ => MRAt.load h hs hal) (fun h0 => by subst h0; exact Decomp.own (.load hl hs hal) hg ht)

theorem dec_passL {nd ty k n cl p n₁ r} (hc : cl ≠ [])
    (d : cl ≠ [] → GR L a k → TR Y k → Decomp L a X G Y ρ m k n cl (MLP X G n p n₁))
    (hf : ∀ ρ' m' e c, ML X G ρ' m' e n c p n₁ → MR X G ρ' m' (.op nd ty [e]) n c r n₁)
    (hg : GR L a (.op nd ty [k])) (ht : TR Y (.op nd ty [k])) :
    Decomp L a X G Y ρ m (.op nd ty [k]) n cl (MRP X G n r n₁) :=
  dec_pass (isCtx_one _ _) (Nat.le_refl _) hc (fun h => d h (gr_kid hg (by simp)) (tr_kid ht (by simp)))
    fun ρ' m' e c h _ => hf ρ' m' e c h

theorem dec_passR {nd ty k n cl r₁ n₁ r} (hc : cl ≠ [])
    (d : cl ≠ [] → GR L a k → TR Y k → Decomp L a X G Y ρ m k n cl (MRP X G n r₁ n₁))
    (hf : ∀ ρ' m' e c, MR X G ρ' m' e n c r₁ n₁ → MR X G ρ' m' (.op nd ty [e]) n c r n₁)
    (hg : GR L a (.op nd ty [k])) (ht : TR Y (.op nd ty [k])) :
    Decomp L a X G Y ρ m (.op nd ty [k]) n cl (MRP X G n r n₁) :=
  dec_pass (isCtx_one _ _) (Nat.le_refl _) hc (fun h => d h (gr_kid hg (by simp)) (tr_kid ht (by simp)))
    fun ρ' m' e c h _ => hf ρ' m' e c h

/-- One operand, then the node's own code. -/
theorem dec_oneR {nd ty k n cl r₁ n₁ own r n'}
    (d : cl ≠ [] → GR L a k → TR Y k → Decomp L a X G Y ρ m k n cl (MRP X G n r₁ n₁))
    (hf : ∀ ρ' m' e c, MR X G ρ' m' e n c r₁ n₁ → MR X G ρ' m' (.op nd ty [e]) n (c ++ own) r n')
    (hb : cl = [] → Own X G ρ m (.op nd ty [k]) n own r n')
    (hg : GR L a (.op nd ty [k])) (ht : TR Y (.op nd ty [k])) :
    Decomp L a X G Y ρ m (.op nd ty [k]) n (cl ++ own) (MRP X G n r n') :=
  dec_one (isCtx_one _ _) (Nat.le_refl _) (fun h => d h (gr_kid hg (by simp)) (tr_kid ht (by simp)))
    (fun ρ' m' e c h _ => hf ρ' m' e c h) (fun h0 => Decomp.own (hb h0) hg ht)

theorem dec_oneL {nd ty k n cl p n₁ own r n'}
    (d : cl ≠ [] → GR L a k → TR Y k → Decomp L a X G Y ρ m k n cl (MLP X G n p n₁))
    (hf : ∀ ρ' m' e c, ML X G ρ' m' e n c p n₁ → MR X G ρ' m' (.op nd ty [e]) n (c ++ own) r n')
    (hb : cl = [] → Own X G ρ m (.op nd ty [k]) n own r n')
    (hg : GR L a (.op nd ty [k])) (ht : TR Y (.op nd ty [k])) :
    Decomp L a X G Y ρ m (.op nd ty [k]) n (cl ++ own) (MRP X G n r n') :=
  dec_one (isCtx_one _ _) (Nat.le_refl _) (fun h => d h (gr_kid hg (by simp)) (tr_kid ht (by simp)))
    (fun ρ' m' e c h _ => hf ρ' m' e c h) (fun h0 => Decomp.own (hb h0) hg ht)

/-- Two operands (each a value or a designator), then the node's own
code. -/
theorem dec_twoG {nd ty ka kb n ca cb n₁ own r n'} {Pa Pb : Cfg.Temps → C.Mem → C.RExpr → List St → Prop}
    (hs : Seq2 ca kb) (hb₁ : n ≤ n₁)
    (da : ca ≠ [] → GR L a ka → TR Y ka → Decomp L a X G Y ρ m ka n ca Pa)
    (db : cb ≠ [] → GR L a kb → TR Y kb → Decomp L a X G Y ρ m kb n₁ cb Pb)
    (hfa : ∀ ρ' m' e c, IsSrc kb → Pa ρ' m' e c → AgreeBelow n ρ ρ' →
      MR X G ρ' m' (.op nd ty [e, kb]) n (c ++ cb ++ own) r n')
    (hfb : ∀ ρ' m' e c, ca = [] → Pb ρ' m' e c → AgreeBelow n₁ ρ ρ' →
      MR X G ρ' m' (.op nd ty [ka, e]) n (c ++ own) r n')
    (hb : ca = [] → cb = [] → Own X G ρ m (.op nd ty [ka, kb]) n own r n')
    (hg : GR L a (.op nd ty [ka, kb])) (ht : TR Y (.op nd ty [ka, kb])) :
    Decomp L a X G Y ρ m (.op nd ty [ka, kb]) n (ca ++ cb ++ own) (MRP X G n r n') :=
  dec_two (Nat.le_refl _) hb₁ hs (fun h => da h (gr_kid hg (by simp)) (tr_kid ht (by simp)))
    (fun h => db h (gr_kid hg (by simp)) (tr_kid ht (by simp)))
    (fun ρ' m' e c hk hp ha => by simpa using hfa ρ' m' e c hk hp ha) hfb
    (fun h0 h1 => Decomp.own (hb h0 h1) hg ht)

end Nodes

variable (L a X G Y ρ m) in
/-- A decomposition of an operand with code. -/
abbrev DR (k : C.RExpr) (n : Nat) (c : List St) (r : Option AExpr) (n' : Nat) : Prop :=
  c ≠ [] → GR L a k → TR Y k → Decomp L a X G Y ρ m k n c (MRP X G n r n')

variable (L a X G Y ρ m) in
abbrev DL (k : C.RExpr) (n : Nat) (c : List St) (p : Expr .ptr) (n' : Nat) : Prop :=
  c ≠ [] → GR L a k → TR Y k → Decomp L a X G Y ρ m k n c (MLP X G n p n')

variable (L a X G Y ρ m) in
abbrev DC (k : C.RExpr) (n : Nat) (c : List St) (f : Callee) (n' : Nat) : Prop :=
  c ≠ [] → GR L a k → TR Y k → Decomp L a X G Y ρ m k n c (MCP X G n f n')

section Nodes2

theorem dec_toVoid {cf fe : Bool} {e ty k n c r₁ n₁} (h : MR X G ρ m k n c r₁ n₁) (d : DR L a X G Y ρ m k n c r₁ n₁) (hc : c ≠ [])
    (hg : GR L a (.op (.conv .toVoid e cf fe) ty [k])) (ht : TR Y (.op (.conv .toVoid e cf fe) ty [k])) :
    Decomp L a X G Y ρ m (.op (.conv .toVoid e cf fe) ty [k]) n c (MRP X G n none n₁) :=
  dec_passR hc d (fun _ _ _ _ h => .toVoid h) hg ht

theorem dec_nullPtr {cf fe : Bool} {e ty k n c r₁ n₁} (h : MR X G ρ m k n c r₁ n₁) (hp : ∀ p, r₁ ≠ some ⟨.ptr, p⟩)
    (d : DR L a X G Y ρ m k n c r₁ n₁) (hc : c ≠ [])
    (hg : GR L a (.op (.conv .nullToPointer e cf fe) ty [k])) (ht : TR Y (.op (.conv .nullToPointer e cf fe) ty [k])) :
    Decomp L a X G Y ρ m (.op (.conv .nullToPointer e cf fe) ty [k]) n c (MRP X G n (some ⟨.ptr, .null⟩) n₁) :=
  dec_passR hc d (fun _ _ _ _ h => .nullPtr h hp) hg ht

theorem dec_ptrToInt {cf fe : Bool} {e ty k n c p n₁ w s} (h : MR X G ρ m k n c (some ⟨.ptr, p⟩) n₁)
    (hs : styOf? X.T ty.ty = some (.int w s)) (d : DR L a X G Y ρ m k n c (some ⟨.ptr, p⟩) n₁)
    (hg : GR L a (.op (.conv .pointerToInt e cf fe) ty [k])) (ht : TR Y (.op (.conv .pointerToInt e cf fe) ty [k])) :
    Decomp L a X G Y ρ m (.op (.conv .pointerToInt e cf fe) ty [k]) n (c ++ [.instr (.ptrToInt (⟨n₁⟩ : Temp (.int w s)) p)])
      (MRP X G n (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1)) :=
  dec_oneR d (fun _ _ _ _ h => .ptrToInt h hs) (fun h0 => by subst h0; exact .ptrToInt h hs) hg ht

theorem dec_intToPtr {cf fe : Bool} {e ty k n c w s v n₁} (h : MR X G ρ m k n c (some ⟨.int w s, v⟩) n₁)
    (d : DR L a X G Y ρ m k n c (some ⟨.int w s, v⟩) n₁)
    (hg : GR L a (.op (.conv .intToPointer e cf fe) ty [k])) (ht : TR Y (.op (.conv .intToPointer e cf fe) ty [k])) :
    Decomp L a X G Y ρ m (.op (.conv .intToPointer e cf fe) ty [k]) n (c ++ [.instr (.intToPtr ⟨n₁⟩ v)])
      (MRP X G n (some ⟨.ptr, .temp ⟨n₁⟩⟩) (n₁ + 1)) :=
  dec_oneR d (fun _ _ _ _ h => .intToPtr h) (fun h0 => by subst h0; exact .intToPtr h) hg ht

theorem dec_convInt {cf fe : Bool} {ck e ty k n c w s v n₁ w' s'}
    (hck : ck = .intPromotion ∨ ck = .usualArith ∨ ck = .defaultArgPromotion ∨ ck = .assign ∨ ck = .cast)
    (h : MR X G ρ m k n c (some ⟨.int w s, v⟩) n₁) (hs : styOf? X.T ty.ty = some (.int w' s'))
    (d : DR L a X G Y ρ m k n c (some ⟨.int w s, v⟩) n₁)
    (hg : GR L a (.op (.conv ck e cf fe) ty [k])) (ht : TR Y (.op (.conv ck e cf fe) ty [k])) :
    Decomp L a X G Y ρ m (.op (.conv ck e cf fe) ty [k]) n (c ++ [.instr (.set (⟨n₁⟩ : Temp (.int w' s')) (.conv v))])
      (MRP X G n (some ⟨.int w' s', .temp ⟨n₁⟩⟩) (n₁ + 1)) :=
  dec_oneR d (fun _ _ _ _ h => .convInt hck h hs) (fun h0 => by subst h0; exact .convInt hck h hs) hg ht

theorem dec_unary {op ak e ty k n c w s v n₁} (h : MR X G ρ m k n c (some ⟨.int w s, v⟩) n₁)
    (hk : KindR ak (.int w s)) (d : DR L a X G Y ρ m k n c (some ⟨.int w s, v⟩) n₁)
    (hg : GR L a (.op (.unary op ak e) ty [k])) (ht : TR Y (.op (.unary op ak e) ty [k])) :
    Decomp L a X G Y ρ m (.op (.unary op ak e) ty [k]) n
      (c ++ [.instr (.set (⟨n₁⟩ : Temp (.int w s)) (.un (match (generalizing := false) op with | .neg => .neg | .bitNot => .not) v))])
      (MRP X G n (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1)) :=
  dec_oneR d (fun _ _ _ _ h => .unary h hk) (fun h0 => by subst h0; exact .unary h hk) hg ht

theorem dec_builtin {nm : String} {fe : Bool} {b e ty k n c w s v n₁ r} (h : MR X G ρ m k n c (some ⟨.int w s, v⟩) n₁)
    (hb : BitOps.bitExpr? b v = some r) (d : DR L a X G Y ρ m k n c (some ⟨.int w s, v⟩) n₁)
    (hg : GR L a (.op (.builtin b ⟨[e]⟩ nm fe) ty [k])) (ht : TR Y (.op (.builtin b ⟨[e]⟩ nm fe) ty [k])) :
    Decomp L a X G Y ρ m (.op (.builtin b ⟨[e]⟩ nm fe) ty [k]) n (c ++ [.instr (.set (⟨n₁⟩ : Temp r.1) r.2)])
      (MRP X G n (some ⟨r.1, .temp ⟨n₁⟩⟩) (n₁ + 1)) :=
  dec_oneR d (fun _ _ _ _ h => .builtin h hb) (fun h0 => by subst h0; exact .builtin h hb) hg ht

theorem dec_logNot {e ty k n c v n₁ cc cv n₂} (h : MR X G ρ m k n c (some v) n₁) (hc : CondR v n₁ cc cv n₂)
    (d : DR L a X G Y ρ m k n c (some v) n₁)
    (hg : GR L a (.op (.logNot e) ty [k])) (ht : TR Y (.op (.logNot e) ty [k])) :
    Decomp L a X G Y ρ m (.op (.logNot e) ty [k]) n (c ++ cc ++ [.instr (.set (⟨n₂⟩ : Temp .cint) (.lnot cv.2.2))])
      (MRP X G n (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)) :=
  (dec_oneR (own := cc ++ [.instr (.set (⟨n₂⟩ : Temp .cint) (.lnot cv.2.2))]) d
    (fun _ _ _ _ h => by simpa using MRAt.logNot h hc) (fun h0 => by subst h0; exact .logNot h hc) hg ht).code (by simp)

theorem dec_toBool {cf fe : Bool} {e ty k n c v n₁ cc cv n₂} (h : MR X G ρ m k n c (some v) n₁) (hc : CondR v n₁ cc cv n₂)
    (d : DR L a X G Y ρ m k n c (some v) n₁)
    (hg : GR L a (.op (.conv .toBool e cf fe) ty [k])) (ht : TR Y (.op (.conv .toBool e cf fe) ty [k])) :
    Decomp L a X G Y ρ m (.op (.conv .toBool e cf fe) ty [k]) n (c ++ cc ++ [.instr (.set (⟨n₂⟩ : Temp (.int .b8 false)) (.conv (.cmp .ne cv.2.2 (constOf _ _ 0))))])
      (MRP X G n (some ⟨.int .b8 false, .temp ⟨n₂⟩⟩) (n₂ + 1)) :=
  (dec_oneR (own := cc ++ [.instr (.set (⟨n₂⟩ : Temp (.int .b8 false)) (.conv (.cmp .ne cv.2.2 (constOf _ _ 0))))]) d
    (fun _ _ _ _ h => by simpa using MRAt.toBool h hc) (fun h0 => by subst h0; exact .toBool h hc) hg ht).code (by simp)

theorem dec_arith {fe : Bool} {op ak x y ty ka kb n ca va n₁ cb vb n₂ r} (ha : MR X G ρ m ka n ca (some va) n₁)
    (hb : MR X G ρ m kb n₁ cb (some vb) n₂) (hs : Seq2 ca kb) (hk : KindR ak va.1) (har : ArithR op va vb r)
    (da : DR L a X G Y ρ m ka n ca (some va) n₁) (db : DR L a X G Y ρ m kb n₁ cb (some vb) n₂)
    (hg : GR L a (.op (.arith op ak x y fe) ty [ka, kb])) (ht : TR Y (.op (.arith op ak x y fe) ty [ka, kb])) :
    Decomp L a X G Y ρ m (.op (.arith op ak x y fe) ty [ka, kb]) n (ca ++ cb ++ [.instr (.set (⟨n₂⟩ : Temp r.1) r.2)])
      (MRP X G n (some ⟨r.1, .temp ⟨n₂⟩⟩) (n₂ + 1)) :=
  dec_twoG hs (MRAt.bounds ha).1 da db (fun _ _ _ _ hsrc h _ => .arith h (hb.src_any hsrc) (.inr hsrc) hk har)
    (fun _ _ _ _ h0 h hag => by subst h0; simpa using MRAt.arith (MRAt.done ha rfl hag) h (.inl rfl) hk har)
    (fun h0 h1 => by subst h0 h1; exact .arith ha hb hk har) hg ht

theorem dec_cmpPtr {fe : Bool} {op x y ty ka kb n ca pa n₁ cb pb n₂} (ha : MR X G ρ m ka n ca (some ⟨.ptr, pa⟩) n₁)
    (hb : MR X G ρ m kb n₁ cb (some ⟨.ptr, pb⟩) n₂) (hs : Seq2 ca kb)
    (da : DR L a X G Y ρ m ka n ca (some ⟨.ptr, pa⟩) n₁) (db : DR L a X G Y ρ m kb n₁ cb (some ⟨.ptr, pb⟩) n₂)
    (hg : GR L a (.op (.cmp op .pointer x y fe) ty [ka, kb])) (ht : TR Y (.op (.cmp op .pointer x y fe) ty [ka, kb])) :
    Decomp L a X G Y ρ m (.op (.cmp op .pointer x y fe) ty [ka, kb]) n
      (ca ++ cb ++ [.instr (.ptrCmp ⟨n₂⟩ (cmpOf op) pa pb)]) (MRP X G n (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)) :=
  dec_twoG hs (MRAt.bounds ha).1 da db (fun _ _ _ _ hsrc h _ => .cmpPtr h (hb.src_any hsrc) (.inr hsrc))
    (fun _ _ _ _ h0 h hag => by subst h0; simpa using MRAt.cmpPtr (MRAt.done ha rfl hag) h (.inl rfl))
    (fun h0 h1 => by subst h0 h1; exact .cmpPtr ha hb) hg ht

theorem dec_cmpInt {fe : Bool} {op ck x y ty ka kb n ca w s ea n₁ cb eb n₂} (hck : ck ≠ .pointer)
    (ha : MR X G ρ m ka n ca (some ⟨.int w s, ea⟩) n₁)
    (hb : MR X G ρ m kb n₁ cb (some ⟨.int w s, eb⟩) n₂) (hs : Seq2 ca kb)
    (da : DR L a X G Y ρ m ka n ca (some ⟨.int w s, ea⟩) n₁) (db : DR L a X G Y ρ m kb n₁ cb (some ⟨.int w s, eb⟩) n₂)
    (hg : GR L a (.op (.cmp op ck x y fe) ty [ka, kb])) (ht : TR Y (.op (.cmp op ck x y fe) ty [ka, kb])) :
    Decomp L a X G Y ρ m (.op (.cmp op ck x y fe) ty [ka, kb]) n
      (ca ++ cb ++ [.instr (.set (⟨n₂⟩ : Temp .cint) (.cmp (cmpOf op) ea eb))])
      (MRP X G n (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)) :=
  dec_twoG hs (MRAt.bounds ha).1 da db (fun _ _ _ _ hsrc h _ => .cmpInt hck h (hb.src_any hsrc) (.inr hsrc))
    (fun _ _ _ _ h0 h hag => by subst h0; simpa using MRAt.cmpInt hck (MRAt.done ha rfl hag) h (.inl rfl))
    (fun h0 h1 => by subst h0 h1; exact .cmpInt hck ha hb) hg ht

theorem dec_ptrAdd {p i sz sub ty kp ki n cp vp n₁ ci vi n₂ cx x n₃} (ha : MR X G ρ m kp n cp (some ⟨.ptr, vp⟩) n₁)
    (hb : MR X G ρ m ki n₁ ci (some vi) n₂) (hs : Seq2 cp ki) (hx : PtrAddR vp sz vi sub n₂ cx x n₃)
    (hvi : ValOk i.ty (some vi)) (da : DR L a X G Y ρ m kp n cp (some ⟨.ptr, vp⟩) n₁) (db : DR L a X G Y ρ m ki n₁ ci (some vi) n₂)
    (hg : GR L a (.op (.ptrAdd p i sz sub) ty [kp, ki])) (ht : TR Y (.op (.ptrAdd p i sz sub) ty [kp, ki])) :
    Decomp L a X G Y ρ m (.op (.ptrAdd p i sz sub) ty [kp, ki]) n (cp ++ ci ++ cx) (MRP X G n (some ⟨.ptr, x⟩) n₃) :=
  dec_twoG hs (MRAt.bounds ha).1 da db (fun _ _ _ _ hsrc h _ => .ptrAdd h (hb.src_any hsrc) (.inr hsrc) hx hvi)
    (fun _ _ _ _ h0 h hag => by subst h0; simpa using MRAt.ptrAdd (MRAt.done ha rfl hag) h (.inl rfl) hx hvi)
    (fun h0 h1 => by subst h0 h1; exact .ptrConv (.conv ha hb hx hvi)) hg ht

theorem dec_ptrDiff {x y sz ty ka kb n ca pa n₁ cb pb n₂} (ha : MR X G ρ m ka n ca (some ⟨.ptr, pa⟩) n₁)
    (hb : MR X G ρ m kb n₁ cb (some ⟨.ptr, pb⟩) n₂) (hs : Seq2 ca kb) (hty : styOf? X.T ty.ty = some .offset)
    (da : DR L a X G Y ρ m ka n ca (some ⟨.ptr, pa⟩) n₁) (db : DR L a X G Y ρ m kb n₁ cb (some ⟨.ptr, pb⟩) n₂)
    (hg : GR L a (.op (.ptrDiff x y sz) ty [ka, kb])) (ht : TR Y (.op (.ptrDiff x y sz) ty [ka, kb])) :
    Decomp L a X G Y ρ m (.op (.ptrDiff x y sz) ty [ka, kb]) n (ca ++ cb ++ [.instr (.ptrDiff ⟨n₂⟩ pa pb sz)])
      (MRP X G n (some ⟨.offset, .temp ⟨n₂⟩⟩) (n₂ + 1)) :=
  dec_twoG hs (MRAt.bounds ha).1 da db (fun _ _ _ _ hsrc h _ => .ptrDiff h (hb.src_any hsrc) (.inr hsrc) hty)
    (fun _ _ _ _ h0 h hag => by subst h0; simpa using MRAt.ptrDiff (MRAt.done ha rfl hag) h (.inl rfl) hty)
    (fun h0 h1 => by subst h0 h1; exact .ptrDiff ha hb hty) hg ht

theorem dec_assign {lv rv ty kl kr n cl p n₁ t cr v n₂ al} (hl : ML X G ρ m kl n cl p n₁)
    (hs : styOf? X.T lv.ty.ty = some t) (hr : MR X G ρ m kr n₁ cr (some ⟨t, v⟩) n₂) (hq : Seq2 cl kr)
    (hal : C.alignOf X.T lv.ty.ty = some al)
    (da : DL L a X G Y ρ m kl n cl p n₁) (db : DR L a X G Y ρ m kr n₁ cr (some ⟨t, v⟩) n₂)
    (hg : GR L a (.op (.assign lv rv) ty [kl, kr])) (ht : TR Y (.op (.assign lv rv) ty [kl, kr])) :
    Decomp L a X G Y ρ m (.op (.assign lv rv) ty [kl, kr]) n (cl ++ cr ++ [.instr (.store p v al)])
      (MRP X G n (some ⟨t, v⟩) n₂) :=
  dec_twoG hq (MLAt.bounds hl).1 da db (fun _ _ _ _ hsrc h _ => .assign h hs (hr.src_any hsrc) (.inr hsrc) hal)
    (fun _ _ _ _ h0 h hag => by subst h0; simpa using MRAt.assign (MLAt.done hl rfl hag) hs h (.inl rfl) hal)
    (fun h0 h1 => by subst h0 h1; exact .assign hl hs hr hal) hg ht

theorem dec_compound {fe : Bool} {op ak lv rv ct tc fc ty kl kr n cl p n₁ cr vr n₂ wl sl wc sc al er}
    (hl : ML X G ρ m kl n cl p n₁) (hr : MR X G ρ m kr n₁ cr (some vr) n₂) (hq : Seq2 cl kr)
    (h₁ : styOf? X.T lv.ty.ty = some (.int wl sl)) (h₂ : styOf? X.T ct.ty = some (.int wc sc))
    (hal : C.alignOf X.T lv.ty.ty = some al) (hk : KindR ak (.int wc sc))
    (har : ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩)
    (da : DL L a X G Y ρ m kl n cl p n₁) (db : DR L a X G Y ρ m kr n₁ cr (some vr) n₂)
    (hg : GR L a (.op (.compoundAssign op ak lv rv ct tc fc fe) ty [kl, kr]))
    (ht : TR Y (.op (.compoundAssign op ak lv rv ct tc fc fe) ty [kl, kr])) :
    Decomp L a X G Y ρ m (.op (.compoundAssign op ak lv rv ct tc fc fe) ty [kl, kr]) n
      (cl ++ cr ++ [.instr (.load (⟨n₂⟩ : Temp (.int wl sl)) p al),
          .instr (.set (⟨n₂ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₂⟩ : Temp (.int wl sl))))),
          .instr (.set (⟨n₂ + 2⟩ : Temp (.int wc sc)) er),
          .instr (.set (⟨n₂ + 3⟩ : Temp (.int wl sl)) (.conv (.temp (⟨n₂ + 2⟩ : Temp (.int wc sc))))),
          .instr (.store p (.temp (⟨n₂ + 3⟩ : Temp (.int wl sl))) al)])
      (MRP X G n (some ⟨.int wl sl, .temp ⟨n₂ + 3⟩⟩) (n₂ + 4)) :=
  dec_twoG hq (MLAt.bounds hl).1 da db
    (fun _ _ _ _ hsrc h _ => .compound h (hr.src_any hsrc) (.inr hsrc) h₁ h₂ hal hk har)
    (fun _ _ _ _ h0 h hag => by subst h0; simpa using MRAt.compound (MLAt.done hl rfl hag) h (.inl rfl) h₁ h₂ hal hk har)
    (fun h0 h1 => by subst h0 h1; exact .compound hl hr h₁ h₂ hal hk har) hg ht

/-- The index of a typed `p += i` is an `int` operand of `Typed`. -/
theorem ptrCompound_idx {Y : Typed.Ctx} {lv i : Ast.Expr} {sz sub ty c l}
    (h : SrcT Y (.mk (.ptrCompoundAssign lv i sz sub) ty c l)) : Typed.expr Y i = true ∧ Typed.isIntTy i = true := by
  rcases h with h | h | h
  · simp only [Typed.expr, Typed.node', Bool.and_eq_true] at h
    exact ⟨h.1.1.1.2, h.1.1.2⟩
  · simp [Typed.lvalue] at h
  · simp [Typed.callee] at h

/-- The element size of a typed `p += i` is positive. -/
theorem ptrCompound_sz {Y : Typed.Ctx} {lv i : Ast.Expr} {sz sub ty c l}
    (h : SrcT Y (.mk (.ptrCompoundAssign lv i sz sub) ty c l)) : 0 < sz := by
  rcases h with h | h | h
  · simp only [Typed.expr, Typed.node', Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  · simp [Typed.lvalue] at h
  · simp [Typed.callee] at h

/-- The lowered index of a typed `p += i` has the lowered type of its
slice type (`lowR_valOk`), for `MRAt.ptrCompound`. -/
theorem ptrCompound_idx_valOk {X : ECtx} (hT : X.T = Target.x86_64_linux) {Y : Typed.Ctx} {lv i : Ast.Expr}
    {sz sub ty c l n code vi n'} (hb : LowR X i n code (some vi) n')
    (h : SrcT Y (.mk (.ptrCompoundAssign lv i sz sub) ty c l)) : ValOk i.ty (some vi) :=
  lowR_valOk hT i hb (ptrCompound_idx h).1

theorem dec_ptrCompound {lv i sz sub ty kl ki n cl p n₁ ci vi n₂ al cx x n₃}
    (hl : ML X G ρ m kl n cl p n₁) (hr : MR X G ρ m ki n₁ ci (some vi) n₂) (hq : Seq2 cl ki)
    (hal : C.alignOf X.T lv.ty.ty = some al) (hx : PtrAddR (.temp ⟨n₂⟩) sz vi sub (n₂ + 1) cx x n₃)
    (hvi : ValOk i.ty (some vi)) (da : DL L a X G Y ρ m kl n cl p n₁) (db : DR L a X G Y ρ m ki n₁ ci (some vi) n₂)
    (hg : GR L a (.op (.ptrCompoundAssign lv i sz sub) ty [kl, ki]))
    (ht : TR Y (.op (.ptrCompoundAssign lv i sz sub) ty [kl, ki])) :
    Decomp L a X G Y ρ m (.op (.ptrCompoundAssign lv i sz sub) ty [kl, ki]) n
      (cl ++ ci ++ [.instr (.load (⟨n₂⟩ : Temp .ptr) p al)] ++ cx ++ [.instr (.store p x al)])
      (MRP X G n (some ⟨.ptr, x⟩) n₃) :=
  (dec_twoG (own := .instr (.load (⟨n₂⟩ : Temp .ptr) p al) :: (cx ++ [.instr (.store p x al)])) hq (MLAt.bounds hl).1 da db
    (fun _ _ _ _ hsrc h _ => by simpa using MRAt.ptrCompound h (hr.src_any hsrc) (.inr hsrc) hal hx hvi)
    (fun _ _ _ _ h0 h hag => by subst h0; simpa using MRAt.ptrCompound (MLAt.done hl rfl hag) h (.inl rfl) hal hx hvi)
    (fun h0 h1 => by subst h0 h1; exact .ptrCompound hl hr hal hx hvi) hg ht).code (by simp)

theorem dec_incDec {fe : Bool} {pre inc lv ak ct ty kl n cl p n₁ wl sl wc sc al} (hl : ML X G ρ m kl n cl p n₁)
    (h₁ : styOf? X.T lv.ty.ty = some (.int wl sl)) (h₂ : styOf? X.T ct.ty = some (.int wc sc))
    (hal : C.alignOf X.T lv.ty.ty = some al) (hk : KindR ak (.int wc sc)) (d : DL L a X G Y ρ m kl n cl p n₁)
    (hg : GR L a (.op (.incDec pre inc lv ak ct fe) ty [kl])) (ht : TR Y (.op (.incDec pre inc lv ak ct fe) ty [kl])) :
    Decomp L a X G Y ρ m (.op (.incDec pre inc lv ak ct fe) ty [kl]) n
      (cl ++ [.instr (.load (⟨n₁⟩ : Temp (.int wl sl)) p al),
          .instr (.set (⟨n₁ + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨n₁⟩ : Temp (.int wl sl))))),
          .instr (.set (⟨n₁ + 2⟩ : Temp (.int wc sc))
            (.bin (if inc then .add else .sub) (.temp ⟨n₁ + 1⟩) (constOf wc sc 1))),
          .instr (.set (⟨n₁ + 3⟩ : Temp (.int wl sl)) (.conv (.temp (⟨n₁ + 2⟩ : Temp (.int wc sc))))),
          .instr (.store p (.temp (⟨n₁ + 3⟩ : Temp (.int wl sl))) al)])
      (MRP X G n (some (if pre then ⟨.int wl sl, .temp ⟨n₁ + 3⟩⟩ else ⟨.int wl sl, .temp ⟨n₁⟩⟩)) (n₁ + 4)) :=
  dec_oneL d (fun _ _ _ _ h => .incDec h h₁ h₂ hal hk) (fun h0 => by subst h0; exact .incDec hl h₁ h₂ hal hk) hg ht

theorem dec_ptrIncDec {pre inc lv sz ty kl n cl p n₁ al} (hl : ML X G ρ m kl n cl p n₁)
    (hal : C.alignOf X.T lv.ty.ty = some al) (d : DL L a X G Y ρ m kl n cl p n₁)
    (hg : GR L a (.op (.ptrIncDec pre inc lv sz) ty [kl])) (ht : TR Y (.op (.ptrIncDec pre inc lv sz) ty [kl])) :
    Decomp L a X G Y ρ m (.op (.ptrIncDec pre inc lv sz) ty [kl]) n
      (cl ++ [.instr (.load (⟨n₁⟩ : Temp .ptr) p al),
          .instr (.ptrAdd ⟨n₁ + 1⟩ (.temp ⟨n₁⟩) (constOf .b64 true (if inc then 1 else -1)) sz none),
          .instr (.store p (.temp (⟨n₁ + 1⟩ : Temp .ptr)) al)])
      (MRP X G n (some ⟨.ptr, .temp (if pre then ⟨n₁ + 1⟩ else ⟨n₁⟩)⟩) (n₁ + 2)) :=
  dec_oneL d (fun _ _ _ _ h => .ptrIncDec h hal) (fun h0 => by subst h0; exact .ptrIncDec hl hal) hg ht

theorem dec_logAnd {x y ty ka n ca va n₁ cc cv n₂ cb vb n₃ sb} (ha : MR X G ρ m ka n ca (some va) n₁)
    (hc : CondR va n₁ cc cv n₂) (hy : LowR X y (n₂ + 1) cb (some vb) n₃) (hsb : TruthR ⟨n₂⟩ vb sb)
    (d : DR L a X G Y ρ m ka n ca (some va) n₁)
    (hg : GR L a (.op (.logAnd x y) ty [ka])) (ht : TR Y (.op (.logAnd x y) ty [ka])) :
    Decomp L a X G Y ρ m (.op (.logAnd x y) ty [ka]) n
      (ca ++ cc ++ [.ite cv.2.2 (seqList (cb ++ [sb])) (.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 0)))])
      (MRP X G n (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃) :=
  (dec_oneR (own := cc ++ [.ite cv.2.2 (seqList (cb ++ [sb])) (.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 0)))])
    d (fun _ _ _ _ h => by simpa using MRAt.logAnd h hc hy hsb)
    (fun h0 => by subst h0; exact .cond (.logAnd ha hc hy hsb)) hg ht).code (by simp)

theorem dec_logOr {x y ty ka n ca va n₁ cc cv n₂ cb vb n₃ sb} (ha : MR X G ρ m ka n ca (some va) n₁)
    (hc : CondR va n₁ cc cv n₂) (hy : LowR X y (n₂ + 1) cb (some vb) n₃) (hsb : TruthR ⟨n₂⟩ vb sb)
    (d : DR L a X G Y ρ m ka n ca (some va) n₁)
    (hg : GR L a (.op (.logOr x y) ty [ka])) (ht : TR Y (.op (.logOr x y) ty [ka])) :
    Decomp L a X G Y ρ m (.op (.logOr x y) ty [ka]) n
      (ca ++ cc ++ [.ite cv.2.2 (.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 1))) (seqList (cb ++ [sb]))])
      (MRP X G n (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃) :=
  (dec_oneR (own := cc ++ [.ite cv.2.2 (.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 1))) (seqList (cb ++ [sb]))])
    d (fun _ _ _ _ h => by simpa using MRAt.logOr h hc hy hsb)
    (fun h0 => by subst h0; exact .cond (.logOr ha hc hy hsb)) hg ht).code (by simp)

theorem dec_condVoid {cnd x y ty kc n cc vc n₁ ct cv n₂ ca ra n₃ cb rb n₄} (hv : ty.ty = .void)
    (hk : MR X G ρ m kc n cc (some vc) n₁) (hc : CondR vc n₁ ct cv n₂) (hx : LowR X x n₂ ca ra n₃)
    (hy : LowR X y n₃ cb rb n₄) (d : DR L a X G Y ρ m kc n cc (some vc) n₁)
    (hg : GR L a (.op (.cond cnd x y) ty [kc])) (ht : TR Y (.op (.cond cnd x y) ty [kc])) :
    Decomp L a X G Y ρ m (.op (.cond cnd x y) ty [kc]) n (cc ++ ct ++ [.ite cv.2.2 (seqList ca) (seqList cb)])
      (MRP X G n none n₄) :=
  (dec_oneR (own := ct ++ [.ite cv.2.2 (seqList ca) (seqList cb)])
    d (fun _ _ _ _ h => by simpa using MRAt.condVoid hv h hc hx hy)
    (fun h0 => by subst h0; exact .cond (.condVoid hv hk hc hx hy)) hg ht).code (by simp)

theorem dec_condVal {cnd x y ty kc n cc vc n₁ ct cv n₂ t ca ea n₃ cb eb n₄} (hv : ty.ty ≠ .void)
    (hk : MR X G ρ m kc n cc (some vc) n₁) (hc : CondR vc n₁ ct cv n₂) (hs : styOf? X.T ty.ty = some t)
    (hx : LowR X x (n₂ + 1) ca (some ⟨t, ea⟩) n₃) (hy : LowR X y n₃ cb (some ⟨t, eb⟩) n₄)
    (d : DR L a X G Y ρ m kc n cc (some vc) n₁)
    (hg : GR L a (.op (.cond cnd x y) ty [kc])) (ht : TR Y (.op (.cond cnd x y) ty [kc])) :
    Decomp L a X G Y ρ m (.op (.cond cnd x y) ty [kc]) n
      (cc ++ ct ++ [.ite cv.2.2 (seqList (ca ++ [.instr (.set (⟨n₂⟩ : Temp t) ea)]))
          (seqList (cb ++ [.instr (.set (⟨n₂⟩ : Temp t) eb)]))])
      (MRP X G n (some ⟨t, .temp ⟨n₂⟩⟩) n₄) :=
  (dec_oneR (own := ct ++ [.ite cv.2.2 (seqList (ca ++ [.instr (.set (⟨n₂⟩ : Temp t) ea)]))
          (seqList (cb ++ [.instr (.set (⟨n₂⟩ : Temp t) eb)]))])
    d (fun _ _ _ _ h => by simpa using MRAt.condVal hv h hc hs hx hy)
    (fun h0 => by subst h0; exact .cond (.condVal hv hk hc hs hx hy)) hg ht).code (by simp)

/-- A comma: its first operand's code, then C evaluates the operand and
takes `commaL`, and the second operand runs. -/
theorem dec_comma (hA : AtomR X G L a) {x y ty ka n ca ra n₁ cb rb n₂} (ha : MR X G ρ m ka n ca ra n₁)
    (hy : LowR X y n₁ cb rb n₂) (hc : ca ++ cb ≠ []) (d : DR L a X G Y ρ m ka n ca ra n₁)
    (dy : cb ≠ [] → GR L a (.src y) → TR Y (.src y) → Decomp L a X G Y ρ m (.src y) n₁ cb (MRP X G n₁ rb n₂))
    (hg : GR L a (.op (.comma x y) ty [ka])) (ht : TR Y (.op (.comma x y) ty [ka])) :
    Decomp L a X G Y ρ m (.op (.comma x y) ty [ka]) n (ca ++ cb) (MRP X G n rb n₂) := by
  by_cases h0 : ca = []
  · subst h0
    have h1 : cb ≠ [] := by simpa using hc
    have hn := (MRAt.bounds ha).1
    rcases MRAt.catchUp (m := m) hA ha rfl (gr_kid hg (by simp)) (tr_kid ht (by simp)) with ⟨v, fp, hs, -⟩ | hw
    · obtain ⟨⟨c, l, hst⟩, -⟩ := tr_op ht
      have hgy : GR L a (.src y) := .src ((gr_op hg).2.1 y (by simp [seqRest]))
      have hty : TR Y (.src y) := .src (srcT_seqRest hst y (by simp [seqRest]))
      refine Decomp.pre ((hs.ctx (isCtx_one _ _)).trans (.single (RStep.red (C.Red.commaL (k := .val v fp) rfl)))) ?_
      have := Decomp.lift (IsCtx.seqd (.comma x y) ty fp.settle) hn (dy h1 hgy hty) (rest := [])
        (Q := MRP X G n rb n₂) fun _ _ _ _ h _ => by simpa using MRAt.commaRight hn h
      simpa using this
    · exact .inl (hw.ctx (isCtx_one _ _))
  · exact Decomp.lift (isCtx_one _ _) (Nat.le_refl _) (d h0 (gr_kid hg (by simp)) (tr_kid ht (by simp)))
      fun _ _ _ _ h _ => MRAt.comma h hy

theorem Decomp.lo {k : C.RExpr} {lo lo' : Nat} {code : List St} {P} (hlo : lo' ≤ lo)
    (h : Decomp L a X G Y ρ m k lo code P) : Decomp L a X G Y ρ m k lo' code P :=
  (Decomp.lift IsCtx.id hlo h (rest := []) (Q := P) fun _ _ _ _ hp _ => by simpa using hp).code (by simp)

/-- A call: the callee's code, the arguments', then the call. -/
theorem dec_call {nd ty kf ks n cc callee n₁ ca vs n₂ s r n'} (hcal : MCallee X G ρ m kf n cc callee n₁)
    (hargs : MArgs X G ρ m ks n₁ ca vs n₂) (hq : cc = [] ∨ ∀ k ∈ ks, IsSrc k)
    (hmk : ∀ ρ' m' kf' ks' cc' ca', MCallee X G ρ' m' kf' n cc' callee n₁ → MArgs X G ρ' m' ks' n₁ ca' vs n₂ →
      (cc' = [] ∨ ∀ k ∈ ks', IsSrc k) → MR X G ρ' m' (.op nd ty (kf' :: ks')) n (cc' ++ ca' ++ [s]) r n')
    (hown : cc = [] → ca = [] → Own X G ρ m (.op nd ty (kf :: ks)) n [s] r n')
    (df : DC L a X G Y ρ m kf n cc callee n₁)
    (dargs : cc = [] → ca ≠ [] →
      (∀ ρ' m' ks' c, MArgs X G ρ' m' ks' n₁ c vs n₂ → AgreeBelow n₁ ρ ρ' →
        MR X G ρ' m' (.op nd ty ([kf] ++ ks')) n (c ++ [s]) r n') →
      Decomp L a X G Y ρ m (.op nd ty ([kf] ++ ks)) n₁ ca (fun ρ' m' e c => MR X G ρ' m' e n (c ++ [s]) r n'))
    (hg : GR L a (.op nd ty (kf :: ks))) (ht : TR Y (.op nd ty (kf :: ks))) :
    Decomp L a X G Y ρ m (.op nd ty (kf :: ks)) n (cc ++ ca ++ [s]) (MRP X G n r n') := by
  by_cases h0 : cc = []
  · subst h0
    by_cases h1 : ca = []
    · subst h1; simpa using Decomp.own (hown rfl rfl) hg ht
    · have d := dargs rfl h1 fun ρ' m' ks' c h ag => by
        simpa using hmk ρ' m' kf ks' [] c (MCalleeAt.done hcal ag) h (.inl rfl)
      have := Decomp.lift IsCtx.id (MCalleeAt.bounds hcal).1 d (rest := [s]) (Q := MRP X G n r n')
        fun _ _ _ _ hp _ => hp
      simpa using this
  · have hsrc := hq.resolve_left h0
    have hK : IsCtx (fun x => C.RExpr.op nd ty (x :: ks)) := by simpa using isCtx_mid nd ty [] ks
    have := Decomp.lift hK (Nat.le_refl _) (df h0 (gr_kid hg (by simp)) (tr_kid ht (by simp))) (rest := ca ++ [s])
      (Q := MRP X G n r n') fun ρ' m' e c h _ => by
        simpa using hmk ρ' m' e ks c ca h (hargs.src_any hsrc) (.inr hsrc)
    simpa using this

/-- An overflow-checking builtin: the operands' code, then its own. -/
theorem dec_ovf {nm : String} {fe : Bool} {o x₁ x₂ x₃ ty ks n ca wa sa ea wb sb eb ep n₁ k pq wk sk al es}
    (hk : C.ovfTarget [x₁, x₂, x₃] = some (k, pq))
    (hargs : MArgs X G ρ m ks n ca [⟨.int wa sa, ea⟩, ⟨.int wb sb, eb⟩, ⟨.ptr, ep⟩] n₁)
    (hs : styOf? X.T pq.ty = some (.int wk sk)) (hal : C.alignOf X.T pq.ty = some al)
    (hes : Overflow.sets o ea eb wk sk n₁ = some es)
    (dargs : ca ≠ [] →
      (∀ ρ' m' ks' c, MArgs X G ρ' m' ks' n c [⟨.int wa sa, ea⟩, ⟨.int wb sb, eb⟩, ⟨.ptr, ep⟩] n₁ →
        AgreeBelow n ρ ρ' →
        MR X G ρ' m' (.op (.builtin (.overflow o) ⟨[x₁, x₂, x₃]⟩ nm fe) ty ([] ++ ks')) n
          (c ++ Overflow.code n₁ es wk sk (Overflow.rkOff o) ep al)
          (some ⟨.int .b8 false, .temp ⟨n₁ + es.length - 1⟩⟩) (n₁ + es.length)) →
      Decomp L a X G Y ρ m (.op (.builtin (.overflow o) ⟨[x₁, x₂, x₃]⟩ nm fe) ty ([] ++ ks)) n ca
        (fun ρ' m' e c => MR X G ρ' m' e n (c ++ Overflow.code n₁ es wk sk (Overflow.rkOff o) ep al)
          (some ⟨.int .b8 false, .temp ⟨n₁ + es.length - 1⟩⟩) (n₁ + es.length)))
    (hg : GR L a (.op (.builtin (.overflow o) ⟨[x₁, x₂, x₃]⟩ nm fe) ty ks))
    (ht : TR Y (.op (.builtin (.overflow o) ⟨[x₁, x₂, x₃]⟩ nm fe) ty ks)) :
    Decomp L a X G Y ρ m (.op (.builtin (.overflow o) ⟨[x₁, x₂, x₃]⟩ nm fe) ty ks) n
      (ca ++ Overflow.code n₁ es wk sk (Overflow.rkOff o) ep al)
      (MRP X G n (some ⟨.int .b8 false, .temp ⟨n₁ + es.length - 1⟩⟩) (n₁ + es.length)) := by
  by_cases h0 : ca = []
  · subst h0; simpa using Decomp.own (.ovf (.start hk hargs hs hal hes)) hg ht
  · have d := dargs h0 fun ρ' m' ks' c h _ => by simpa using MRAt.overflow hk h hs hal hes
    have := Decomp.lift IsCtx.id (Nat.le_refl _) d (rest := Overflow.code n₁ es wk sk (Overflow.rkOff o) ep al)
      (Q := MRP X G n (some ⟨.int .b8 false, .temp ⟨n₁ + es.length - 1⟩⟩) (n₁ + es.length))
      fun _ _ _ _ hp _ => hp
    simpa using this

/-- `__builtin_memcpy`: the operands' code, then the `copy`. -/
theorem dec_copy {d s k ty ks n ca pd ps v n₁ nm fe} (hv : Frontend.Slice.memcpyLen? k = some v)
    (hargs : MArgs X G ρ m ks n ca [⟨.ptr, pd⟩, ⟨.ptr, ps⟩, ⟨.int .b64 false, constOf .b64 false v⟩] n₁)
    (dargs : ca ≠ [] →
      (∀ ρ' m' ks' c, MArgs X G ρ' m' ks' n c [⟨.ptr, pd⟩, ⟨.ptr, ps⟩, ⟨.int .b64 false, constOf .b64 false v⟩] n₁ →
        AgreeBelow n ρ ρ' →
        MR X G ρ' m' (.op (.builtin .memcpy ⟨[d, s, k]⟩ nm fe) ty ([] ++ ks')) n
          (c ++ [.instr (.copy pd ps (BitVec.ofInt 64 v).toNat)]) (some ⟨.ptr, pd⟩) n₁) →
      Decomp L a X G Y ρ m (.op (.builtin .memcpy ⟨[d, s, k]⟩ nm fe) ty ([] ++ ks)) n ca
        (fun ρ' m' e c => MR X G ρ' m' e n (c ++ [.instr (.copy pd ps (BitVec.ofInt 64 v).toNat)])
          (some ⟨.ptr, pd⟩) n₁))
    (hg : GR L a (.op (.builtin .memcpy ⟨[d, s, k]⟩ nm fe) ty ks))
    (ht : TR Y (.op (.builtin .memcpy ⟨[d, s, k]⟩ nm fe) ty ks)) :
    Decomp L a X G Y ρ m (.op (.builtin .memcpy ⟨[d, s, k]⟩ nm fe) ty ks) n
      (ca ++ [.instr (.copy pd ps (BitVec.ofInt 64 v).toNat)]) (MRP X G n (some ⟨.ptr, pd⟩) n₁) := by
  by_cases h0 : ca = []
  · subst h0; simpa using Decomp.own (.copy (.start hv hargs)) hg ht
  · have d := dargs h0 fun ρ' m' ks' c h _ => by simpa using MRAt.memcpy hv h
    have := Decomp.lift IsCtx.id (Nat.le_refl _) d (rest := [.instr (.copy pd ps (BitVec.ofInt 64 v).toNat)])
      (Q := MRP X G n (some ⟨.ptr, pd⟩) n₁) fun _ _ _ _ hp _ => hp
    simpa using this

/-- A builtin the lowering computes unfolds to its operand. -/
theorem kidsOf_bitExpr {nm : String} {fe : Bool} {b : Builtin} {e : Ast.Expr} {w : Bits} {s : Bool} {v : Expr (.int w s)} {r : AExpr}
    (hb : BitOps.bitExpr? b v = some r) : C.kidsOf (.builtin b ⟨[e]⟩ nm fe) = some [e] := by
  obtain ⟨-, -, hw⟩ := Proof.Lower.BitOps.bitExpr?_ty hb
  cases b <;> simp [BitOps.widthOf] at hw <;> simp [C.kidsOf, C.builtinKids, C.bitWidthOk] <;> omega

theorem dec_unfold {nd ty c l es lo code P} (hk : C.kidsOf nd = some es) (hg : GE L a (.mk nd ty c l))
    (ht : SrcT Y (.mk nd ty c l))
    (d : GR L a (.op nd ty (es.map .src)) → TR Y (.op nd ty (es.map .src)) →
      Decomp L a X G Y ρ m (.op nd ty (es.map .src)) lo code P) :
    Decomp L a X G Y ρ m (.src (.mk nd ty c l)) lo code P := by
  obtain ⟨hn, hes, hseq⟩ := ge_node hg hk
  refine Decomp.pre (.single (RStep.red (C.Red.unfold hk))) (d (.op hn hseq (fun k hk' => ?_) fun _ _ h => by subst h; simp [C.kidsOf, C.builtinKids] at hk; subst hk; rfl)
    (.op ⟨c, l, ht⟩ fun k hk' => ?_))
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk'; exact .src (hes e he)
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk'; exact .src (srcT_kids ht hk e he)

theorem argList_typed {Y : Typed.Ctx} :
    ∀ {es : List Ast.Expr} {qs}, Typed.argList Y es qs = true → ∀ e ∈ es, Typed.expr Y e = true
  | [], _, _ => by simp
  | e :: es, q :: qs, h => by
    simp only [Typed.argList, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1.1.1
    · exact argList_typed h.2 x hx
  | _ :: _, [], h => by simp [Typed.argList] at h

/-- The arguments of a typed call are typed. -/
theorem call_args_typed {Y : Typed.Ctx} {fn args fty ty c l} (h : SrcT Y (.mk (.call fn args fty) ty c l)) :
    ∀ e ∈ args.toList, Typed.expr Y e = true := by
  rcases h with h | h | h
  · simp only [Typed.expr, Typed.node', Bool.and_eq_true] at h
    exact argList_typed h.1.2
  · simp [Typed.lvalue] at h
  · simp [Typed.callee] at h

/-- **The lowered arguments of a typed call are of their types.** -/
theorem lowArgs_valOk {X : ECtx} (hT : X.T = Target.x86_64_linux) {Y : Typed.Ctx} :
    ∀ {es n c vs n'}, LowArgs X es n c vs n' → (∀ e ∈ es, Typed.expr Y e = true) →
      Pw (fun (e : Ast.Expr) (v : AExpr) => ValOk e.ty (some v)) es vs
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons (e := e) h hs, ht =>
    .cons (lowR_valOk hT e h (ht e (by simp))) (lowArgs_valOk hT hs fun x hx => ht x (by simp [hx]))

/-- **The lowered arguments of a typed call are of their types**, with
the flag: of their slice types or their floating types. -/
theorem lowArgs_valOkT {X : ECtx} (hT : X.T = Target.x86_64_linux) {Y : Typed.Ctx} :
    ∀ {es n c vs n'}, LowArgsAt X true es n c vs n' → (∀ e ∈ es, Typed.expr Y e true = true) →
      Pw (fun (e : Ast.Expr) (v : AExpr) => ValOk e.ty (some v) ∧ FltOk e.ty (some v)) es vs
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons (e := e) h hs, ht =>
    .cons (lowR_valOkT hT e h (ht e (by simp))) (lowArgs_valOkT hT hs fun x hx => ht x (by simp [hx]))

theorem LowArgs.toM {fl : Bool} {ρ' : Cfg.Temps} {m' : C.Mem} :
    ∀ {es n c vs n'}, LowArgsAt X fl es n c vs n' → MArgsAt X G ρ' m' fl (es.map .src) n c vs n'
  | _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, .cons h hs => .cons (.src h) (LowArgs.toM hs) (.inr fun k hk => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hk; exact ⟨e, rfl⟩)

theorem all_src (es : List Ast.Expr) : ∀ k ∈ es.map C.RExpr.src, IsSrc k := fun k hk => by
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hk; exact ⟨e, rfl⟩

/-! ### Source operands -/

section
variable (hA : AtomR X G L a)
include hA

mutual
theorem LowR.decompAt : ∀ {fl e n code r n'}, fl = false → LowRAt X fl e n code r n' → code ≠ [] → GE L a e → SrcT Y e →
    Decomp L a X G Y ρ m (.src e) n code (MRP X G n r n')
  | _, _, _, _, _, _, rfl, .intConst _, hc, _, _ => absurd rfl hc
  | _, _, _, _, _, _, rfl, .load hl hs hal, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_load (.src hl) hs hal (fun h1 h2 h3 => LowL.decompAt rfl hl h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, rfl, .arrayDecay hl, hc, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_passL hc (fun h1 h2 h3 => LowL.decompAt rfl hl h1 (gr_src h2) (tr_src h3)) (fun _ _ _ _ h => .arrayDecay h) gg tt
  | _, _, _, _, _, _, rfl, .funDecay hl, hc, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_passL hc (fun h1 h2 h3 => LowL.decompAt rfl hl h1 (gr_src h2) (tr_src h3)) (fun _ _ _ _ h => .funDecay h) gg tt
  | _, _, _, _, _, _, rfl, .addrOf hl, hc, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_passL hc (fun h1 h2 h3 => LowL.decompAt rfl hl h1 (gr_src h2) (tr_src h3)) (fun _ _ _ _ h => .addrOf h) gg tt
  | _, _, _, _, _, _, rfl, .toVoid h, hc, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_toVoid (.src h) (fun h1 h2 h3 => LowR.decompAt rfl h h1 (gr_src h2) (tr_src h3)) hc gg tt
  | _, _, _, _, _, _, rfl, .nullPtr h hp, hc, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_nullPtr (.src h) hp (fun h1 h2 h3 => LowR.decompAt rfl h h1 (gr_src h2) (tr_src h3)) hc gg tt
  | _, _, _, _, _, _, rfl, .nullKeep h, hc, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_passR hc (fun h1 h2 h3 => LowR.decompAt rfl h h1 (gr_src h2) (tr_src h3)) (fun _ _ _ _ h => .nullKeep h) gg tt
  | _, _, _, _, _, _, rfl, .ptrPtr h, hc, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_passR hc (fun h1 h2 h3 => LowR.decompAt rfl h h1 (gr_src h2) (tr_src h3)) (fun _ _ _ _ h => .ptrPtr h) gg tt
  | _, _, _, _, _, _, rfl, .convPtr hk h hs, hc, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_passR hc (fun h1 h2 h3 => LowR.decompAt rfl h h1 (gr_src h2) (tr_src h3)) (fun _ _ _ _ h => .convPtr hk h hs) gg tt
  | _, _, _, _, _, _, rfl, .ptrToInt h hs, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_ptrToInt (.src h) hs (fun h1 h2 h3 => LowR.decompAt rfl h h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, rfl, .intToPtr h, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_intToPtr (.src h) (fun h1 h2 h3 => LowR.decompAt rfl h h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, rfl, .convInt hk h hs, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_convInt hk (.src h) hs (fun h1 h2 h3 => LowR.decompAt rfl h h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, rfl, .unary h hk, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_unary (.src h) hk (fun h1 h2 h3 => LowR.decompAt rfl h h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, rfl, .builtin h hb, _, hg, ht => dec_unfold (kidsOf_bitExpr hb) hg ht fun gg tt =>
    dec_builtin (.src h) hb (fun h1 h2 h3 => LowR.decompAt rfl h h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, rfl, .unreachable, hc, _, _ => absurd rfl hc
  | _, _, _, _, _, _, rfl, .trap, _, hg, ht => dec_unfold rfl hg ht fun gg tt => Decomp.own .trap gg tt
  | _, _, _, _, _, _, rfl, .logNot h hc', _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_logNot (.src h) hc' (fun h1 h2 h3 => LowR.decompAt rfl h h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, rfl, .toBool h hc', _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_toBool (.src h) hc' (fun h1 h2 h3 => LowR.decompAt rfl h h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, rfl, .arith ha hb hk har, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_arith (.src ha) (.src hb) (.inr ⟨_, rfl⟩) hk har (fun h1 h2 h3 => LowR.decompAt rfl ha h1 (gr_src h2) (tr_src h3))
      (fun h1 h2 h3 => LowR.decompAt rfl hb h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, rfl, .cmpPtr ha hb, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_cmpPtr (.src ha) (.src hb) (.inr ⟨_, rfl⟩) (fun h1 h2 h3 => LowR.decompAt rfl ha h1 (gr_src h2) (tr_src h3))
      (fun h1 h2 h3 => LowR.decompAt rfl hb h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, rfl, .cmpInt hk ha hb, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_cmpInt hk (.src ha) (.src hb) (.inr ⟨_, rfl⟩) (fun h1 h2 h3 => LowR.decompAt rfl ha h1 (gr_src h2) (tr_src h3))
      (fun h1 h2 h3 => LowR.decompAt rfl hb h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, rfl, .ptrAdd ha hb hx, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_ptrAdd (.src ha) (.src hb) (.inr ⟨_, rfl⟩) hx (ptrAdd_idx_valOk hA.T hb ht) (fun h1 h2 h3 => LowR.decompAt rfl ha h1 (gr_src h2) (tr_src h3))
      (fun h1 h2 h3 => LowR.decompAt rfl hb h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, rfl, .ptrDiff ha hb hs, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_ptrDiff (.src ha) (.src hb) (.inr ⟨_, rfl⟩) hs (fun h1 h2 h3 => LowR.decompAt rfl ha h1 (gr_src h2) (tr_src h3))
      (fun h1 h2 h3 => LowR.decompAt rfl hb h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, rfl, .logAnd ha hc' hy hsb, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_logAnd (.src ha) hc' hy hsb (fun h1 h2 h3 => LowR.decompAt rfl ha h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, rfl, .logOr ha hc' hy hsb, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_logOr (.src ha) hc' hy hsb (fun h1 h2 h3 => LowR.decompAt rfl ha h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, rfl, .condVoid hv hk hc' hx hy, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_condVoid hv (.src hk) hc' hx hy (fun h1 h2 h3 => LowR.decompAt rfl hk h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, rfl, .condVal hv hk hc' hs hx hy, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_condVal hv (.src hk) hc' hs hx hy (fun h1 h2 h3 => LowR.decompAt rfl hk h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, rfl, .comma ha hb, hc, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_comma hA (.src ha) hb hc (fun h1 h2 h3 => LowR.decompAt rfl ha h1 (gr_src h2) (tr_src h3))
      (fun h1 h2 h3 => LowR.decompAt rfl hb h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, rfl, .assign hl hs hr hal, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_assign (.src hl) hs (.src hr) (.inr ⟨_, rfl⟩) hal (fun h1 h2 h3 => LowL.decompAt rfl hl h1 (gr_src h2) (tr_src h3))
      (fun h1 h2 h3 => LowR.decompAt rfl hr h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, rfl, .compound hl hr h₁ h₂ hal hk har, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_compound (.src hl) (.src hr) (.inr ⟨_, rfl⟩) h₁ h₂ hal hk har
      (fun h1 h2 h3 => LowL.decompAt rfl hl h1 (gr_src h2) (tr_src h3))
      (fun h1 h2 h3 => LowR.decompAt rfl hr h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, rfl, .ptrCompound hl hr hal hx, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_ptrCompound (.src hl) (.src hr) (.inr ⟨_, rfl⟩) hal hx (ptrCompound_idx_valOk hA.T hr ht)
      (fun h1 h2 h3 => LowL.decompAt rfl hl h1 (gr_src h2) (tr_src h3))
      (fun h1 h2 h3 => LowR.decompAt rfl hr h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, rfl, .incDec hl h₁ h₂ hal hk, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_incDec (.src hl) h₁ h₂ hal hk (fun h1 h2 h3 => LowL.decompAt rfl hl h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, rfl, .ptrIncDec hl hal, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_ptrIncDec (.src hl) hal (fun h1 h2 h3 => LowL.decompAt rfl hl h1 (gr_src h2) (tr_src h3)) gg tt
  | _, _, _, _, _, _, rfl, .overflow hk hargs hs hal hes, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_ovf hk (LowArgs.toM hargs) hs hal hes
      (fun h1 hf => LowArgs.decompAt rfl hargs (pre := []) h1
        (fun e he => gr_src (gr_kid gg (by simp_all))) (fun e he => tr_src (tr_kid tt (by simp_all))) hf) gg tt
  | _, _, _, _, _, _, rfl, .memcpy hv hargs, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_copy hv (LowArgs.toM hargs)
      (fun h1 hf => LowArgs.decompAt rfl hargs (pre := []) h1
        (fun e he => gr_src (gr_kid gg (by simp_all))) (fun e he => tr_src (tr_kid tt (by simp_all))) hf) gg tt
  | _, _, _, _, _, _, rfl, .callVoid (fn := fn) hcal hargs hsig hret, _, hg, ht =>
    have hvo := lowArgs_valOk hA.T hargs (call_args_typed ht)
    dec_unfold rfl hg ht fun gg tt =>
    dec_call (.src hcal) (LowArgs.toM hargs) (.inr (all_src _))
      (fun _ _ _ _ _ _ h₁ h₂ h₃ => .callVoid h₁ h₂ h₃ hsig hret hvo)
      (fun h0 h1 => by subst h0 h1; exact .call (.src hcal) (LowArgs.toM hargs) hsig (.inl ⟨hret, rfl, rfl, rfl⟩) hvo)
      (fun h1 h2 h3 => CalleeR.decompAt rfl hcal h1 (gr_src h2) (tr_src h3))
      (fun _ h1 hf => LowArgs.decompAt rfl hargs (pre := [.src fn]) h1
        (fun e he => gr_src (gr_kid gg (by simp_all))) (fun e he => tr_src (tr_kid tt (by simp_all))) hf) gg tt
  | _, _, _, _, _, _, rfl, .callVal (fn := fn) hcal hargs hsig hret, _, hg, ht =>
    have hvo := lowArgs_valOk hA.T hargs (call_args_typed ht)
    dec_unfold rfl hg ht fun gg tt =>
    dec_call (.src hcal) (LowArgs.toM hargs) (.inr (all_src _))
      (fun _ _ _ _ _ _ h₁ h₂ h₃ => .callVal h₁ h₂ h₃ hsig hret hvo)
      (fun h0 h1 => by subst h0 h1; exact .call (.src hcal) (LowArgs.toM hargs) hsig (.inr ⟨_, hret, rfl, rfl, rfl⟩) hvo)
      (fun h1 h2 h3 => CalleeR.decompAt rfl hcal h1 (gr_src h2) (tr_src h3))
      (fun _ h1 hf => LowArgs.decompAt rfl hargs (pre := [.src fn]) h1
        (fun e he => gr_src (gr_kid gg (by simp_all))) (fun e he => tr_src (tr_kid tt (by simp_all))) hf) gg tt

theorem LowL.decompAt : ∀ {fl e n code p n'}, fl = false → LowLAt X fl e n code p n' → code ≠ [] → GE L a e → SrcT Y e →
    Decomp L a X G Y ρ m (.src e) n code (MLP X G n p n')
  | _, _, _, _, _, _, rfl, .local _, hc, _, _ => absurd rfl hc
  | _, _, _, _, _, _, rfl, .global _, hc, _, _ => absurd rfl hc
  | _, _, _, _, _, _, rfl, .deref h, hc, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_pass (isCtx_one _ _) (Nat.le_refl _) hc
      (fun h1 => LowR.decompAt rfl h h1 (gr_src (gr_kid gg (by simp))) (tr_src (tr_kid tt (by simp))))
      fun _ _ _ _ h _ => MLAt.deref h
  | _, _, _, _, _, _, rfl, .member h hmb, _, hg, ht => dec_unfold rfl hg ht fun gg tt =>
    dec_one (isCtx_one _ _) (Nat.le_refl _)
      (fun h1 => LowL.decompAt rfl h h1 (gr_src (gr_kid gg (by simp))) (tr_src (tr_kid tt (by simp))))
      (fun _ _ _ _ h' _ => MLAt.member h' hmb)
      (fun h0 => by subst h0; exact Decomp.ownL (.member (.src h) hmb) gg tt)

theorem CalleeR.decompAt : ∀ {fl e n code f n'}, fl = false → CalleeRAt X fl e n code f n' → code ≠ [] → GE L a e → SrcT Y e →
    Decomp L a X G Y ρ m (.src e) n code (MCP X G n f n')
  | _, _, _, _, _, _, rfl, .direct _ _, hc, _, _ => absurd rfl hc
  | _, _, _, _, _, _, rfl, .indirect _ h, hc, hg, ht => (LowR.decompAt rfl h hc hg ht).map fun _ _ _ _ h _ => .indirect h

theorem LowArgs.decompAt : ∀ {fl es n code vs n'}, fl = false → LowArgsAt X fl es n code vs n' → ∀ {nd ty pre}
    {Q : Cfg.Temps → C.Mem → C.RExpr → List St → Prop}, code ≠ [] → (∀ e ∈ es, GE L a e) → (∀ e ∈ es, SrcT Y e) →
    (∀ ρ' m' ks' c, MArgs X G ρ' m' ks' n c vs n' → AgreeBelow n ρ ρ' → Q ρ' m' (.op nd ty (pre ++ ks')) c) →
    Decomp L a X G Y ρ m (.op nd ty (pre ++ es.map .src)) n code Q
  | _, _, _, _, _, _, rfl, .nil, _, _, _, _, hc, _, _, _ => absurd rfl hc
  | _, _, _, _, _, _, rfl, .cons (e := e) (es := es) (c := c0) h hs, nd, ty, pre, _, hc, hg, ht, hf => by
    by_cases h0 : c0 = []
    case pos =>
      subst h0
      have hn := (lowR_temps h).1
      have := LowArgs.decompAt rfl hs (nd := nd) (ty := ty) (pre := pre ++ [.src e]) (by simpa using hc)
        (fun e' he => hg e' (by simp [he])) (fun e' he => ht e' (by simp [he])) fun ρ' m' ks' c h' ag => by
          simpa using hf ρ' m' (.src e :: ks') c (.cons (.src h) h' (.inl rfl)) (ag.mono hn)
      simpa using this.lo hn
    case neg =>
      exact Decomp.lift (isCtx_mid nd ty pre (es.map .src)) (Nat.le_refl _)
        (LowR.decompAt rfl h h0 (hg e (by simp)) (ht e (by simp))) fun ρ' m' e' c h' ag =>
          hf ρ' m' (e' :: es.map .src) _ (.cons h' (LowArgs.toM hs) (.inr (all_src _))) ag
end

theorem LowR.decomp {e n code r n'} (h : LowR X e n code r n') : code ≠ [] → GE L a e → SrcT Y e →
    Decomp L a X G Y ρ m (.src e) n code (MRP X G n r n') := LowR.decompAt hA rfl h
theorem LowL.decomp {e n code p n'} (h : LowL X e n code p n') : code ≠ [] → GE L a e → SrcT Y e →
    Decomp L a X G Y ρ m (.src e) n code (MLP X G n p n') := LowL.decompAt hA rfl h
theorem CalleeR.decomp {e n code f n'} (h : CalleeR X e n code f n') : code ≠ [] → GE L a e → SrcT Y e →
    Decomp L a X G Y ρ m (.src e) n code (MCP X G n f n') := CalleeR.decompAt hA rfl h

end

/-- A sequenced node (`.seqd`): the running operand's code, then the
node's own. -/
theorem dec_seqd {nd ty fp k lo n c own r n'} {P : Cfg.Temps → C.Mem → C.RExpr → List St → Prop} (hn : n ≤ lo)
    (d : c ≠ [] → GR L a k → TR Y k → Decomp L a X G Y ρ m k lo c P)
    (hf : ∀ ρ' m' e c', P ρ' m' e c' → MR X G ρ' m' (.seqd nd ty fp e) n (c' ++ own) r n')
    (hb : c = [] → Own X G ρ m (.seqd nd ty fp k) n own r n') (hc : c ++ own ≠ [])
    (hg : GR L a (.seqd nd ty fp k)) (ht : TR Y (.seqd nd ty fp k)) :
    Decomp L a X G Y ρ m (.seqd nd ty fp k) n (c ++ own) (MRP X G n r n') := by
  by_cases h0 : c = []
  · subst h0; simpa using Decomp.own (hb rfl) hg ht
  · exact Decomp.lift (IsCtx.seqd nd ty fp) hn (d h0 (gr_seqd hg) (tr_seqd ht)) fun ρ' m' e c' h _ => hf ρ' m' e c' h

theorem dec_ptrAddTail {p i sz sub ty q f₁ j f₂ n n₀ vp code x n₃} (hv : vp.eval G ρ = some (.ptr q))
    (h₀ : n ≤ n₀) (hr : ReadsBelow n₀ vp) (hpt : PtrTail G ρ vp sz j sub code x) (hn : n₀ ≤ n₃)
    (hw : WritesIn n₀ n₃ code)
    (hrb : ReadsBelow n₃ x) (hg : GR L a (.op (.ptrAdd p i sz sub) ty [.val (.ptr q) f₁, .val (.int j) f₂]))
    (ht : TR Y (.op (.ptrAdd p i sz sub) ty [.val (.ptr q) f₁, .val (.int j) f₂])) :
    Decomp L a X G Y ρ m (.op (.ptrAdd p i sz sub) ty [.val (.ptr q) f₁, .val (.int j) f₂]) n code
      (MRP X G n (some ⟨.ptr, x⟩) n₃) := by
  cases hpt with
  | last ho => exact Decomp.own (.ptrAddLast hv h₀ hr ho hn hw hrb) hg ht
  | neg hsub ho hf => exact Decomp.own (.ptrConv (.neg hv h₀ hr hsub ho hf hn hw hrb)) hg ht

section
variable (hA : AtomR X G L a)
include hA

mutual
theorem MRAt.decomp : ∀ {k n code r n'}, MR X G ρ m k n code r n' → code ≠ [] → GR L a k → TR Y k →
    Decomp L a X G Y ρ m k n code (MRP X G n r n')
  | _, _, _, _, _, .src h, hc, hg, ht => LowR.decomp hA h hc (gr_src hg) (tr_src ht)
  | _, _, _, _, _, .val _ _ _, hc, _, _ => absurd rfl hc
  | _, _, _, _, _, .valSet hv hty hx hx', _, hg, ht => Decomp.own (.valSet hv hty hx hx') hg ht
  | _, _, _, _, _, .load hl hs hal, _, hg, ht =>
    dec_load hl hs hal (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3) hg ht
  | _, _, _, _, _, .arrayDecay hl, hc, hg, ht =>
    dec_passL hc (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3) (fun _ _ _ _ h => .arrayDecay h) hg ht
  | _, _, _, _, _, .funDecay hl, hc, hg, ht =>
    dec_passL hc (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3) (fun _ _ _ _ h => .funDecay h) hg ht
  | _, _, _, _, _, .addrOf hl, hc, hg, ht =>
    dec_passL hc (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3) (fun _ _ _ _ h => .addrOf h) hg ht
  | _, _, _, _, _, .toVoid h, hc, hg, ht => dec_toVoid h (fun h1 h2 h3 => MRAt.decomp h h1 h2 h3) hc hg ht
  | _, _, _, _, _, .nullPtr h hp, hc, hg, ht => dec_nullPtr h hp (fun h1 h2 h3 => MRAt.decomp h h1 h2 h3) hc hg ht
  | _, _, _, _, _, .nullKeep h, hc, hg, ht =>
    dec_passR hc (fun h1 h2 h3 => MRAt.decomp h h1 h2 h3) (fun _ _ _ _ h => .nullKeep h) hg ht
  | _, _, _, _, _, .ptrPtr h, hc, hg, ht =>
    dec_passR hc (fun h1 h2 h3 => MRAt.decomp h h1 h2 h3) (fun _ _ _ _ h => .ptrPtr h) hg ht
  | _, _, _, _, _, .convPtr hk h hs, hc, hg, ht =>
    dec_passR hc (fun h1 h2 h3 => MRAt.decomp h h1 h2 h3) (fun _ _ _ _ h => .convPtr hk h hs) hg ht
  | _, _, _, _, _, .ptrToInt h hs, _, hg, ht => dec_ptrToInt h hs (fun h1 h2 h3 => MRAt.decomp h h1 h2 h3) hg ht
  | _, _, _, _, _, .intToPtr h, _, hg, ht => dec_intToPtr h (fun h1 h2 h3 => MRAt.decomp h h1 h2 h3) hg ht
  | _, _, _, _, _, .convInt hk h hs, _, hg, ht => dec_convInt hk h hs (fun h1 h2 h3 => MRAt.decomp h h1 h2 h3) hg ht
  | _, _, _, _, _, .unary h hk, _, hg, ht => dec_unary h hk (fun h1 h2 h3 => MRAt.decomp h h1 h2 h3) hg ht
  | _, _, _, _, _, .builtin h hb, _, hg, ht => dec_builtin h hb (fun h1 h2 h3 => MRAt.decomp h h1 h2 h3) hg ht
  | _, _, _, _, _, .logNot h hc', _, hg, ht => dec_logNot h hc' (fun h1 h2 h3 => MRAt.decomp h h1 h2 h3) hg ht
  | _, _, _, _, _, .logNotReady hr hn, _, hg, ht => Decomp.own (.logNotReady hr hn) hg ht
  | _, _, _, _, _, .toBool h hc', _, hg, ht => dec_toBool h hc' (fun h1 h2 h3 => MRAt.decomp h h1 h2 h3) hg ht
  | _, _, _, _, _, .toBoolReady hr hn, _, hg, ht => Decomp.own (.toBoolReady hr hn) hg ht
  | _, _, _, _, _, .trap, _, hg, ht => Decomp.own .trap hg ht
  | _, _, _, _, _, .arith ha hb hs hk har, _, hg, ht =>
    dec_arith ha hb hs hk har (fun h1 h2 h3 => MRAt.decomp ha h1 h2 h3) (fun h1 h2 h3 => MRAt.decomp hb h1 h2 h3) hg ht
  | _, _, _, _, _, .cmpPtr ha hb hs, _, hg, ht =>
    dec_cmpPtr ha hb hs (fun h1 h2 h3 => MRAt.decomp ha h1 h2 h3) (fun h1 h2 h3 => MRAt.decomp hb h1 h2 h3) hg ht
  | _, _, _, _, _, .cmpInt hk ha hb hs, _, hg, ht =>
    dec_cmpInt hk ha hb hs (fun h1 h2 h3 => MRAt.decomp ha h1 h2 h3) (fun h1 h2 h3 => MRAt.decomp hb h1 h2 h3) hg ht
  | _, _, _, _, _, .ptrAdd ha hb hs hx hvi, _, hg, ht =>
    dec_ptrAdd ha hb hs hx hvi (fun h1 h2 h3 => MRAt.decomp ha h1 h2 h3) (fun h1 h2 h3 => MRAt.decomp hb h1 h2 h3) hg ht
  | _, _, _, _, _, .ptrAddTail hv h₀ hr hpt hn hw hrb, _, hg, ht => dec_ptrAddTail hv h₀ hr hpt hn hw hrb hg ht
  | _, _, _, _, _, .ptrDiff ha hb hs hty, _, hg, ht =>
    dec_ptrDiff ha hb hs hty (fun h1 h2 h3 => MRAt.decomp ha h1 h2 h3) (fun h1 h2 h3 => MRAt.decomp hb h1 h2 h3) hg ht
  | _, _, _, _, _, .logAnd ha hc' hy hsb, _, hg, ht =>
    dec_logAnd ha hc' hy hsb (fun h1 h2 h3 => MRAt.decomp ha h1 h2 h3) hg ht
  | _, _, _, _, _, .logAndReady hr hn hy hsb, _, hg, ht => Decomp.own (.cond (.logAndReady hr hn hy hsb)) hg ht
  | _, _, _, _, _, .logOr ha hc' hy hsb, _, hg, ht =>
    dec_logOr ha hc' hy hsb (fun h1 h2 h3 => MRAt.decomp ha h1 h2 h3) hg ht
  | _, _, _, _, _, .logOrReady hr hn hy hsb, _, hg, ht => Decomp.own (.cond (.logOrReady hr hn hy hsb)) hg ht
  | _, _, _, _, _, .logRight hnd hn hb hsb, hc, hg, ht =>
    dec_seqd (by omega) (fun h1 h2 h3 => MRAt.decomp hb h1 h2 h3) (fun _ _ _ _ h => .logRight hnd hn h hsb)
      (fun h0 => by subst h0; exact .logRight hnd hn hb hsb) hc hg ht
  | _, _, _, _, _, .condVoid hv hk hc' hx hy, _, hg, ht =>
    dec_condVoid hv hk hc' hx hy (fun h1 h2 h3 => MRAt.decomp hk h1 h2 h3) hg ht
  | _, _, _, _, _, .condVoidReady hv hr hn hx hy, _, hg, ht =>
    Decomp.own (.cond (.condVoidReady hv hr hn hx hy)) hg ht
  | _, _, _, _, _, .condVoidRight hv hn hn' hb, hc, hg, ht =>
    (dec_seqd (own := []) hn (fun h1 h2 h3 => MRAt.decomp hb h1 h2 h3)
      (fun _ _ _ _ h => by simpa using MRAt.condVoidRight hv hn hn' h)
      (fun h0 => absurd h0 hc) (by simpa using hc) hg ht).code (by simp)
  | _, _, _, _, _, .condVal hv hk hc' hs hx hy, _, hg, ht =>
    dec_condVal hv hk hc' hs hx hy (fun h1 h2 h3 => MRAt.decomp hk h1 h2 h3) hg ht
  | _, _, _, _, _, .condValReady hv hr hn hs hx hy, _, hg, ht =>
    Decomp.own (.cond (.condValReady hv hr hn hs hx hy)) hg ht
  | _, _, _, _, _, .condValRight hv hn hn5 hn3 hb, hc, hg, ht =>
    dec_seqd (by omega) (fun h1 h2 h3 => MRAt.decomp hb h1 h2 h3) (fun _ _ _ _ h => .condValRight hv hn hn5 hn3 h)
      (fun h0 => by subst h0; exact .condValRight hv hn hn5 hn3 hb) hc hg ht
  | _, _, _, _, _, .comma ha hy, hc, hg, ht =>
    dec_comma hA ha hy hc (fun h1 h2 h3 => MRAt.decomp ha h1 h2 h3)
      (fun h1 h2 h3 => LowR.decomp hA hy h1 (gr_src h2) (tr_src h3)) hg ht
  | _, _, _, _, _, .commaRight hn hb, hc, hg, ht =>
    (dec_seqd (own := []) hn (fun h1 h2 h3 => MRAt.decomp hb h1 h2 h3)
      (fun _ _ _ _ h => by simpa using MRAt.commaRight hn h)
      (fun h0 => absurd h0 hc) (by simpa using hc) hg ht).code (by simp)
  | _, _, _, _, _, .assign hl hs hr hq hal, _, hg, ht =>
    dec_assign hl hs hr hq hal (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3) (fun h1 h2 h3 => MRAt.decomp hr h1 h2 h3) hg ht
  | _, _, _, _, _, .compound hl hr hq h₁ h₂ hal hk har, _, hg, ht =>
    dec_compound hl hr hq h₁ h₂ hal hk har (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3)
      (fun h1 h2 h3 => MRAt.decomp hr h1 h2 h3) hg ht
  | _, _, _, _, _, .ptrCompound hl hr hq hal hx hvi, _, hg, ht =>
    dec_ptrCompound hl hr hq hal hx hvi (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3)
      (fun h1 h2 h3 => MRAt.decomp hr h1 h2 h3) hg ht
  | _, _, _, _, _, .incDec hl h₁ h₂ hal hk, _, hg, ht =>
    dec_incDec hl h₁ h₂ hal hk (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3) hg ht
  | _, _, _, _, _, .ptrIncDec hl hal, _, hg, ht =>
    dec_ptrIncDec hl hal (fun h1 h2 h3 => MLAt.decomp hl h1 h2 h3) hg ht
  | _, _, _, _, _, .overflow hk hargs hs hal hes, _, hg, ht =>
    dec_ovf hk hargs hs hal hes
      (fun h1 hf => MArgsAt.decomp hargs (pre := []) h1
        (fun k hk => gr_kid hg (by simp [hk])) (fun k hk => tr_kid ht (by simp [hk])) hf) hg ht
  | _, _, _, _, _, .ovfTail hk hs hal hot, _, hg, ht => Decomp.own (.ovf (.tail hk hs hal hot)) hg ht
  | _, _, _, _, _, .memcpy hv hargs, _, hg, ht =>
    dec_copy hv hargs
      (fun h1 hf => MArgsAt.decomp hargs (pre := []) h1
        (fun k hk => gr_kid hg (by simp [hk])) (fun k hk => tr_kid ht (by simp [hk])) hf) hg ht
  | _, _, _, _, _, .callVoid (kf := kf) hcal hargs hq hsig hret hvo, _, hg, ht =>
    dec_call hcal hargs hq (fun _ _ _ _ _ _ h₁ h₂ h₃ => .callVoid h₁ h₂ h₃ hsig hret hvo)
      (fun h0 h1 => by subst h0 h1; exact .call hcal hargs hsig (.inl ⟨hret, rfl, rfl, rfl⟩) hvo)
      (fun h1 h2 h3 => MCalleeAt.decomp hcal h1 h2 h3)
      (fun _ h1 hf => MArgsAt.decomp hargs (pre := [kf]) h1
        (fun k hk => gr_kid hg (by simp [hk])) (fun k hk => tr_kid ht (by simp [hk])) hf) hg ht
  | _, _, _, _, _, .callVal (kf := kf) hcal hargs hq hsig hret hvo, _, hg, ht =>
    dec_call hcal hargs hq (fun _ _ _ _ _ _ h₁ h₂ h₃ => .callVal h₁ h₂ h₃ hsig hret hvo)
      (fun h0 h1 => by subst h0 h1; exact .call hcal hargs hsig (.inr ⟨_, hret, rfl, rfl, rfl⟩) hvo)
      (fun h1 h2 h3 => MCalleeAt.decomp hcal h1 h2 h3)
      (fun _ h1 hf => MArgsAt.decomp hargs (pre := [kf]) h1
        (fun k hk => gr_kid hg (by simp [hk])) (fun k hk => tr_kid ht (by simp [hk])) hf) hg ht

theorem MLAt.decomp : ∀ {k n code p n'}, ML X G ρ m k n code p n' → code ≠ [] → GR L a k → TR Y k →
    Decomp L a X G Y ρ m k n code (MLP X G n p n')
  | _, _, _, _, _, .src h, hc, hg, ht => LowL.decomp hA h hc (gr_src hg) (tr_src ht)
  | _, _, _, _, _, .loc _ _ _, hc, _, _ => absurd rfl hc
  | _, _, _, _, _, .deref h, hc, hg, ht =>
    dec_pass (isCtx_one _ _) (Nat.le_refl _) hc
      (fun h1 => MRAt.decomp h h1 (gr_kid hg (by simp)) (tr_kid ht (by simp))) fun _ _ _ _ h _ => MLAt.deref h
  | _, _, _, _, _, .member h hmb, _, hg, ht =>
    dec_one (isCtx_one _ _) (Nat.le_refl _)
      (fun h1 => MLAt.decomp h h1 (gr_kid hg (by simp)) (tr_kid ht (by simp)))
      (fun _ _ _ _ h' _ => MLAt.member h' hmb)
      (fun h0 => by subst h0; exact Decomp.ownL (.member h hmb) hg ht)

theorem MCalleeAt.decomp : ∀ {k n code f n'}, MCallee X G ρ m k n code f n' → code ≠ [] → GR L a k → TR Y k →
    Decomp L a X G Y ρ m k n code (MCP X G n f n')
  | _, _, _, _, _, .src h, hc, hg, ht => CalleeR.decomp hA h hc (gr_src hg) (tr_src ht)
  | _, _, _, _, _, .val _ _ _, hc, _, _ => absurd rfl hc
  | _, _, _, _, _, .indirect h, hc, hg, ht => (MRAt.decomp h hc hg ht).map fun _ _ _ _ h _ => .indirect h

theorem MArgsAt.decomp : ∀ {ks n code vs n'}, MArgs X G ρ m ks n code vs n' → ∀ {nd ty pre}
    {Q : Cfg.Temps → C.Mem → C.RExpr → List St → Prop}, code ≠ [] → (∀ k ∈ ks, GR L a k) → (∀ k ∈ ks, TR Y k) →
    (∀ ρ' m' ks' c, MArgs X G ρ' m' ks' n c vs n' → AgreeBelow n ρ ρ' → Q ρ' m' (.op nd ty (pre ++ ks')) c) →
    Decomp L a X G Y ρ m (.op nd ty (pre ++ ks)) n code Q
  | _, _, _, _, _, .nil, _, _, _, _, hc, _, _, _ => absurd rfl hc
  | _, _, _, _, _, .cons (k := k) (ks := ks) (c := c0) h hs hq, nd, ty, pre, _, hc, hg, ht, hf => by
    by_cases h0 : c0 = []
    case pos =>
      subst h0
      have hn := (MRAt.bounds h).1
      have := MArgsAt.decomp hs (nd := nd) (ty := ty) (pre := pre ++ [k]) (by simpa using hc)
        (fun k' hk => hg k' (by simp [hk])) (fun k' hk => ht k' (by simp [hk])) fun ρ' m' ks' c h' ag => by
          simpa using hf ρ' m' (k :: ks') c (.cons (MRAt.done h rfl ag) h' (.inl rfl)) (ag.mono hn)
      simpa using this.lo hn
    case neg =>
      exact Decomp.lift (isCtx_mid nd ty pre ks) (Nat.le_refl _)
        (MRAt.decomp h h0 (hg k (by simp)) (ht k (by simp))) fun ρ' m' e' c h' ag =>
          hf ρ' m' (e' :: ks) _ (.cons h' (hs.src_any (hq.resolve_left h0)) (.inr (hq.resolve_left h0))) ag
end

end

end Nodes2

end

end VerifiedCC.Proof.Lower
