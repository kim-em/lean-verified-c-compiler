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
offset of pointer arithmetic, …). `MR.decomp` finds it: C reaches, by
redex steps that keep the memory (unfolding source operands, and
evaluating the first operand of a comma), an expression `K h` with the
head `h` at an evaluable position `K`, or goes wrong on the way
(`Decomp`); and the match is a context around the head's
(`MCtx`): any match of the head's temporaries, in temporaries that agree
below them and in any memory, gives one of the whole expression.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend

section
variable (X : ECtx) (G : Cfg.Ctx) (ρ : Cfg.Temps) (m : C.Mem)

/-- **The head nodes**: the operands' code has run, and the code still
to run starts with the node's own statements. -/
inductive Own : C.RExpr → Nat → List St → Option AExpr → Nat → Prop
  | cond {k n c r n'} : CondHead X G ρ m k n c r n' → Own k n c r n'
  | ptrConv {k n c r n'} : PtrConvHead X G ρ m k n c r n' → Own k n c r n'
  | valSet {v fp n t x n'} {e : Expr t} : e.eval G ρ = some v → TyOK t v → n ≤ x → x < n' →
      Own (.val v fp) n [.instr (.set (⟨x⟩ : Temp t) e)] (some ⟨t, .temp ⟨x⟩⟩) n'
  | load {e ty k n a n₁ t al} : ML X G ρ m k n [] a n₁ → styOf? X.T ty.ty = some t →
      C.alignOf X.T e.ty.ty = some al →
      Own (.op (.conv .lvalue e) ty [k]) n [.instr (.load (⟨n₁⟩ : Temp t) a al)] (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1)
  | ptrToInt {e ty k n p n₁ w s} : MR X G ρ m k n [] (some ⟨.ptr, p⟩) n₁ → styOf? X.T ty.ty = some (.int w s) →
      Own (.op (.conv .pointerToInt e) ty [k]) n [.instr (.ptrToInt (⟨n₁⟩ : Temp (.int w s)) p)]
        (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1)
  | intToPtr {e ty k n w s v n₁} : MR X G ρ m k n [] (some ⟨.int w s, v⟩) n₁ →
      Own (.op (.conv .intToPointer e) ty [k]) n [.instr (.intToPtr ⟨n₁⟩ v)] (some ⟨.ptr, .temp ⟨n₁⟩⟩) (n₁ + 1)
  | convInt {ck e ty k n w s v n₁ w' s'} :
      (ck = .intPromotion ∨ ck = .usualArith ∨ ck = .defaultArgPromotion ∨ ck = .assign ∨ ck = .cast) →
      MR X G ρ m k n [] (some ⟨.int w s, v⟩) n₁ → styOf? X.T ty.ty = some (.int w' s') →
      Own (.op (.conv ck e) ty [k]) n [.instr (.set (⟨n₁⟩ : Temp (.int w' s')) (.conv v))]
        (some ⟨.int w' s', .temp ⟨n₁⟩⟩) (n₁ + 1)
  | unary {op ak e ty k n w s v n₁} : MR X G ρ m k n [] (some ⟨.int w s, v⟩) n₁ → KindR ak (.int w s) →
      Own (.op (.unary op ak e) ty [k]) n
        [.instr (.set (⟨n₁⟩ : Temp (.int w s)) (.un (match op with | .neg => .neg | .bitNot => .not) v))]
        (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1)
  | logNot {e ty k n v n₁ cc cv n₂} : MR X G ρ m k n [] (some v) n₁ → CondR v n₁ cc cv n₂ →
      Own (.op (.logNot e) ty [k]) n (cc ++ [.instr (.set (⟨n₂⟩ : Temp .cint) (.lnot cv.2.2))])
        (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | logNotReady {e ty w fp n cv n₂} : Ready G ρ m w cv → n ≤ n₂ →
      Own (.op (.logNot e) ty [.val w fp]) n [.instr (.set (⟨n₂⟩ : Temp .cint) (.lnot cv.2.2))]
        (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | arith {op ak x y ty ka kb n va n₁ vb n₂ r} : MR X G ρ m ka n [] (some va) n₁ → MR X G ρ m kb n₁ [] (some vb) n₂ →
      KindR ak va.1 → ArithR op va vb r →
      Own (.op (.arith op ak x y) ty [ka, kb]) n [.instr (.set (⟨n₂⟩ : Temp r.1) r.2)] (some ⟨r.1, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | cmpPtr {op x y ty ka kb n pa n₁ pb n₂} : MR X G ρ m ka n [] (some ⟨.ptr, pa⟩) n₁ →
      MR X G ρ m kb n₁ [] (some ⟨.ptr, pb⟩) n₂ →
      Own (.op (.cmp op .pointer x y) ty [ka, kb]) n [.instr (.ptrCmp ⟨n₂⟩ (cmpOf op) pa pb)]
        (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | cmpInt {op ck x y ty ka kb n w s ea n₁ eb n₂} : ck ≠ .pointer →
      MR X G ρ m ka n [] (some ⟨.int w s, ea⟩) n₁ → MR X G ρ m kb n₁ [] (some ⟨.int w s, eb⟩) n₂ →
      Own (.op (.cmp op ck x y) ty [ka, kb]) n [.instr (.set (⟨n₂⟩ : Temp .cint) (.cmp (cmpOf op) ea eb))]
        (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1)
  | ptrAddLast {p i sz sub ty q f₁ j f₂ n vp o x n₃} : vp.eval G ρ = some (.ptr q) → ReadsBelow n vp →
      (Expr.temp (⟨o⟩ : Temp .offset)).eval G ρ = some (.int (if sub then -j else j)) → n ≤ n₃ →
      WritesIn n n₃ [.instr (.ptrAdd ⟨x⟩ vp (.temp ⟨o⟩) sz)] → ReadsBelow n₃ (.temp (⟨x⟩ : Temp .ptr)) →
      Own (.op (.ptrAdd p i sz sub) ty [.val (.ptr q) f₁, .val (.int j) f₂]) n
        [.instr (.ptrAdd ⟨x⟩ vp (.temp ⟨o⟩) sz)] (some ⟨.ptr, .temp ⟨x⟩⟩) n₃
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
  | compound {op ak lv rv ct tc fc ty kl kr n a n₁ vr n₂ wl sl wc sc al er} :
      ML X G ρ m kl n [] a n₁ → MR X G ρ m kr n₁ [] (some vr) n₂ → styOf? X.T lv.ty.ty = some (.int wl sl) →
      styOf? X.T ct.ty = some (.int wc sc) → C.alignOf X.T lv.ty.ty = some al → KindR ak (.int wc sc) →
      ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩ →
      Own (.op (.compoundAssign op ak lv rv ct tc fc) ty [kl, kr]) n
        (.instr (.load (⟨n₂⟩ : Temp (.int wl sl)) a al) :: compSets n₂ a al (wl := wl) (sl := sl) er)
        (some ⟨.int wl sl, .temp ⟨n₂ + 3⟩⟩) (n₂ + 4)
  | ptrCompound {lv i sz sub ty kl ki n a n₁ vi n₂ al cx x n₃} :
      ML X G ρ m kl n [] a n₁ → MR X G ρ m ki n₁ [] (some vi) n₂ → C.alignOf X.T lv.ty.ty = some al →
      PtrAddR (.temp ⟨n₂⟩) sz vi sub (n₂ + 1) cx x n₃ →
      Own (.op (.ptrCompoundAssign lv i sz sub) ty [kl, ki]) n
        (.instr (.load (⟨n₂⟩ : Temp .ptr) a al) :: (cx ++ [.instr (.store a x al)])) (some ⟨.ptr, x⟩) n₃
  | incDec {pre inc lv ak ct ty kl n a n₁ wl sl wc sc al} :
      ML X G ρ m kl n [] a n₁ → styOf? X.T lv.ty.ty = some (.int wl sl) → styOf? X.T ct.ty = some (.int wc sc) →
      C.alignOf X.T lv.ty.ty = some al → KindR ak (.int wc sc) →
      Own (.op (.incDec pre inc lv ak ct) ty [kl]) n
        (.instr (.load (⟨n₁⟩ : Temp (.int wl sl)) a al) :: compSets n₁ a al (wl := wl) (sl := sl) (incEr inc n₁ wc sc))
        (some (if pre then ⟨.int wl sl, .temp ⟨n₁ + 3⟩⟩ else ⟨.int wl sl, .temp ⟨n₁⟩⟩)) (n₁ + 4)
  | ptrIncDec {pre inc lv sz ty kl n a n₁ al} :
      ML X G ρ m kl n [] a n₁ → C.alignOf X.T lv.ty.ty = some al →
      Own (.op (.ptrIncDec pre inc lv sz) ty [kl]) n
        [.instr (.load (⟨n₁⟩ : Temp .ptr) a al),
          .instr (.ptrAdd ⟨n₁ + 1⟩ (.temp ⟨n₁⟩) (constOf .b64 true (if inc then 1 else -1)) sz),
          .instr (.store a (.temp (⟨n₁ + 1⟩ : Temp .ptr)) al)]
        (some ⟨.ptr, .temp (if pre then ⟨n₁ + 1⟩ else ⟨n₁⟩)⟩) (n₁ + 2)
  /-- A call, its operands evaluated: its own statement is the call. -/
  | call {k n dst callee sig vs r n'} : Own k n [.instr (.call dst callee sig vs)] r n'

end

section
variable {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Typed1.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

variable (X G ρ) in
/-- **A context of the match**: a match of the head's temporaries (from
`n₀`, of result `r₀`, ending at `n₀'`), in temporaries that agree with
`ρ` below `n₀` and in any memory, gives `P` of the whole expression. -/
def MCtx (K : C.RExpr → C.RExpr) (n₀ : Nat) (r₀ : Option AExpr) (n₀' : Nat)
    (P : Cfg.Temps → C.Mem → C.RExpr → List St → Prop) : Prop :=
  ∀ ρ' m' k' c', MR X G ρ' m' k' n₀ c' r₀ n₀' → AgreeBelow n₀ ρ ρ' → P ρ' m' (K k') c'

variable (L a X G Y ρ m) in
/-- **The decomposition at the head**: C goes wrong, or reaches by redex
steps keeping the memory `K h`, `h` the head (from temporary `n₀ ≥ lo`),
the code `c₀` it owns followed by `tail`, and the rest a context. -/
def Decomp (k : C.RExpr) (lo : Nat) (code : List St) (P : Cfg.Temps → C.Mem → C.RExpr → List St → Prop) : Prop :=
  Wrongs L a k m ∨ ∃ K h n₀ c₀ r₀ n₀' tail, IsCtx K ∧ RStar L a k m (K h) m ∧ code = c₀ ++ tail ∧ lo ≤ n₀ ∧
    Own X G ρ m h n₀ c₀ r₀ n₀' ∧ GR L a h ∧ TR Y h ∧ MCtx X G ρ K n₀ r₀ n₀' (fun ρ' m' e c => P ρ' m' e (c ++ tail))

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
  rcases h with hw | ⟨K, h, n₀, c₀, r₀, n₀', tail, hK', hs, rfl, hn, ho, hg, ht, hc⟩
  · exact .inl (hw.ctx hK)
  · refine .inr ⟨fun x => K₁ (K x), h, n₀, c₀, r₀, n₀', tail ++ rest, hK.comp hK', hs.ctx hK, by simp, by omega,
      ho, hg, ht, fun ρ' m' k' c' hk ha => ?_⟩
    have := hf _ _ _ _ (hc ρ' m' k' c' hk ha) (ha.mono hn)
    simpa using this

theorem Decomp.pre {k k₁ : C.RExpr} {lo : Nat} {code : List St} {P : Cfg.Temps → C.Mem → C.RExpr → List St → Prop}
    (hs : RStar L a k m k₁ m) (h : Decomp L a X G Y ρ m k₁ lo code P) : Decomp L a X G Y ρ m k lo code P := by
  rcases h with hw | ⟨K, h, n₀, c₀, r₀, n₀', tail, hK, hs', hc, hn, ho, hg, ht, hm⟩
  · exact .inl (hw.pre hs)
  · exact .inr ⟨K, h, n₀, c₀, r₀, n₀', tail, hK, hs.trans hs', hc, hn, ho, hg, ht, hm⟩

/-- A head is its own decomposition. -/
theorem Decomp.own {h : C.RExpr} {n : Nat} {c : List St} {r : Option AExpr} {n' : Nat}
    (ho : Own X G ρ m h n c r n') (hg : GR L a h) (ht : TR Y h) : Decomp L a X G Y ρ m h n c (MRP X G n r n') :=
  .inr ⟨fun x => x, h, n, c, r, n', [], IsCtx.id, .refl, by simp, Nat.le_refl _, ho, hg, ht,
    fun _ _ _ _ hk _ => by simpa using hk⟩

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

theorem MR.src_any {ρ' : Cfg.Temps} {m' : C.Mem} {k : C.RExpr} {n : Nat} {c : List St} {r : Option AExpr} {n' : Nat}
    (h : MR X G ρ m k n c r n') (hk : IsSrc k) : MR X G ρ' m' k n c r n' := by
  obtain ⟨e, rfl⟩ := hk
  cases h with
  | src h => exact .src h

theorem MCallee.src_any {ρ' : Cfg.Temps} {m' : C.Mem} {k : C.RExpr} {n : Nat} {c : List St} {f : Callee} {n' : Nat}
    (h : MCallee X G ρ m k n c f n') (hk : IsSrc k) : MCallee X G ρ' m' k n c f n' := by
  obtain ⟨e, rfl⟩ := hk
  cases h with
  | src h => exact .src h
  | indirect h => exact .indirect (h.src_any ⟨e, rfl⟩)

theorem MArgs.src_any {ρ' : Cfg.Temps} {m' : C.Mem} :
    ∀ {ks : List C.RExpr} {n : Nat} {c : List St} {vs : List AExpr} {n' : Nat},
      MArgs X G ρ m ks n c vs n' → (∀ k ∈ ks, IsSrc k) → MArgs X G ρ' m' ks n c vs n'
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons h hs hc, hk =>
    .cons (h.src_any (hk _ (by simp))) (MArgs.src_any hs fun k hk' => hk k (by simp [hk'])) hc

end



open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend

section
variable {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Typed1.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

theorem MCallee.done {ρ' : Cfg.Temps} {m' : C.Mem} {k : C.RExpr} {n : Nat} {f : Callee} {n' : Nat}
    (h : MCallee X G ρ m k n [] f n') (ha : AgreeBelow n' ρ ρ') : MCallee X G ρ' m' k n [] f n' := by
  cases h with
  | src h => exact .src h
  | val hv hr hn => exact .val (by rw [← calleeVal_agree ha hr]; exact hv) hr hn
  | indirect h => exact .indirect (MR.done h rfl ha)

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

theorem dec_load {e ty k n cl p n₁ t al} (hl : ML X G ρ m k n cl p n₁) (hs : styOf? X.T ty.ty = some t)
    (hal : C.alignOf X.T e.ty.ty = some al) (d : cl ≠ [] → GR L a k → TR Y k → Decomp L a X G Y ρ m k n cl (MLP X G n p n₁))
    (hg : GR L a (.op (.conv .lvalue e) ty [k])) (ht : TR Y (.op (.conv .lvalue e) ty [k])) :
    Decomp L a X G Y ρ m (.op (.conv .lvalue e) ty [k]) n (cl ++ [.instr (.load (⟨n₁⟩ : Temp t) p al)])
      (MRP X G n (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1)) :=
  dec_one (isCtx_one _ _) (Nat.le_refl _) (fun h => d h (gr_kid hg (by simp)) (tr_kid ht (by simp)))
    (fun _ _ _ _ h _ => MR.load h hs hal) (fun h0 => by subst h0; exact Decomp.own (.load hl hs hal) hg ht)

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

end

end VerifiedCC.Proof.Lower
