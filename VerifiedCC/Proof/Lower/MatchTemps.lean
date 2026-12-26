/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.MatchCont

/-!
# The match relation, temporaries

The values of the evaluated operands of a C expression are, in the
lowered code, expressions over temporaries that the code has already set
(the results `r` of `LowR`). They keep their values while the rest of the
expression's code runs because that code sets only fresher temporaries:
the code of `LowR X e n code r n'` sets temporaries numbered from `n` to
below `n'` (`WritesIn n n' code`), and its result reads only temporaries
below `n'` (`ReadsBelow n' r`) (`lowR_temps`, with `lowL_temps`,
`calleeR_temps`, `lowArgs_temps`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

/-- The temporary an instruction sets, if any. -/
def Instr.dst : Instr → Option Nat
  | .set x _ | .load x _ _ _ | .ptrAdd x .. | .ptrCmp x .. | .ptrDiff x .. | .ptrToInt x _ | .intToPtr x _
  | .ptrTruth x _ | .farith x .. | .fconv x _ | .vload x .. | .ptrAddDyn x .. | .ptrDiffDyn x .. => some x.idx
  | .aload x .. | .armw _ x .. | .vaArg x .. | .bfload x .. => some x.idx
  | .bfstore .. => none
  | .store .. | .init .. | .copy .. | .vstore .. | .astore .. | .afence _ | .asfence _ | .vaStart _ | .vaEnd _ | .vaCopy _ _ => none
  | .call d .. => d.map (·.2.idx)

/-- The temporaries a statement sets. -/
def stWrites : St → List Nat
  | .instr i => (Instr.dst i).toList
  | .seq a b | .ite _ a b => stWrites a ++ stWrites b
  | .block b | .loop b | .scope _ b | .label _ b | .case _ _ _ b | .dflt _ b | .switch _ b => stWrites b
  | .dynExit _ b => stWrites b
  | .alloca x _ | .callMem x .. => [x.idx]
  | .endFull | .skip | .exit _ | .ret _ | .goto _ _ | .trap | .dynAlloc .. | .dynFree _ => []

/-- `code` sets only temporaries numbered from `lo` to below `hi`. -/
def WritesIn (lo hi : Nat) (code : List St) : Prop := ∀ c ∈ code, ∀ i ∈ stWrites c, lo ≤ i ∧ i < hi

/-- An expression reads only temporaries below `hi`. -/
def ReadsBelow {t : Sty} (hi : Nat) (e : Expr t) : Prop := ∀ p ∈ e.temps, p.1 < hi

theorem WritesIn.nil {lo hi} : WritesIn lo hi [] := by simp [WritesIn]

theorem WritesIn.append {lo hi a b} (ha : WritesIn lo hi a) (hb : WritesIn lo hi b) : WritesIn lo hi (a ++ b) := by
  intro c hc; rcases List.mem_append.1 hc with h | h
  · exact ha c h
  · exact hb c h

theorem WritesIn.mono {lo hi lo' hi' code} (h : WritesIn lo hi code) (h₁ : lo' ≤ lo) (h₂ : hi ≤ hi') :
    WritesIn lo' hi' code := fun c hc i hi => by have := h c hc i hi; omega

theorem WritesIn.instr {lo hi} {i : Instr} (h : ∀ x, Instr.dst i = some x → lo ≤ x ∧ x < hi) :
    WritesIn lo hi [.instr i] := by
  intro c hc j hj
  simp only [List.mem_singleton] at hc; subst hc
  simp only [stWrites, Option.mem_toList] at hj
  exact h j hj

theorem stWrites_seqList {lo hi} : ∀ {code : List St}, WritesIn lo hi code → ∀ i ∈ stWrites (seqList code), lo ≤ i ∧ i < hi
  | [], _ => by simp [seqList, stWrites]
  | [c], h => h c (by simp)
  | c :: d :: cs, h => by
    intro i hi
    rw [show seqList (c :: d :: cs) = .seq c (seqList (d :: cs)) from rfl, stWrites] at hi
    rcases List.mem_append.1 hi with hi | hi
    · exact h c (by simp) i hi
    · exact stWrites_seqList (code := d :: cs) (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) i hi

theorem WritesIn.ite {lo hi w s} {c : Expr (.int w s)} {a b : St} (ha : ∀ i ∈ stWrites a, lo ≤ i ∧ i < hi)
    (hb : ∀ i ∈ stWrites b, lo ≤ i ∧ i < hi) : WritesIn lo hi [.ite c a b] := by
  intro c' hc i hi
  simp only [List.mem_singleton] at hc; subst hc
  rcases List.mem_append.1 hi with h | h
  · exact ha i h
  · exact hb i h

theorem ReadsBelow.mono {t : Sty} {e : Expr t} {hi hi'} (h : ReadsBelow hi e) (h' : hi ≤ hi') : ReadsBelow hi' e :=
  fun p hp => by have := h p hp; omega

theorem ReadsBelow.temp {t : Sty} {x hi} (h : x < hi) : ReadsBelow hi (Expr.temp (⟨x⟩ : Temp t)) := by
  intro p hp; simp [Expr.temps] at hp; subst hp; exact h

theorem ReadsBelow.const {w s v hi} : ReadsBelow hi (constOf w s v) := by
  intro p hp; simp [constOf, Expr.temps] at hp

theorem condR_temps {fl v n cc cv n'} (h : CondRAt fl v n cc cv n') (hv : ReadsBelow n v.2) :
    n ≤ n' ∧ WritesIn n n' cc ∧ ReadsBelow n' cv.2.2 := by
  cases h with
  | int => exact ⟨Nat.le_refl _, .nil, hv⟩
  | ptr => exact ⟨by omega, .instr (by simp [Instr.dst]), .temp (by omega)⟩
  | flt => exact ⟨Nat.le_refl _, .nil, fun p hp => hv p (by simpa [Expr.temps] using hp)⟩

theorem truthR_temps {fl x v sb hi} (h : TruthRAt x fl v sb) (hx : x.idx < hi) (lo) (hlo : lo ≤ x.idx) :
    ∀ i ∈ stWrites sb, lo ≤ i ∧ i < hi := by
  cases h <;> simp [stWrites, Instr.dst] <;> omega

theorem ptrAddR_temps {p sc v sub n c x n'} (h : PtrAddR p sc v sub n c x n') :
    n ≤ n' ∧ WritesIn n n' c ∧ ReadsBelow n' x := by
  cases h with
  | add => exact ⟨by omega, (WritesIn.instr (by simp [Instr.dst])).append (.instr (by simp [Instr.dst])),
      .temp (by omega)⟩
  | sub => exact ⟨by omega, ((WritesIn.instr (by simp [Instr.dst])).append (.instr (by simp [Instr.dst]))).append
      (.instr (by simp [Instr.dst])), .temp (by omega)⟩

/-- What a value result reads. -/
def RB (hi : Nat) (r : Option AExpr) : Prop := ∀ v, r = some v → ReadsBelow hi v.2

theorem RB.none {hi} : RB hi none := fun _ h => by cases h

theorem RB.some {hi} {v : AExpr} (h : ReadsBelow hi v.2) : RB hi (some v) := fun _ e => by cases e; exact h

theorem RB.mono {hi hi' r} (h : RB hi r) (h' : hi ≤ hi') : RB hi' r := fun v e => (h v e).mono h'

theorem WritesIn.set {lo hi} {t : Sty} {x : Nat} {e : Expr t} (h₁ : lo ≤ x) (h₂ : x < hi) :
    WritesIn lo hi [.instr (.set (⟨x⟩ : Temp t) e)] := .instr (by simp [Instr.dst]; omega)

/-- The two-word arithmetic of the overflow builtins sets `rkOff o + 4`
temporaries: 11 for an addition or subtraction, 15 for a multiplication. -/
theorem ovfSets_length {o : OverflowOp} {wa sa wb sb} {ea : Expr (.int wa sa)} {eb : Expr (.int wb sb)}
    {wk sk n es} (h : Overflow.sets o ea eb wk sk n = some es) : es.length = Overflow.rkOff o + 4 := by
  cases o <;> simp [Overflow.sets, Overflow.fit] at h <;> (subst h; rfl)

theorem setsFrom_writes : ∀ (n : Nat) (es : List AExpr), WritesIn n (n + es.length) (Overflow.setsFrom n es)
  | _, [] => .nil
  | n, ⟨t, e⟩ :: es => by
    have := setsFrom_writes (n + 1) es
    simp only [Overflow.setsFrom, List.length_cons]
    have h1 : WritesIn n (n + (es.length + 1)) [Lc.Stmt.instr (.set (⟨n⟩ : Temp t) e)] :=
      WritesIn.set (Nat.le_refl _) (by omega)
    exact (h1.append (this.mono (by omega) (by omega)) : WritesIn _ _ ([_] ++ _))

theorem ovfCode_writes (n : Nat) (es : List AExpr) (wk sk rk ep al) :
    WritesIn n (n + es.length) (Overflow.code n es wk sk rk ep al) :=
  (setsFrom_writes n es).append (.instr (by simp [Instr.dst]))

mutual
theorem lowR_temps {fl : Bool} {X : ECtx} {e n code r n'} : LowRAt X fl e n code r n' →
    n ≤ n' ∧ WritesIn n n' code ∧ RB n' r
  | .intConst _ | .sizeofType _ | .alignofType _ => ⟨Nat.le_refl _, .nil, .some .const⟩
  | .load h _ _ _ _ => by
    obtain ⟨h₁, h₂, h₃⟩ := lowL_temps h
    exact ⟨by omega, (h₂.mono (by omega) (by omega)).append (.instr (by simp [Instr.dst]; omega)), .some (.temp (by omega))⟩
  | .arrayDecay h | .funDecay h | .addrOf h => by
    obtain ⟨h₁, h₂, h₃⟩ := lowL_temps h
    exact ⟨h₁, h₂, .some h₃⟩
  | .toVoid h => by
    obtain ⟨h₁, h₂, -⟩ := lowR_temps h
    exact ⟨h₁, h₂, .none⟩
  | .nullPtr h _ => by
    obtain ⟨h₁, h₂, -⟩ := lowR_temps h
    exact ⟨h₁, h₂, .some (fun p hp => by simp [Expr.temps] at hp)⟩
  | .ptrPtr h | .convPtr _ h _ | .nullKeep h => lowR_temps h
  | .ptrToInt h _ | .intToPtr h | .convInt _ h _ | .unary h _ | .builtin h _ | .fneg h _ | .vaArg _ _ h => by
    obtain ⟨h₁, h₂, -⟩ := lowR_temps h
    exact ⟨by omega, (h₂.mono (by omega) (by omega)).append (.instr (by simp [Instr.dst]; omega)), .some (.temp (by omega))⟩
  | .vaStart h | .vaEnd h => by
    obtain ⟨h₁, h₂, -⟩ := lowR_temps h
    exact ⟨h₁, h₂.append (.instr (by simp [Instr.dst])), .none⟩
  | .unreachable => ⟨Nat.le_refl _, .nil, .none⟩
  | .trap => ⟨Nat.le_refl _, fun c hc i hi => by simp_all [stWrites], .none⟩
  | .overflow _ ha _ _ hs => by
    obtain ⟨h₁, h₂, -⟩ := lowArgs_temps ha
    have hl := ovfSets_length hs
    exact ⟨by omega, (h₂.mono (by omega) (by omega)).append ((ovfCode_writes _ _ _ _ _ _ _).mono (by omega) (by omega)),
      .some (.temp (by omega))⟩
  | .memcpyLen _ => ⟨Nat.le_refl _, .nil, .some .const⟩
  | .vaCopy ha => by
    obtain ⟨h₁, h₂, -⟩ := lowArgs_temps ha
    exact ⟨h₁, h₂.append (.instr (by simp [Instr.dst])), .none⟩
  | .memcpy _ ha => by
    obtain ⟨h₁, h₂, h₃⟩ := lowArgs_temps ha
    exact ⟨h₁, h₂.append (.instr (by simp [Instr.dst])), .some (h₃ _ (by simp))⟩
  | .logNot h hc | .toBool h hc => by
    obtain ⟨h₁, h₂, h₃⟩ := lowR_temps h
    obtain ⟨h₄, h₅, -⟩ := condR_temps hc (h₃ _ rfl)
    exact ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.set (by omega) (by omega)), .some (.temp (by omega))⟩
  | .arith ha hb _ _ | .cmpPtr ha hb | .cmpInt _ ha hb | .ptrDiff ha hb _ | .farith ha hb _ _ | .fcmp _ ha hb _ => by
    obtain ⟨h₁, h₂, -⟩ := lowR_temps ha
    obtain ⟨h₄, h₅, -⟩ := lowR_temps hb
    exact ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.instr (by simp [Instr.dst]; omega)), .some (.temp (by omega))⟩
  | .ptrAdd ha hb hx => by
    obtain ⟨h₁, h₂, -⟩ := lowR_temps ha
    obtain ⟨h₄, h₅, -⟩ := lowR_temps hb
    obtain ⟨h₆, h₇, h₈⟩ := ptrAddR_temps hx
    exact ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (h₇.mono (by omega) (by omega)), .some h₈⟩
  | .logAnd ha hc hb ht | .logOr ha hc hb ht => by
    obtain ⟨h₁, h₂, h₃⟩ := lowR_temps ha
    obtain ⟨h₄, h₅, -⟩ := condR_temps hc (h₃ _ rfl)
    obtain ⟨h₆, h₇, -⟩ := lowR_temps hb
    have hsb := truthR_temps ht (Nat.lt_succ_self _) _ (Nat.le_refl _)
    refine ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.ite ?_ ?_), .some (.temp (by omega))⟩ <;>
    first
    | exact fun i hi => by simp [stWrites, Instr.dst] at hi; omega
    | exact stWrites_seqList ((h₇.mono (by omega) (Nat.le_refl _)).append
        (fun c hc i hi => by simp at hc; subst hc; have := hsb i hi; dsimp only at this; omega))
  | .condVoid _ hc ht ha hb => by
    obtain ⟨h₁, h₂, h₃⟩ := lowR_temps hc
    obtain ⟨h₄, h₅, -⟩ := condR_temps ht (h₃ _ rfl)
    obtain ⟨h₆, h₇, -⟩ := lowR_temps ha
    obtain ⟨h₈, h₉, -⟩ := lowR_temps hb
    exact ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.ite (stWrites_seqList (h₇.mono (by omega) (by omega))) (stWrites_seqList (h₉.mono (by omega) (by omega)))),
      .none⟩
  | .condVal _ hc ht _ ha hb => by
    obtain ⟨h₁, h₂, h₃⟩ := lowR_temps hc
    obtain ⟨h₄, h₅, -⟩ := condR_temps ht (h₃ _ rfl)
    obtain ⟨h₆, h₇, -⟩ := lowR_temps ha
    obtain ⟨h₈, h₉, -⟩ := lowR_temps hb
    exact ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.ite (stWrites_seqList ((h₇.mono (by omega) (by omega)).append (.set (by omega) (by omega))))
        (stWrites_seqList ((h₉.mono (by omega) (by omega)).append (.set (by omega) (by omega))))),
      .some (.temp (by omega))⟩
  | .comma ha hb => by
    obtain ⟨h₁, h₂, -⟩ := lowR_temps ha
    obtain ⟨h₄, h₅, h₆⟩ := lowR_temps hb
    exact ⟨by omega, (h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega)), h₆⟩
  | .assign hl _ hr _ _ => by
    obtain ⟨h₁, h₂, -⟩ := lowL_temps hl
    obtain ⟨h₄, h₅, h₆⟩ := lowR_temps hr
    exact ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.instr (by simp [Instr.dst])), h₆⟩
  | .assignAgg _ _ hl he _ => by
    obtain ⟨h₁, h₂, -⟩ := lowL_temps hl
    obtain ⟨h₄, h₅, -⟩ := lowL_temps he
    exact ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.instr (by simp [Instr.dst])), .none⟩
  | .compound hl hr _ _ _ _ _ => by
    obtain ⟨h₁, h₂, -⟩ := lowL_temps hl
    obtain ⟨h₄, h₅, -⟩ := lowR_temps hr
    refine ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append ?_,
      .some (.temp (by omega))⟩
    intro c hc i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega
  | .ptrCompound hl hr _ hx => by
    obtain ⟨h₁, h₂, -⟩ := lowL_temps hl
    obtain ⟨h₄, h₅, -⟩ := lowR_temps hr
    obtain ⟨h₆, h₇, h₈⟩ := ptrAddR_temps hx
    exact ⟨by omega, ((((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.instr (by simp [Instr.dst]; omega))).append (h₇.mono (by omega) (by omega))).append
      (.instr (by simp [Instr.dst])), .some h₈⟩
  | .incDec (pre := pre) hl _ _ _ _ => by
    obtain ⟨h₁, h₂, -⟩ := lowL_temps hl
    refine ⟨by omega, (h₂.mono (by omega) (by omega)).append ?_, ?_⟩
    · intro c hc i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega
    · cases pre <;> exact .some (.temp (by omega))
  | .ptrIncDec (pre := pre) hl _ => by
    obtain ⟨h₁, h₂, -⟩ := lowL_temps hl
    refine ⟨by omega, (h₂.mono (by omega) (by omega)).append ?_, ?_⟩
    · intro c hc i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega
    · cases pre <;> exact .some (.temp (by first | omega | simp))
  | .vload h _ _ _ _ => by
    obtain ⟨h₁, h₂, h₃⟩ := lowL_temps h
    exact ⟨by omega, (h₂.mono (by omega) (by omega)).append (.instr (by simp [Instr.dst]; omega)), .some (.temp (by omega))⟩
  | .vassign hl _ hr _ _ _ => by
    obtain ⟨h₁, h₂, -⟩ := lowL_temps hl
    obtain ⟨h₄, h₅, h₆⟩ := lowR_temps hr
    exact ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.instr (by simp [Instr.dst])), h₆⟩
  | .vcompound hl hr _ _ _ _ _ _ => by
    obtain ⟨h₁, h₂, -⟩ := lowL_temps hl
    obtain ⟨h₄, h₅, -⟩ := lowR_temps hr
    refine ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append ?_,
      .some (.temp (by omega))⟩
    intro c hc i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega
  | .vptrCompound hl hr _ hx _ _ => by
    obtain ⟨h₁, h₂, -⟩ := lowL_temps hl
    obtain ⟨h₄, h₅, -⟩ := lowR_temps hr
    obtain ⟨h₆, h₇, h₈⟩ := ptrAddR_temps hx
    exact ⟨by omega, ((((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.instr (by simp [Instr.dst]; omega))).append (h₇.mono (by omega) (by omega))).append
      (.instr (by simp [Instr.dst])), .some h₈⟩
  | .vincDec (pre := pre) hl _ _ _ _ _ => by
    obtain ⟨h₁, h₂, -⟩ := lowL_temps hl
    refine ⟨by omega, (h₂.mono (by omega) (by omega)).append ?_, ?_⟩
    · intro c hc i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega
    · cases pre <;> exact .some (.temp (by omega))
  | .vptrIncDec (pre := pre) hl _ _ _ => by
    obtain ⟨h₁, h₂, -⟩ := lowL_temps hl
    refine ⟨by omega, (h₂.mono (by omega) (by omega)).append ?_, ?_⟩
    · intro c hc i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega
    · cases pre <;> exact .some (.temp (by first | omega | simp))
  | .aload h _ _ => by
    obtain ⟨h₁, h₂, h₃⟩ := lowL_temps h
    exact ⟨by omega, (h₂.mono (by omega) (by omega)).append (.instr (by simp [Instr.dst]; omega)), .some (.temp (by omega))⟩
  | .astore (ty := ty) hl _ _ hr => by
    obtain ⟨h₁, h₂, -⟩ := lowL_temps hl
    obtain ⟨h₄, h₅, h₆⟩ := lowR_temps hr
    refine ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.instr (by simp [Instr.dst])), ?_⟩
    unfold storeRes; split
    · exact .none
    · exact h₆
  | .axchg hl _ hr => by
    obtain ⟨h₁, h₂, -⟩ := lowL_temps hl
    obtain ⟨h₄, h₅, -⟩ := lowR_temps hr
    exact ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.instr (by simp [Instr.dst]; omega)), .some (.temp (by omega))⟩
  | .armwOld _ _ _ _ _ _ hl hr | .armwNew _ _ _ _ _ _ hl hr _ => by
    obtain ⟨h₁, h₂, -⟩ := lowL_temps hl
    obtain ⟨h₄, h₅, -⟩ := lowR_temps hr
    refine ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append ?_,
      .some (.temp (by omega))⟩
    intro c hc i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega
  | .afence => ⟨Nat.le_refl _, .instr (by simp [Instr.dst]), .none⟩
  | .asfence => ⟨Nat.le_refl _, .instr (by simp [Instr.dst]), .none⟩
  | .bfload h _ => by
    obtain ⟨h₁, h₂, h₃⟩ := lowL_temps h
    exact ⟨by omega, (h₂.mono (by omega) (by omega)).append (.instr (by simp [Instr.dst]; omega)), .some (.temp (by omega))⟩
  | .bfassign hl _ hr => by
    obtain ⟨h₁, h₂, -⟩ := lowL_temps hl
    obtain ⟨h₄, h₅, -⟩ := lowR_temps hr
    refine ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append ?_,
      .some (.temp (by omega))⟩
    intro c hc i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega
  | .bfcompound hl _ hr _ _ _ => by
    obtain ⟨h₁, h₂, -⟩ := lowL_temps hl
    obtain ⟨h₄, h₅, -⟩ := lowR_temps hr
    refine ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append ?_,
      .some (.temp (by omega))⟩
    intro c hc i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega
  | .bfincDec (pre := pre) hl _ _ _ => by
    obtain ⟨h₁, h₂, -⟩ := lowL_temps hl
    refine ⟨by omega, (h₂.mono (by omega) (by omega)).append ?_, ?_⟩
    · intro c hc i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega
    · cases pre <;> exact .some (.temp (by omega))
  | .vlaSizeof h => lowR_temps h
  | .vlaBoundExpr hs _ _ hr => by
    obtain ⟨h₁, h₂, -⟩ := lowR_temps hs
    obtain ⟨h₄, h₅, h₆⟩ := lowR_temps hr
    exact ⟨by omega, ((h₂.mono (by omega) (by omega)).append (.instr (by simp [Instr.dst]))).append
      (h₅.mono (by omega) (by omega)), h₆⟩
  | .vmPtrAdd hp hx hs => by
    obtain ⟨h₁, h₂, -⟩ := lowR_temps hp
    obtain ⟨h₃, h₄, -⟩ := lowR_temps hx
    obtain ⟨h₅, h₆, -⟩ := lowR_temps hs
    exact ⟨by omega, (((h₂.mono (by omega) (by omega)).append (h₄.mono (by omega) (by omega))).append
      (h₆.mono (by omega) (by omega))).append (.instr (by simp [Instr.dst]; omega)), .some (.temp (by omega))⟩
  | .vmPtrDiff hp hx hs _ => by
    obtain ⟨h₁, h₂, -⟩ := lowR_temps hp
    obtain ⟨h₃, h₄, -⟩ := lowR_temps hx
    obtain ⟨h₅, h₆, -⟩ := lowR_temps hs
    exact ⟨by omega, (((h₂.mono (by omega) (by omega)).append (h₄.mono (by omega) (by omega))).append
      (h₆.mono (by omega) (by omega))).append (.instr (by simp [Instr.dst]; omega)), .some (.temp (by omega))⟩
  | .vmPtrCompound _ hl hx hs _ => by
    obtain ⟨h₁, h₂, -⟩ := lowL_temps hl
    obtain ⟨h₃, h₄, -⟩ := lowR_temps hx
    obtain ⟨h₅, h₆, -⟩ := lowR_temps hs
    refine ⟨by omega, (((h₂.mono (by omega) (by omega)).append (h₄.mono (by omega) (by omega))).append
      (h₆.mono (by omega) (by omega))).append ?_, .some (.temp (by omega))⟩
    intro c hc i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega
  | .vmPtrIncDec (pre := pre) _ hl hs _ => by
    obtain ⟨h₁, h₂, -⟩ := lowL_temps hl
    obtain ⟨h₅, h₆, -⟩ := lowR_temps hs
    refine ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₆.mono (by omega) (by omega))).append ?_, ?_⟩
    · intro c hc i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega
    · cases pre <;> exact .some (.temp (by first | omega | simp))
  | .callVoid hc ha _ _ => by
    obtain ⟨h₁, h₂, -⟩ := calleeR_temps hc
    obtain ⟨h₄, h₅, -⟩ := lowArgs_temps ha
    exact ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.instr (by simp [Instr.dst])), .none⟩
  | .callVal hc ha _ _ => by
    obtain ⟨h₁, h₂, -⟩ := calleeR_temps hc
    obtain ⟨h₄, h₅, -⟩ := lowArgs_temps ha
    exact ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append
      (.instr (by simp [Instr.dst]; omega)), .some (.temp (by omega))⟩
  | .fconst32 _ | .fconst64 _ => ⟨Nat.le_refl _, .nil, .some (fun p hp => by simp [Expr.temps] at hp)⟩
  | .fltConv _ h _ _ hst => by
    obtain ⟨h₁, h₂, -⟩ := lowR_temps h
    refine ⟨by omega, (h₂.mono (by omega) (by omega)).append ?_, .some (.temp (by omega))⟩
    cases hst <;> exact .instr (by simp [Instr.dst]; omega)
  | .fcompound hl hr _ _ _ _ _ _ hy hz => by
    obtain ⟨h₁, h₂, -⟩ := lowL_temps hl
    obtain ⟨h₄, h₅, -⟩ := lowR_temps hr
    refine ⟨by omega, ((h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega))).append ?_,
      .some (.temp (by omega))⟩
    intro c hc i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    cases hy <;> cases hz <;>
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega
  | .fincDec (pre := pre) hl _ _ _ _ => by
    obtain ⟨h₁, h₂, -⟩ := lowL_temps hl
    refine ⟨by omega, (h₂.mono (by omega) (by omega)).append ?_, ?_⟩
    · intro c hc i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> simp [stWrites, Instr.dst] at hi <;> omega
    · cases pre <;> exact .some (.temp (by omega))
theorem lowL_temps {fl : Bool} {X : ECtx} {e n code a n'} : LowLAt X fl e n code a n' →
    n ≤ n' ∧ WritesIn n n' code ∧ ReadsBelow n' a
  | .local _ => ⟨Nat.le_refl _, .nil, fun p hp => by simp [Expr.temps] at hp⟩
  | .global _ => ⟨Nat.le_refl _, .nil, fun p hp => by simp [Expr.temps] at hp⟩
  | .str _ _ => ⟨Nat.le_refl _, .nil, fun p hp => by simp [Expr.temps] at hp⟩
  | .deref h => by
    obtain ⟨h₁, h₂, h₃⟩ := lowR_temps h
    exact ⟨h₁, h₂, h₃ _ rfl⟩
  | .member h _ => by
    obtain ⟨h₁, h₂, -⟩ := lowL_temps h
    exact ⟨by omega, (h₂.mono (by omega) (by omega)).append (.instr (by simp [Instr.dst]; omega)),
      .temp (by omega)⟩
theorem calleeR_temps {fl : Bool} {X : ECtx} {e n code c n'} : CalleeRAt X fl e n code c n' →
    n ≤ n' ∧ WritesIn n n' code ∧ ∀ p, c = .indirect p → ReadsBelow n' p
  | .direct _ _ => ⟨Nat.le_refl _, .nil, fun _ h => by cases h⟩
  | .indirect _ h => by
    obtain ⟨h₁, h₂, h₃⟩ := lowR_temps h
    exact ⟨h₁, h₂, fun _ e => by cases e; exact h₃ _ rfl⟩
theorem lowArgs_temps {fl : Bool} {X : ECtx} {es n code vs n'} : LowArgsAt X fl es n code vs n' →
    n ≤ n' ∧ WritesIn n n' code ∧ ∀ v ∈ vs, ReadsBelow n' v.2
  | .nil => ⟨Nat.le_refl _, .nil, fun _ h => by cases h⟩
  | .cons h hs => by
    obtain ⟨h₁, h₂, h₃⟩ := lowR_temps h
    obtain ⟨h₄, h₅, h₆⟩ := lowArgs_temps hs
    refine ⟨by omega, (h₂.mono (by omega) (by omega)).append (h₅.mono (by omega) (by omega)), ?_⟩
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact (h₃ _ rfl).mono h₄
    · exact h₆ v hv
end

/-! ### Values of results -/

/-- Two temporaries maps agree below `hi`. -/
def AgreeBelow (hi : Nat) (ρ ρ' : Cfg.Temps) : Prop := ∀ x : ATemp, x.2.idx < hi → ρ x = ρ' x

theorem AgreeBelow.refl {hi} (ρ : Cfg.Temps) : AgreeBelow hi ρ ρ := fun _ _ => rfl

theorem AgreeBelow.trans {hi ρ₁ ρ₂ ρ₃} (h₁ : AgreeBelow hi ρ₁ ρ₂) (h₂ : AgreeBelow hi ρ₂ ρ₃) :
    AgreeBelow hi ρ₁ ρ₃ := fun x hx => (h₁ x hx).trans (h₂ x hx)

theorem AgreeBelow.mono {hi hi' ρ ρ'} (h : AgreeBelow hi ρ ρ') (h' : hi' ≤ hi) : AgreeBelow hi' ρ ρ' :=
  fun x hx => h x (by omega)

/-- Setting a temporary at or above `hi` keeps what is below. -/
theorem AgreeBelow.set {hi} (ρ : Cfg.Temps) {x : ATemp} (hx : hi ≤ x.2.idx) (v : C.Val) :
    AgreeBelow hi ρ (ρ.set x v) := by
  intro y hy
  simp only [Cfg.Temps.set]
  have : y ≠ x := fun e => by subst e; omega
  simp [this]

/-- An expression that reads only temporaries below `hi` has the same
value in temporaries that agree below `hi`. -/
theorem eval_agree {X : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {hi : Nat} (h : AgreeBelow hi ρ ρ') :
    ∀ {t : Sty} (e : Expr t), ReadsBelow hi e → e.eval X ρ = e.eval X ρ'
  | t, .temp x, hr => by
    have := hr (x.idx, t) (by simp [Expr.temps])
    simp only [Expr.eval]; rw [h ⟨t, x⟩ this]
  | _, .const _, _ | _, .sym _, _ | _, .slot _, _ | _, .null, _ => rfl
  | _, .bin _ a b, hr | _, .shift _ a b, hr | _, .cmp _ a b, hr => by
    simp only [Expr.eval]
    rw [eval_agree h a (fun p hp => hr p (by simp [Expr.temps, hp])),
      eval_agree h b (fun p hp => hr p (by simp [Expr.temps, hp]))]
  | _, .un _ a, hr | _, .lnot a, hr | _, .conv a, hr => by
    simp only [Expr.eval]
    rw [eval_agree h a (fun p hp => hr p (by simp [Expr.temps, hp]))]
  | _, .fconst _, _ => rfl
  | _, .fcmp _ a b, hr => by
    simp only [Expr.eval]
    rw [eval_agree h a (fun p hp => hr p (by simp [Expr.temps, hp])),
      eval_agree h b (fun p hp => hr p (by simp [Expr.temps, hp]))]
  | _, .fneg a, hr | _, .ftruth a, hr | _, .itof a, hr | _, .ftoi a, hr => by
    simp only [Expr.eval]
    rw [eval_agree h a (fun p hp => hr p (by simp [Expr.temps, hp]))]

/-- An instruction other than a call sets at most its destination. -/
theorem instrStep_temps {X : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {i : Instr} {m m' : C.Mem}
    (h : InstrStep X ρ i m ρ' m') {hi : Nat} (hd : ∀ x, Instr.dst i = some x → hi ≤ x) : AgreeBelow hi ρ ρ' := by
  cases h <;> first
    | exact AgreeBelow.refl _
    | exact AgreeBelow.set _ (hd _ (by simp [Instr.dst])) _

end VerifiedCC.Proof.Lower
