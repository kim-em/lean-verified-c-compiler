/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.MatchTemps
import VerifiedCC.Proof.Lower.CodeStmt
/-!
# The temporaries a lowered statement sets

The code of `LowSAt fl X s n S n'` sets only temporaries numbered from
`n` to below `n'` (`lowS_writes`), as the code of an expression does
(`lowR_temps`). A definition whose result is returned in memory
(`Lower.funcMem`) lowers its body from temporary 1, so no code of its
body sets `resTemp` (temporary 0), which its entry load sets: the
static half of the invariant that keeps the result object's address in
`resTemp` for the whole body (Quake Q5 PR C1b-ii-b 2c-ii-a, `NoSetRes`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

/-- The statement `S` sets only temporaries numbered from `lo` to below
`hi`. -/
def SWrites (lo hi : Nat) (S : St) : Prop := ∀ i ∈ stWrites S, lo ≤ i ∧ i < hi

theorem SWrites.mono {lo hi lo' hi' S} (h : SWrites lo hi S) (h₁ : lo' ≤ lo) (h₂ : hi ≤ hi') : SWrites lo' hi' S :=
  fun i hi => by have := h i hi; omega

theorem sWrites_seqList {lo hi code} (h : WritesIn lo hi code) : SWrites lo hi (seqList code) :=
  stWrites_seqList h

theorem sWrites_seq {lo hi a b} (ha : SWrites lo hi a) (hb : SWrites lo hi b) : SWrites lo hi (.seq a b) := by
  intro i hi; rcases List.mem_append.1 hi with h | h
  · exact ha i h
  · exact hb i h

theorem sWrites_ite {lo hi w s} {c : Expr (.int w s)} {a b : St} (ha : SWrites lo hi a) (hb : SWrites lo hi b) :
    SWrites lo hi (.ite c a b) := by
  intro i hi; rcases List.mem_append.1 hi with h | h
  · exact ha i h
  · exact hb i h

theorem writesIn_cons {lo hi c code} (hc : SWrites lo hi c) (h : WritesIn lo hi code) : WritesIn lo hi (c :: code) := by
  intro c' hc' i hi
  rcases List.mem_cons.1 hc' with rfl | h'
  · exact hc i hi
  · exact h c' h' i hi

theorem writesIn_of_sWrites {lo hi} : ∀ {sts : List St}, (∀ s ∈ sts, SWrites lo hi s) → WritesIn lo hi sts :=
  fun h c hc i hi => h c hc i hi

theorem offR_writes {base : Expr .ptr} {off n co a n'} (h : OffR base off n co a n') : n ≤ n' ∧ WritesIn n n' co := by
  cases h with
  | zero => exact ⟨Nat.le_refl _, .nil⟩
  | pos _ => exact ⟨Nat.le_succ _, WritesIn.instr fun x hx => by simp [Instr.dst] at hx; omega⟩

theorem zeroL_writes {base : Expr .ptr} {es k n cs n'} (h : ZeroL base es k n cs n') : n ≤ n' ∧ WritesIn n n' cs := by
  cases h with
  | one _ => exact ⟨Nat.le_refl _, WritesIn.instr fun x hx => by simp [Instr.dst] at hx⟩
  | mk _ _ =>
    refine ⟨by omega, ?_⟩
    intro c hc i hi
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl
    · simp [stWrites, Instr.dst] at hi; omega
    · simp [stWrites, zeroBody, Instr.dst] at hi; omega

theorem strSt_writes {s : SlotId} : ∀ {off bs n cs n'}, StrSt s off bs n cs n' → n ≤ n' ∧ WritesIn n n' cs
  | _, _, _, _, _, .nil => ⟨Nat.le_refl _, .nil⟩
  | _, _, _, _, _, .cons _ _ ho hr => by
    obtain ⟨h₁, w₁⟩ := offR_writes ho
    obtain ⟨h₂, w₂⟩ := strSt_writes hr
    refine ⟨by omega, ((w₁.mono (Nat.le_refl _) h₂).append (WritesIn.instr fun x hx => by simp [Instr.dst] at hx)).append
      (w₂.mono h₁ (Nat.le_refl _))⟩

theorem strFill_writes {s : SlotId} {o w count N n cf n'} (h : StrFill s o w count N n cf n') : n ≤ n' ∧ WritesIn n n' cf := by
  cases h with
  | none _ => exact ⟨Nat.le_refl _, .nil⟩
  | some _ ho hz =>
    obtain ⟨h₁, w₁⟩ := offR_writes ho
    obtain ⟨h₂, w₂⟩ := zeroL_writes hz
    exact ⟨by omega, (w₁.mono (Nat.le_refl _) h₂).append (w₂.mono h₁ (Nat.le_refl _))⟩

theorem lowI_writes {fl : Bool} {X : SCtx} {s : SlotId} {ty : QualType} {i n st n'} (h : LowIAt fl X s ty i n st n') :
    n ≤ n' ∧ SWrites n n' st := by
  cases h with
  | store _ _ _ hl ho =>
    obtain ⟨h₁, w₁, -⟩ := lowR_temps hl
    obtain ⟨h₂, w₂⟩ := offR_writes ho
    refine ⟨by omega, sWrites_seqList (((w₁.mono (Nat.le_refl _) h₂).append (w₂.mono h₁ (Nat.le_refl _))).append
      (WritesIn.instr fun x hx => by simp [Instr.dst] at hx))⟩
  | zero _ _ ho hz =>
    obtain ⟨h₁, w₁⟩ := offR_writes ho
    obtain ⟨h₂, w₂⟩ := zeroL_writes hz
    exact ⟨by omega, sWrites_seqList ((w₁.mono (Nat.le_refl _) h₂).append (w₂.mono h₁ (Nat.le_refl _)))⟩
  | string _ _ hs hf =>
    obtain ⟨h₁, w₁⟩ := strSt_writes hs
    obtain ⟨h₂, w₂⟩ := strFill_writes hf
    exact ⟨by omega, sWrites_seqList ((w₁.mono (Nat.le_refl _) h₂).append (w₂.mono h₁ (Nat.le_refl _)))⟩

theorem lowIs_writes {fl : Bool} {X : SCtx} {s : SlotId} {ty : QualType} :
    ∀ {is n sts n'}, LowIsAt fl X s ty is n sts n' → n ≤ n' ∧ WritesIn n n' sts
  | _, _, _, _, .nil => ⟨Nat.le_refl _, .nil⟩
  | _, _, _, _, .cons hi hs => by
    obtain ⟨h₁, w₁⟩ := lowI_writes hi
    obtain ⟨h₂, w₂⟩ := lowIs_writes hs
    exact ⟨by omega, writesIn_cons (w₁.mono (Nat.le_refl _) h₂) (w₂.mono h₁ (Nat.le_refl _))⟩
  | _, _, _, _, .zrun _ _ _ _ ho hz hs => by
    obtain ⟨h₁, w₁⟩ := offR_writes ho
    obtain ⟨h₂, w₂⟩ := zeroL_writes hz
    obtain ⟨h₃, w₃⟩ := lowIs_writes hs
    exact ⟨by omega, writesIn_cons (sWrites_seqList ((w₁.mono (Nat.le_refl _) (by omega)).append (w₂.mono h₁ h₃)))
      (w₃.mono (by omega) (Nat.le_refl _))⟩

theorem condR_writes {fl v n cc cv n'} (h : CondRAt fl v n cc cv n') : n ≤ n' ∧ WritesIn n n' cc := by
  cases h with
  | int => exact ⟨Nat.le_refl _, .nil⟩
  | flt => exact ⟨Nat.le_refl _, .nil⟩
  | ptr => exact ⟨Nat.le_succ _, WritesIn.instr fun x hx => by simp [Instr.dst] at hx; omega⟩

theorem condS_writes {fl : Bool} {X : SCtx} {c n sc cv n'} (h : CondSAt fl X c n sc cv n') : n ≤ n' ∧ SWrites n n' sc := by
  cases h with
  | mk hl hc =>
    obtain ⟨h₁, w₁, -⟩ := lowR_temps hl
    obtain ⟨h₂, w₂⟩ := condR_writes hc
    exact ⟨by omega, sWrites_seqList ((w₁.mono (Nat.le_refl _) h₂).append (w₂.mono h₁ (Nat.le_refl _)))⟩

theorem sWrites_loop {lo hi b} (h : SWrites lo hi b) : SWrites lo hi (.loop b) := h
theorem sWrites_block {lo hi b} (h : SWrites lo hi b) : SWrites lo hi (.block b) := h
theorem sWrites_skip {lo hi} : SWrites lo hi .skip := fun i hi => by simp [stWrites] at hi

theorem testS_writes {fl : Bool} {X : SCtx} {c n st n'} (h : TestSAt fl X c n st n') : n ≤ n' ∧ SWrites n n' st := by
  cases h with
  | mk hc =>
    obtain ⟨h₁, w₁⟩ := condS_writes hc
    exact ⟨h₁, sWrites_seq w₁ (sWrites_ite (fun i hi => by simp [stWrites] at hi) (fun i hi => by simp [stWrites] at hi))⟩

theorem swV_writes {fl : Bool} {X : SCtx} {e n sc v n'} (h : SwVAt fl X e n sc v n') : n ≤ n' ∧ SWrites n n' sc := by
  cases h with
  | mk hl => obtain ⟨h₁, w₁, -⟩ := lowR_temps hl; exact ⟨h₁, sWrites_seqList w₁⟩

theorem lowStep_writes {fl : Bool} {X : SCtx} {e n st n'} (h : LowStepAt fl X e n st n') : n ≤ n' ∧ SWrites n n' st := by
  cases h with
  | some hl => obtain ⟨h₁, w₁, -⟩ := lowR_temps hl; exact ⟨h₁, sWrites_seqList w₁⟩
  | none => exact ⟨Nat.le_refl _, fun i hi => by simp [stWrites] at hi⟩

mutual
/-- **The code of a lowered statement** sets only the temporaries from
its first to below its next fresh one. -/
theorem lowS_writes {fl : Bool} : ∀ {X : SCtx} {s n S n'}, LowSAt fl X s n S n' → n ≤ n' ∧ SWrites n n' S
  | _, _, _, _, _, .expr hl => by obtain ⟨h₁, w₁, -⟩ := lowR_temps hl; exact ⟨h₁, sWrites_seqList w₁⟩
  | _, _, _, _, _, .stmtExpr _ _ hl => by obtain ⟨h₁, w₁⟩ := lowSL_writes hl; exact ⟨h₁, sWrites_seqList w₁⟩
  | _, _, _, _, _, .init _ _ hl => by obtain ⟨h₁, w₁⟩ := lowIs_writes hl; exact ⟨h₁, sWrites_seqList w₁⟩
  | _, _, _, _, _, .block _ hl => by
    obtain ⟨h₁, w₁⟩ := lowSL_writes hl
    exact ⟨h₁, fun i hi => sWrites_seqList w₁ i (by simpa [stWrites] using hi)⟩
  | _, _, _, _, _, .ite hc ht he => by
    obtain ⟨h₁, w₁⟩ := condS_writes hc
    obtain ⟨h₂, w₂⟩ := lowS_writes ht
    obtain ⟨h₃, w₃⟩ := lowS_writes he
    exact ⟨by omega, sWrites_seq (w₁.mono (Nat.le_refl _) (by omega))
      (sWrites_ite (w₂.mono h₁ h₃) (w₃.mono (by omega) (Nat.le_refl _)))⟩
  | _, _, _, _, _, .while ht hb => by
    obtain ⟨h₁, w₁⟩ := testS_writes ht
    obtain ⟨h₂, w₂⟩ := lowS_writes hb
    exact ⟨by omega, fun i hi => by
      simp only [stWrites] at hi
      exact sWrites_seq (w₁.mono (Nat.le_refl _) h₂) (fun j hj => w₂.mono h₁ (Nat.le_refl _) j (by simpa [stWrites] using hj)) i hi⟩
  | _, _, _, _, _, .doWhile hb ht => by
    obtain ⟨h₁, w₁⟩ := lowS_writes hb
    obtain ⟨h₂, w₂⟩ := testS_writes ht
    exact ⟨by omega, fun i hi => by
      simp only [stWrites] at hi
      exact sWrites_seq (fun j hj => w₁.mono (Nat.le_refl _) h₂ j (by simpa [stWrites] using hj)) (w₂.mono h₁ (Nat.le_refl _)) i hi⟩
  | _, _, _, _, _, .forTest ht hb hs => by
    obtain ⟨h₁, w₁⟩ := testS_writes ht
    obtain ⟨h₂, w₂⟩ := lowS_writes hb
    obtain ⟨h₃, w₃⟩ := lowStep_writes hs
    exact ⟨by omega, fun i hi => by
      simp only [stWrites] at hi
      exact sWrites_seq (w₁.mono (Nat.le_refl _) (by omega))
        (sWrites_seq (fun j hj => w₂.mono h₁ h₃ j (by simpa [stWrites] using hj)) (w₃.mono (by omega) (Nat.le_refl _))) i hi⟩
  | _, _, _, _, _, .forNone hb hs => by
    obtain ⟨h₂, w₂⟩ := lowS_writes hb
    obtain ⟨h₃, w₃⟩ := lowStep_writes hs
    exact ⟨by omega, sWrites_loop (sWrites_seq sWrites_skip
      (sWrites_seq (sWrites_block (w₂.mono (Nat.le_refl _) h₃)) (w₃.mono h₂ (Nat.le_refl _))))⟩
  | _, _, _, _, _, .brk _ | _, _, _, _, _, .cont _ | _, _, _, _, _, .retNone | _, _, _, _, _, .null
  | _, _, _, _, _, .goto _ => ⟨Nat.le_refl _, fun i hi => by simp [stWrites] at hi⟩
  | _, _, _, _, _, .retSome _ hl => by
    obtain ⟨h₁, w₁, -⟩ := lowR_temps hl
    exact ⟨h₁, sWrites_seq (sWrites_seqList w₁) (fun i hi => by simp [stWrites] at hi)⟩
  | _, _, _, _, _, .retMem _ _ _ hl => by
    obtain ⟨h₁, w₁, -⟩ := lowL_temps hl
    exact ⟨h₁, sWrites_seq (sWrites_seqList w₁) (fun i hi => by simp [stWrites, Instr.dst] at hi)⟩
  | _, _, _, _, _, .switch hv hb => by
    obtain ⟨h₁, w₁⟩ := swV_writes hv
    obtain ⟨h₂, w₂⟩ := lowS_writes hb
    exact ⟨by omega, sWrites_seq (w₁.mono (Nat.le_refl _) h₂) (fun i hi => w₂.mono h₁ (Nat.le_refl _) i (by simpa [stWrites] using hi))⟩
  | _, _, _, _, _, .case hb | _, _, _, _, _, .dflt hb | _, _, _, _, _, .label _ hb => by
    obtain ⟨h₁, w₁⟩ := lowS_writes hb
    exact ⟨h₁, fun i hi => w₁ i (by simpa [stWrites] using hi)⟩

theorem lowSL_writes {fl : Bool} : ∀ {X : SCtx} {ss n sts n'}, LowSLAt fl X ss n sts n' → n ≤ n' ∧ WritesIn n n' sts
  | _, _, _, _, _, .nil => ⟨Nat.le_refl _, .nil⟩
  | _, _, _, _, _, .cons h hs => by
    obtain ⟨h₁, w₁⟩ := lowS_writes h
    obtain ⟨h₂, w₂⟩ := lowSL_writes hs
    exact ⟨by omega, writesIn_cons (w₁.mono (Nat.le_refl _) h₂) (w₂.mono h₁ (Nat.le_refl _))⟩
end

/-- **No code of a body lowered from temporary 1 sets `resTemp`.** -/
theorem lowS_noSetRes {fl : Bool} {X : SCtx} {s S n'} (h : LowSAt fl X s 1 S n') : resTemp.idx ∉ stWrites S := fun hi =>
  absurd ((lowS_writes h).2 _ hi).1 (by decide)

end VerifiedCC.Proof.Lower
