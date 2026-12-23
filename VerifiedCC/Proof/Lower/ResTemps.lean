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
      (WritesIn.instr fun x hx => by unfold initInstr at hx; split at hx <;> simp [Instr.dst] at hx))⟩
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


/-! ### `NoSetRes`: the dynamic invariant, of `Lc` alone -/

/-- The temporaries the statements of a continuation set. -/
def contWrites : Lc.Cont → List Nat
  | .stop => []
  | .seq s k => stWrites s ++ contWrites k
  | .block k | .scope _ k => contWrites k
  | .loop b k => stWrites b ++ contWrites k

/-- The function is lowered by `Lower.funcMem`, as far as `Lc` sees it: its
body loads `resTemp` and then runs code that sets no `resTemp`, and it
has no temp entry parameter (`Func.resParam`), so `resTemp` starts
`.undef` (`Lc.Act.start`). -/
def MemBody (fn : Lc.Func) : Prop :=
  ∃ s al bd, fn.body = .seq (.instr (.load resTemp (.slot s) al .plain)) bd ∧ resTemp.idx ∉ stWrites bd ∧
    fn.resParam = none

/-- When `fn` is `MemBody`, the continuation `K` of an activation of `fn`
with temporaries `ρ` sets no `resTemp`, and either `S` sets none or
`resTemp` is `.undef` and `S` is the function's body or a plain load of
`resTemp` from a slot. (On reachable runs that load is the body's own
entry load, by `Act.start` and the sequence step; the predicate does not
say so.) -/
def ActRes (fn : Lc.Func) (ρ : Cfg.Temps) (S : St) (K : Lc.Cont) : Prop :=
  MemBody fn → resTemp.idx ∉ contWrites K ∧
    (resTemp.idx ∉ stWrites S ∨ (ρ ⟨.ptr, resTemp⟩ = .undef ∧
      (S = fn.body ∨ ∃ s al, S = .instr (.load resTemp (.slot s) al .plain))))

/-- A suspended caller whose own function is `fn`: when `fn` is
`MemBody`, the rest of its code, and the destination of the call's
result, set no `resTemp`. -/
def FrameRes (fn : Lc.Func) (dst : Option ATemp) (k : Lc.Cont) : Prop :=
  MemBody fn → resTemp.idx ∉ contWrites k ∧ ∀ d ∈ dst, d.2.idx ≠ resTemp.idx

/-- Every suspended caller (`FrameRes`). -/
def FramesRes : List Lc.Frame → Prop
  | [] => True
  | .internal dst k a :: stk => FrameRes a.fn dst k ∧ FramesRes stk
  | .pending _ _ _ _ dst k a :: stk => FrameRes a.fn dst k ∧ FramesRes stk

/-- **`NoSetRes`**: no code a memory-result activation still runs sets
`resTemp`, but its entry load (Quake Q5 PR C1b-ii-b 2c-ii-a). -/
def LcRes : Lc.State → Prop
  | .stmt S K a stk _ => ActRes a.fn a.temps S K ∧ FramesRes stk
  | .ret _ K a stk _ => (MemBody a.fn → resTemp.idx ∉ contWrites K) ∧ FramesRes stk
  | .wait stk _ => FramesRes stk
  | _ => True

/-- **No code of a body lowered from temporary 1 sets `resTemp`.** -/
theorem lowS_noSetRes {fl : Bool} {X : SCtx} {s S n'} (h : LowSAt fl X s 1 S n') : resTemp.idx ∉ stWrites S := fun hi =>
  absurd ((lowS_writes h).2 _ hi).1 (by decide)

/-! ### `NoSetRes` is preserved by every `Lc` step -/

/-- The temporaries the statements of a jump path's frames set. -/
def pathWrites : List Lc.PathFrame → List Nat
  | [] => []
  | .seq b :: fs | .loop b :: fs => stWrites b ++ pathWrites fs
  | _ :: fs => pathWrites fs

theorem contWrites_addBase (b : C.BlockId) : ∀ k : Lc.Cont, contWrites (k.addBase b) = contWrites k
  | .stop => rfl
  | .seq s k => by simp [Lc.Cont.addBase, contWrites, contWrites_addBase b k]
  | .block k => by simp [Lc.Cont.addBase, contWrites, contWrites_addBase b k]
  | .loop body k => by simp [Lc.Cont.addBase, contWrites, contWrites_addBase b k]
  | .scope bs .stop => rfl
  | .scope bs (.seq s k) => by
    simp only [Lc.Cont.addBase, contWrites]; exact contWrites_addBase b (.seq s k)
  | .scope bs (.block k) => by
    simp only [Lc.Cont.addBase, contWrites]; exact contWrites_addBase b (.block k)
  | .scope bs (.loop body k) => by
    simp only [Lc.Cont.addBase, contWrites]; exact contWrites_addBase b (.loop body k)
  | .scope bs (.scope bs' k) => by
    simp only [Lc.Cont.addBase, contWrites]; exact contWrites_addBase b (.scope bs' k)

theorem contWrites_base : ∀ k : Lc.Cont, contWrites k.base = []
  | .stop => rfl
  | .seq _ k | .block k | .loop _ k => by simp only [Lc.Cont.base]; exact contWrites_base k
  | .scope bs k => by
    have := contWrites_base k
    simp only [Lc.Cont.base]
    split
    · rfl
    · assumption

theorem contWrites_exitOut : ∀ {n : Nat} {k : Lc.Cont} {bs k'}, k.exitOut n = some (bs, k') →
    ∀ i ∈ contWrites k', i ∈ contWrites k
  | _, .stop, _, _, h => by simp [Lc.Cont.exitOut] at h
  | n, .seq s k, bs, k', h => fun i hi => by
    simp only [Lc.Cont.exitOut] at h
    simp [contWrites, contWrites_exitOut h i hi]
  | n, .scope bs₀ k, bs, k', h => fun i hi => by
    simp only [Lc.Cont.exitOut, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', k''⟩, h, he⟩ := h
    cases he
    simpa [contWrites] using contWrites_exitOut h i hi
  | 0, .block k, bs, k', h | 0, .loop _ k, bs, k', h => fun i hi => by
    simp only [Lc.Cont.exitOut, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp [contWrites, hi]
  | n + 1, .block k, bs, k', h | n + 1, .loop _ k, bs, k', h => fun i hi => by
    simp only [Lc.Cont.exitOut] at h
    simp [contWrites, contWrites_exitOut h i hi]

theorem keptPart_writes {a : Lc.Act} {keep : List C.BlockId} : ∀ {fs : List Lc.PathFrame} {k k₁ rest},
    Lc.keptPart a keep fs k = (k₁, rest) →
    ∀ i, i ∈ contWrites k₁ ∨ i ∈ pathWrites rest → i ∈ contWrites k ∨ i ∈ pathWrites fs
  | [], k, k₁, rest, h, i, hi => by
    simp only [Lc.keptPart, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa [pathWrites] using hi
  | .seq b :: fs, k, k₁, rest, h, i, hi => by
    have := keptPart_writes (fs := fs) h i hi
    simp only [contWrites, pathWrites, List.mem_append] at this ⊢
    rcases this with (h | h) | h <;> simp [h]
  | .loop b :: fs, k, k₁, rest, h, i, hi => by
    have := keptPart_writes (fs := fs) h i hi
    simp only [contWrites, pathWrites, List.mem_append] at this ⊢
    rcases this with (h | h) | h <;> simp [h]
  | .block :: fs, k, k₁, rest, h, i, hi => by
    have := keptPart_writes (fs := fs) h i hi
    simpa only [contWrites, pathWrites] using this
  | .scope ss :: fs, k, k₁, rest, h, i, hi => by
    simp only [Lc.keptPart] at h
    split at h
    · have := keptPart_writes (fs := fs) h i hi
      simpa only [contWrites, pathWrites] using this
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simpa only [pathWrites] using hi

theorem enter_writes {a : Lc.Act} {m : C.Mem} {fs : List Lc.PathFrame} {k : Lc.Cont} {a' m' k'}
    (h : Lc.Enter a m fs k a' m' k') :
    (∀ i ∈ contWrites k', i ∈ contWrites k ∨ i ∈ pathWrites fs) ∧ a'.fn = a.fn ∧ a'.temps = a.temps := by
  induction h with
  | nil => exact ⟨fun i hi => .inl hi, rfl, rfl⟩
  | seq _ ih | loop _ ih =>
    refine ⟨fun i hi => ?_, ih.2⟩
    have := ih.1 i hi
    simp only [contWrites, pathWrites, List.mem_append] at this ⊢
    rcases this with (h | h) | h <;> simp [h]
  | block _ ih | scope _ _ ih =>
    exact ⟨fun i hi => by simpa only [contWrites, pathWrites] using ih.1 i hi, ih.2⟩

theorem seek_writes {J : Lc.JumpTo} : ∀ {s : St} {fs t}, Lc.seek J s = some (fs, t) →
    (∀ i ∈ pathWrites fs, i ∈ stWrites s) ∧ ∀ i ∈ stWrites t, i ∈ stWrites s
  | .label l s, fs, t, h | .case l _ _ s, fs, t, h | .dflt l s, fs, t, h => by
    simp only [Lc.seek] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp [pathWrites], fun i hi => hi⟩
    · obtain ⟨h₁, h₂⟩ := seek_writes h
      exact ⟨fun i hi => by simpa [stWrites] using h₁ i hi, fun i hi => by simpa [stWrites] using h₂ i hi⟩
  | .seq a b, fs, t, h => by
    simp only [Lc.seek] at h
    split at h
    · rename_i fs' t' ha
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h₁, h₂⟩ := seek_writes ha
      refine ⟨fun i hi => ?_, fun i hi => by simp [stWrites, h₂ i hi]⟩
      simp only [pathWrites, List.mem_append] at hi
      rcases hi with hi | hi
      · simp [stWrites, hi]
      · simp [stWrites, h₁ i hi]
    · obtain ⟨h₁, h₂⟩ := seek_writes h
      exact ⟨fun i hi => by simp [stWrites, h₁ i hi], fun i hi => by simp [stWrites, h₂ i hi]⟩
  | .ite _ a b, fs, t, h => by
    simp only [Lc.seek] at h
    cases ha : Lc.seek J a with
    | some p =>
      rw [ha] at h
      simp only [Option.orElse_some, Option.some.injEq] at h
      subst h
      obtain ⟨h₁, h₂⟩ := seek_writes ha
      exact ⟨fun i hi => by simp [stWrites, h₁ i hi], fun i hi => by simp [stWrites, h₂ i hi]⟩
    | none =>
      rw [ha] at h
      simp only [Option.orElse_none] at h
      obtain ⟨h₁, h₂⟩ := seek_writes h
      exact ⟨fun i hi => by simp [stWrites, h₁ i hi], fun i hi => by simp [stWrites, h₂ i hi]⟩
  | .block b, fs, t, h | .scope _ b, fs, t, h => by
    simp only [Lc.seek, Option.map_eq_some_iff] at h
    obtain ⟨⟨fs', t'⟩, hb, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨h₁, h₂⟩ := seek_writes hb
    exact ⟨fun i hi => by simpa [stWrites, pathWrites] using h₁ i (by simpa [pathWrites] using hi),
      fun i hi => by simpa [stWrites] using h₂ i hi⟩
  | .loop b, fs, t, h => by
    simp only [Lc.seek, Option.map_eq_some_iff] at h
    obtain ⟨⟨fs', t'⟩, hb, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨h₁, h₂⟩ := seek_writes hb
    refine ⟨fun i hi => ?_, fun i hi => by simpa [stWrites] using h₂ i hi⟩
    simp only [pathWrites, List.mem_append] at hi
    rcases hi with hi | hi
    · simpa [stWrites] using hi
    · simpa [stWrites] using h₁ i hi
  | .switch _ b, fs, t, h => by
    simp only [Lc.seek] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨fs', t'⟩, hb, he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨h₁, h₂⟩ := seek_writes hb
      exact ⟨fun i hi => by simpa [stWrites, pathWrites] using h₁ i (by simpa [pathWrites] using hi),
        fun i hi => by simpa [stWrites] using h₂ i hi⟩
    · simp at h
  | .skip, _, _, h | .instr _, _, _, h | .exit _, _, _, h | .ret _, _, _, h | .goto _ _, _, _, h
  | .trap, _, _, h | .dynAlloc .., _, _, h | .dynFree _, _, _, h | .dynExit .., _, _, h
  | .alloca .., _, _, h => by simp [Lc.seek] at h

theorem selectCase_writes {n : Int} {body : St} {fs t} (h : Lc.selectCase n body = some (fs, t)) :
    (∀ i ∈ pathWrites fs, i ∈ stWrites body) ∧ ∀ i ∈ stWrites t, i ∈ stWrites body := by
  simp only [Lc.selectCase] at h
  cases hc : Lc.seek (.case n) body with
  | some p =>
    rw [hc] at h
    simp only [Option.orElse_some, Option.some.injEq] at h
    subst h
    exact seek_writes hc
  | none =>
    rw [hc] at h
    simp only [Option.orElse_none] at h
    exact seek_writes h

/-- A `goto` target in the body of a memory-result function is in the
code after the entry load. -/
theorem seek_memBody {fn : Lc.Func} (hm : MemBody fn) {J : Lc.JumpTo} {fs t}
    (h : Lc.seek J fn.body = some (fs, t)) :
    resTemp.idx ∉ pathWrites fs ∧ resTemp.idx ∉ stWrites t := by
  obtain ⟨s, al, bd, hb, hr, -⟩ := hm
  rw [hb] at h
  simp only [Lc.seek] at h
  obtain ⟨h₁, h₂⟩ := seek_writes h
  exact ⟨fun hi => hr (h₁ _ hi), fun hi => hr (h₂ _ hi)⟩

theorem framesRes_recordEv : ∀ {stk : List Lc.Frame} (ev : C.Event), FramesRes stk → FramesRes (Lc.recordEv stk ev)
  | [], _, _ => trivial
  | .pending .. :: _, _, h => h
  | .internal .. :: stk, ev, h => ⟨h.1, framesRes_recordEv (stk := stk) ev h.2⟩

theorem setDst_fn (a : Lc.Act) (dst : Option ATemp) (v : C.Val) : (a.setDst dst v).fn = a.fn := by
  cases dst <;> rfl

/-- Storing a call's result in a destination whose index is not
`resTemp`'s keeps `resTemp`. -/
theorem setDst_resTemp {a : Lc.Act} {dst : Option ATemp} (h : ∀ d ∈ dst, d.2.idx ≠ resTemp.idx) (v) :
    (a.setDst dst v).temps ⟨.ptr, resTemp⟩ = a.temps ⟨.ptr, resTemp⟩ := by
  cases dst with
  | none => rfl
  | some d =>
    have hne : (⟨.ptr, resTemp⟩ : ATemp) ≠ d := fun e => h d rfl (by subst e; rfl)
    simp [Lc.Act.setDst, Cfg.Temps.set, hne]

theorem ActRes.plain {fn ρ S K ρ' S' K'} (h : ActRes fn ρ S K) (hS : ∀ a b, S ≠ .seq a b) (hI : ∀ i, S ≠ .instr i)
    (hw : resTemp.idx ∉ contWrites K → resTemp.idx ∉ stWrites S →
      resTemp.idx ∉ contWrites K' ∧ resTemp.idx ∉ stWrites S') : ActRes fn ρ' S' K' := fun hm => by
  obtain ⟨hk, hs | ⟨-, hs | ⟨s, al, hs⟩⟩⟩ := h hm
  · exact (hw hk hs).imp_right .inl
  · obtain ⟨_, _, _, hb, _⟩ := hm; exact absurd (hs.trans hb) (hS _ _)
  · exact absurd hs (hI _)

theorem ActRes.skip {fn ρ S K ρ' K'} (h : ActRes fn ρ S K) (hK : resTemp.idx ∉ contWrites K → resTemp.idx ∉ contWrites K') :
    ActRes fn ρ' .skip K' := fun hm => ⟨hK (h hm).1, .inl (by simp [stWrites])⟩

theorem ActRes.seq {fn ρ s₁ s₂ K} (h : ActRes fn ρ (.seq s₁ s₂) K) : ActRes fn ρ s₁ (.seq s₂ K) := fun hm => by
  obtain ⟨hk, hs | ⟨hu, hs | ⟨s, al, hs⟩⟩⟩ := h hm
  · simp only [stWrites, List.mem_append, not_or] at hs
    exact ⟨by simp [contWrites, hs.2, hk], .inl hs.1⟩
  · obtain ⟨s, al, bd, hb, hr, -⟩ := hm
    rw [hb] at hs
    cases hs
    exact ⟨by simp [contWrites, hr, hk], .inr ⟨hu, .inr ⟨s, al, rfl⟩⟩⟩
  · cases hs

/-- The caller of a call keeps the invariant as a frame: when its function
is `MemBody`, the call is not the entry load, so its destination's index
is not `resTemp`'s. -/
theorem ActRes.call {fn : Lc.Func} {ρ dst f sig args K} (h : ActRes fn ρ (.instr (.call dst f sig args)) K) :
    FrameRes fn dst K := fun hm => by
  obtain ⟨hk, hs | ⟨-, hs | ⟨s, al, hs⟩⟩⟩ := h hm
  · refine ⟨hk, fun d hd he => hs ?_⟩
    simp only [Option.mem_def] at hd
    subst hd
    simp [stWrites, Instr.dst, he]
  · obtain ⟨_, _, _, hb, _⟩ := hm; rw [hb] at hs; cases hs
  · cases hs

theorem actRes_goto {a : Lc.Act} {l : Nat} {k : Lc.Cont} {fs t k₁ rest} (hs : Lc.seek (.label l) a.fn.body = some (fs, t))
    (hk : Lc.keptPart a k.scopes fs k.base = (k₁, rest)) :
    MemBody a.fn → ∀ i, i ∈ contWrites k₁ ∨ i ∈ pathWrites rest → i ≠ resTemp.idx := by
  intro hm i hi he
  subst he
  rcases keptPart_writes hk _ hi with h | h
  · simp [contWrites_base] at h
  · exact (seek_memBody hm hs).1 h

/-- **`NoSetRes` is an invariant of `Lc`**: every step keeps it. -/
theorem lcRes_step {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {t t' : Lc.State} {l : Option C.Event}
    (h : LcRes t) (hst : Lc.Step us E log t l t') : LcRes t' := by
  cases hst <;> simp only [LcRes, FramesRes] at h ⊢
  case skipSeq | skipBlock | skipLoop | skipScope | block | loop | labelS | caseS | dfltS | scope | dynExit =>
    exact ⟨h.1.plain (by simp) (by simp) (fun hk hs => by simp_all [stWrites, contWrites]), h.2⟩
  case skipStop => exact ⟨fun _ => by simp [contWrites], h.2⟩
  case seq => exact ⟨h.1.seq, h.2⟩
  case instr | dynAlloc | dynFree => exact ⟨h.1.skip id, h.2⟩
  case vol => exact ⟨h.1.skip id, framesRes_recordEv _ h.2⟩
  case alloca => exact ⟨h.1.skip (by rw [contWrites_addBase]; exact id), h.2⟩
  case switchSkip => exact ⟨h.1.skip id, h.2⟩
  case ite b _ _ =>
    exact ⟨h.1.plain (by simp) (by simp) (fun hk hs => by cases b <;> simp_all [stWrites]), h.2⟩
  case exit hx =>
    exact ⟨h.1.plain (by simp) (by simp) (fun hk _ => ⟨fun hi => hk (contWrites_exitOut hx _ hi), by simp [stWrites]⟩),
      h.2⟩
  case retNone | retSome => exact ⟨fun hm => (h.1 hm).1, h.2⟩
  case call hc =>
    cases hc
    · exact ⟨fun ⟨_, _, _, _, _, hr⟩ => ⟨by simp [contWrites], .inr ⟨by simp only [Lc.Act.start] at hr ⊢; rw [hr, Cfg.Temps.start_none]; rfl, .inl rfl⟩⟩,
        h.1.call, h.2⟩
    · exact ⟨h.1.call, h.2⟩
    · trivial
  case switchV hsel he =>
    rw [(enter_writes he).2.1]
    refine ⟨h.1.plain (by simp) (by simp) fun hk hs => ⟨fun hi => ?_, fun hi => ?_⟩, h.2⟩
    · rcases (enter_writes he).1 _ hi with h' | h'
      · exact hk (by simpa [contWrites] using h')
      · exact hs (by simpa [stWrites] using (selectCase_writes hsel).1 _ h')
    · exact hs (by simpa [stWrites] using (selectCase_writes hsel).2 _ hi)
  case gotoLeave hs hk _ =>
    exact ⟨fun hm => ⟨fun hi => actRes_goto hs hk hm _ (.inl hi) rfl, .inl (by simp [stWrites])⟩, h.2⟩
  case gotoS hs hk _ he =>
    rw [(enter_writes he).2.1]
    refine ⟨fun hm => ⟨fun hi => ?_, .inl (seek_memBody hm hs).2⟩, h.2⟩
    rcases (enter_writes he).1 _ hi with h' | h'
    · exact actRes_goto hs hk hm _ (.inl h') rfl
    · exact actRes_goto hs hk hm _ (.inr h') rfl
  case retInternal =>
    rw [setDst_fn]
    exact ⟨fun hm => ⟨(h.2.1 hm).1, .inl (by simp [stWrites])⟩, h.2.2⟩
  case extRet =>
    rw [setDst_fn]
    exact ⟨fun hm => ⟨(h.1 hm).1, .inl (by simp [stWrites])⟩, h.2⟩
  case retOut => exact framesRes_recordEv _ h.2
  case callIn =>
    exact ⟨fun ⟨_, _, _, _, _, hr⟩ => ⟨by simp [contWrites], .inr ⟨by simp only [Lc.Act.start] at hr ⊢; rw [hr, Cfg.Temps.start_none]; rfl, .inl rfl⟩⟩,
      framesRes_recordEv _ h⟩
  case envIdle | envStep => exact h

/-- A volatile access sets at most its destination. -/
theorem volInstrStep_temps {X : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {i : Instr} {m m' : C.Mem} {ev : C.Event}
    (h : VolInstrStep X ρ i m ev ρ' m') {hi : Nat} (hd : ∀ x, Instr.dst i = some x → hi ≤ x) : AgreeBelow hi ρ ρ' := by
  cases h <;> first
    | exact AgreeBelow.refl _
    | exact AgreeBelow.set _ (hd _ (by simp [Instr.dst])) _

/-- **A step of code that sets no `resTemp` keeps it**, but for a call
(whose callee has its own temporaries). -/
theorem lcStep_resTemp {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {S K a stk m l S' K' a' stk' m'}
    (hst : Lc.Step us E log (.stmt S K a stk m) l (.stmt S' K' a' stk' m'))
    (hnc : ∀ i, S = .instr i → Cfg.isCall i = false) (hS : resTemp.idx ∉ stWrites S) :
    a'.temps ⟨.ptr, resTemp⟩ = a.temps ⟨.ptr, resTemp⟩ := by
  have h0 : resTemp.idx = 0 := rfl
  rw [h0] at hS
  cases hst with
  | instr hi =>
    refine (instrStep_temps hi (hi := 1) (fun x hx => ?_) ⟨.ptr, resTemp⟩ (by rw [h0]; decide)).symm
    have : x ≠ 0 := fun e => hS (by simp [stWrites, hx, e])
    omega
  | vol hv =>
    refine (volInstrStep_temps hv (hi := 1) (fun x hx => ?_) ⟨.ptr, resTemp⟩ (by rw [h0]; decide)).symm
    have : x ≠ 0 := fun e => hS (by simp [stWrites, hx, e])
    omega
  | call hc =>
    cases hc
    exact absurd (hnc _ rfl) (by simp [Cfg.isCall])
  | @alloca x _ _ _ _ _ _ _ _ =>
    refine (AgreeBelow.set (hi := 1) _ ?_ _ ⟨.ptr, resTemp⟩ (by rw [h0]; decide)).symm
    have : x.idx ≠ 0 := fun e => hS (by simp [stWrites, e])
    simp only
    omega
  | switchV _ _ he => rw [(enter_writes he).2.2]
  | gotoS _ _ _ he => rw [(enter_writes he).2.2]
  | _ => rfl

/-- **A step that keeps the stack** keeps `resTemp`, if the code sets no
`resTemp`: it is not a call, which pushes a frame (`lcStep_resTemp`). -/
theorem lcStep_resTemp_stk {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {S K a stk m l S' K' a' m'}
    (hst : Lc.Step us E log (.stmt S K a stk m) l (.stmt S' K' a' stk m')) (hS : resTemp.idx ∉ stWrites S) :
    a'.temps ⟨.ptr, resTemp⟩ = a.temps ⟨.ptr, resTemp⟩ := by
  refine lcStep_resTemp hst (fun i hi => ?_) hS
  subst hi
  cases i with
  | call dst f sig args =>
    exfalso
    generalize ht : Lc.State.stmt S' K' a' stk m' = t at hst
    cases hst with
    | instr h => cases h
    | vol h => cases h
    | call hc =>
      cases hc with
      | internal =>
        injection ht with _ _ _ h4
        exact List.cons_ne_self _ _ h4.symm
      | _ => cases ht
    | _ => cases ht
  | _ => rfl

end VerifiedCC.Proof.Lower
