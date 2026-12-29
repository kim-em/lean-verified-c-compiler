/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachEngines
import TrackerTheorems.VCG.IncIdx
import TrackerTheorems.VCG.HeapIte
import TrackerTheorems.VCG.ReachIncAsg

/-!
# Reach statement rules: `while (O[++x] op R)`

The twins of PR1b's `exec_cmpIdx`, `exec_whileIdx` and `vcg_whileIdx`
(`TrackerTheorems/VCG/IncIdx.lean`; cheapautom's `while (ptn[++i] > level)`):
the evaluation passes through `XC`, whose memories are the start's and the
one with `x`'s store made (`IAS.InM`). The expression and statement rules
ask for `¬ K S.bx` (`x` may be any unprotected index, a global too); in
`reach_vcg_whileIdx` `x` is a frame slot, so not protected (`Fr.notK`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {m : Mem} {S : IAS} {D : LdC} {C : IdxCmp} {c : Int} {n : Nat} {sg : Bool} {al : Nat} {kC kA : IntKind}

/-- **`*(O + I) op R` evaluates silently** to the comparison of the element
read with `R`'s value, `I`'s store made into a block not protected
(`exec_cmpIdx`). -/
theorem reach_cmpIdx (hIK : IKeep I K) (hS : S.PtrOK L a m) (hD : D.OK L a m S n sg al c kC kA) (hC : C.OK L a m S)
    {ec : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm ec) (hK : ¬ K S.bx)
    (hI : I (.expr (.src (C.E S D)) ec k a stk m, log))
    (hk : ∀ fp, I (.expr (.val (.int (C.z c)) fp) ec k a stk (S.mS L.target m), log) →
      Reach (openLTS L E) I W Q (.expr (.val (.int (C.z c)) fp) ec k a stk (S.mS L.target m), log)) :
    Reach (openLTS L E) I W Q (.expr (.src (C.E S D)) ec k a stk m, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src (C.E S D)) ec k a stk m) rfl (XC L a m S D C c) (xcW S.O S.lv C.R)
    ?_ ?_ ?_ hI ?_ _ _ .src
  · intro r M h
    rcases h.inM with rfl | rfl
    · exact Kept.refl _
    · exact Kept.storeMem hK _ _
  · intro r M h hd; exact h.step_exists hS hD hC hd
  · intro r M h hd l st hs; exact h.stepS hS hD hC hc hd hs
  · intro r M h hd hI'
    cases h with
    | done => exact hk _ hI'
    | _ => simp [RExpr.done] at hd

/-- **A `while` loop's test on `*(O + I) op R`**, split on its value; the
loop goes on with `I`'s store made (`exec_whileIdx`). -/
theorem reach_whileIdx (hIK : IKeep I K) (hS : S.PtrOK L a m) (hD : D.OK L a m S n sg al c kC kA)
    (hC : C.OK L a m S) {body : Stmt} {kk : Cont} {stk : List Frame} (hK : ¬ K S.bx)
    (hI : I (.stmt (.while (C.E S D) body) kk a stk m, log))
    (ht : C.z c ≠ 0 → I (.stmt body (.loopWhile (C.E S D) body kk) a stk (S.mS L.target m), log) →
      Reach (openLTS L E) I W Q (.stmt body (.loopWhile (C.E S D) body kk) a stk (S.mS L.target m), log))
    (hf : C.z c = 0 → I (.stmt .null kk a stk (S.mS L.target m), log) →
      Reach (openLTS L E) I W Q (.stmt .null kk a stk (S.mS L.target m), log)) :
    Reach (openLTS L E) I W Q (.stmt (.while (C.E S D) body) kk a stk m, log) := by
  refine Only.reachSame hIK only_whileS rfl rfl hI fun hI₀ =>
    reach_cmpIdx hIK hS hD hC notAsm_whileCond hK hI₀ fun fp hI₁ => ?_
  by_cases hx : C.z c = 0
  · have ho := only_whileV (L := L) (E := E) (log := log) (x := C.z c) (fp := fp) (c := C.E S D) (body := body)
      (k := kk) (a := a) (stk := stk) (m := S.mS L.target m)
    rw [ite_eq_right (fun h => h hx)] at ho
    exact Only.reachSame hIK ho rfl rfl hI₁ (hf hx)
  · have ho := only_whileV (L := L) (E := E) (log := log) (x := C.z c) (fp := fp) (c := C.E S D) (body := body)
      (k := kk) (a := a) (stk := stk) (m := S.mS L.target m)
    rw [ite_eq_left hx] at ho
    exact Only.reachSame hIK ho rfl rfl hI₁ (ht hx)

/-- **An `if`'s test on `*(O + I) op R`**: the branch its value picks,
with `I`'s store made. The comparison's left operand is the element's
lvalue conversion itself (`C.E S D`), with no promotion node around it
(so not, say, a `signed char` element compared after promotion). -/
theorem reach_iteIdx (hIK : IKeep I K) (hS : S.PtrOK L a m) (hD : D.OK L a m S n sg al c kC kA)
    (hC : C.OK L a m S) {t e : Stmt} {kk : Cont} {stk : List Frame} (hK : ¬ K S.bx)
    (hI : I (.stmt (.ite (C.E S D) t e) kk a stk m, log))
    (hk : I (.stmt (if C.z c ≠ 0 then t else e) kk a stk (S.mS L.target m), log) →
      Reach (openLTS L E) I W Q (.stmt (if C.z c ≠ 0 then t else e) kk a stk (S.mS L.target m), log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (C.E S D) t e) kk a stk m, log) :=
  Only.reachSame hIK ⟨.iteS, by intro l s hs; cases hs <;> simp_all⟩ rfl rfl hI fun hI₀ =>
    reach_cmpIdx hIK hS hD hC notAsm_ite hK hI₀ fun _ hI₁ => Only.reachSame hIK only_iteV rfl rfl hI₁ hk

end

/-! ### Through a pointer that may be ambiguous

`O`'s value is a pointer `q` to offset `o0` of a live object `bo`
(`PtrTo`, `HeapPtr.lean`): one that normalizes to the block pointer
(a block pointer, or an ambiguous pointer whose class has a choice or
whose other candidate is dead), or an ambiguous pointer, such as one
`malloc` returns, at `bo`'s start with no choice recorded. The forms are
the literal ones (`XC`), in the memory the literal form names or that
memory with `q`'s class committed to `bo` (`HC`): the pointer addition by
a positive offset commits it (`Mem.commitAdd`), and its result is the
block pointer at the element. Before that step the memory is the form's;
from it on, the form's with the class committed (`preA`), so the
evaluation ends in that one. A displacement that is not positive is
asked of a pointer whose commit changes nothing and which normalizes to
the block pointer at `o0` (`IAS.PtrH.fix`; a block pointer, or an
ambiguity whose class has its choice). `O` and `R` are evaluated in
either memory, so their values must not depend on the choices
(`ChoiceBlind`), unless the commit changes nothing (`IAS.PtrH.blO`,
`IAS.AsgH.blR`). -/

/-- **`e`'s values do not depend on the ambiguity choices**: for every
subexpression, the three partial evaluators `ValsAgree` compares give the
same results, `none` included, in any memory with its choices replaced. A
variable's read is (`ChoiceBlind.varRd`). -/
def ChoiceBlind (X : Ctx) (e : Ast.Expr) : Prop :=
  ∀ (m : Mem) (f : Nat → Option Bool) e₀, Sub e₀ e → ValsAgree X { m with ambChoice := f } m e₀

/-- The memory `M₀` of a literal form, or it with `q`'s class committed. -/
def HC (q : Ptr) (M₀ M : Mem) : Prop := M = M₀ ∨ M = M₀.commit q true

section
variable {L : Linked} {a : Act}

theorem commit_commit_true (m : Mem) (q : Ptr) : (m.commit q true).commit q true = m.commit q true := by
  cases q with
  | amb b₁ b₂ i s =>
    have e : ∀ m' : Mem, m'.choiceOf i ≠ none → m'.commit (.amb b₁ b₂ i s) true = m' := fun m' hm => by
      simp [Mem.commit, hm]
    by_cases h : m.choiceOf i = none
    · exact e _ (by rw [PtrTo.choiceOf_commit_self h]; simp)
    · simp only [e m h]
  | _ => rfl

theorem storeMem_choice (m : Mem) (b : BlockId) (n : Nat) (v : Int) :
    (storeMem m b n v).ambChoice = m.ambChoice ∧ (storeMem m b n v).ambRep = m.ambRep := by
  unfold storeMem; split <;> exact ⟨rfl, rfl⟩

theorem storeMem_setChoice (m : Mem) (f : Nat → Option Bool) (b : BlockId) (n : Nat) (v : Int) :
    storeMem { m with ambChoice := f } b n v = { storeMem m b n v with ambChoice := f } := by
  unfold storeMem; cases m.blocks b <;> simp [Mem.update]

theorem commit_choice_congr {m m' : Mem} (h₁ : m'.ambChoice = m.ambChoice) (h₂ : m'.ambRep = m.ambRep) (q : Ptr)
    (c : Bool) : (m'.commit q c).ambChoice = (m.commit q c).ambChoice := by
  cases q with
  | amb b₁ b₂ i s => simp only [Mem.commit, Mem.choiceOf, h₁, h₂]; split <;> simp_all
  | _ => exact h₁

theorem storeMem_commit (m : Mem) (b : BlockId) (n : Nat) (v : Int) (q : Ptr) (c : Bool) :
    storeMem (m.commit q c) b n v = (storeMem m b n v).commit q c := by
  rw [commit_eq m q c, commit_eq (storeMem m b n v) q c, storeMem_setChoice,
    commit_choice_congr (storeMem_choice m b n v).1 (storeMem_choice m b n v).2]

theorem kept_commit {K : BlockId → Prop} (m : Mem) (q : Ptr) (c : Bool) : Kept K m (m.commit q c) := by
  rw [commit_eq]
  exact ⟨fun _ blk h => .inr ⟨blk, h, rfl, fun _ => rfl⟩, fun _ blk h => ⟨blk, h⟩, Nat.le_refl _⟩

theorem ValsAgree.trans {X : Ctx} {m₁ m₂ m₃ : Mem} {e : Ast.Expr} (h₁ : ValsAgree X m₁ m₂ e)
    (h₂ : ValsAgree X m₂ m₃ e) : ValsAgree X m₁ m₃ e :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩

theorem ChoiceBlind.commit {X : Ctx} {e : Ast.Expr} (h : ChoiceBlind X e) (m : Mem) (q : Ptr) (c : Bool) :
    ∀ e₀, Sub e₀ e → ValsAgree X (m.commit q c) m e₀ := by
  rw [commit_eq]; exact h m _

/-- **A variable's read is blind to the choices.** -/
theorem ChoiceBlind.varRd {X : Ctx} {r : VarRef} {t : QualType} {l : SrcPos} {cst fe : Bool} {rp : List ConvKind}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} :
    ChoiceBlind X (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty cat loc) := by
  intro m f e₀ hs
  cases hs with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | kid hs hk =>
    cases hk
    cases hs with
    | refl => exact ⟨rfl, rfl, rfl⟩
    | kid _ hk => cases hk

theorem _root_.VerifiedCC.Logic.Inc.of_blocks {X : Ctx} {m m' : Mem} {lhs : Ast.Expr} {inc : Bool} {k : ArithKind} {ct : QualType}
    {b n : Nat} {s : Bool} {al : Nat} {x r : Int} {kl : IntKind} (h : Inc X m lhs inc k ct b n s al x r kl)
    (hb : m'.blocks = m.blocks) : Inc X m' lhs inc k ct b n s al x r kl :=
  ⟨h.var, by unfold cellVal; rw [hb]; exact h.cell, h.arith⟩

end

/-- A variable is blind to the choices. -/
theorem ChoiceBlind.var {X : Ctx} {r : VarRef} {t : QualType} {l : SrcPos} :
    ChoiceBlind X (.mk (.var r) t .lvalue l) := by
  intro m f e₀ hs
  cases hs with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | kid _ hk => cases hk

/-- An integer constant is blind to the choices. -/
theorem ChoiceBlind.intConst {X : Ctx} {v : Int} {t : QualType} {cat : ValueCat} {l : SrcPos} :
    ChoiceBlind X (.mk (.intConst v) t cat l) := by
  intro m f e₀ hs
  cases hs with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | kid _ hk => cases hk

namespace HC
variable {q : Ptr} {M₀ M : Mem}

theorem blocks (hM : HC q M₀ M) : M.blocks = M₀.blocks := by
  rcases hM with rfl | rfl
  · rfl
  · exact PtrTo.commit_blocks _ _ _

theorem store (hM : HC q M₀ M) (b : BlockId) (n : Nat) (v : Int) : HC q (storeMem M₀ b n v) (storeMem M b n v) := by
  rcases hM with rfl | rfl
  · exact .inl rfl
  · exact .inr (storeMem_commit _ _ _ _ _ _)

theorem commit (hM : HC q M₀ M) : HC q M₀ (M.commit q true) := by
  rcases hM with rfl | rfl
  · exact .inr rfl
  · exact .inr (commit_commit_true _ _)

theorem agree {X : Ctx} {m : Mem} {e : Ast.Expr} (hb : ChoiceBlind X e) (hM : HC q M₀ M)
    (h : ∀ e₀, Sub e₀ e → ValsAgree X M₀ m e₀) : ∀ e₀, Sub e₀ e → ValsAgree X M m e₀ := by
  rcases hM with rfl | rfl
  · exact h
  · exact fun e₀ hs => ValsAgree.trans (hb.commit M₀ q true e₀ hs) (h e₀ hs)

/-- The same, `e` blind to the choices or the commit changing nothing. -/
theorem agreeC {X : Ctx} {m : Mem} {e : Ast.Expr} (hb : M₀.commit q true = M₀ ∨ ChoiceBlind X e) (hM : HC q M₀ M)
    (h : ∀ e₀, Sub e₀ e → ValsAgree X M₀ m e₀) : ∀ e₀, Sub e₀ e → ValsAgree X M m e₀ := by
  rcases hb with hc | hb
  · rcases hM with rfl | rfl
    · exact h
    · rw [hc]; exact h
  · exact hM.agree hb h

theorem kept {K : BlockId → Prop} {m : Mem} (hM : HC q M₀ M) (h : Kept K m M₀) : Kept K m M := by
  rcases hM with rfl | rfl
  · exact h
  · exact h.trans (kept_commit _ _ _)

/-- Committing `q`'s class in either memory gives the same one. -/
theorem commit_same (hM : HC q M₀ M) : M.commit q true = M₀.commit q true := by
  rcases hM with rfl | rfl
  · rfl
  · exact commit_commit_true _ _

end HC

/-! #### A class that already has its choice -/

/-- A `true` commit that changes nothing changes nothing for either side:
`q`'s class already has its choice, or `q` is not ambiguous. -/
theorem choiceOf_ne_none_of_commit {m : Mem} {b₁ b₂ : BlockId} {i : Nat} {s : PtrSub}
    (h : m.commit (.amb b₁ b₂ i s) true = m) : m.choiceOf i ≠ none := by
  intro hn
  have e := congrArg (fun m' : Mem => m'.ambChoice (m.ambRep i)) h
  simp only [Mem.commit, hn, ite_true] at e
  simp only [Mem.choiceOf] at hn; rw [hn] at e; simp at e

theorem commit_any_of_true {m : Mem} {q : Ptr} (h : m.commit q true = m) (c : Bool) : m.commit q c = m := by
  cases q with
  | amb b₁ b₂ i s => simp only [Mem.commit, choiceOf_ne_none_of_commit h, ite_false]
  | _ => rfl

/-- A class with its choice keeps it across a `HeapFrame`. -/
theorem commit_true_heapFrame {m M : Mem} {X : List BlockId} {q : Ptr} (hF : HeapFrame m M X)
    (h : m.commit q true = m) : M.commit q true = M := by
  cases q with
  | amb b₁ b₂ i s =>
    have hn := choiceOf_ne_none_of_commit h
    rcases hF.choice i with e | ⟨hn', -⟩
    · simp only [Mem.commit, e, hn, ite_false]
    · exact absurd hn' hn
  | _ => rfl

/-- So does its normal form. -/
theorem norm_heapFrame {m M : Mem} {X : List BlockId} {q : Ptr} (hF : HeapFrame m M X)
    (h : m.commit q true = m) : M.norm q = m.norm q := by
  cases q with
  | amb b₁ b₂ i s =>
    have hn := choiceOf_ne_none_of_commit h
    rcases hF.choice i with e | ⟨hn', -⟩
    · simp only [Mem.norm, e, hF.size, hF.alive]
    · exact absurd hn' hn
  | _ => rfl

/-- Whether a form of the run is still before the pointer addition's step:
going down first operands and through pending stores (`.pend`), it stops
`true` at an unevaluated expression or the pointer addition's node, and
`false` at anything else (a value, a location). After that step, the run's
memory is the form's memory with `q`'s class committed (`XC.stepH`). -/
def preA : RExpr → Bool
  | .src _ => true
  | .op (.ptrAdd ..) _ _ => true
  | .op _ _ (k :: _) => preA k
  | .pend _ k => preA k
  | _ => false

/-- The committed memory after `I`'s store: the store made in the
committed memory. -/
theorem commit_store {q : Ptr} {M₀ M : Mem} (h : M = M₀.commit q true) (b : BlockId) (n : Nat) (v : Int) :
    storeMem M b n v = (storeMem M₀ b n v).commit q true := by
  subst h; exact storeMem_commit _ _ _ _ _ _

/-- The byte offset the pointer addition moves `O`'s value by. -/
abbrev _root_.VerifiedCC.Logic.IAS.kk (S : IAS) (T : Target) : Int := (if S.sub then -S.vI T else S.vI T) * S.sz

/-- **The premises of `*(O + I)` read through `q`**, `IAS.PtrOK`'s with
`O`'s value a pointer `q` to offset `o0` of the live object `bo`
(`PtrTo`) and the pointer addition's result at byte offset `S.off`, at
most the block's size (one past its end is allowed here; `LdC.OK`'s cell
premise asks for a readable element); the displacement `S.kk` positive,
or, at any displacement, `q`'s commit a no-op (`q` a block pointer, or an
ambiguity whose class has its choice) and `q` normalizing to the block
pointer at `o0`; `O`'s values blind to the choices, or `q`'s commit a
no-op. -/
structure _root_.VerifiedCC.Logic.IAS.PtrH (L : Linked) (a : Act) (m : Mem) (S : IAS) (q : Ptr) : Prop where
  inc : Inc ⟨L, a⟩ m S.lv S.inc S.k S.ct S.bx S.n S.s S.al S.x S.r S.kl
  ptr : ptrVal ⟨L, a⟩ m S.O = some q
  pto : PtrTo m q S.bo S.o0
  blk : ∃ blk, m.blocks S.bo = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧ S.o0 ≤ blk.size ∧
    S.off ≤ blk.size
  add : (S.o0 : Int) + S.kk L.target = S.off
  fix : 0 < S.kk L.target ∨ (m.commit q true = m ∧ m.norm q = .blk S.bo S.o0 .whole)
  ne : S.bo ≠ S.bx
  vol : volFree ⟨L, a⟩ S.Lx = true
  agO : ∀ e₀, Sub e₀ S.O → ValsAgree ⟨L, a⟩ (S.mS L.target m) m e₀
  avO : LoadsAvoid ⟨L, a⟩ m S.bx S.O
  blO : m.commit q true = m ∨ ChoiceBlind ⟨L, a⟩ S.O

section
variable {L : Linked} {a : Act} {m : Mem} {S : IAS} {q : Ptr} {M₀ M : Mem}

variable (hS : S.PtrH L a m q)
include hS

omit hS in
/-- A commit that changes nothing in `m` changes nothing after `I`'s store. -/
theorem commit_id_inM {T : Target} {m M₀ : Mem} {S : IAS} {q : Ptr} (hM₀ : S.InM T m M₀)
    (h : m.commit q true = m) : M₀.commit q true = M₀ := by
  rcases hM₀ with rfl | rfl
  · exact h
  · simp only [IAS.mS]; rw [← storeMem_commit, h]

omit hS in
/-- The blindness premise, in a memory of the run's form. -/
theorem blindM {X : Ctx} {e : Ast.Expr} {T : Target} {M₀ : Mem} (hM₀ : S.InM T m M₀)
    (h : m.commit q true = m ∨ ChoiceBlind X e) : M₀.commit q true = M₀ ∨ ChoiceBlind X e :=
  h.imp_left (commit_id_inM hM₀)

theorem _root_.VerifiedCC.Logic.IAS.PtrH.agOM (hM₀ : S.InM L.target m M₀) (hM : HC q M₀ M) : ∀ e₀, Sub e₀ S.O → ValsAgree ⟨L, a⟩ M m e₀ :=
  hM.agreeC (blindM hM₀ hS.blO) (by
    rcases hM₀ with rfl | rfl
    · exact fun e₀ _ => valsAgree_refl e₀
    · exact hS.agO)

theorem _root_.VerifiedCC.Logic.IAS.PtrH.agLv (hM : HC q m M) : ∀ e₀, Sub e₀ S.lv → ValsAgree ⟨L, a⟩ M m e₀ := by
  obtain ⟨rr, t, l, he, -⟩ := hS.inc.var
  rw [he]; exact hM.agree ChoiceBlind.var fun e₀ _ => valsAgree_refl e₀

theorem _root_.VerifiedCC.Logic.IAS.PtrH.incM (hM : HC q m M) : Inc ⟨L, a⟩ M S.lv S.inc S.k S.ct S.bx S.n S.s S.al S.x S.r S.kl :=
  hS.inc.of_blocks hM.blocks

theorem _root_.VerifiedCC.Logic.IAS.PtrH.frame (hM₀ : S.InM L.target m M₀) (hM : HC q M₀ M) : HeapFrame m M [S.bx] := by
  obtain ⟨blk, hb, -⟩ := cellAt_of_cellVal hS.inc.cell
  have h₀ : HeapFrame m M₀ [S.bx] := by
    rcases hM₀ with rfl | rfl
    · exact (HeapFrame.refl _).mono (by simp)
    · have h := HeapFrame.update (M := m) hb (blk' := Mem.setBytes blk 0
        ((bytesOfInt S.n (S.wI L.target)).map VerifiedCC.C.AByte.int)) rfl rfl
      simpa [IAS.mS, storeMem, hb] using h
  rcases hM with rfl | rfl
  · exact h₀
  · exact (h₀.trans (HeapFrame.commit _ q)).mono (by simp)

theorem _root_.VerifiedCC.Logic.IAS.PtrH.blkM (hM₀ : S.InM L.target m M₀) (hM : HC q M₀ M) : M.blocks S.bo = m.blocks S.bo :=
  (hS.frame hM₀ hM).blocks S.bo (by simp [hS.ne])

theorem _root_.VerifiedCC.Logic.IAS.PtrH.ptoM (hM₀ : S.InM L.target m M₀) (hM : HC q M₀ M) : PtrTo M q S.bo S.o0 := by
  obtain ⟨blk, hb, -, -, ho0, hoff⟩ := hS.blk
  rcases hS.fix with hk | ⟨hc, hn⟩
  · have hadd := hS.add
    exact PtrTo.heapFrame (hS.frame hM₀ hM) hS.pto (by simp [Mem.blockSize, hb]; omega)
  · exact .inl (by rw [norm_heapFrame (hS.frame hM₀ hM) hc, hn])

theorem _root_.VerifiedCC.Logic.IAS.PtrH.keptM {K : BlockId → Prop} (hK : ¬ K S.bx) (hM₀ : S.InM L.target m M₀) (hM : HC q M₀ M) : Kept K m M :=
  hM.kept (by
    rcases hM₀ with rfl | rfl
    · exact Kept.refl _
    · exact Kept.storeMem hK _ _)

omit hS in
theorem _root_.VerifiedCC.Logic.IAS.PtrH.cellM {D : LdC} {n : Nat} {sg : Bool} {al : Nat} {c : Int} {kC kA : IntKind}
    (hD : D.OK L a m S n sg al c kC kA) (hM₀ : S.InM L.target m M₀) (hM : HC q M₀ M) :
    cellValAt M S.bo S.off n sg al = some c := by
  have e : M.blocks S.bo = M₀.blocks S.bo := by rw [hM.blocks]
  rw [cellValAt_eqB e]; exact hD.cell M₀ hM₀

/-- The value of `O`, once evaluated: `q`. -/
theorem _root_.VerifiedCC.Logic.IAS.PtrH.o_done {kO : RExpr} (hO : PE ⟨L, a⟩ m S.O kO) (hd : kO.done.isSome) :
    ∃ fp, Reads fp ∧ kO = .val (.ptr q) fp := by
  obtain ⟨q', fp, hq, hf, rfl⟩ := hO.done_ptr hd (by simp [hS.ptr])
  rw [hS.ptr] at hq; cases hq; exact ⟨fp, hf, rfl⟩

/-- **The pointer addition has a step** in a memory of the run, or one
revealing more of it. -/
theorem _root_.VerifiedCC.Logic.IAS.PtrH.ptrAdd_exists (hM₀ : S.InM L.target m M₀) (hM : HC q M₀ M) {M₁ : Mem} (hsh : ShapeLE M₁ M S.bo)
    (hsp : Shape M M₁) : ∃ r, M₁.PtrAdd (M₁.norm q) (S.kk L.target) r := by
  obtain ⟨blk, hb, hal, hob, ho0, hoff⟩ := hS.blk
  have hbM : M.blocks S.bo = some blk := (hS.blkM hM₀ hM).trans hb
  have hadd := hS.add
  rcases hsh with ⟨-, h₂⟩ | ⟨blk₁, blk', h₁, h₂, e1, -, e3, e4, -, -, -⟩
  · rw [hbM] at h₂; cases h₂
  · rw [hbM] at h₂; cases h₂
    exact ((hS.ptoM hM₀ hM).shape hsp).ptrAdd_exists h₁ (by rw [e3]; exact hal)
      (by simpa [Block.isObject, e4] using hob) (by rw [e1]; omega) (by omega) (by rw [e1]; omega)

/-- **The pointer addition is inert** in a memory of the run, when its
second operand, once a value, is `I`'s value. -/
theorem _root_.VerifiedCC.Logic.IAS.PtrH.inert_ptrAdd (hM₀ : S.InM L.target m M₀) (hM : HC q M₀ M) {kO kI : RExpr} (hO : PE ⟨L, a⟩ m S.O kO)
    (htO : TAvoid S.bx kO) (hI : kI.done.isSome → ∃ fp, kI = .val (.int (S.vI L.target)) fp ∧ WAt S.bx fp) :
    Inert L a M (.op (.ptrAdd S.O S.I S.sz S.sub) S.tP [kO, kI]) := by
  have hex : ∀ M₁, ShapeLE M₁ M S.bo → Shape M M₁ → (∀ k ∈ [kO, kI], k.done.isSome) →
      ∃ r' m', Red ⟨L, a⟩ (.op (.ptrAdd S.O S.I S.sz S.sub) S.tP [kO, kI]) M₁ r' m' := by
    intro M₁ hsh hsp hd
    obtain ⟨f₁, hf₁, rfl⟩ := hS.o_done hO (hd kO (by simp))
    obtain ⟨f₂, rfl, hf₂⟩ := hI (hd kI (by simp))
    have hc := not_conflict_avoid hf₁ (fun t ht => htO t (by simpa [RExpr.touched] using ht)) hf₂
    obtain ⟨r, hr⟩ := hS.ptrAdd_exists hM₀ hM hsh hsp
    exact ⟨_, _, .ptrAdd (noConflict_pair hc.1 hc.2) hr⟩
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by intro _ _ _ he hagg; cases he; simp [AggNodeIn] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu with
      | placed hrm hs hn => exact hn (hex _ (shapeLE_revealMore hrm _) (Shape.revealMore hrm) hs.1)
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
      | earlyRead hl => simp [compoundLhs] at hl
      | earlyVolObj hl => simp [compoundLhs] at hl
    slice := fun hs => hex _ (.of_eq rfl) (Shape.refl _) hs.1 }

/-- **The pointer addition's step**, its operands evaluated: the block
pointer at `S.off`, which may be one past the block, in the form's memory with `q`'s class committed
(by a positive displacement; otherwise the commit changes nothing, and
the addition moves `q`'s normal form, the block pointer at `o0`). -/
theorem _root_.VerifiedCC.Logic.IAS.PtrH.red_ptrAdd (hM₀ : S.InM L.target m M₀) (hM : HC q M₀ M) {kO kI : RExpr} (hO : PE ⟨L, a⟩ m S.O kO)
    {fp : Footprint} (hf : WAt S.bx fp) (hkI : kI = .val (.int (S.vI L.target)) fp) {r' : RExpr} {M' : Mem}
    (hred : Red ⟨L, a⟩ (.op (.ptrAdd S.O S.I S.sz S.sub) S.tP [kO, kI]) M r' M') :
    M' = M₀.commit q true ∧ ∃ fp', r' = .val (.ptr S.q) fp' ∧ WAt S.bx fp' := by
  subst hkI
  obtain ⟨blk, hb, hal, -, -, hoff⟩ := hS.blk
  have hbM : M.blocks S.bo = some blk := (hS.blkM hM₀ hM).trans hb
  have hadd := hS.add
  have hkk : S.kk L.target = (if S.sub then -S.vI L.target else S.vI L.target) * S.sz := rfl
  have hoff' : ((S.o0 : Int) + S.kk L.target).toNat = S.off := by omega
  cases hred
  case ptrAdd =>
    obtain ⟨hq', hf₁⟩ := hO.ptr_inv
    rw [hS.ptr] at hq'; cases hq'
    have hpa := ‹M.PtrAdd _ _ _›
    rcases hS.fix with hk | ⟨hc, hn⟩
    · have hz : S.kk L.target ≠ 0 := by omega
      obtain ⟨⟨rfl⟩ | ⟨hz', -⟩, -⟩ := (hS.ptoM hM₀ hM).ptrAdd hbM hal (by omega) (by omega) hpa
      · refine ⟨?_, _, by rw [hoff'], wat_append (wat_reads hf₁) hf⟩
        simp only [Mem.commitAdd, hz, ite_false, decide_eq_true hk]
        exact hM.commit_same
      · exact absurd hz' hz
    · have hcM := commit_true_heapFrame (hS.frame hM₀ hM) hc
      rw [norm_heapFrame (hS.frame hM₀ hM) hc, hn] at hpa
      have := ptrAdd_blk_inv hpa
      subst this
      refine ⟨?_, _, by rw [hoff'], wat_append (wat_reads hf₁) hf⟩
      have hM' : M.commitAdd q (S.kk L.target) = M := by
        unfold Mem.commitAdd; split
        · rfl
        · exact commit_any_of_true hcM _
      rw [hM', ← hM.commit_same, hcM]
  case pendLift i _ _ _ hk =>
    match i, hk with
    | 0, hk => simp at hk; subst hk; exact hO.not_pend.elim
    | 1, hk => simp at hk
  all_goals simp_all [storeLhs, compoundLhs, vmStride]


/-! #### `I`, in a memory of the run -/

variable (hS : S.PtrH L a m q)
include hS

theorem _root_.VerifiedCC.Logic.IF.inertH (hM : HC q m M) {k r₀ x k' : RExpr} (h : IF L a m S k) (hp : Plug k r₀ x k') :
    Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hl =>
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · exact (hS.incM hM).inert_node (hl.agree (hS.agLv hM))
    · exact hl.inert_agree (hS.agLv hM) hp'
  | pend =>
    cases hp with
    | here => exact (hS.incM hM).inert_pend
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val

theorem _root_.VerifiedCC.Logic.IF.inertRetH (hM : HC q m M) {k r₀ x k' : RExpr} (h : IF L a m S k) (hp : PlugRet k r₀ x k') :
    Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hl =>
    rcases plugRet_single hp with rfl | ⟨_, hp'⟩
    · exact (hS.incM hM).inert_node (hl.agree (hS.agLv hM))
    · exact hl.inertRet_agree (hS.agLv hM) hp'
  | pend =>
    cases hp with
    | here => exact (hS.incM hM).inert_pend
    | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val

/-- **The steps of `I`** in a memory of the run (`IF.step`). -/
theorem _root_.VerifiedCC.Logic.IF.stepH (hM : HC q m M) {k r₀ x k' : RExpr} {M' : Mem} (h : IF L a m S k) (hp : Plug k r₀ x k')
    (hred : Red ⟨L, a⟩ r₀ M x M') :
    (M' = M ∧ IF L a m S k' ∧ incW S.lv k' < incW S.lv k) ∨
      (∃ fp, k' = .val (.int (S.vI L.target)) fp ∧ WAt S.bx fp ∧ M' = storeMem M S.bx S.n (S.wI L.target)) := by
  have hi := hS.incM hM
  have hag := hS.agLv hM
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      have hl : Good ⟨L, a⟩ m S.lv := by
        obtain ⟨rr, t, l, he, hb, -⟩ := hS.inc.var
        rw [he]; exact .inr (.inl ⟨rr, t, l, rfl, by simp [hb]⟩)
      exact .inl ⟨rfl, .node (.src hl), by simp [incW, Wl, W]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node kk hl =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨kk', hp'', rfl⟩
    · rcases hi.red_node_wat (hl.agree hag) hred with ⟨fp, hf, rfl, rfl⟩ | ⟨fp, hf, rfl, rfl⟩
      · exact .inr ⟨fp, rfl, hf, rfl⟩
      · exact .inl ⟨rfl, .pend hf, by simp [incW]⟩
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp'' (hl.agree hag)
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp'' hw
      exact .inl ⟨rfl, .node ((back hx).agree fun e₁ hs => (hag e₁ hs).symm), by simp [incW, Wl]; omega⟩
  | @pend fp hf =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hi.red_pend hred
      exact .inr ⟨fp, rfl, hf, rfl⟩
    | pend hp'' => obtain ⟨rfl, -⟩ := plug_val hp''; cases hred

theorem _root_.VerifiedCC.Logic.IF.existsH (hM : HC q m M) {k : RExpr} (h : IF L a m S k) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  have hi := hS.incM hM
  obtain ⟨blk, hb, hok⟩ := cellAt_of_cellVal hi.cell
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node kk hl =>
    have hl' := hl.agree (hS.agLv hM)
    cases hdl : kk.done with
    | none =>
      obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl' hdl
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, he₀.not_builtin⟩
    | some _ =>
      obtain ⟨r', m'', hred⟩ := hi.red_exists (pre := S.pre) (fe := S.fe) (ty := S.tyI) hl' (by simp [hdl]) hi.cell
      exact ⟨_, _, _, _, .here, hred, rfl⟩
  | pend => exact ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb) hok.2.1, rfl⟩

end

/-! #### `O + I`, `*(O + I)`, in a memory of the run -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : IAS} {q : Ptr} {M₀ M : Mem}
variable (hS : S.PtrH L a m q)
include hS

theorem _root_.VerifiedCC.Logic.PV.inertH (hM₀ : S.InM L.target m M₀) (hM : HC q M₀ M) {k r₀ x k' : RExpr}
    (h : PV L a m S k) (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | node hO ht hf =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact hS.inert_ptrAdd hM₀ hM hO ht (fun _ => ⟨_, rfl, hf⟩)
    · exact hO.inert_agree (hS.agOM hM₀ hM) hp'
    · obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
  | val => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val

theorem _root_.VerifiedCC.Logic.PV.inertRetH (hM₀ : S.InM L.target m M₀) (hM : HC q M₀ M) {k r₀ x k' : RExpr}
    (h : PV L a m S k) (hp : PlugRet k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | node hO ht hf =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact hS.inert_ptrAdd hM₀ hM hO ht (fun _ => ⟨_, rfl, hf⟩)
    · exact hO.inertRet_agree (hS.agOM hM₀ hM) hp'
    · obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
  | val => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val

theorem _root_.VerifiedCC.Logic.PV.stepH (hM₀ : S.InM L.target m M₀) (hM : HC q M₀ M) {k r₀ x k' : RExpr}
    {M' : Mem} (h : PV L a m S k) (hp : Plug k r₀ x k') (hred : Red ⟨L, a⟩ r₀ M x M') :
    HC q M₀ M' ∧ PV L a m S k' ∧ pW S.O S.lv k' < pW S.O S.lv k ∧ (preA k' = false → M' = M₀.commit q true) := by
  cases h with
  | node hO ht hf =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kO', hp', rfl⟩ | ⟨_, hp', rfl⟩
    · obtain ⟨hM', fp', rfl, hf'⟩ := hS.red_ptrAdd hM₀ hM hO hf rfl hred
      exact ⟨.inr hM', .val hf', by simp [pW], fun _ => hM'⟩
    · obtain ⟨rfl, hO', ht', hw⟩ := hO.step_agree (hS.agOM hM₀ hM) hS.avO ht hp' hred
      exact ⟨hM, .node hO' ht' hf, by simp [pW, incW]; omega, fun h => by simp [preA] at h⟩
    · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | val => obtain ⟨rfl, -⟩ := plug_val hp; cases hred

theorem _root_.VerifiedCC.Logic.PV.existsH (hM₀ : S.InM L.target m M₀) (hM : HC q M₀ M) {k : RExpr}
    (h : PV L a m S k) (hd : k.done = none) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  obtain ⟨kO, fp, rfl, hO, ht, hf⟩ := h.not_done_node hd
  have hO' := hO.agree (hS.agOM hM₀ hM)
  cases hdO : kO.done with
  | none =>
    obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hO' hdO
    exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, he₀.not_builtin⟩
  | some _ =>
    obtain ⟨r', M', hred⟩ := (hS.inert_ptrAdd hM₀ hM hO ht (fun _ => ⟨_, rfl, hf⟩)).slice
      ⟨by intro k hk; simp at hk; rcases hk with rfl | rfl; · rw [hdO]; rfl
          · rfl, by simp [NodeInSlice]⟩
    exact ⟨_, _, _, _, .here, hred, rfl⟩

theorem _root_.VerifiedCC.Logic.PF.inertH {k r₀ x k' : RExpr} (h : PF L a m S k M₀) (hM : HC q M₀ M)
    (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hO ht hI =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact hS.inert_ptrAdd (.inl rfl) hM hO ht (fun hd => by rw [hI.not_done] at hd; cases hd)
    · exact hO.inert_agree (hS.agOM (.inl rfl) hM) hp'
    · exact hI.inertH hS hM hp'
  | vd hv => exact hv.inertH hS (.inr rfl) hM hp
  | vp hv =>
    cases hp with
    | here => exact (hS.incM hM).inert_pend
    | pend hp' => exact hv.inertH hS (.inl rfl) hM hp'

theorem _root_.VerifiedCC.Logic.PF.inertRetH {k r₀ x k' : RExpr} (h : PF L a m S k M₀) (hM : HC q M₀ M)
    (hp : PlugRet k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hO ht hI =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact hS.inert_ptrAdd (.inl rfl) hM hO ht (fun hd => by rw [hI.not_done] at hd; cases hd)
    · exact hO.inertRet_agree (hS.agOM (.inl rfl) hM) hp'
    · exact hI.inertRetH hS hM hp'
  | vd hv => exact hv.inertRetH hS (.inr rfl) hM hp
  | vp hv =>
    cases hp with
    | here => exact (hS.incM hM).inert_pend
    | pend hp' => exact hv.inertRetH hS (.inl rfl) hM hp'

theorem _root_.VerifiedCC.Logic.PF.stepH {k r₀ x k' : RExpr} {M' : Mem} (h : PF L a m S k M₀) (hM : HC q M₀ M)
    (hP : preA k = false → M = M₀.commit q true) (hp : Plug k r₀ x k') (hred : Red ⟨L, a⟩ r₀ M x M') :
    ∃ M₀', PF L a m S k' M₀' ∧ HC q M₀' M' ∧ pW S.O S.lv k' < pW S.O S.lv k ∧
      (preA k' = false → M' = M₀'.commit q true) := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨_, .node (.src (good_of_ptrVal hS.ptr)) TAvoid.src .src, hM, by simp [pW, W, incW] <;> omega, fun h => by simp [preA] at h⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node kO kI hO ht hI =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kO', hp', rfl⟩ | ⟨kI', hp', rfl⟩
    · cases hred
      case pendLift i _ _ _ hk =>
        match i, hk with
        | 0, hk => simp at hk; subst hk; exact hO.not_pend.elim
        | 1, hk =>
          simp at hk; subst hk
          obtain ⟨rfl, fp, rfl, hf⟩ := hI.not_pendLift rfl
          exact ⟨_, by simpa using PF.vp (.node hO ht hf), hM, by simp [pW, incW], fun h => by simp [preA] at h⟩
      all_goals first
        | (simp_all [storeLhs, compoundLhs, vmStride]; done)
        | (cases hI; done)
        | skip
    · obtain ⟨rfl, hO', ht', hw⟩ := hO.step_agree (hS.agOM (.inl rfl) hM) hS.avO ht hp' hred
      exact ⟨_, .node hO' ht' hI, hM, by simp [pW]; omega, fun h => by simp [preA] at h⟩
    · rcases hI.stepH hS hM hp' hred with ⟨rfl, hI', hw⟩ | ⟨fp, rfl, hf, rfl⟩
      · exact ⟨_, .node hO ht hI', hM, by simp [pW]; omega, fun h => by simp [preA] at h⟩
      · refine ⟨_, .vd (.node hO ht hf), hM.store _ _ _, ?_, fun h => by simp [preA] at h⟩
        cases hI <;> simp [pW, incW]
  | vd hv =>
    obtain ⟨hM', hv', hw, hP'⟩ := hv.stepH hS (.inr rfl) hM hp hred
    exact ⟨_, .vd hv', hM', hw, hP'⟩
  | vp hv =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := (hS.incM hM).red_pend hred
      exact ⟨_, .vd hv, hM.store _ _ _, by simp [pW], fun h => commit_store (hP (by simpa [preA] using h)) _ _ _⟩
    | pend hp' =>
      obtain ⟨hM', hv', hw, hP'⟩ := hv.stepH hS (.inl rfl) hM hp' hred
      exact ⟨_, .vp hv', hM', by simp [pW]; omega, fun h => hP' (by simpa [preA] using h)⟩

theorem _root_.VerifiedCC.Logic.PF.existsH {k : RExpr} (h : PF L a m S k M₀) (hM : HC q M₀ M) (hd : k.done = none) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node kO kI hO ht hI =>
    cases hdO : kO.done with
    | none =>
      obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red (hO.agree (hS.agOM (.inl rfl) hM)) hdO
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, he₀.not_builtin⟩
    | some _ =>
      obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := hI.existsH hS hM
      exact ⟨_, _, _, _, .kid (i := 1) rfl hp, hred, hb⟩
  | vd hv => exact hv.existsH hS (.inr rfl) hM hd
  | vp hv =>
    obtain ⟨blk, hb, hok⟩ := cellAt_of_cellVal (hS.incM hM).cell
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb) hok.2.1, rfl⟩

theorem _root_.VerifiedCC.Logic.LV.inertH (hM₀ : S.InM L.target m M₀) (hM : HC q M₀ M) {k r₀ x k' : RExpr}
    (h : LV L a m S k) (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | node hv =>
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · exact inert_derefQ fun hd => (hv.done_q hd).imp fun _ h => h.1
    · exact hv.inertH hS hM₀ hM hp'
  | loc => obtain ⟨rfl, -⟩ := plug_loc hp; exact inert_loc

theorem _root_.VerifiedCC.Logic.LV.inertRetH (hM₀ : S.InM L.target m M₀) (hM : HC q M₀ M) {k r₀ x k' : RExpr}
    (h : LV L a m S k) (hp : PlugRet k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | node hv =>
    rcases plugRet_single hp with rfl | ⟨_, hp'⟩
    · exact inert_derefQ fun hd => (hv.done_q hd).imp fun _ h => h.1
    · exact hv.inertRetH hS hM₀ hM hp'
  | loc => obtain ⟨rfl, -⟩ := plugRet_loc hp; exact inert_loc

theorem _root_.VerifiedCC.Logic.LV.stepH (hM₀ : S.InM L.target m M₀) (hM : HC q M₀ M) {k r₀ x k' : RExpr}
    {M' : Mem} (h : LV L a m S k) (hP : preA k = false → M = M₀.commit q true) (hp : Plug k r₀ x k')
    (hred : Red ⟨L, a⟩ r₀ M x M') :
    HC q M₀ M' ∧ LV L a m S k' ∧ dW S.O S.lv k' < dW S.O S.lv k ∧ (preA k' = false → M' = M₀.commit q true) := by
  cases h with
  | node hv =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₁, hp', rfl⟩
    · obtain ⟨rfl, fp, rfl, rfl, hf⟩ := red_derefQ (fun _ _ => hv.not_pend) (hv.done_q) hred
      exact ⟨hM, .loc hf, by simp [dW], fun _ => hP (by simp [preA])⟩
    · obtain ⟨hM', hv', hw, hP'⟩ := hv.stepH hS hM₀ hM hp' hred
      exact ⟨hM', .node hv', by simp [dW]; omega, fun h => hP' (by simpa [preA] using h)⟩
  | loc => obtain ⟨rfl, -⟩ := plug_loc hp; cases hred

theorem _root_.VerifiedCC.Logic.LV.existsH (hM₀ : S.InM L.target m M₀) (hM : HC q M₀ M) {k : RExpr}
    (h : LV L a m S k) (hd : k.done = none) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  cases h with
  | @node k₁ hv =>
    cases hd₁ : k₁.done with
    | none =>
      obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := hv.existsH hS hM₀ hM hd₁
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
    | some _ =>
      obtain ⟨fp, rfl, -⟩ := hv.done_q (by simp [hd₁])
      exact ⟨_, _, _, _, .here, .deref, rfl⟩
  | loc => simp [RExpr.done] at hd

theorem _root_.VerifiedCC.Logic.DF.inertH {k r₀ x k' : RExpr} (h : DF L a m S k M₀) (hM : HC q M₀ M)
    (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hk =>
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · exact inert_derefQ fun hd => (hk.done_q hd).imp fun _ h => h.1
    · exact hk.inertH hS hM hp'
  | vd hv => exact hv.inertH hS (.inr rfl) hM hp
  | vp hv =>
    cases hp with
    | here => exact (hS.incM hM).inert_pend
    | pend hp' => exact hv.inertH hS (.inl rfl) hM hp'

theorem _root_.VerifiedCC.Logic.DF.inertRetH {k r₀ x k' : RExpr} (h : DF L a m S k M₀) (hM : HC q M₀ M)
    (hp : PlugRet k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hk =>
    rcases plugRet_single hp with rfl | ⟨_, hp'⟩
    · exact inert_derefQ fun hd => (hk.done_q hd).imp fun _ h => h.1
    · exact hk.inertRetH hS hM hp'
  | vd hv => exact hv.inertRetH hS (.inr rfl) hM hp
  | vp hv =>
    cases hp with
    | here => exact (hS.incM hM).inert_pend
    | pend hp' => exact hv.inertRetH hS (.inl rfl) hM hp'

theorem _root_.VerifiedCC.Logic.DF.stepH {k r₀ x k' : RExpr} {M' : Mem} (h : DF L a m S k M₀) (hM : HC q M₀ M)
    (hP : preA k = false → M = M₀.commit q true) (hp : Plug k r₀ x k') (hred : Red ⟨L, a⟩ r₀ M x M') :
    ∃ M₀', DF L a m S k' M₀' ∧ HC q M₀' M' ∧ dW S.O S.lv k' < dW S.O S.lv k ∧
      (preA k' = false → M' = M₀'.commit q true) := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨_, .node .src, hM, by simp [dW, pW], fun h => by simp [preA] at h⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node k₁ _ hk =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₂, hp', rfl⟩
    · by_cases hpe : ∃ st e, k₁ = .pend st e
      · obtain ⟨st, e, rfl⟩ := hpe
        cases hk with
        | vp hv =>
          cases hred
          case pendLift i _ _ _ hk' =>
            match i, hk' with
            | 0, hk' =>
              simp at hk'; obtain ⟨rfl, rfl⟩ := hk'
              exact ⟨_, by simpa using DF.vp (.node hv), hM, by simp [dW, pW]; omega,
                fun h => hP (by simpa [preA] using h)⟩
          all_goals simp_all [storeLhs, compoundLhs, vmStride]
        | vd hv => exact (hv.not_pend rfl).elim
      · obtain ⟨rfl, fp, rfl, rfl, hf⟩ := red_derefQ (fun st e he => hpe ⟨st, e, he⟩)
          (fun hd => (hk.done_q hd).imp fun _ h => ⟨h.1, h.2.1⟩) hred
        obtain ⟨-, -, -, rfl⟩ := hk.done_q rfl
        exact ⟨_, .vd (.loc hf), hM, by simp [dW], fun _ => hP (by simp [preA])⟩
    · obtain ⟨M₀', hk', hM', hw, hP'⟩ := hk.stepH hS hM (fun h => hP (by simpa [preA] using h)) hp' hred
      exact ⟨_, .node hk', hM', by simp [dW]; omega, fun h => hP' (by simpa [preA] using h)⟩
  | vd hv =>
    obtain ⟨hM', hv', hw, hP'⟩ := hv.stepH hS (.inr rfl) hM hP hp hred
    exact ⟨_, .vd hv', hM', hw, hP'⟩
  | vp hv =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := (hS.incM hM).red_pend hred
      exact ⟨_, .vd hv, hM.store _ _ _, by simp [dW], fun h => commit_store (hP (by simpa [preA] using h)) _ _ _⟩
    | pend hp' =>
      obtain ⟨hM', hv', hw, hP'⟩ := hv.stepH hS (.inl rfl) hM (fun h => hP (by simpa [preA] using h)) hp' hred
      exact ⟨_, .vp hv', hM', by simp [dW]; omega, fun h => hP' (by simpa [preA] using h)⟩

theorem _root_.VerifiedCC.Logic.DF.existsH {k : RExpr} (h : DF L a m S k M₀) (hM : HC q M₀ M) (hd : k.done = none) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node k₁ _ hk =>
    cases hd₁ : k₁.done with
    | none =>
      obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := hk.existsH hS hM hd₁
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
    | some _ =>
      obtain ⟨fp, rfl, -⟩ := hk.done_q (by simp [hd₁])
      exact ⟨_, _, _, _, .here, .deref, rfl⟩
  | vd hv => exact hv.existsH hS (.inr rfl) hM hd
  | vp hv =>
    obtain ⟨blk, hb, hok⟩ := cellAt_of_cellVal (hS.incM hM).cell
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb) hok.2.1, rfl⟩

end

/-! #### The read and the comparison, in a memory of the run -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : IAS} {D : LdC} {n : Nat} {sg : Bool} {al : Nat} {c : Int}
  {kC kA : IntKind}

/-- **The read is inert** (`inert_loadQ`, from the two facts of
`IAS.PtrOK` it uses). -/
theorem inert_loadQH (hne : S.bo ≠ S.bx) (hvf : volFree ⟨L, a⟩ S.Lx = true) (hD : D.OK L a m S n sg al c kC kA) {M : Mem}
    (hc : cellValAt M S.bo S.off n sg al = some c) {k : RExpr}
    (hk : k.done.isSome → ∃ fp, k = .loc S.q fp ∧ WAt S.bx fp)
    (hkb : ∀ x c i t ks, k ≠ .op (.bitField x c i) t ks) :
    Inert L a M (.op (D.nL S) D.tC [k]) := by
  have hvl := hD.vol
  have htl := hD.tL
  have hex : ∀ M₁, cellValAt M₁ S.bo S.off n sg al = some c → (∀ k' ∈ [k], k'.done.isSome) →
      ∃ r' m', Red ⟨L, a⟩ (.op (D.nL S) D.tC [k]) M₁ r' m' := by
    intro M₁ hc₁ hd
    obtain ⟨fp, rfl, hf⟩ := hk (hd k (by simp))
    exact ⟨_, _, .load hD.vol hD.acc (loadV_cellAt hc₁) (not_writeClash_wat hf hne)⟩
  have hrv : ∀ {M₁}, Mem.RevealMore M M₁ → cellValAt M₁ S.bo S.off n sg al = some c := fun hrm => by
    exact cellValAt_le (shapeLE_revealMore hrm _) hc
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv <;> simp_all [Ast.Expr.ty]
    notVolRedex := by cases k <;> simp [VolRedex, Ast.Expr.ty, hD.vol]
    notAtomic := by intro _ _ _ _ _ h; cases h <;> simp_all [Ast.Expr.ty]
    notAtomicVol := by intro _ _ _ _ _ h; cases h <;> simp_all [Ast.Expr.ty]
    notAtomicRedex := by cases k <;> simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h <;> simp_all [Ast.Expr.ty]
    notAgg := by intro _ _ _ he hagg; cases he; simp [AggNodeIn, Ast.Expr.ty, hD.tL] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu with
      | placed hrm hs hn => exact hn (hex _ (hrv hrm) hs.1)
      | picked hrm hrc hpk hs hn =>
        obtain ⟨t, p, c', al', hrt, ha, -, hsz, hres⟩ := hrc
        cases k with
        | loc p' fp =>
          obtain ⟨fp', he, -⟩ := hk rfl; cases he
          simp only [readTarget, Option.some.injEq, Prod.mk.injEq] at hrt
          obtain ⟨rfl, rfl⟩ := hrt
          have hacc := hD.acc
          simp only [Ast.Expr.ty] at ha
          rw [hacc] at ha
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ha)
          obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
          have hc₀ := hrv hrm
          obtain ⟨blk, ints, hblk, hok, -, -⟩ := cellValAt_some hc₀
          cases hpk with
          | mk hb₀ _ _ hex =>
            obtain ⟨i, hi, hu⟩ := hex
            rw [hblk] at hb₀; cases hb₀
            obtain ⟨x', hx'⟩ := cellValAt_byte hc₀ hblk (i := i) (by simp only [Chunk.size] at hsz; omega)
            rw [hx'] at hu; cases hu
        | _ => simp [readTarget] at hrt
      | volObj hacc htv hen hva hres hb hvt hs =>
        cases k with
        | loc p' fp =>
          obtain ⟨fp', he, -⟩ := hk rfl; cases he
          simp only [accessed, Option.some.injEq, Prod.mk.injEq] at hacc
          obtain ⟨rfl, rfl, rfl⟩ := hacc
          obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
          exact not_volTouch (by simpa using namedObj_volFree hvf) (cellValAt_nonvol hc hb) hvt
        | _ => simp [accessed] at hacc
      | volCplxLoad hv => simp [Ast.Expr.ty, hD.vol] at hv
      | nullptrAccess hn => cases k <;> simp [NullptrRedex, Ast.Expr.ty, hD.tL] at hn
      | bitField _ hb _ =>
        cases hb
        exact hkb _ _ _ _ _ rfl
      | volBitField =>
        have hba := ‹bfAccessed _ = some _›
        cases k <;> simp [bfAccessed] at hba
        rename_i nd _ ks
        cases nd <;> first | exact hkb _ _ _ _ _ rfl | simp_all
      | volAgg =>
        have hacc := ‹accessed _ = some _›
        have htc : _ = CType.composite _ := ‹_ = CType.composite _›
        cases k <;> simp [accessed] at hacc
        obtain ⟨-, rfl, -⟩ := hacc
        simp [Ast.Expr.ty, hD.tL] at htc
      | volVa =>
        have hva := ‹_ ∈ vaAccessed _›
        cases k <;> simp [vaAccessed] at hva
      | _ => simp_all
    slice := fun hs => hex _ hc hs.1 }


end

section
variable {L : Linked} {a : Act} {m : Mem} {S : IAS} {D : LdC} {C : IdxCmp} {n : Nat} {sg : Bool} {al : Nat}
  {c : Int} {kC kA : IntKind} {q : Ptr} {M₀ M : Mem}

/-- `R`'s values in a memory of the run are those of `m`. -/
theorem IdxCmp.OK.agMH (hC : C.OK L a m S) (hb : ChoiceBlind ⟨L, a⟩ C.R) (hM₀ : S.InM L.target m M₀)
    (hM : HC q M₀ M) : ∀ e₀, Sub e₀ C.R → ValsAgree ⟨L, a⟩ M m e₀ :=
  hM.agree hb (hC.agM hM₀)

variable (hS : S.PtrH L a m q) (hD : D.OK L a m S n sg al c kC kA)
include hS hD

theorem _root_.VerifiedCC.Logic.LF0.inertH (hM : HC q m M) {k r₀ x k' : RExpr} (h : LF0 L a m S D c k)
    (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | node hv =>
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · exact inert_loadQH hS.ne hS.vol hD (IAS.PtrH.cellM hD (.inl rfl) hM) hv.done_q hv.not_bitField
    · exact hv.inertH hS (.inl rfl) hM hp'
  | val => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val

theorem _root_.VerifiedCC.Logic.LF0.inertRetH (hM : HC q m M) {k r₀ x k' : RExpr} (h : LF0 L a m S D c k)
    (hp : PlugRet k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | node hv =>
    rcases plugRet_single hp with rfl | ⟨_, hp'⟩
    · exact inert_loadQH hS.ne hS.vol hD (IAS.PtrH.cellM hD (.inl rfl) hM) hv.done_q hv.not_bitField
    · exact hv.inertRetH hS (.inl rfl) hM hp'
  | val => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val

theorem _root_.VerifiedCC.Logic.LF0.stepH (hM : HC q m M) {k r₀ x k' : RExpr} {M' : Mem} (h : LF0 L a m S D c k)
    (hP : preA k = false → M = m.commit q true) (hp : Plug k r₀ x k') (hred : Red ⟨L, a⟩ r₀ M x M') :
    HC q m M' ∧ LF0 L a m S D c k' ∧ lW S.O S.lv k' < lW S.O S.lv k ∧ (preA k' = false → M' = m.commit q true) := by
  cases h with
  | node hv =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨_, hp', rfl⟩
    · obtain ⟨rfl, fp, rfl, rfl, hf⟩ := red_loadQ hD (IAS.PtrH.cellM hD (.inl rfl) hM) (fun _ _ => hv.not_pend)
        hv.done_q hv.not_bitField hred
      exact ⟨hM, .val (wat_touch hf), by simp [lW], fun _ => hP (by simp [preA])⟩
    · obtain ⟨hM', hv', hw, hP'⟩ := hv.stepH hS (.inl rfl) hM (fun h => hP (by simpa [preA] using h)) hp' hred
      exact ⟨hM', .node hv', by simp [lW]; omega, fun h => hP' (by simpa [preA] using h)⟩
  | val => obtain ⟨rfl, -⟩ := plug_val hp; cases hred

theorem _root_.VerifiedCC.Logic.LF0.existsH (hM : HC q m M) {k : RExpr} (h : LF0 L a m S D c k)
    (hd : k.done = none) : ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  cases h with
  | @node k₁ hv =>
    cases hd₁ : k₁.done with
    | none =>
      obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := hv.existsH hS (.inl rfl) hM hd₁
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
    | some _ =>
      obtain ⟨fp, rfl, hf⟩ := hv.done_q (by simp [hd₁])
      exact ⟨_, _, _, _, .here,
        .load hD.vol hD.acc (loadV_cellAt (IAS.PtrH.cellM hD (.inl rfl) hM)) (not_writeClash_wat hf hS.ne), rfl⟩
  | val => simp [RExpr.done] at hd

theorem _root_.VerifiedCC.Logic.LF.inertH {k r₀ x k' : RExpr} (h : LF L a m S D c k M₀) (hM : HC q M₀ M)
    (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hd =>
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · exact inert_loadQH hS.ne hS.vol hD (IAS.PtrH.cellM hD hd.inM hM)
        (fun h => (hd.done_q h).imp fun _ h => ⟨h.1, h.2.1⟩) hd.not_bitField
    · exact hd.inertH hS hM hp'
  | vd => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val
  | vp hk =>
    cases hp with
    | here => exact (hS.incM hM).inert_pend
    | pend hp' => exact hk.inertH hS hD hM hp'

theorem _root_.VerifiedCC.Logic.LF.inertRetH {k r₀ x k' : RExpr} (h : LF L a m S D c k M₀) (hM : HC q M₀ M)
    (hp : PlugRet k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hd =>
    rcases plugRet_single hp with rfl | ⟨_, hp'⟩
    · exact inert_loadQH hS.ne hS.vol hD (IAS.PtrH.cellM hD hd.inM hM)
        (fun h => (hd.done_q h).imp fun _ h => ⟨h.1, h.2.1⟩) hd.not_bitField
    · exact hd.inertRetH hS hM hp'
  | vd => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val
  | vp hk =>
    cases hp with
    | here => exact (hS.incM hM).inert_pend
    | pend hp' => exact hk.inertRetH hS hD hM hp'

theorem _root_.VerifiedCC.Logic.LF.stepH {k r₀ x k' : RExpr} {M' : Mem} (h : LF L a m S D c k M₀) (hM : HC q M₀ M)
    (hP : preA k = false → M = M₀.commit q true) (hp : Plug k r₀ x k') (hred : Red ⟨L, a⟩ r₀ M x M') :
    ∃ M₀', LF L a m S D c k' M₀' ∧ HC q M₀' M' ∧ lW S.O S.lv k' < lW S.O S.lv k ∧
      (preA k' = false → M' = M₀'.commit q true) := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨_, .node .src, hM, by simp [lW, dW], fun h => by simp [preA] at h⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node kd _ hd =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨_, hp', rfl⟩
    · by_cases hpe : ∃ st e, kd = .pend st e
      · obtain ⟨st, e, rfl⟩ := hpe
        cases hd with
        | vp hv =>
          cases hred
          case pendLift i _ _ _ hk' =>
            match i, hk' with
            | 0, hk' =>
              simp at hk'; obtain ⟨rfl, rfl⟩ := hk'
              exact ⟨_, by simpa using LF.vp (.node hv), hM, by simp [lW, dW]; omega,
                fun h => hP (by simpa [preA] using h)⟩
          all_goals simp_all [storeLhs, compoundLhs, vmStride]
        | vd hv => exact (hv.not_pend rfl).elim
      · obtain ⟨rfl, fp, rfl, rfl, hf⟩ := red_loadQ hD (IAS.PtrH.cellM hD hd.inM hM) (fun st e he => hpe ⟨st, e, he⟩)
          (fun h => (hd.done_q h).imp fun _ h => ⟨h.1, h.2.1⟩) hd.not_bitField hred
        obtain ⟨-, -, -, rfl⟩ := hd.done_q rfl
        exact ⟨_, .vd (wat_touch hf), hM, by simp [lW], fun _ => hP (by simp [preA])⟩
    · obtain ⟨M₀', hd', hM', hw, hP'⟩ := hd.stepH hS hM (fun h => hP (by simpa [preA] using h)) hp' hred
      exact ⟨_, .node hd', hM', by simp [lW]; omega, fun h => hP' (by simpa [preA] using h)⟩
  | vd => obtain ⟨rfl, -⟩ := plug_val hp; cases hred
  | vp hk =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := (hS.incM hM).red_pend hred
      exact ⟨_, hk.lift, hM.store _ _ _, by cases hk <;> simp [lW],
        fun h => commit_store (hP (by simpa [preA] using h)) _ _ _⟩
    | pend hp' =>
      obtain ⟨hM', hk', hw, hP'⟩ := hk.stepH hS hD hM (fun h => hP (by simpa [preA] using h)) hp' hred
      exact ⟨_, .vp hk', hM', by simp [lW]; omega, fun h => hP' (by simpa [preA] using h)⟩

theorem _root_.VerifiedCC.Logic.LF.existsH {k : RExpr} (h : LF L a m S D c k M₀) (hM : HC q M₀ M)
    (hd : k.done = none) : ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node k₁ _ hd' =>
    cases hd₁ : k₁.done with
    | none =>
      obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := hd'.existsH hS hM hd₁
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
    | some _ =>
      obtain ⟨fp, rfl, hf, -⟩ := hd'.done_q (by simp [hd₁])
      exact ⟨_, _, _, _, .here,
        .load hD.vol hD.acc (loadV_cellAt (IAS.PtrH.cellM hD hd'.inM hM)) (not_writeClash_wat hf hS.ne), rfl⟩
  | vd => simp [RExpr.done] at hd
  | vp =>
    obtain ⟨blk, hb, hok⟩ := cellAt_of_cellVal (hS.incM hM).cell
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb) hok.2.1, rfl⟩

variable (hC : C.OK L a m S) (hCb : ChoiceBlind ⟨L, a⟩ C.R)
include hC hCb

theorem XC.inertH {k r₀ x k' : RExpr} (h : XC L a m S D C c k M₀) (hM : HC q M₀ M) (hp : Plug k r₀ x k') :
    Inert L a M r₀ := by
  have hag := hC.agMH hCb h.inM hM
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hA hR ha =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact inert_nodeX hC hA.vals hA.wat hR ha
    · exact hA.inertH hS hD hM hp'
    · exact hR.inert_agree hag hp'
  | lift hA hR ha =>
    cases hp with
    | here => exact (hS.incM hM).inert_pend
    | pend hp =>
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact inert_nodeX hC hA.vals hA.wat hR ha
      · exact hA.inertH hS hD hM hp'
      · exact hR.inert_agree hag hp'
  | pval =>
    cases hp with
    | here => exact (hS.incM hM).inert_pend
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
  | done => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val

theorem XC.inertRetH {k r₀ x k' : RExpr} (h : XC L a m S D C c k M₀) (hM : HC q M₀ M) (hp : PlugRet k r₀ x k') :
    Inert L a M r₀ := by
  have hag := hC.agMH hCb h.inM hM
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hA hR ha =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact inert_nodeX hC hA.vals hA.wat hR ha
    · exact hA.inertRetH hS hD hM hp'
    · exact hR.inertRet_agree hag hp'
  | lift hA hR ha =>
    cases hp with
    | here => exact (hS.incM hM).inert_pend
    | pend hp =>
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact inert_nodeX hC hA.vals hA.wat hR ha
      · exact hA.inertRetH hS hD hM hp'
      · exact hR.inertRet_agree hag hp'
  | pval =>
    cases hp with
    | here => exact (hS.incM hM).inert_pend
    | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
  | done => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val

/-- **The steps of `*(O + I) op R`** in a memory of the run (`XC.step`). -/
theorem XC.stepH {k r₀ x k' : RExpr} {M' : Mem} (h : XC L a m S D C c k M₀) (hM : HC q M₀ M)
    (hP : preA k = false → M = M₀.commit q true) (hp : Plug k r₀ x k') (hred : Red ⟨L, a⟩ r₀ M x M') :
    ∃ M₀', XC L a m S D C c k' M₀' ∧ HC q M₀' M' ∧ xcW S.O S.lv C.R k' < xcW S.O S.lv C.R k ∧
      (preA k' = false → M' = M₀'.commit q true) := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨_, .node .src (.src hC.good) TAvoid.src, hM, by simp [xcW, lW, W], fun h => by simp [preA] at h⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node kA kR M₁ hA hR htR =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kA', hp', rfl⟩ | ⟨kR', hp', rfl⟩
    · cases hdA : kA.done with
      | none =>
        obtain ⟨st, e', rfl, rfl, rfl⟩ :=
          red_cmpNode hC.kc hdA (fun _ _ he => by subst he; exact hR.not_pend) hred
        cases hA with
        | vp hk => exact ⟨_, .lift hk hR htR, hM, by simp [xcW, lW]; omega, fun h => hP (by simpa [preA] using h)⟩
      | some fA =>
        cases kA with
        | val v fp =>
          obtain ⟨rfl, rfl⟩ := hA.done rfl
          obtain ⟨rfl, y, fR, rfl, rfl⟩ :=
            red_cmpV hC.kc (fun _ _ he => by subst he; exact hR.not_pend) hred
          obtain ⟨he, -⟩ := hC.r_done hR rfl
          cases he
          exact ⟨_, .done, hM, by simp [xcW], fun _ => hP (by simp [preA])⟩
        | _ => cases hA <;> simp [RExpr.done] at hdA
    · obtain ⟨M₀', hA', hM', hw, hP'⟩ := hA.stepH hS hD hM (fun h => hP (by simpa [preA] using h)) hp' hred
      exact ⟨_, .node hA' hR htR, hM', by simp [xcW]; omega, fun h => hP' (by simpa [preA] using h)⟩
    · obtain ⟨rfl, hR', htR', hw⟩ := hR.step_agree (hC.agMH hCb hA.inM hM) hC.avR htR hp' hred
      exact ⟨_, .node hA hR' htR', hM, by simp [xcW]; omega, fun h => hP (by simpa [preA] using h)⟩
  | @lift kA kR hA hR htR =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := (hS.incM hM).red_pend hred
      exact ⟨_, .node hA.lift hR htR, hM.store _ _ _, by simp [xcW],
        fun h => commit_store (hP (by simpa [preA] using h)) _ _ _⟩
    | pend hp =>
      rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kA', hp', rfl⟩ | ⟨kR', hp', rfl⟩
      · cases hdA : kA.done with
        | none =>
          obtain ⟨st, e', rfl, -, -⟩ :=
            red_cmpNode hC.kc hdA (fun _ _ he => by subst he; exact hR.not_pend) hred
          exact (hA.not_pend rfl).elim
        | some fA =>
          cases kA with
          | val v fp =>
            obtain ⟨rfl⟩ := hA.done rfl
            obtain ⟨rfl, y, fR, rfl, rfl⟩ :=
              red_cmpV hC.kc (fun _ _ he => by subst he; exact hR.not_pend) hred
            obtain ⟨he, -⟩ := hC.r_done hR rfl
            cases he
            exact ⟨_, .pval, hM, by simp [xcW], fun _ => hP (by simp [preA])⟩
          | _ => cases hA <;> simp [RExpr.done] at hdA
      · obtain ⟨hM', hA', hw, hP'⟩ := hA.stepH hS hD hM (fun h => hP (by simpa [preA] using h)) hp' hred
        exact ⟨_, .lift hA' hR htR, hM', by simp [xcW]; omega, fun h => hP' (by simpa [preA] using h)⟩
      · obtain ⟨rfl, hR', htR', hw⟩ := hR.step_agree (hC.agMH hCb (.inl rfl) hM) hC.avR htR hp' hred
        exact ⟨_, .lift hA hR' htR', hM, by simp [xcW]; omega, fun h => hP (by simpa [preA] using h)⟩
  | pval =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := (hS.incM hM).red_pend hred
      exact ⟨_, .done, hM.store _ _ _, by simp [xcW], fun _ => commit_store (hP (by simp [preA])) _ _ _⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | done => obtain ⟨rfl, -⟩ := plug_val hp; cases hred

theorem XC.existsH {k : RExpr} (h : XC L a m S D C c k M₀) (hM : HC q M₀ M) (hd : k.done = none) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node kA kR M₁ hA hR htR =>
    cases hdA : kA.done with
    | none =>
      obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := hA.existsH hS hD hM hdA
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
    | some fA =>
      have hR' := hR.agree (hC.agMH hCb hA.inM hM)
      cases hdR : kR.done with
      | none =>
        obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hR' hdR
        exact ⟨_, _, _, _, .kid (i := 1) rfl hp, hred, he₀.not_builtin⟩
      | some f =>
        cases kA with
        | val v fp =>
          obtain ⟨rfl, -⟩ := hA.done rfl
          obtain ⟨rfl, -⟩ := hC.r_done hR hdR
          obtain ⟨h₁, h₂⟩ := hR.not_conflict htR hA.wat
          exact ⟨_, _, _, _, .here, .cmpInt hC.kc (noConflict_pair h₂ h₁), rfl⟩
        | _ => cases hA <;> simp [RExpr.done] at hdA
  | lift =>
    obtain ⟨blk, hb, hok⟩ := cellAt_of_cellVal (hS.incM hM).cell
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb) hok.2.1, rfl⟩
  | pval =>
    obtain ⟨blk, hb, hok⟩ := cellAt_of_cellVal (hS.incM hM).cell
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb) hok.2.1, rfl⟩
  | done => simp [RExpr.done] at hd

end

/-! #### The evaluation, through a pointer that may be ambiguous -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {m : Mem} {S : IAS} {D : LdC} {C : IdxCmp} {c : Int} {n : Nat} {sg : Bool} {al : Nat}
  {kC kA : IntKind} {q : Ptr}

/-- **`*(O + I) op R` evaluates silently**, `O`'s value `q` a pointer that
may be ambiguous (`IAS.PtrH`), to the comparison of the element read with
`R`'s value, `I`'s store made, in that memory with `q`'s class committed
(the identity when the class has a choice, or when `q` is a block pointer). -/
theorem reach_cmpIdxH (hIK : IKeep I K) (hS : S.PtrH L a m q) (hD : D.OK L a m S n sg al c kC kA)
    (hC : C.OK L a m S) (hCb : ChoiceBlind ⟨L, a⟩ C.R) {ec : ExprCont} {k : Cont} {stk : List Frame}
    (hc : NotAsm ec) (hK : ¬ K S.bx) (hI : I (.expr (.src (C.E S D)) ec k a stk m, log))
    (hk : ∀ fp M', M' = (S.mS L.target m).commit q true → I (.expr (.val (.int (C.z c)) fp) ec k a stk M', log) →
      Reach (openLTS L E) I W Q (.expr (.val (.int (C.z c)) fp) ec k a stk M', log)) :
    Reach (openLTS L E) I W Q (.expr (.src (C.E S D)) ec k a stk m, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src (C.E S D)) ec k a stk m) rfl
    (fun r M => ∃ M₀, XC L a m S D C c r M₀ ∧ HC q M₀ M ∧ (preA r = false → M = M₀.commit q true))
    (xcW S.O S.lv C.R) ?_ ?_ ?_ hI ?_ _ _ ⟨_, .src, .inl rfl, fun h => by simp [preA] at h⟩
  · rintro r M ⟨M₀, h, hM, -⟩; exact hS.keptM hK h.inM hM
  · rintro r M ⟨M₀, h, hM, -⟩ hd
    obtain ⟨r₀, x, k', M', hp, hred, hb⟩ := h.existsH hS hD hC hCb hM hd
    exact step_of_red h.nc hb hp hred
  · rintro r M ⟨M₀, h, hM, hP⟩ hd l st hs
    obtain ⟨rfl, r₀, x, r', M', hp, hred, rfl⟩ := step_inert (fun _ _ _ hp => h.inertH hS hD hC hCb hM hp)
      (fun _ _ _ hp => h.inertRetH hS hD hC hCb hM hp) h.nc hd hc hs
    obtain ⟨M₀', h', hM', hw', hP'⟩ := h.stepH hS hD hC hCb hM hP hp hred
    exact ⟨rfl, r', M', rfl, ⟨M₀', h', hM', hP'⟩, hw'⟩
  · rintro r M ⟨M₀, h, hM, hP⟩ hd hI'
    cases h with
    | done => exact hk _ _ (hP (by simp [preA])) hI'
    | _ => simp [RExpr.done] at hd

/-- **A `while` loop's test on `*(O + I) op R`** through a pointer that
may be ambiguous (`reach_whileIdx`). -/
theorem reach_whileIdxH (hIK : IKeep I K) (hS : S.PtrH L a m q) (hD : D.OK L a m S n sg al c kC kA)
    (hC : C.OK L a m S) (hCb : ChoiceBlind ⟨L, a⟩ C.R) {body : Stmt} {kk : Cont} {stk : List Frame}
    (hK : ¬ K S.bx) (hI : I (.stmt (.while (C.E S D) body) kk a stk m, log))
    (ht : C.z c ≠ 0 → ∀ M', M' = (S.mS L.target m).commit q true →
      I (.stmt body (.loopWhile (C.E S D) body kk) a stk M', log) →
      Reach (openLTS L E) I W Q (.stmt body (.loopWhile (C.E S D) body kk) a stk M', log))
    (hf : C.z c = 0 → ∀ M', M' = (S.mS L.target m).commit q true → I (.stmt .null kk a stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null kk a stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.while (C.E S D) body) kk a stk m, log) := by
  refine Only.reachSame hIK only_whileS rfl rfl hI fun hI₀ =>
    reach_cmpIdxH hIK hS hD hC hCb notAsm_whileCond hK hI₀ fun fp M' hM hI₁ => ?_
  by_cases hx : C.z c = 0
  · have ho := only_whileV (L := L) (E := E) (log := log) (x := C.z c) (fp := fp) (c := C.E S D) (body := body)
      (k := kk) (a := a) (stk := stk) (m := M')
    rw [ite_eq_right (fun h => h hx)] at ho
    exact Only.reachSame hIK ho rfl rfl hI₁ (hf hx M' hM)
  · have ho := only_whileV (L := L) (E := E) (log := log) (x := C.z c) (fp := fp) (c := C.E S D) (body := body)
      (k := kk) (a := a) (stk := stk) (m := M')
    rw [ite_eq_left hx] at ho
    exact Only.reachSame hIK ho rfl rfl hI₁ (ht hx M' hM)

/-- **An `if`'s test on `*(O + I) op R`** through a pointer that may be
ambiguous (`reach_iteIdx`). -/
theorem reach_iteIdxH (hIK : IKeep I K) (hS : S.PtrH L a m q) (hD : D.OK L a m S n sg al c kC kA)
    (hC : C.OK L a m S) (hCb : ChoiceBlind ⟨L, a⟩ C.R) {t e : Stmt} {kk : Cont} {stk : List Frame}
    (hK : ¬ K S.bx) (hI : I (.stmt (.ite (C.E S D) t e) kk a stk m, log))
    (hk : ∀ M', M' = (S.mS L.target m).commit q true → I (.stmt (if C.z c ≠ 0 then t else e) kk a stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (if C.z c ≠ 0 then t else e) kk a stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (C.E S D) t e) kk a stk m, log) :=
  Only.reachSame hIK ⟨.iteS, by intro l s hs; cases hs <;> simp_all⟩ rfl rfl hI fun hI₀ =>
    reach_cmpIdxH hIK hS hD hC hCb notAsm_ite hK hI₀ fun _ M' hM hI₁ =>
      Only.reachSame hIK only_iteV rfl rfl hI₁ (hk M' hM)

end

/-- A memory with `q`'s class committed is the memory with its choices. -/
theorem HC.eq {q : Ptr} {M₀ M : Mem} (hM : HC q M₀ M) : M = { M₀ with ambChoice := M.ambChoice } := by
  rcases hM with rfl | rfl
  · rfl
  · exact commit_eq _ _ _

/-- A commit keeps every recorded choice. -/
theorem commit_ambChoice_some {m : Mem} {q : Ptr} {c : Bool} {i : Nat} {v : Bool} (h : m.ambChoice i = some v) :
    (m.commit q c).ambChoice i = some v := by
  cases q with
  | amb b₁ b₂ j s =>
    simp only [Mem.commit]
    split
    · rename_i hj
      simp only
      split
      · rename_i e; subst e; simp [Mem.choiceOf, h] at hj
      · exact h
    · exact h
  | _ => exact h

/-! ### `*(O + I) = R` through a pointer that may be ambiguous -/

theorem setMem_choice (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) :
    (setMem m b off bs).ambChoice = m.ambChoice ∧ (setMem m b off bs).ambRep = m.ambRep := by
  unfold setMem; split <;> exact ⟨rfl, rfl⟩

theorem setMem_setChoice (m : Mem) (f : Nat → Option Bool) (b : BlockId) (off : Nat) (bs : List AByte) :
    setMem { m with ambChoice := f } b off bs = { setMem m b off bs with ambChoice := f } := by
  unfold setMem; cases m.blocks b <;> simp [Mem.update]

theorem setMem_commit (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) (q : Ptr) (c : Bool) :
    setMem (m.commit q c) b off bs = (setMem m b off bs).commit q c := by
  rw [commit_eq m q c, commit_eq (setMem m b off bs) q c, setMem_setChoice,
    commit_choice_congr (setMem_choice m b off bs).1 (setMem_choice m b off bs).2]

theorem HC.setMem {q : Ptr} {M₀ M : Mem} (hM : HC q M₀ M) (b : BlockId) (off : Nat) (bs : List AByte) :
    HC q (setMem M₀ b off bs) (setMem M b off bs) := by
  rcases hM with rfl | rfl
  · exact .inl rfl
  · exact .inr (setMem_commit _ _ _ _ _ _)

theorem commit_setMem {q : Ptr} {M₀ M : Mem} (h : M = M₀.commit q true) (b : BlockId) (off : Nat)
    (bs : List AByte) : setMem M b off bs = (setMem M₀ b off bs).commit q true := by
  subst h; exact setMem_commit _ _ _ _ _ _

/-- **The premises of `*(O + I) = R` through `q`**: `*(O + I)`'s through a
pointer that may be ambiguous (`IAS.PtrH`), the object a slot for `R`'s
value `w`, and `R`'s values agreeing across `I`'s store, avoiding its
block's loads, and blind to the choices unless `q`'s commit is a
no-op. -/
structure _root_.VerifiedCC.Logic.IAS.AsgH (L : Linked) (a : Act) (m : Mem) (S : IAS) (q : Ptr) : Prop where
  ptr : S.PtrH L a m q
  acc : accessOf L.target (L.enums a.unit) S.tL = some (S.c, S.alA)
  slot : SlotAt m S.bo S.off S.c.size S.alA
  enc : Mem.encode S.c S.w = some S.bs
  val : AsgVal ⟨L, a⟩ m S.Lx S.R S.c S.w
  agR : ∀ e₀, Sub e₀ S.R → ValsAgree ⟨L, a⟩ (S.mS L.target m) m e₀
  avR : LoadsAvoid ⟨L, a⟩ m S.bx S.R
  blR : m.commit q true = m ∨ ChoiceBlind ⟨L, a⟩ S.R

section
variable {L : Linked} {a : Act} {m : Mem} {S : IAS} {q : Ptr} {M₀ M : Mem}

/-- The store's premises (`IAS.StOK`). -/
theorem _root_.VerifiedCC.Logic.IAS.AsgH.toStOK (hA : S.AsgH L a m q) : S.StOK L a m :=
  ⟨hA.ptr.inc, hA.ptr.ne, hA.ptr.vol, hA.acc, hA.slot, hA.enc, hA.val⟩

/-- The object is a slot in every memory of the run. -/
theorem _root_.VerifiedCC.Logic.IAS.AsgH.slotH (hA : S.AsgH L a m q) (hM₀ : M₀.blocks S.bo = m.blocks S.bo ∨
    M₀ = S.mS L.target m) (hM : HC q M₀ M) : SlotAt M S.bo S.off S.c.size S.alA := by
  have e : M.blocks S.bo = m.blocks S.bo := by
    rw [hM.blocks]
    rcases hM₀ with h | rfl
    · exact h
    · exact storeMem_blocks_ne hA.ptr.ne
  exact slotAt_eqB e hA.slot

/-- `R`'s values agree in every memory of the run before the store. -/
theorem _root_.VerifiedCC.Logic.IAS.AsgH.agRH (hA : S.AsgH L a m q) (hM₀ : S.InM L.target m M₀) (hM : HC q M₀ M) :
    ∀ e₀, Sub e₀ S.R → ValsAgree ⟨L, a⟩ M m e₀ :=
  hM.agreeC (blindM hM₀ hA.blR) (by
    rcases hM₀ with rfl | rfl
    · exact fun e₀ _ => valsAgree_refl e₀
    · exact hA.agR)

/-- `I`'s variable in every memory of the run before its store. -/
theorem _root_.VerifiedCC.Logic.IAS.AsgH.incH (hA : S.AsgH L a m q) (hM₀ : M₀ = m ∨ M₀ = setMem m S.bo S.off S.bs)
    (hM : HC q M₀ M) : Inc ⟨L, a⟩ M S.lv S.inc S.k S.ct S.bx S.n S.s S.al S.x S.r S.kl := by
  rcases hM₀ with rfl | rfl
  · exact hA.ptr.incM hM
  · exact hA.toStOK.incA.of_blocks hM.blocks

end

section
variable {L : Linked} {a : Act} {m : Mem} {S : IAS} {q : Ptr} {M₀ M : Mem}
variable (hA : S.AsgH L a m q)
include hA

theorem _root_.VerifiedCC.Logic.IAS.AsgH.slotI (hM₀ : S.InM L.target m M₀) (hM : HC q M₀ M) :
    SlotAt M S.bo S.off S.c.size S.alA := by
  refine hA.slotH ?_ hM
  rcases hM₀ with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

theorem _root_.VerifiedCC.Logic.AF.inertH {k r₀ x k' : RExpr} (h : AF L a m S k M₀) (hM : HC q M₀ M)
    (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hL hR htR =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact hA.toStOK.inert_asg (hA.slotI hL.inM hM) (fun hd => (hL.done_q hd).imp fun _ h => ⟨h.1, h.2.1⟩)
        hL.not_bitField hR htR
    · exact hL.inertH hA.ptr hM hp'
    · exact hR.inert_agree (hA.agRH hL.inM hM) hp'
  | vp hL hR htR =>
    cases hp with
    | here => exact (hA.ptr.incM hM).inert_pend
    | pend hp =>
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact hA.toStOK.inert_asg (hA.slotI (.inl rfl) hM) (fun hd => hL.done_q hd) hL.not_bitField hR htR
      · exact hL.inertH hA.ptr (.inl rfl) hM hp'
      · exact hR.inert_agree (hA.agRH (.inl rfl) hM) hp'
  | done => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val
  | pA =>
    cases hp with
    | here => exact inert_pendA (hA.slotI (.inr rfl) hM)
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
  | pI =>
    cases hp with
    | here => exact (hA.incH (.inr rfl) hM).inert_pend
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
  | pIA =>
    cases hp with
    | here => exact (hA.ptr.incM hM).inert_pend
    | pend hp' =>
      cases hp' with
      | here => exact inert_pendA (hA.slotI (.inl rfl) hM)
      | pend hp'' => obtain ⟨rfl, -⟩ := plug_val hp''; exact inert_val

theorem _root_.VerifiedCC.Logic.AF.inertRetH {k r₀ x k' : RExpr} (h : AF L a m S k M₀) (hM : HC q M₀ M)
    (hp : PlugRet k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hL hR htR =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact hA.toStOK.inert_asg (hA.slotI hL.inM hM) (fun hd => (hL.done_q hd).imp fun _ h => ⟨h.1, h.2.1⟩)
        hL.not_bitField hR htR
    · exact hL.inertRetH hA.ptr hM hp'
    · exact hR.inertRet_agree (hA.agRH hL.inM hM) hp'
  | vp hL hR htR =>
    cases hp with
    | here => exact (hA.ptr.incM hM).inert_pend
    | pend hp =>
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact hA.toStOK.inert_asg (hA.slotI (.inl rfl) hM) (fun hd => hL.done_q hd) hL.not_bitField hR htR
      · exact hL.inertRetH hA.ptr (.inl rfl) hM hp'
      · exact hR.inertRet_agree (hA.agRH (.inl rfl) hM) hp'
  | done => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val
  | pA =>
    cases hp with
    | here => exact inert_pendA (hA.slotI (.inr rfl) hM)
    | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
  | pI =>
    cases hp with
    | here => exact (hA.incH (.inr rfl) hM).inert_pend
    | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
  | pIA =>
    cases hp with
    | here => exact (hA.ptr.incM hM).inert_pend
    | pend hp' =>
      cases hp' with
      | here => exact inert_pendA (hA.slotI (.inl rfl) hM)
      | pend hp'' => obtain ⟨rfl, -⟩ := plugRet_val hp''; exact inert_val

/-- **The steps of `*(O + I) = R`** through a pointer that may be
ambiguous (`AF.step`), the memory the form's, with `q`'s class committed
from the pointer addition on (`preA`). -/
theorem _root_.VerifiedCC.Logic.AF.stepH {k r₀ x k' : RExpr} {M' : Mem} (h : AF L a m S k M₀) (hM : HC q M₀ M)
    (hP : preA k = false → M = M₀.commit q true) (hp : Plug k r₀ x k') (hred : Red ⟨L, a⟩ r₀ M x M') :
    ∃ M₀', AF L a m S k' M₀' ∧ HC q M₀' M' ∧ aW S.O S.lv S.R k' < aW S.O S.lv S.R k ∧
      (preA k' = false → M' = M₀'.commit q true) := by
  have hT := hA.toStOK
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨_, .node .src (.src hT.rhs_good) TAvoid.src, hM, by simp [aW, dW, W], fun h => by simp [preA] at h⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node kL kR M₁ hL hR htR =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kL', hp', rfl⟩ | ⟨kR', hp', rfl⟩
    · by_cases hdone : kL.done.isSome ∧ kR.done.isSome
      · obtain ⟨f₁, rfl, hf₁, rfl⟩ := hL.done_q hdone.1
        obtain ⟨f₂, hf₂, rfl⟩ := hT.rhs_done hR hdone.2
        have hc := hP (by simp [preA])
        rcases hT.red_asg (hA.slotI (.inr rfl) hM) rfl hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
        · exact ⟨_, .done, hM.setMem _ _ _, by simp [aW], fun _ => commit_setMem hc _ _ _⟩
        · exact ⟨_, .pA, hM, by simp [aW], fun _ => hc⟩
      · cases hred
        case pendLift i _ _ _ hk =>
          match i, hk with
          | 0, hk =>
            simp at hk; subst hk
            cases hL with
            | vp hv => exact ⟨_, by simpa using AF.vp hv hR htR, hM, by simp [aW, dW]; omega,
                fun h => hP (by simpa [preA] using h)⟩
            | vd hv => exact (hv.not_pend rfl).elim
          | 1, hk => simp at hk; subst hk; exact hR.not_pend.elim
        all_goals first
          | (simp_all [RExpr.done, compoundLhs]; done)
          | (exact (hL.not_bitField _ _ _ _ _ rfl).elim)
          | (cases ‹Red _ (.op _ _ _) _ (.val _ _) _› <;> simp_all [RExpr.done]; done)
    · obtain ⟨M₀', hL', hM', hw, hP'⟩ := hL.stepH hA.ptr hM (fun h => hP (by simpa [preA] using h)) hp' hred
      exact ⟨_, .node hL' hR htR, hM', by simp [aW]; omega, fun h => hP' (by simpa [preA] using h)⟩
    · obtain ⟨rfl, hR', htR', hw⟩ := hR.step_agree (hA.agRH hL.inM hM) hA.avR htR hp' hred
      exact ⟨_, .node hL hR' htR', hM, by simp [aW]; omega, fun h => hP (by simpa [preA] using h)⟩
  | @vp kL kR hL hR htR =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := (hA.ptr.incM hM).red_pend hred
      exact ⟨_, .node (.vd hL) hR htR, hM.store _ _ _, by simp [aW],
        fun h => commit_store (hP (by simpa [preA] using h)) _ _ _⟩
    | pend hp =>
      rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kL', hp', rfl⟩ | ⟨kR', hp', rfl⟩
      · by_cases hdone : kL.done.isSome ∧ kR.done.isSome
        · obtain ⟨f₁, rfl, hf₁⟩ := hL.done_q hdone.1
          obtain ⟨f₂, hf₂, rfl⟩ := hT.rhs_done hR hdone.2
          have hc := hP (by simp [preA])
          rcases hT.red_asg (hA.slotI (.inl rfl) hM) rfl hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
          · exact ⟨_, .pI, hM.setMem _ _ _, by simp [aW], fun _ => commit_setMem hc _ _ _⟩
          · exact ⟨_, .pIA, hM, by simp [aW], fun _ => hc⟩
        · cases hred
          case pendLift i _ _ _ hk =>
            match i, hk with
            | 0, hk => simp at hk; subst hk; exact (hL.not_pend rfl).elim
            | 1, hk => simp at hk; subst hk; exact hR.not_pend.elim
          all_goals first
            | (simp_all [RExpr.done, compoundLhs]; done)
            | (exact (hL.not_bitField _ _ _ _ _ rfl).elim)
            | (cases ‹Red _ (.op _ _ _) _ (.val _ _) _› <;> simp_all [RExpr.done]; done)
      · obtain ⟨hM', hL', hw, hP'⟩ := hL.stepH hA.ptr (.inl rfl) hM (fun h => hP (by simpa [preA] using h)) hp' hred
        exact ⟨_, .vp hL' hR htR, hM', by simp [aW]; omega, fun h => hP' (by simpa [preA] using h)⟩
      · obtain ⟨rfl, hR', htR', hw⟩ := hR.step_agree (hA.agRH (.inl rfl) hM) hA.avR htR hp' hred
        exact ⟨_, .vp hL hR' htR', hM, by simp [aW]; omega, fun h => hP (by simpa [preA] using h)⟩
  | done => obtain ⟨rfl, -⟩ := plug_val hp; cases hred
  | pA =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_pendA (hA.slotI (.inr rfl) hM) hred
      exact ⟨_, .done, hM.setMem _ _ _, by simp [aW], fun _ => commit_setMem (hP (by simp [preA])) _ _ _⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | pI =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := (hA.incH (.inr rfl) hM).red_pend hred
      have hs := hT.stores
      refine ⟨_, .done, ?_, by simp [aW], fun _ => ?_⟩
      · rw [← hs]; exact hM.store _ _ _
      · rw [← hs]; exact commit_store (hP (by simp [preA])) _ _ _
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | pIA =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := (hA.ptr.incM hM).red_pend hred
      exact ⟨_, .pA, hM.store _ _ _, by simp [aW], fun _ => commit_store (hP (by simp [preA])) _ _ _⟩
    | pend hp' =>
      cases hp' with
      | here =>
        obtain ⟨rfl, rfl⟩ := red_pendA (hA.slotI (.inl rfl) hM) hred
        exact ⟨_, .pI, hM.setMem _ _ _, by simp [aW], fun _ => commit_setMem (hP (by simp [preA])) _ _ _⟩
      | pend hp'' => obtain ⟨rfl, -⟩ := plug_val hp''; cases hred

theorem _root_.VerifiedCC.Logic.AF.existsH {k : RExpr} (h : AF L a m S k M₀) (hM : HC q M₀ M)
    (hd : k.done = none) : ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  have hT := hA.toStOK
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node kL kR M₁ hL hR htR =>
    cases hdL : kL.done with
    | none =>
      obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := hL.existsH hA.ptr hM hdL
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
    | some _ =>
      cases hdR : kR.done with
      | none =>
        obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red (hR.agree (hA.agRH hL.inM hM)) hdR
        exact ⟨_, _, _, _, .kid (i := 1) rfl hp, hred, he₀.not_builtin⟩
      | some _ =>
        have hin : Inert L a M (.op (.assign S.Lx S.R) S.ty [kL, kR]) :=
          hT.inert_asg (hA.slotI hL.inM hM) (fun hd => (hL.done_q hd).imp fun _ h => ⟨h.1, h.2.1⟩) hL.not_bitField
            hR htR
        obtain ⟨r', M', hred⟩ := hin.slice
          ⟨by
            intro k hk; simp at hk
            rcases hk with rfl | rfl
            · rw [hdL]; rfl
            · rw [hdR]; rfl, by simp [NodeInSlice, Ast.Expr.ty, hT.ty.1, hT.acc]⟩
        exact ⟨_, _, _, _, .here, hred, rfl⟩
  | vp =>
    obtain ⟨blk', hb', hok'⟩ := cellAt_of_cellVal (hA.ptr.incM hM).cell
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb') hok'.2.1, rfl⟩
  | done => simp [RExpr.done] at hd
  | pA =>
    obtain ⟨blk', hb', hok', -⟩ := hA.slotI (.inr rfl) hM
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [asgLPend] using hb') hok'.2.1, rfl⟩
  | pI =>
    obtain ⟨blk', hb', hok'⟩ := cellAt_of_cellVal (hA.incH (.inr rfl) hM).cell
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb') hok'.2.1, rfl⟩
  | pIA =>
    obtain ⟨blk', hb', hok'⟩ := cellAt_of_cellVal (hA.ptr.incM hM).cell
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb') hok'.2.1, rfl⟩

end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {m : Mem} {S : IAS} {q : Ptr}

/-- **`*(O + I) = R` evaluates silently** through a pointer `q` that may be
ambiguous (`reach_asgInc`), to `R`'s value, `I`'s store made and the bytes
written, in the memory with `q`'s class committed (the identity when the
class has a choice, or `q` is a block pointer). -/
theorem reach_asgIncH (hIK : IKeep I K) (hA : S.AsgH L a m q) {ec : ExprCont} {k : Cont} {stk : List Frame}
    (hc : NotAsm ec) (hx : ¬ K S.bx) (ho : ¬ K S.bo) (hI : I (.expr (.src S.A) ec k a stk m, log))
    (hk : ∀ fp, I (.expr (.val S.w fp) ec k a stk (setMem (S.mS L.target (m.commit q true)) S.bo S.off S.bs), log) →
      Reach (openLTS L E) I W Q
        (.expr (.val S.w fp) ec k a stk (setMem (S.mS L.target (m.commit q true)) S.bo S.off S.bs), log)) :
    Reach (openLTS L E) I W Q (.expr (.src S.A) ec k a stk m, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src S.A) ec k a stk m) rfl
    (fun r M => ∃ M₀, AF L a m S r M₀ ∧ HC q M₀ M ∧ (preA r = false → M = M₀.commit q true))
    (aW S.O S.lv S.R) ?_ ?_ ?_ hI ?_ _ _ ⟨_, .src, .inl rfl, fun h => by simp [preA] at h⟩
  · rintro r M ⟨M₀, h, hM, -⟩; exact hM.kept (AF.kept hx ho h)
  · rintro r M ⟨M₀, h, hM, -⟩ hd
    obtain ⟨r₀, x, k', M', hp, hred, hb⟩ := h.existsH hA hM hd
    exact step_of_red h.nc hb hp hred
  · rintro r M ⟨M₀, h, hM, hP⟩ hd l st hs
    obtain ⟨rfl, r₀, x, r', M', hp, hred, rfl⟩ := step_inert (fun _ _ _ hp => h.inertH hA hM hp)
      (fun _ _ _ hp => h.inertRetH hA hM hp) h.nc hd hc hs
    obtain ⟨M₀', h', hM', hw', hP'⟩ := h.stepH hA hM hP hp hred
    exact ⟨rfl, r', M', rfl, ⟨M₀', h', hM', hP'⟩, hw'⟩
  · rintro r M ⟨M₀, h, hM, hP⟩ hd hI'
    cases h with
    | done =>
      have e : M = setMem (S.mS L.target (m.commit q true)) S.bo S.off S.bs := by
        rw [hP (by simp [preA]), ← setMem_commit]; simp only [IAS.mS, storeMem_commit]
      subst e; exact hk _ hI'
    | _ => simp [RExpr.done] at hd

/-- **The statement `*(O + I) = R;`** through a pointer that may be
ambiguous (`reach_asgIncStmt`). -/
theorem reach_asgIncStmtH (hIK : IKeep I K) (hA : S.AsgH L a m q) {k : Cont} {stk : List Frame} (hx : ¬ K S.bx)
    (ho : ¬ K S.bo) (hI : I (.stmt (.expr S.A) k a stk m, log))
    (h : I (.stmt .null k a stk (setMem (S.mS L.target (m.commit q true)) S.bo S.off S.bs), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (setMem (S.mS L.target (m.commit q true)) S.bo S.off S.bs), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr S.A) k a stk m, log) :=
  Only.reachSame hIK only_exprS rfl rfl hI fun hI₀ =>
    reach_asgIncH hIK hA notAsm_discard hx ho hI₀ fun _ hI₁ => Only.reachSame hIK only_discardV rfl rfl hI₁ h

end

/-! ### Over the frame -/

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem} {kk : Cont} {stk : List Frame}

/-- **`while (O[I] op R) body`** for `I` a `++`/`--` of an integer slot `x`
(`vcg_whileIdx`), under `I`. -/
theorem reach_vcg_whileIdx (hIK : IKeep I K) (hF : FrB heap L m₀ A Sc M) {x : String} {s : Slot} (hl : look Sc x = some s) {n : Nat}
    {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) {z : Int} (hv : s.v = .int z) {t : QualType}
    {l : SrcPos} (hlo : LayOK L A t (.int n sg al)) {kl : IntKind} (hkl : t.ty = .int kl) {pre inc : Bool}
    {kd : ArithKind} {ct : QualType} {fe : Bool} {kc : IntKind} {sg' : Bool} {w : Nat} {r : Int}
    (hct : ct.ty = .int kc) (hkd : arithIntOf kd = some (sg', w))
    (har : intArith (if inc then .add else .sub) sg' w (convInt L.target kc z) 1 = some r)
    {O : Ast.Expr} {bo : BlockId} {off : Nat} (hO : ptrVal ⟨L, A⟩ M O = some (.blk bo off .whole))
    (hagO : ∀ e₀, Sub e₀ O → ValsAgree ⟨L, A⟩ (storeMem M s.b n (convInt L.target kl r)) M e₀)
    (havO : LoadsAvoid ⟨L, A⟩ M s.b O)
    {ne : Nat} {sge : Bool} {len : Nat} {f : Nat → Int} (hAr : IntsAt M bo off ne sge len f) (hne : bo ≠ s.b)
    (h0 : 0 ≤ incVal L.target pre kl z r) (hlt : incVal L.target pre kl z r < len)
    {tyI : QualType} {catI : ValueCat} {locI : SrcPos} {tP : QualType} {catP : ValueCat} {locP : SrcPos}
    {sb : Bool} {tL : QualType} {lL : SrcPos} {kC : IntKind} (htL : tL.ty = .int kC)
    (htv : tL.quals.volatile = false) (hacc : accessOf L.target (L.enums A.unit) tL = some (.int ne sge, ne))
    (hvol : volFree ⟨L, A⟩ (.mk (.deref (.mk (.ptrAdd O (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l)
      kd ct fe) tyI catI locI) ne false) tP catP locP) sb) tL .lvalue lL) = true)
    {cL fL : Bool} {rL : List ConvKind} {tC : QualType} {catC : ValueCat} {lC : SrcPos} (htC : tC.ty = .int kC)
    {o : CmpOp} {kcm : CmpKind} {R : Ast.Expr} {fe' : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {y : Int} (hkc : cmpIsInt kcm) (hR : pureVal ⟨L, A⟩ M R = some y)
    (hag : ∀ e₀, Sub e₀ R → ValsAgree ⟨L, A⟩ (storeMem M s.b n (convInt L.target kl r)) M e₀)
    (hav : LoadsAvoid ⟨L, A⟩ M s.b R) {v' : Int} (hw : wrapInt sg n (convInt L.target kl r) = v')
    {body : Stmt}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.while (.mk (.cmp o kcm (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd O
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP)
        sb) tL .lvalue lL) cL fL rL) tC catC lC) R fe') ty cat loc) body) kk A stk M, log))
    (ht : cmpRes o (f (incVal L.target pre kl z r).toNat) y ≠ 0 → ∀ M', FrB heap L m₀ A (upd Sc x (.int v')) M' → KeptOut [s.b] M M' →
      I (.stmt body (.loopWhile (.mk (.cmp o kcm (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd O
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP)
        sb) tL .lvalue lL) cL fL rL) tC catC lC) R fe') ty cat loc) body kk) A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt body (.loopWhile (.mk (.cmp o kcm (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd O
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP)
        sb) tL .lvalue lL) cL fL rL) tC catC lC) R fe') ty cat loc) body kk) A stk M', log))
    (hf : cmpRes o (f (incVal L.target pre kl z r).toNat) y = 0 → ∀ M', FrB heap L m₀ A (upd Sc x (.int v')) M' → KeptOut [s.b] M M' →
      I (.stmt .null kk A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null kk A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.while (.mk (.cmp o kcm (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd O
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP)
        sb) tL .lvalue lL) cL fL rL) tC catC lC) R fe') ty cat loc) body) kk A stk M, log) := by
  have hnk := hF.notK hK hl
  obtain ⟨k, hk⟩ : ∃ k : Nat, incVal L.target pre kl z r = k := ⟨_, (Int.toNat_of_nonneg h0).symm⟩
  have hkl' : k < len := by omega
  rw [hk, Int.toNat_natCast] at ht hf
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay, hv] at hva
  obtain ⟨-, ⟨blk, hb, hal, hobj, hsz⟩, hc⟩ := hAr
  have hle : ne * k + ne ≤ ne * len := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hkl'
  let S : IAS :=
    { O := O, R := R, lv := .mk (.var (.local s.x)) t .lvalue l, pre := pre, inc := inc, k := kd, ct := ct,
      fe := fe, tyI := tyI, catI := catI, locI := locI, sz := ne, sub := false, tP := tP, catP := catP,
      locP := locP, sb := sb, tL := tL, lL := lL, ty := ty, cat := cat, loc := loc, bx := s.b, n := n, s := sg,
      al := al, x := z, r := r, kl := kl, bo := bo, o0 := off, off := off + ne * k, c := .int ne sge, alA := ne,
      w := .int 0, bs := [] }
  have hS : S.PtrOK L A M :=
    { inc := ⟨⟨.local s.x, t, l, rfl, hok.loc, hlo.1, hok.vol, hlo.2, hkl⟩, hva.2, kc, sg', w, hct, hkd, har⟩
      ptr := hO
      add := by
        show addPtr M _ ((if false then -incVal L.target pre kl z r else incVal L.target pre kl z r) * ne) = _
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [hk, show ((k : Int) * (ne : Int)) = ((ne * k : Nat) : Int) by
          push_cast; rw [Int.mul_comm]]
        exact addPtr_of_le (off := off) hb hal hobj (by omega)
      ne := hne
      vol := hvol
      agO := hagO
      avO := havO }
  let D : LdC := ⟨cL, fL, rL, tC, catC, lC, cL, fL, rL, tC, catC, lC⟩
  have hD : D.OK L A M S ne sge ne (f k) kC kC :=
    { vol := htv, tL := htL, tC := htC, tA := htC, acc := hacc
      cell := by
        rintro M' (rfl | rfl)
        · exact hc k hkl'
        · show cellValAt (storeMem M s.b n _) bo (off + ne * k) ne sge ne = _
          rw [cellValAt_storeMem_ne hne]; exact hc k hkl' }
  let C : IdxCmp := ⟨o, kcm, R, fe', ty, cat, loc, y⟩
  have hC : C.OK L A M S := { kc := hkc, rv := hR, agR := hag, avR := hav }
  have hF' := hw ▸ hF.store hl hlay (convInt L.target kl r)
  exact reach_whileIdx (S := S) (D := D) (C := C) hIK hS hD hC hnk hI (fun hz => ht hz _ hF' (keptOut_storeMem _ _ _ _)) (fun hz => hf hz _ hF' (keptOut_storeMem _ _ _ _))

/-- **`if (O[I] op R) tb else eb`** for `I` a `++`/`--` of an integer slot
`x` (`reach_vcg_whileIdx`'s premises), under `I`: the branch taken, `x`
updated. The comparison's left operand is the element's lvalue
conversion itself, with no promotion node around it, and the updated
index is nonnegative and inside the array `IntsAt` gives. -/
theorem reach_vcg_iteIdx (hIK : IKeep I K) (hF : Fr L m₀ A Sc M) {x : String} {s : Slot} (hl : look Sc x = some s) {n : Nat}
    {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) {z : Int} (hv : s.v = .int z) {t : QualType}
    {l : SrcPos} (hlo : LayOK L A t (.int n sg al)) {kl : IntKind} (hkl : t.ty = .int kl) {pre inc : Bool}
    {kd : ArithKind} {ct : QualType} {fe : Bool} {kc : IntKind} {sg' : Bool} {w : Nat} {r : Int}
    (hct : ct.ty = .int kc) (hkd : arithIntOf kd = some (sg', w))
    (har : intArith (if inc then .add else .sub) sg' w (convInt L.target kc z) 1 = some r)
    {O : Ast.Expr} {bo : BlockId} {off : Nat} (hO : ptrVal ⟨L, A⟩ M O = some (.blk bo off .whole))
    (hagO : ∀ e₀, Sub e₀ O → ValsAgree ⟨L, A⟩ (storeMem M s.b n (convInt L.target kl r)) M e₀)
    (havO : LoadsAvoid ⟨L, A⟩ M s.b O)
    {ne : Nat} {sge : Bool} {len : Nat} {f : Nat → Int} (hAr : IntsAt M bo off ne sge len f) (hne : bo ≠ s.b)
    (h0 : 0 ≤ incVal L.target pre kl z r) (hlt : incVal L.target pre kl z r < len)
    {tyI : QualType} {catI : ValueCat} {locI : SrcPos} {tP : QualType} {catP : ValueCat} {locP : SrcPos}
    {sb : Bool} {tL : QualType} {lL : SrcPos} {kC : IntKind} (htL : tL.ty = .int kC)
    (htv : tL.quals.volatile = false) (hacc : accessOf L.target (L.enums A.unit) tL = some (.int ne sge, ne))
    (hvol : volFree ⟨L, A⟩ (.mk (.deref (.mk (.ptrAdd O (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l)
      kd ct fe) tyI catI locI) ne false) tP catP locP) sb) tL .lvalue lL) = true)
    {cL fL : Bool} {rL : List ConvKind} {tC : QualType} {catC : ValueCat} {lC : SrcPos} (htC : tC.ty = .int kC)
    {o : CmpOp} {kcm : CmpKind} {R : Ast.Expr} {fe' : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {y : Int} (hkc : cmpIsInt kcm) (hR : pureVal ⟨L, A⟩ M R = some y)
    (hag : ∀ e₀, Sub e₀ R → ValsAgree ⟨L, A⟩ (storeMem M s.b n (convInt L.target kl r)) M e₀)
    (hav : LoadsAvoid ⟨L, A⟩ M s.b R) {v' : Int} (hw : wrapInt sg n (convInt L.target kl r) = v')
    {tb eb : Stmt}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.ite (.mk (.cmp o kcm (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd O
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP)
        sb) tL .lvalue lL) cL fL rL) tC catC lC) R fe') ty cat loc) tb eb) kk A stk M, log))
    (hbr : ∀ M', Fr L m₀ A (upd Sc x (.int v')) M' →
      I (.stmt (if cmpRes o (f (incVal L.target pre kl z r).toNat) y ≠ 0 then tb else eb) kk A stk M', log) →
      Reach (openLTS L E) I W Q
        (.stmt (if cmpRes o (f (incVal L.target pre kl z r).toNat) y ≠ 0 then tb else eb) kk A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (.mk (.cmp o kcm (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd O
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP)
        sb) tL .lvalue lL) cL fL rL) tC catC lC) R fe') ty cat loc) tb eb) kk A stk M, log) := by
  have hnk := hF.notK hK hl
  obtain ⟨k, hk⟩ : ∃ k : Nat, incVal L.target pre kl z r = k := ⟨_, (Int.toNat_of_nonneg h0).symm⟩
  have hkl' : k < len := by omega
  rw [hk, Int.toNat_natCast] at hbr
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay, hv] at hva
  obtain ⟨-, ⟨blk, hb, hal, hobj, hsz⟩, hc⟩ := hAr
  have hle : ne * k + ne ≤ ne * len := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hkl'
  let S : IAS :=
    { O := O, R := R, lv := .mk (.var (.local s.x)) t .lvalue l, pre := pre, inc := inc, k := kd, ct := ct,
      fe := fe, tyI := tyI, catI := catI, locI := locI, sz := ne, sub := false, tP := tP, catP := catP,
      locP := locP, sb := sb, tL := tL, lL := lL, ty := ty, cat := cat, loc := loc, bx := s.b, n := n, s := sg,
      al := al, x := z, r := r, kl := kl, bo := bo, o0 := off, off := off + ne * k, c := .int ne sge, alA := ne,
      w := .int 0, bs := [] }
  have hS : S.PtrOK L A M :=
    { inc := ⟨⟨.local s.x, t, l, rfl, hok.loc, hlo.1, hok.vol, hlo.2, hkl⟩, hva.2, kc, sg', w, hct, hkd, har⟩
      ptr := hO
      add := by
        show addPtr M _ ((if false then -incVal L.target pre kl z r else incVal L.target pre kl z r) * ne) = _
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [hk, show ((k : Int) * (ne : Int)) = ((ne * k : Nat) : Int) by
          push_cast; rw [Int.mul_comm]]
        exact addPtr_of_le (off := off) hb hal hobj (by omega)
      ne := hne
      vol := hvol
      agO := hagO
      avO := havO }
  let D : LdC := ⟨cL, fL, rL, tC, catC, lC, cL, fL, rL, tC, catC, lC⟩
  have hD : D.OK L A M S ne sge ne (f k) kC kC :=
    { vol := htv, tL := htL, tC := htC, tA := htC, acc := hacc
      cell := by
        rintro M' (rfl | rfl)
        · exact hc k hkl'
        · show cellValAt (storeMem M s.b n _) bo (off + ne * k) ne sge ne = _
          rw [cellValAt_storeMem_ne hne]; exact hc k hkl' }
  let C : IdxCmp := ⟨o, kcm, R, fe', ty, cat, loc, y⟩
  have hC : C.OK L A M S := { kc := hkc, rv := hR, agR := hag, avR := hav }
  have hF' := hw ▸ hF.store hl hlay (convInt L.target kl r)
  exact reach_iteIdx (S := S) (D := D) (C := C) hIK hS hD hC hnk hI (hbr _ hF')

end

/-! ### Over the frame, through a heap pointer -/

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem} {kk : Cont} {stk : List Frame}

/-- **The frame after a test through a heap pointer**: `x`'s slot updated,
the memory and the entry memory given the same choices, which keep every
choice the entry memory has (a memory with `q`'s class committed or
not). -/
theorem FrB.afterIdxH (hF : FrB heap L m₀ A Sc M) {x : String} {s : Slot} (hl : look Sc x = some s) {n : Nat}
    {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) (u : Int) {q : Ptr} {M' : Mem}
    (hM : HC q (storeMem M s.b n u) M') :
    FrB heap L { m₀ with ambChoice := M'.ambChoice } A (upd Sc x (.int (wrapInt sg n u))) M' ∧
      (∃ g, M' = { storeMem M s.b n u with ambChoice := g } ∧ { m₀ with ambChoice := M'.ambChoice } = { m₀ with ambChoice := g } ∧
        ∀ i v, m₀.ambChoice i = some v → g i = some v) := by
  have hmono : ∀ i v, m₀.ambChoice i = some v → M'.ambChoice i = some v := by
    intro i v h
    have h' : (storeMem M s.b n u).ambChoice i = some v := by
      rw [(storeMem_choice _ _ _ _).1, hF.choice.1]; exact h
    rcases hM with rfl | rfl
    · exact h'
    · exact commit_ambChoice_some h'
  refine ⟨?_, M'.ambChoice, hM.eq, rfl, hmono⟩
  have h := (hF.store hl hlay u).setChoice M'.ambChoice
  rwa [← hM.eq] at h

/-- **`while (O[I] op R) body` through a heap pointer** (`reach_vcg_whileIdx`,
cheapautom's `while (ptn[++i] > level)`, `ptn` a pointer parameter,
heap-allocated or not): `O`'s value is a pointer `q` to byte `off` of the
block `bo` (`PtrTo`; an ambiguous pointer such as `malloc`'s, with no
choice made yet, is one at `off = 0`), which holds `len` integers of `ne`
bytes from there (`IntsAt`). The index is in `0 ≤ index < len`, and 0
only when `q` is the block pointer itself. The test's first operand is
the element's lvalue conversion itself, so an element type that promotes
(`signed char`, C17 6.3.1.1p2) adds a node this rule does not take. `O`'s
and `R`'s values do not depend on the ambiguity choices (`ChoiceBlind`; a
variable's read, `ChoiceBlind.varRd`). The loop
goes on with `x` updated, in the memory after `x`'s store with `q`'s class
committed (the identity when it has a choice, or `q` is a block pointer),
and the entry memory given the same choices, which keep every choice it
had. -/
theorem reach_vcg_whileIdxH (hIK : IKeep I K) (hF : FrB heap L m₀ A Sc M) {x : String} {s : Slot}
    (hl : look Sc x = some s) {n : Nat}
    {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) {z : Int} (hv : s.v = .int z) {t : QualType}
    {l : SrcPos} (hlo : LayOK L A t (.int n sg al)) {kl : IntKind} (hkl : t.ty = .int kl) {pre inc : Bool}
    {kd : ArithKind} {ct : QualType} {fe : Bool} {kc : IntKind} {sg' : Bool} {w : Nat} {r : Int}
    (hct : ct.ty = .int kc) (hkd : arithIntOf kd = some (sg', w))
    (har : intArith (if inc then .add else .sub) sg' w (convInt L.target kc z) 1 = some r)
    {O : Ast.Expr} {q : Ptr} (hO : ptrVal ⟨L, A⟩ M O = some q) {bo : BlockId} {off : Nat} (hq : PtrTo M q bo off)
    (hagO : ∀ e₀, Sub e₀ O → ValsAgree ⟨L, A⟩ (storeMem M s.b n (convInt L.target kl r)) M e₀)
    (havO : LoadsAvoid ⟨L, A⟩ M s.b O) (hbO : ChoiceBlind ⟨L, A⟩ O)
    {ne : Nat} {sge : Bool} {len : Nat} {f : Nat → Int} (hAr : IntsAt M bo off ne sge len f) (hne : bo ≠ s.b)
    (h0 : 0 ≤ incVal L.target pre kl z r) (hlt : incVal L.target pre kl z r < len)
    (hz : 0 < incVal L.target pre kl z r ∨ q = .blk bo off .whole)
    {tyI : QualType} {catI : ValueCat} {locI : SrcPos} {tP : QualType} {catP : ValueCat} {locP : SrcPos}
    {sb : Bool} {tL : QualType} {lL : SrcPos} {kC : IntKind} (htL : tL.ty = .int kC)
    (htv : tL.quals.volatile = false) (hacc : accessOf L.target (L.enums A.unit) tL = some (.int ne sge, ne))
    (hvol : volFree ⟨L, A⟩ (.mk (.deref (.mk (.ptrAdd O (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l)
      kd ct fe) tyI catI locI) ne false) tP catP locP) sb) tL .lvalue lL) = true)
    {cL fL : Bool} {rL : List ConvKind} {tC : QualType} {catC : ValueCat} {lC : SrcPos} (htC : tC.ty = .int kC)
    {o : CmpOp} {kcm : CmpKind} {R : Ast.Expr} {fe' : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {y : Int} (hkc : cmpIsInt kcm) (hR : pureVal ⟨L, A⟩ M R = some y)
    (hag : ∀ e₀, Sub e₀ R → ValsAgree ⟨L, A⟩ (storeMem M s.b n (convInt L.target kl r)) M e₀)
    (hav : LoadsAvoid ⟨L, A⟩ M s.b R) (hbR : ChoiceBlind ⟨L, A⟩ R) {v' : Int}
    (hw : wrapInt sg n (convInt L.target kl r) = v')
    {body : Stmt}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.while (.mk (.cmp o kcm (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd O
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP)
        sb) tL .lvalue lL) cL fL rL) tC catC lC) R fe') ty cat loc) body) kk A stk M, log))
    (ht : cmpRes o (f (incVal L.target pre kl z r).toNat) y ≠ 0 → ∀ m₀' M',
      FrB heap L m₀' A (upd Sc x (.int v')) M' → HeapFrame M M' [s.b] →
      M' = (storeMem M s.b n (convInt L.target kl r)).commit q true →
      (∃ g, M' = { storeMem M s.b n (convInt L.target kl r) with ambChoice := g } ∧ m₀' = { m₀ with ambChoice := g } ∧
        ∀ i v, m₀.ambChoice i = some v → g i = some v) →
      I (.stmt body (.loopWhile (.mk (.cmp o kcm (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd O
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP)
        sb) tL .lvalue lL) cL fL rL) tC catC lC) R fe') ty cat loc) body kk) A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt body (.loopWhile (.mk (.cmp o kcm (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd O
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP)
        sb) tL .lvalue lL) cL fL rL) tC catC lC) R fe') ty cat loc) body kk) A stk M', log))
    (hf : cmpRes o (f (incVal L.target pre kl z r).toNat) y = 0 → ∀ m₀' M',
      FrB heap L m₀' A (upd Sc x (.int v')) M' → HeapFrame M M' [s.b] →
      M' = (storeMem M s.b n (convInt L.target kl r)).commit q true →
      (∃ g, M' = { storeMem M s.b n (convInt L.target kl r) with ambChoice := g } ∧ m₀' = { m₀ with ambChoice := g } ∧
        ∀ i v, m₀.ambChoice i = some v → g i = some v) →
      I (.stmt .null kk A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null kk A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.while (.mk (.cmp o kcm (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd O
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP)
        sb) tL .lvalue lL) cL fL rL) tC catC lC) R fe') ty cat loc) body) kk A stk M, log) := by
  have hnk := hF.notK hK hl
  obtain ⟨k, hk⟩ : ∃ k : Nat, incVal L.target pre kl z r = k := ⟨_, (Int.toNat_of_nonneg h0).symm⟩
  have hkl' : k < len := by omega
  rw [hk, Int.toNat_natCast] at ht hf
  rw [hk] at hz
  have hF₀ := hF
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay, hv] at hva
  obtain ⟨-, ⟨blk, hb, hal, hobj, -⟩, hc⟩ := hAr
  obtain ⟨blk', ints, hb', ⟨hn0, -, -, hrd, -⟩, -⟩ := cellValAt_some (hc k hkl')
  rw [hb] at hb'; cases hb'
  have hk0 : 0 ≤ ne * k := Nat.zero_le _
  let S : IAS :=
    { O := O, R := R, lv := .mk (.var (.local s.x)) t .lvalue l, pre := pre, inc := inc, k := kd, ct := ct,
      fe := fe, tyI := tyI, catI := catI, locI := locI, sz := ne, sub := false, tP := tP, catP := catP,
      locP := locP, sb := sb, tL := tL, lL := lL, ty := ty, cat := cat, loc := loc, bx := s.b, n := n, s := sg,
      al := al, x := z, r := r, kl := kl, bo := bo, o0 := off, off := off + ne * k, c := .int ne sge, alA := ne,
      w := .int 0, bs := [] }
  have hkk : S.kk L.target = ((ne * k : Nat) : Int) := by
    show (if false then -incVal L.target pre kl z r else incVal L.target pre kl z r) * (ne : Int) = _
    simp only [Bool.false_eq_true, ↓reduceIte]; rw [hk]; push_cast; rw [Int.mul_comm]
  have hS : S.PtrH L A M q :=
    { inc := ⟨⟨.local s.x, t, l, rfl, hok.loc, hlo.1, hok.vol, hlo.2, hkl⟩, hva.2, kc, sg', w, hct, hkd, har⟩
      ptr := hO
      pto := hq
      blk := ⟨blk, hb, hal, hobj, by show off ≤ blk.size; omega, by show off + ne * k ≤ blk.size; omega⟩
      add := by rw [hkk]; push_cast; rfl
      fix := by
        rcases hz with hz | rfl
        · left; rw [hkk]; have : 0 < ne * k := Nat.mul_pos (by omega) (by omega)
          exact_mod_cast this
        · exact .inr ⟨rfl, rfl⟩
      ne := hne
      vol := hvol
      agO := hagO
      avO := havO
      blO := .inr hbO }
  let D : LdC := ⟨cL, fL, rL, tC, catC, lC, cL, fL, rL, tC, catC, lC⟩
  have hD : D.OK L A M S ne sge ne (f k) kC kC :=
    { vol := htv, tL := htL, tC := htC, tA := htC, acc := hacc
      cell := by
        rintro M' (rfl | rfl)
        · exact hc k hkl'
        · show cellValAt (storeMem M s.b n _) bo (off + ne * k) ne sge ne = _
          rw [cellValAt_storeMem_ne hne]; exact hc k hkl' }
  let C : IdxCmp := ⟨o, kcm, R, fe', ty, cat, loc, y⟩
  have hC : C.OK L A M S := { kc := hkc, rv := hR, agR := hag, avR := hav }
  refine reach_whileIdxH (S := S) (D := D) (C := C) hIK hS hD hC hbR hnk hI (fun hz' M' hM => ?_)
    (fun hz' M' hM => ?_)
  · obtain ⟨hF', hg⟩ := hF₀.afterIdxH hl hlay (convInt L.target kl r) (.inr hM)
    rw [hw] at hF'
    exact ht hz' _ M' hF' (hS.frame (.inr rfl) (.inr hM)) hM hg
  · obtain ⟨hF', hg⟩ := hF₀.afterIdxH hl hlay (convInt L.target kl r) (.inr hM)
    rw [hw] at hF'
    exact hf hz' _ M' hF' (hS.frame (.inr rfl) (.inr hM)) hM hg


/-- **`if (O[I] op R) tb else eb` through a heap pointer** (`reach_vcg_iteIdx`;
fmptn's `if (lab[++i] < lmin)`, `lab` a pointer parameter, heap-allocated
or not), with `reach_vcg_whileIdxH`'s premises: `O`'s value is a pointer
`q` to byte `off` of the block `bo` (`PtrTo`; an ambiguous pointer such as
`malloc`'s, with no choice made yet, is one at `off = 0`), which holds
`len` integers of `ne` bytes from there (`IntsAt`). The index is in
`0 ≤ index < len`, and 0 only when `q` is the block pointer itself; the
test's first operand is the element's lvalue conversion itself, as in
`reach_vcg_whileIdxH`. `O`'s and `R`'s values do not depend on
the ambiguity choices (`ChoiceBlind`; a variable's read,
`ChoiceBlind.varRd`). The branch taken runs with `x` updated, in the
memory after `x`'s store with `q`'s class committed (the identity when it
has a choice, or `q` is a block pointer), and the entry memory given the
same choices, which keep every choice it had. -/
theorem reach_vcg_iteIdxH (hIK : IKeep I K) (hF : FrB heap L m₀ A Sc M) {x : String} {s : Slot}
    (hl : look Sc x = some s) {n : Nat}
    {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) {z : Int} (hv : s.v = .int z) {t : QualType}
    {l : SrcPos} (hlo : LayOK L A t (.int n sg al)) {kl : IntKind} (hkl : t.ty = .int kl) {pre inc : Bool}
    {kd : ArithKind} {ct : QualType} {fe : Bool} {kc : IntKind} {sg' : Bool} {w : Nat} {r : Int}
    (hct : ct.ty = .int kc) (hkd : arithIntOf kd = some (sg', w))
    (har : intArith (if inc then .add else .sub) sg' w (convInt L.target kc z) 1 = some r)
    {O : Ast.Expr} {q : Ptr} (hO : ptrVal ⟨L, A⟩ M O = some q) {bo : BlockId} {off : Nat} (hq : PtrTo M q bo off)
    (hagO : ∀ e₀, Sub e₀ O → ValsAgree ⟨L, A⟩ (storeMem M s.b n (convInt L.target kl r)) M e₀)
    (havO : LoadsAvoid ⟨L, A⟩ M s.b O) (hbO : ChoiceBlind ⟨L, A⟩ O)
    {ne : Nat} {sge : Bool} {len : Nat} {f : Nat → Int} (hAr : IntsAt M bo off ne sge len f) (hne : bo ≠ s.b)
    (h0 : 0 ≤ incVal L.target pre kl z r) (hlt : incVal L.target pre kl z r < len)
    (hz : 0 < incVal L.target pre kl z r ∨ q = .blk bo off .whole)
    {tyI : QualType} {catI : ValueCat} {locI : SrcPos} {tP : QualType} {catP : ValueCat} {locP : SrcPos}
    {sb : Bool} {tL : QualType} {lL : SrcPos} {kC : IntKind} (htL : tL.ty = .int kC)
    (htv : tL.quals.volatile = false) (hacc : accessOf L.target (L.enums A.unit) tL = some (.int ne sge, ne))
    (hvol : volFree ⟨L, A⟩ (.mk (.deref (.mk (.ptrAdd O (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l)
      kd ct fe) tyI catI locI) ne false) tP catP locP) sb) tL .lvalue lL) = true)
    {cL fL : Bool} {rL : List ConvKind} {tC : QualType} {catC : ValueCat} {lC : SrcPos} (htC : tC.ty = .int kC)
    {o : CmpOp} {kcm : CmpKind} {R : Ast.Expr} {fe' : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {y : Int} (hkc : cmpIsInt kcm) (hR : pureVal ⟨L, A⟩ M R = some y)
    (hag : ∀ e₀, Sub e₀ R → ValsAgree ⟨L, A⟩ (storeMem M s.b n (convInt L.target kl r)) M e₀)
    (hav : LoadsAvoid ⟨L, A⟩ M s.b R) (hbR : ChoiceBlind ⟨L, A⟩ R) {v' : Int}
    (hw : wrapInt sg n (convInt L.target kl r) = v')
    {tb eb : Stmt}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.ite (.mk (.cmp o kcm (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd O
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP)
        sb) tL .lvalue lL) cL fL rL) tC catC lC) R fe') ty cat loc) tb eb) kk A stk M, log))
    (hbr : ∀ m₀' M', FrB heap L m₀' A (upd Sc x (.int v')) M' → HeapFrame M M' [s.b] →
      M' = (storeMem M s.b n (convInt L.target kl r)).commit q true →
      (∃ g, M' = { storeMem M s.b n (convInt L.target kl r) with ambChoice := g } ∧ m₀' = { m₀ with ambChoice := g } ∧
        ∀ i v, m₀.ambChoice i = some v → g i = some v) →
      I (.stmt (if cmpRes o (f (incVal L.target pre kl z r).toNat) y ≠ 0 then tb else eb) kk A stk M', log) →
      Reach (openLTS L E) I W Q
        (.stmt (if cmpRes o (f (incVal L.target pre kl z r).toNat) y ≠ 0 then tb else eb) kk A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (.mk (.cmp o kcm (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd O
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) tyI catI locI) ne false) tP catP locP)
        sb) tL .lvalue lL) cL fL rL) tC catC lC) R fe') ty cat loc) tb eb) kk A stk M, log) := by
  have hnk := hF.notK hK hl
  obtain ⟨k, hk⟩ : ∃ k : Nat, incVal L.target pre kl z r = k := ⟨_, (Int.toNat_of_nonneg h0).symm⟩
  have hkl' : k < len := by omega
  rw [hk, Int.toNat_natCast] at hbr
  rw [hk] at hz
  have hF₀ := hF
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay, hv] at hva
  obtain ⟨-, ⟨blk, hb, hal, hobj, -⟩, hc⟩ := hAr
  obtain ⟨blk', ints, hb', ⟨hn0, -, -, hrd, -⟩, -⟩ := cellValAt_some (hc k hkl')
  rw [hb] at hb'; cases hb'
  have hk0 : 0 ≤ ne * k := Nat.zero_le _
  let S : IAS :=
    { O := O, R := R, lv := .mk (.var (.local s.x)) t .lvalue l, pre := pre, inc := inc, k := kd, ct := ct,
      fe := fe, tyI := tyI, catI := catI, locI := locI, sz := ne, sub := false, tP := tP, catP := catP,
      locP := locP, sb := sb, tL := tL, lL := lL, ty := ty, cat := cat, loc := loc, bx := s.b, n := n, s := sg,
      al := al, x := z, r := r, kl := kl, bo := bo, o0 := off, off := off + ne * k, c := .int ne sge, alA := ne,
      w := .int 0, bs := [] }
  have hkk : S.kk L.target = ((ne * k : Nat) : Int) := by
    show (if false then -incVal L.target pre kl z r else incVal L.target pre kl z r) * (ne : Int) = _
    simp only [Bool.false_eq_true, ↓reduceIte]; rw [hk]; push_cast; rw [Int.mul_comm]
  have hS : S.PtrH L A M q :=
    { inc := ⟨⟨.local s.x, t, l, rfl, hok.loc, hlo.1, hok.vol, hlo.2, hkl⟩, hva.2, kc, sg', w, hct, hkd, har⟩
      ptr := hO
      pto := hq
      blk := ⟨blk, hb, hal, hobj, by show off ≤ blk.size; omega, by show off + ne * k ≤ blk.size; omega⟩
      add := by rw [hkk]; push_cast; rfl
      fix := by
        rcases hz with hz | rfl
        · left; rw [hkk]; have : 0 < ne * k := Nat.mul_pos (by omega) (by omega)
          exact_mod_cast this
        · exact .inr ⟨rfl, rfl⟩
      ne := hne
      vol := hvol
      agO := hagO
      avO := havO
      blO := .inr hbO }
  let D : LdC := ⟨cL, fL, rL, tC, catC, lC, cL, fL, rL, tC, catC, lC⟩
  have hD : D.OK L A M S ne sge ne (f k) kC kC :=
    { vol := htv, tL := htL, tC := htC, tA := htC, acc := hacc
      cell := by
        rintro M' (rfl | rfl)
        · exact hc k hkl'
        · show cellValAt (storeMem M s.b n _) bo (off + ne * k) ne sge ne = _
          rw [cellValAt_storeMem_ne hne]; exact hc k hkl' }
  let C : IdxCmp := ⟨o, kcm, R, fe', ty, cat, loc, y⟩
  have hC : C.OK L A M S := { kc := hkc, rv := hR, agR := hag, avR := hav }
  refine reach_iteIdxH (S := S) (D := D) (C := C) hIK hS hD hC hbR hnk hI fun M' hM => ?_
  obtain ⟨hF', hg⟩ := hF₀.afterIdxH hl hlay (convInt L.target kl r) (.inr hM)
  rw [hw] at hF'
  exact hbr _ M' hF' (hS.frame (.inr rfl) (.inr hM)) hM hg
end

attribute [c_enter_rule] reach_vcg_whileIdx

end VerifiedCC.Logic.VCG
