/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachStmt
import TrackerTheorems.Logic.Keeps
import TrackerTheorems.Logic.Stack

/-!
# Reach statement rules: sequencing, blocks, declarations, `if`, `return`, assignment

The twins of the rest of `VerifiedCCLogic/Rules.lean` (from the nauty
lead's `nextelement` proof, restated in this library's conventions: `hIK`
first, the `Exec` rule's premises, `¬ K b` for a store's block, `I` at the
first state, each continuation given `I` at its own).

* Sequencing and the ends of blocks and passes: `reach_nullSeq`,
  `reach_nullSeqEnd`, `reach_nullEnd`, `reach_nullWhile`, `reach_nullFor`,
  `reach_forNone`.
* Blocks: `reach_block` (its objects pushed above every protected block,
  `Kept.allocLocals`), `reach_block_nil`.
* `reach_initNone` (the bytes kept or reset, `Kept.resetOf`), `reach_ite`,
  `reach_ret`, `reach_assign`, `reach_assignStmt`, `reach_nullForAssign`,
  and the `_auto` forms.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

namespace Kept
variable {K : BlockId → Prop}

/-- A block's bytes kept or reset (`ResetOf`), the block not protected. -/
theorem resetOf {m m' : Mem} {b : BlockId} {n : Nat} (h : ResetOf m b n m') (hk : ¬ K b) : Kept K m m' := by
  rcases h with rfl | ⟨blk, hb, -, -, rfl⟩
  · exact refl _
  · exact update hb rfl fun h => absurd h hk

/-- **A block's objects allocated** (`AllocLocals`), in a memory with no
block at or above `next` (`Mem.Fresh`), above every protected block. -/
theorem allocLocals {L : Linked} {a : Act} {m : Mem} {xs : List String} {a' : Act} {m' : Mem} {bs : List BlockId}
    (h : AllocLocals L a m xs a' m' bs) : Mem.Fresh m → (∀ b, K b → b < m.next) → Kept K m m' := by
  induction h with
  | nil => intro _ _; exact refl _
  | @cons a₀ m₀ x xs₀ lv n a₁ m₁ bs₁ hlv hn _ _ ih =>
    intro hf hK
    have hk : ¬ K m₀.next := fun h => Nat.lt_irrefl _ (hK _ h)
    refine (alloc hk (hf _ (Nat.le_refl _)) _ _ _ _ _ _).trans (ih (fresh_alloc hf) fun b hb => ?_)
    simp only [Mem.alloc]; exact Nat.lt_succ_of_lt (hK b hb)

end Kept

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}

/-! ### Steps to the only successor -/

theorem reach_nullSeq (hIK : IKeep I K) {s : Stmt} {rest k a stk m}
    (hI : I (.stmt .null (.seq (s :: rest) k) a stk m, log))
    (h : I (.stmt s (.seq rest k) a stk m, log) → Reach (openLTS L E) I W Q (.stmt s (.seq rest k) a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt .null (.seq (s :: rest) k) a stk m, log) :=
  Only.reachSame hIK only_nullSeq rfl rfl hI h

theorem reach_nullSeqEnd (hIK : IKeep I K) {k a stk m} (hI : I (.stmt .null (.seq [] k) a stk m, log))
    (h : I (.stmt .null k a stk m, log) → Reach (openLTS L E) I W Q (.stmt .null k a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt .null (.seq [] k) a stk m, log) :=
  Only.reachSame hIK only_nullSeqEnd rfl rfl hI h

/-- **The end of a block**, its objects freed. -/
theorem reach_nullEnd (hIK : IKeep I K) {bs k a stk m} (hI : I (.stmt .null (.endBlock bs k) a stk m, log))
    (h : I (.stmt .null k a stk (m.freeAll bs), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (m.freeAll bs), log)) :
    Reach (openLTS L E) I W Q (.stmt .null (.endBlock bs k) a stk m, log) :=
  Only.reachI hIK only_nullEnd rfl rfl (Kept.freeAll m bs) hI h

theorem reach_nullWhile (hIK : IKeep I K) {c body k a stk m} (hI : I (.stmt .null (.loopWhile c body k) a stk m, log))
    (h : I (.stmt (.while c body) k a stk m, log) → Reach (openLTS L E) I W Q (.stmt (.while c body) k a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt .null (.loopWhile c body k) a stk m, log) :=
  Only.reachSame hIK only_nullWhile rfl rfl hI h

theorem reach_nullFor (hIK : IKeep I K) {c : Option Ast.Expr} {body : Stmt} {i : ForInit} {k a stk m}
    (hI : I (.stmt .null (.loopFor c none body i k) a stk m, log))
    (h : I (.stmt (.for c none body i) k a stk m, log) →
      Reach (openLTS L E) I W Q (.stmt (.for c none body i) k a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt .null (.loopFor c none body i k) a stk m, log) :=
  Only.reachSame hIK ⟨.nullFor, by intro l s hs; cases hs <;> simp_all⟩ rfl rfl hI h

/-- **A `for` loop with no condition** enters its body. -/
theorem reach_forNone (hIK : IKeep I K) {st : Option Ast.Expr} {body : Stmt} {i : ForInit} {k a stk m}
    (hI : I (.stmt (.for none st body i) k a stk m, log))
    (h : I (.stmt body (.loopFor none st body i k) a stk m, log) →
      Reach (openLTS L E) I W Q (.stmt body (.loopFor none st body i k) a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt (.for none st body i) k a stk m, log) :=
  Only.reachSame hIK ⟨.forNone, by intro l s hs; cases hs <;> simp_all⟩ rfl rfl hI h

/-! ### Blocks -/

/-- **Entering a block** (`exec_block`): its objects are pushed above
every protected block, in a memory with no block at or above `next`. -/
theorem reach_block (hIK : IKeep I K) {xs body k a stk m a' m' bs} (hal : AllocLocals L a m xs.toList a' m' bs)
    (hf : Mem.Fresh m) (hK : ∀ b, K b → b < m.next) (hI : I (.stmt (.block xs body) k a stk m, log))
    (h : I (.stmt .null (.seq body.toList (.endBlock bs k)) a' stk m', log) →
      Reach (openLTS L E) I W Q (.stmt .null (.seq body.toList (.endBlock bs k)) a' stk m', log)) :
    Reach (openLTS L E) I W Q (.stmt (.block xs body) k a stk m, log) := by
  refine Only.reachI hIK ⟨.block hal, ?_⟩ rfl rfl (Kept.allocLocals hal hf hK) hI h
  intro l s hs
  cases hs with
  | block hal' => obtain ⟨rfl, rfl, rfl⟩ := allocLocals_det hal hal'; exact ⟨rfl, rfl⟩
  | blockUB _ hn => exact absurd ⟨_, _, _, hal⟩ hn

/-- **A block with no objects.** -/
theorem reach_block_nil (hIK : IKeep I K) {body k a stk m} (hI : I (.stmt (.block #[] body) k a stk m, log))
    (h : I (.stmt .null (.seq body.toList (.endBlock [] k)) a stk m, log) →
      Reach (openLTS L E) I W Q (.stmt .null (.seq body.toList (.endBlock [] k)) a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt (.block #[] body) k a stk m, log) := by
  refine Only.reachSame hIK ⟨.block .nil, ?_⟩ rfl rfl hI h
  intro l s hs
  cases hs with
  | block hal' => obtain ⟨rfl, rfl, rfl⟩ := allocLocals_det .nil hal'; exact ⟨rfl, rfl⟩
  | blockUB _ hn => exact absurd ⟨_, _, _, .nil⟩ hn

/-! ### Declarations, `if`, `return` -/

/-- **A declaration with no initialiser** (`exec_initNone`) of an object
not holding a composite (`holdsComp = false`; not `struct S x;`): every
execution goes on from the object's bytes kept or reset, the block not
protected. -/
theorem reach_initNone (hIK : IKeep I K) {x : String} {k a stk m} {b : BlockId} {lv : LocalVar} {n : Nat}
    (hb : a.locals x = some b) (hlv : a.localVar x = some lv) (hcomp : holdsComp lv.type.ty = false)
    (hn : objSize L.target (L.comps a.unit) (L.enums a.unit) lv.type.ty = some n) (hK : ¬ K b)
    (hI : I (.stmt (.init x #[]) k a stk m, log))
    (h : ∀ m', ResetOf m b n m' → I (.stmt .null k a stk m', log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk m', log)) :
    Reach (openLTS L E) I W Q (.stmt (.init x #[]) k a stk m, log) := by
  refine reach_silent hI ⟨_, .initS hb hlv (.inl hcomp)⟩ (fun l st hs => by cases hs <;> rfl) ?_
  intro st hs
  cases hs with
  | initS hb' hlv' =>
    rw [hb] at hb'; cases hb'; rw [hlv] at hlv'; cases hlv'
    refine Only.reachSame hIK ⟨.initNil, by intro l st hs; cases hs <;> simp_all⟩ rfl rfl
      (hIK.same rfl rfl hI) (h m (.inl rfl))
  | initAgg hb' hlv' hc' => rw [hlv] at hlv'; cases hlv'; simp [hcomp] at hc'
  | initIndet hb' hlv' hn' hblk hal hsz =>
    rw [hb] at hb'; cases hb'; rw [hlv] at hlv'; cases hlv'; rw [hn] at hn'; cases hn'
    have hr : ResetOf m b n _ := .inr ⟨_, hblk, hal, hsz, rfl⟩
    exact h _ hr (hIK.of_kept rfl hI rfl (Kept.resetOf hr hK) (HeapSame.update_same (blk' := Mem.setBytes _ _ _) hblk rfl rfl rfl rfl).ok)

/-- **A declaration with no initialiser**, as a postcondition
(`exec_initNone_post`), of an object not holding a composite
(`holdsComp = false`): every execution reaches the object's bytes kept or
reset, with `I` there. -/
theorem reach_initNone_post (hIK : IKeep I K) {x : String} {k a stk m} {b : BlockId} {lv : LocalVar} {n : Nat}
    (hb : a.locals x = some b) (hlv : a.localVar x = some lv) (hcomp : holdsComp lv.type.ty = false)
    (hn : objSize L.target (L.comps a.unit) (L.enums a.unit) lv.type.ty = some n) (hK : ¬ K b)
    (hI : I (.stmt (.init x #[]) k a stk m, log)) :
    Reach (openLTS L E) I W (fun q => ∃ m', ResetOf m b n m' ∧ q = (.stmt .null k a stk m', log) ∧ I q)
      (.stmt (.init x #[]) k a stk m, log) :=
  reach_initNone hIK hb hlv hcomp hn hK hI fun m' hr hI' => .done ⟨m', hr, rfl, hI'⟩

/-- **`if (c) t else e`** of a pure condition (`exec_ite`). -/
theorem reach_ite (hIK : IKeep I K) {c : Ast.Expr} {t e : Stmt} {k a stk m} {x : Int}
    (hv : pureVal ⟨L, a⟩ m c = some x) (hI : I (.stmt (.ite c t e) k a stk m, log))
    (ht : x ≠ 0 → I (.stmt t k a stk m, log) → Reach (openLTS L E) I W Q (.stmt t k a stk m, log))
    (hf : x = 0 → I (.stmt e k a stk m, log) → Reach (openLTS L E) I W Q (.stmt e k a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite c t e) k a stk m, log) := by
  refine reach_test hIK (s₁ := .stmt t k a stk m) (s₂ := .stmt e k a stk m) notAsm_ite hv
    ⟨.iteS, by intro l s hs; cases hs <;> simp_all⟩ rfl (fun fp => ?_) rfl rfl hI ht hf
  have := only_iteV (L := L) (E := E) (log := log) (x := x) (fp := fp) (t := t) (e := e) (k := k) (a := a)
    (stk := stk) (m := m)
  by_cases hx : x = 0 <;> simp_all

/-- **`return e`** of a pure expression (`exec_ret`). -/
theorem reach_ret (hIK : IKeep I K) {e : Ast.Expr} {k a stk m} {x : Int} (hv : pureVal ⟨L, a⟩ m e = some x)
    (hI : I (.stmt (.ret (some e)) k a stk m, log))
    (h : I (.ret (.int x) k a stk m, log) → Reach (openLTS L E) I W Q (.ret (.int x) k a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt (.ret (some e)) k a stk m, log) := by
  refine Only.reachSame hIK only_retSome rfl rfl hI fun hI₀ => reach_pure hIK notAsm_ret (by simp [hv]) hI₀ ?_
  rintro _ ⟨v, fp, hv', -, rfl⟩ hI₁
  rw [hv] at hv'; cases hv'
  exact Only.reachSame hIK only_retV rfl rfl hI₁ h

/-! ### Assignment -/

/-- The memories of an assignment's evaluation: before and after its store. -/
theorem AS.mem {X : Ctx} {m : Mem} {lhs rhs : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {b n : Nat} {v : Int} {r : RExpr} {m' : Mem} (h : AS X m lhs rhs ty cat loc b n v r m') :
    m' = m ∨ m' = storeMem m b n v := by
  cases h <;> simp

/-- **An assignment evaluates silently**, its store made (`exec_assign`),
into a block not protected. -/
theorem reach_assign (hIK : IKeep I K) {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {b n : Nat} {s : Bool} {al : Nat}
    {v : Int} (ha : Asg ⟨L, a⟩ m lhs rhs b n s al v) {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {c : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm c) (hK : ¬ K b)
    (hI : I (.expr (.src (.mk (.assign lhs rhs) ty cat loc)) c k a stk m, log))
    (hk : ∀ fp, I (.expr (.val (.int v) fp) c k a stk (storeMem m b n v), log) →
      Reach (openLTS L E) I W Q (.expr (.val (.int v) fp) c k a stk (storeMem m b n v), log)) :
    Reach (openLTS L E) I W Q (.expr (.src (.mk (.assign lhs rhs) ty cat loc)) c k a stk m, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src (.mk (.assign lhs rhs) ty cat loc)) c k a stk m) rfl
    (AS ⟨L, a⟩ m lhs rhs ty cat loc b n v) (asgW lhs rhs) ?_ ?_ ?_ hI ?_ _ _ .src
  · intro r m' h
    rcases AS.mem h with rfl | rfl
    · exact Kept.refl _
    · exact Kept.storeMem hK _ _
  · intro r m' h hd; exact step_AS_exists ha h hd
  · intro r m' h hd l st hs; exact step_AS ha h hd hc hs
  · intro r m' h hd hI'
    cases h with
    | done => exact hk _ hI'
    | _ => simp [RExpr.done] at hd

/-- **An assignment statement** (`exec_assignStmt`), into a block not protected. -/
theorem reach_assignStmt (hIK : IKeep I K) {lhs rhs : Ast.Expr} {ty cat loc} {k a stk m} {b n s al v}
    (ha : Asg ⟨L, a⟩ m lhs rhs b n s al v) (hK : ¬ K b)
    (hI : I (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k a stk m, log))
    (h : I (.stmt .null k a stk (storeMem m b n v), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (storeMem m b n v), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k a stk m, log) :=
  Only.reachSame hIK only_exprS rfl rfl hI fun hI₀ =>
    reach_assign hIK ha notAsm_discard hK hI₀ fun _ hI₁ => Only.reachSame hIK only_discardV rfl rfl hI₁ h

/-- **A `for` step that is an assignment** (`exec_nullForAssign`), into a block not protected. -/
theorem reach_nullForAssign (hIK : IKeep I K) {c : Option Ast.Expr} {lhs rhs : Ast.Expr} {ty cat loc} {body : Stmt}
    {i : ForInit} {k a stk m} {b n s al v} (ha : Asg ⟨L, a⟩ m lhs rhs b n s al v) (hK : ¬ K b)
    (hI : I (.stmt .null (.loopFor c (some (.mk (.assign lhs rhs) ty cat loc)) body i k) a stk m, log))
    (h : I (.stmt (.for c (some (.mk (.assign lhs rhs) ty cat loc)) body i) k a stk (storeMem m b n v), log) →
      Reach (openLTS L E) I W Q
        (.stmt (.for c (some (.mk (.assign lhs rhs) ty cat loc)) body i) k a stk (storeMem m b n v), log)) :
    Reach (openLTS L E) I W Q (.stmt .null (.loopFor c (some (.mk (.assign lhs rhs) ty cat loc)) body i k) a stk m,
      log) :=
  reach_nullForStep hIK hI fun hI₀ =>
    reach_assign hIK ha notAsm_forStep hK hI₀ fun _ hI₁ => Only.reachSame hIK only_forStepV rfl rfl hI₁ h

/-! ### The forms with computed values -/

theorem reach_assignStmt_auto (hIK : IKeep I K) {lhs rhs : Ast.Expr} {ty cat loc} {k a stk m} {r : VarRef}
    {t : QualType} {l : SrcPos} {b n s al} (hl : lhs = .mk (.var r) t .lvalue l) (hb : refBlock ⟨L, a⟩ r = some b)
    (ht : intTy t = true) (hd : declVol ⟨L, a⟩ r = false)
    (hacc : accessOf L.target (L.enums a.unit) t = some (.int n s, al)) (hc : CellAt m b n al)
    (hv : (pureVal ⟨L, a⟩ m rhs).isSome) (hK : ¬ K b)
    (hI : I (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k a stk m, log))
    (h : I (.stmt .null k a stk (storeMem m b n (valOf L a m rhs)), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (storeMem m b n (valOf L a m rhs)), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k a stk m, log) :=
  reach_assignStmt hIK ⟨⟨r, t, l, hl, hb, ht, hd, hacc⟩, hc, pureVal_valOf hv⟩ hK hI h

theorem reach_nullForAssign_auto (hIK : IKeep I K) {c : Option Ast.Expr} {lhs rhs : Ast.Expr} {ty cat loc}
    {body : Stmt} {i : ForInit} {k a stk m} {r : VarRef} {t : QualType} {l : SrcPos} {b n s al}
    (hl : lhs = .mk (.var r) t .lvalue l) (hb : refBlock ⟨L, a⟩ r = some b) (ht : intTy t = true)
    (hd : declVol ⟨L, a⟩ r = false) (hacc : accessOf L.target (L.enums a.unit) t = some (.int n s, al))
    (hc : CellAt m b n al) (hv : (pureVal ⟨L, a⟩ m rhs).isSome) (hK : ¬ K b)
    (hI : I (.stmt .null (.loopFor c (some (.mk (.assign lhs rhs) ty cat loc)) body i k) a stk m, log))
    (h : I (.stmt (.for c (some (.mk (.assign lhs rhs) ty cat loc)) body i) k a stk
        (storeMem m b n (valOf L a m rhs)), log) →
      Reach (openLTS L E) I W Q (.stmt (.for c (some (.mk (.assign lhs rhs) ty cat loc)) body i) k a stk
        (storeMem m b n (valOf L a m rhs)), log)) :
    Reach (openLTS L E) I W Q (.stmt .null (.loopFor c (some (.mk (.assign lhs rhs) ty cat loc)) body i k) a stk m,
      log) :=
  reach_nullForAssign hIK ⟨⟨r, t, l, hl, hb, ht, hd, hacc⟩, hc, pureVal_valOf hv⟩ hK hI h

theorem reach_ite_auto (hIK : IKeep I K) {c : Ast.Expr} {t e : Stmt} {k a stk m} (hv : (pureVal ⟨L, a⟩ m c).isSome)
    (hI : I (.stmt (.ite c t e) k a stk m, log))
    (ht : valOf L a m c ≠ 0 → I (.stmt t k a stk m, log) → Reach (openLTS L E) I W Q (.stmt t k a stk m, log))
    (hf : valOf L a m c = 0 → I (.stmt e k a stk m, log) → Reach (openLTS L E) I W Q (.stmt e k a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite c t e) k a stk m, log) :=
  reach_ite hIK (pureVal_valOf hv) hI ht hf

theorem reach_ret_auto (hIK : IKeep I K) {e : Ast.Expr} {k a stk m} (hv : (pureVal ⟨L, a⟩ m e).isSome)
    (hI : I (.stmt (.ret (some e)) k a stk m, log))
    (h : I (.ret (.int (valOf L a m e)) k a stk m, log) →
      Reach (openLTS L E) I W Q (.ret (.int (valOf L a m e)) k a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt (.ret (some e)) k a stk m, log) :=
  reach_ret hIK (pureVal_valOf hv) hI h

end

end VerifiedCC.Logic.VCG
