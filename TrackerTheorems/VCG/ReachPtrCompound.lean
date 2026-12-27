/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.FrameStore
import TrackerTheorems.VCG.ReachAsg
import VerifiedCCLogic.PtrCompound
import VerifiedCCLogic.Comma

/-!
# Reach rules: forms, `p += n`, the comma, and their frame rules

The twins of `VerifiedCCLogic/Forms.lean`, `PtrCompound.lean` and
`Comma.lean` under a state-and-trace invariant `I` kept by the changes of
memory that keep the protected blocks `K` (`IKeep`), in the convention of
`ReachStmt.lean`.

* `reach_forms`, `reach_formsStmt`, `reach_formsForStep`: an evaluation
  over forms (`Forms`) whose memories keep `K` of the first, as an
  expression, an expression statement, and a `for` step.
* `reach_ptrCompound`, `reach_ptrCompoundStmt`, `reach_nullForPtrCompound`:
  `p += n`, `p -= n` on a pointer variable whose cell is not protected.
* `reach_nullForIncPtrCompound`: the `for` step `++i, p += n`
  (densenauty's `++i, gi += m`); `reach_asgAsgStmt`: the statement
  `x = e₁, y = e₂;` (its for-init `i = 0, gi = g`).
* Over the frame (`@[c_stmt]`): `reach_vcg_ptrCompoundStmt` and
  `reach_vcg_nullForPtrCompound` for a pointer slot,
  `reach_vcg_ptrCompoundStatic` for a static pointer variable below the
  entry memory's `next` (processnode's `fmptr -= 2*M`; `Fr.setMem_lt`),
  `reach_vcg_nullForIncPtrCompound` for `++i, p += n` over an integer and
  a pointer slot, `reach_vcg_assignPtr` for `p = e;` and
  `reach_vcg_asgIntPtr` for `i = e₁, p = e₂;`. The pointer's move is
  `addPtr`'s (C17 6.5.6p8, the model's `PtrAdd`: within the live object or
  one past its end), a premise; the premises read after a first store
  are stated over the frame that store gives, so that `c_val` computes
  them (`∀ M, Fr .. M → ..`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- An `addPtr` reads only the blocks' metadata, which a byte write keeps. -/
theorem addPtr_setMem (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) (q : Ptr) (k : Int) :
    addPtr (setMem m b off bs) q k = addPtr m q k := by
  have hblk : ∀ b' o s, addPtr (setMem m b off bs) (.blk b' o s) k = addPtr m (.blk b' o s) k := by
    intro b' o s
    by_cases h : b' = b
    · subst h
      simp only [addPtr, setMem_blocks, ↓reduceIte]
      cases m.blocks b' with
      | none => rfl
      | some blk => simp only [Option.map, Mem.setBytes]; split <;> split <;> simp_all [Block.isObject]
    · simp only [addPtr, setMem_blocks, h, ↓reduceIte]
  cases q with
  | blk b' o s => exact hblk b' o s
  | amb b₁ b₂ i s => rw [addPtr_amb, addPtr_amb, hblk, setMem_choiceOf]
  | _ => simp [addPtr]

/-- A local variable not declared `volatile` designates no volatile object. -/
theorem volFree_local {X : Ctx} {x : String} {t : QualType} {l : SrcPos} (h : declVol X (.local x) = false) :
    volFree X (.mk (.var (.local x)) t .lvalue l) = true := by
  simp only [declVol] at h
  cases e : X.act.localVar x <;> simp_all [volFree, namedObj]

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}

/-! ### Forms -/

/-- **An evaluation over forms** whose memories keep `K` of the first runs
to its done forms (`Forms.exec`). -/
theorem reach_forms (hIK : IKeep I K) {a : Act} {F : RExpr → Mem → Prop} {μ : RExpr → Nat} (hF : Forms L a F μ)
    {c : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm c) {r : RExpr} {m : Mem} (h0 : F r m)
    (hkept : ∀ r' M, F r' M → Kept K m M) (hI : I (.expr r c k a stk m, log))
    (hk : ∀ r' M, F r' M → r'.done.isSome → I (.expr r' c k a stk M, log) →
      Reach (openLTS L E) I W Q (.expr r' c k a stk M, log)) :
    Reach (openLTS L E) I W Q (.expr r c k a stk m, log) :=
  reach_exprInv hIK (s₀ := .expr r c k a stk m) rfl F μ hkept (fun _ _ h hd => hF.hex h hd)
    (fun _ _ h hd _ _ hs => hF.hstep h hd hc hs) hI hk r m h0

/-- **An expression statement over forms** whose done forms are values
(`Forms.execStmt`). -/
theorem reach_formsStmt (hIK : IKeep I K) {a : Act} {F : RExpr → Mem → Prop} {μ : RExpr → Nat} (hF : Forms L a F μ)
    {e : Ast.Expr} {k : Cont} {stk : List Frame} {m : Mem} (h0 : F (.src e) m)
    (hv : ∀ r M, F r M → r.done.isSome → ∃ v fp, r = .val v fp) (hkept : ∀ r M, F r M → Kept K m M)
    (hI : I (.stmt (.expr e) k a stk m, log))
    (hk : ∀ r M, F r M → r.done.isSome → I (.stmt .null k a stk M, log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr e) k a stk m, log) :=
  Only.reachSame hIK only_exprS rfl rfl hI fun hI₀ =>
    reach_forms hIK hF notAsm_discard h0 hkept hI₀ fun r M h hd hI₁ => by
      obtain ⟨v, fp, rfl⟩ := hv r M h hd
      exact Only.reachSame hIK only_discardV rfl rfl hI₁ (hk _ M h hd)

/-- **A `for` step over forms** whose done forms are values
(`Forms.execForStep`). -/
theorem reach_formsForStep (hIK : IKeep I K) {a : Act} {F : RExpr → Mem → Prop} {μ : RExpr → Nat}
    (hF : Forms L a F μ) {cnd : Option Ast.Expr} {e : Ast.Expr} {body : Stmt} {i : ForInit} {k : Cont}
    {stk : List Frame} {m : Mem} (h0 : F (.src e) m)
    (hv : ∀ r M, F r M → r.done.isSome → ∃ v fp, r = .val v fp) (hkept : ∀ r M, F r M → Kept K m M)
    (hI : I (.stmt .null (.loopFor cnd (some e) body i k) a stk m, log))
    (hk : ∀ r M, F r M → r.done.isSome → I (.stmt (.for cnd (some e) body i) k a stk M, log) →
      Reach (openLTS L E) I W Q (.stmt (.for cnd (some e) body i) k a stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt .null (.loopFor cnd (some e) body i k) a stk m, log) :=
  reach_nullForStep hIK hI fun hI₀ =>
    reach_forms hIK hF notAsm_forStep h0 hkept hI₀ fun r M h hd hI₁ => by
      obtain ⟨v, fp, rfl⟩ := hv r M h hd
      exact Only.reachSame hIK only_forStepV rfl rfl hI₁ (hk _ M h hd)

/-- The memories of `A, B`'s forms keep `K` of the first when its
operands' do. -/
theorem _root_.VerifiedCC.Logic.CmF.kept {A B : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {FA FB : RExpr → Mem → Prop}
    {m : Mem} (hA : ∀ r M, FA r M → Kept K m M) (hB : ∀ r M, FB r M → Kept K m M) :
    ∀ r M, CmF A B ty cat loc FA FB r M → Kept K m M := by
  intro r M h
  cases h with
  | src h => exact hA _ _ h
  | left h => exact hA _ _ h
  | right h => exact hB _ _ h
  | lift h => exact hB _ _ h
  | pval h => exact hB _ _ h
  | done h => exact hB _ _ h

/-! ### The forms of the operations -/

section
variable {a : Act} {m : Mem}

theorem _root_.VerifiedCC.Logic.PCS.kept {lhs rhs : Ast.Expr} {sz : Nat} {sub : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {b : BlockId} {w : Ptr} (hK : ¬ K b) {r : RExpr} {M : Mem} (h : PCS ⟨L, a⟩ m lhs rhs sz sub ty cat loc b w r M) :
    Kept K m M := by
  cases h <;> first | exact Kept.refl _ | exact Kept.storePtrMem hK _ _

theorem _root_.VerifiedCC.Logic.IS.kept {pre inc : Bool} {lhs : Ast.Expr} {kd : ArithKind} {ct : QualType} {fe : Bool} {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} {b : BlockId} {n : Nat} {v w : Int} (hK : ¬ K b) {r : RExpr} {M : Mem}
    (h : IS ⟨L, a⟩ m pre inc lhs kd ct fe ty cat loc b n v w r M) : Kept K m M := by
  cases h <;> first | exact Kept.refl _ | exact Kept.storeMem hK _ _

theorem _root_.VerifiedCC.Logic.ASL.kept {lhs rhs : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {b : BlockId} {off : Nat}
    {w : Val} {bs : List AByte} (hK : ¬ K b) {r : RExpr} {M : Mem}
    (h : ASL ⟨L, a⟩ m lhs rhs ty cat loc b off w bs r M) : Kept K m M := by
  cases h <;> first | exact Kept.refl _ | exact Kept.setMem hK _ _

end

/-! ### `p += n`, `p -= n` -/

section
variable {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {sub : Bool} {sz : Nat} {b : BlockId} {al : Nat} {q : Ptr}
  {y : Int} {q' : Ptr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}

/-- **`p += n`, `p -= n` on a pointer variable evaluates silently** to the
new pointer, stored into the variable's cell, a block not protected
(`exec_ptrCompound`). -/
theorem reach_ptrCompound (hIK : IKeep I K) (ha : PCpd ⟨L, a⟩ m lhs rhs sub sz b al q y q') {c : ExprCont}
    {kc : Cont} {stk : List Frame} (hc : NotAsm c) (hK : ¬ K b)
    (hI : I (.expr (.src (.mk (.ptrCompoundAssign lhs rhs sz sub) ty cat loc)) c kc a stk m, log))
    (hk : ∀ fp, I (.expr (.val (.ptr q') fp) c kc a stk (storePtrMem m b 0 q'), log) →
      Reach (openLTS L E) I W Q (.expr (.val (.ptr q') fp) c kc a stk (storePtrMem m b 0 q'), log)) :
    Reach (openLTS L E) I W Q (.expr (.src (.mk (.ptrCompoundAssign lhs rhs sz sub) ty cat loc)) c kc a stk m, log) :=
  reach_forms hIK ha.forms hc .src (fun _ _ h => h.kept hK) hI fun _ _ h hd hI' => by
    obtain ⟨fp, rfl, rfl⟩ := h.done_inv hd
    exact hk fp hI'

/-- **A pointer compound assignment statement** (`exec_ptrCompoundStmt`). -/
theorem reach_ptrCompoundStmt (hIK : IKeep I K) (ha : PCpd ⟨L, a⟩ m lhs rhs sub sz b al q y q') {k : Cont}
    {stk : List Frame} (hK : ¬ K b)
    (hI : I (.stmt (.expr (.mk (.ptrCompoundAssign lhs rhs sz sub) ty cat loc)) k a stk m, log))
    (h : I (.stmt .null k a stk (storePtrMem m b 0 q'), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (storePtrMem m b 0 q'), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.ptrCompoundAssign lhs rhs sz sub) ty cat loc)) k a stk m, log) :=
  reach_formsStmt hIK ha.forms .src (fun _ _ h hd => by obtain ⟨fp, rfl, -⟩ := h.done_inv hd; exact ⟨_, _, rfl⟩)
    (fun _ _ h => h.kept hK) hI fun _ _ hf hd hI' => by
      obtain ⟨fp, rfl, rfl⟩ := hf.done_inv hd
      exact h hI'

/-- **A `for` step that is a pointer compound assignment**
(`exec_nullForPtrCompound`). -/
theorem reach_nullForPtrCompound (hIK : IKeep I K) (ha : PCpd ⟨L, a⟩ m lhs rhs sub sz b al q y q')
    {cnd : Option Ast.Expr} {body : Stmt} {i : ForInit} {k : Cont} {stk : List Frame} (hK : ¬ K b)
    (hI : I (.stmt .null (.loopFor cnd (some (.mk (.ptrCompoundAssign lhs rhs sz sub) ty cat loc)) body i k) a stk m,
      log))
    (h : I (.stmt (.for cnd (some (.mk (.ptrCompoundAssign lhs rhs sz sub) ty cat loc)) body i) k a stk
        (storePtrMem m b 0 q'), log) →
      Reach (openLTS L E) I W Q (.stmt (.for cnd (some (.mk (.ptrCompoundAssign lhs rhs sz sub) ty cat loc)) body i) k
        a stk (storePtrMem m b 0 q'), log)) :
    Reach (openLTS L E) I W Q
      (.stmt .null (.loopFor cnd (some (.mk (.ptrCompoundAssign lhs rhs sz sub) ty cat loc)) body i k) a stk m, log) :=
  reach_formsForStep hIK ha.forms .src (fun _ _ h hd => by obtain ⟨fp, rfl, -⟩ := h.done_inv hd; exact ⟨_, _, rfl⟩)
    (fun _ _ h => h.kept hK) hI fun _ _ hf hd hI' => by
      obtain ⟨fp, rfl, rfl⟩ := hf.done_inv hd
      exact h hI'

end

/-! ### The comma: `++i, p += n` and `x = e₁, y = e₂` -/

section
variable {a : Act} {m : Mem}

/-- **The `for` step `++i, p += n`** (`i++`, `--i`, … and `p += n`,
`p -= n`): the increment's store into `b₁`, then the pointer's into `b`
in the memory it leaves, both blocks not protected. -/
theorem reach_nullForIncPtrCompound (hIK : IKeep I K) {lhs₁ : Ast.Expr} {pre inc fe : Bool} {kd : ArithKind}
    {ct ty₁ : QualType} {cat₁ : ValueCat} {loc₁ : SrcPos} {b₁ n₁ : Nat} {s₁ : Bool} {al₁ : Nat} {x r : Int}
    {kl : IntKind} (ha₁ : Inc ⟨L, a⟩ m lhs₁ inc kd ct b₁ n₁ s₁ al₁ x r kl)
    {lhs rhs : Ast.Expr} {sub : Bool} {sz : Nat} {b : BlockId} {al : Nat} {q : Ptr} {y : Int} {q' : Ptr}
    {ty₂ : QualType} {cat₂ : ValueCat} {loc₂ : SrcPos}
    (ha : PCpd ⟨L, a⟩ (storeMem m b₁ n₁ (convInt L.target kl r)) lhs rhs sub sz b al q y q')
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {cnd : Option Ast.Expr} {body : Stmt} {i : ForInit}
    {k : Cont} {stk : List Frame} (hK₁ : ¬ K b₁) (hK : ¬ K b)
    (hI : I (.stmt .null (.loopFor cnd (some (.mk (.comma (.mk (.incDec pre inc lhs₁ kd ct fe) ty₁ cat₁ loc₁)
      (.mk (.ptrCompoundAssign lhs rhs sz sub) ty₂ cat₂ loc₂)) ty cat loc)) body i k) a stk m, log))
    (h : I (.stmt (.for cnd (some (.mk (.comma (.mk (.incDec pre inc lhs₁ kd ct fe) ty₁ cat₁ loc₁)
        (.mk (.ptrCompoundAssign lhs rhs sz sub) ty₂ cat₂ loc₂)) ty cat loc)) body i) k a stk
        (storePtrMem (storeMem m b₁ n₁ (convInt L.target kl r)) b 0 q'), log) →
      Reach (openLTS L E) I W Q (.stmt (.for cnd (some (.mk (.comma (.mk (.incDec pre inc lhs₁ kd ct fe) ty₁ cat₁ loc₁)
        (.mk (.ptrCompoundAssign lhs rhs sz sub) ty₂ cat₂ loc₂)) ty cat loc)) body i) k a stk
        (storePtrMem (storeMem m b₁ n₁ (convInt L.target kl r)) b 0 q'), log)) :
    Reach (openLTS L E) I W Q (.stmt .null (.loopFor cnd (some (.mk (.comma (.mk (.incDec pre inc lhs₁ kd ct fe) ty₁
      cat₁ loc₁) (.mk (.ptrCompoundAssign lhs rhs sz sub) ty₂ cat₂ loc₂)) ty cat loc)) body i k) a stk m, log) := by
  have hF := commaForms (A := .mk (.incDec pre inc lhs₁ kd ct fe) ty₁ cat₁ loc₁)
    (B := .mk (.ptrCompoundAssign lhs rhs sz sub) ty₂ cat₂ loc₂) (ty := ty) (cat := cat) (loc := loc) (ha₁.forms (pre := pre) (fe := fe) (ty := ty₁)
      (cat := cat₁) (loc := loc₁)) (ha.forms (ty := ty₂) (cat := cat₂) (loc := loc₂))
    (fun h hd => by obtain ⟨fp, rfl, -⟩ := h.done_inv hd; exact ⟨_, _, rfl⟩)
    (fun h hd => by obtain ⟨fp, rfl, rfl⟩ := h.done_inv hd; exact .src)
    (fun h hd => by obtain ⟨fp, rfl, -⟩ := h.done_inv hd; exact ⟨_, _, rfl⟩)
    (fun h => by cases h; exact ⟨_, _, rfl⟩)
  refine reach_formsForStep hIK hF (.src .src)
    (fun _ _ h hd => by obtain ⟨v, fp, fp', g, rfl, -⟩ := h.done_inv hd; exact ⟨_, _, rfl⟩)
    (CmF.kept (fun _ _ h => h.kept hK₁) fun _ _ h => (Kept.storeMem hK₁ _ _).trans (h.kept hK)) hI
    fun _ _ hf hd hI' => ?_
  obtain ⟨v, fp, fp', g, rfl, hB⟩ := hf.done_inv hd
  obtain ⟨fp'', -, rfl⟩ := hB.done_inv rfl
  exact h hI'

/-- **The statement `x = e₁, y = e₂;`** of two assignments through
lvalues: the first's bytes written into `b₁`, then the second's into
`b₂` in the memory the first leaves, both blocks not protected. -/
theorem reach_asgAsgStmt (hIK : IKeep I K) {lhs₁ rhs₁ : Ast.Expr} {b₁ off₁ : Nat} {c₁ : Chunk} {al₁ : Nat}
    {w₁ : Val} {bs₁ : List AByte} (ha₁ : AsgL ⟨L, a⟩ m lhs₁ rhs₁ b₁ off₁ c₁ al₁ w₁ bs₁)
    {lhs₂ rhs₂ : Ast.Expr} {b₂ off₂ : Nat} {c₂ : Chunk} {al₂ : Nat} {w₂ : Val} {bs₂ : List AByte}
    (ha₂ : AsgL ⟨L, a⟩ (setMem m b₁ off₁ bs₁) lhs₂ rhs₂ b₂ off₂ c₂ al₂ w₂ bs₂)
    {ty₁ ty₂ ty : QualType} {cat₁ cat₂ cat : ValueCat} {loc₁ loc₂ loc : SrcPos} {k : Cont} {stk : List Frame}
    (hK₁ : ¬ K b₁) (hK₂ : ¬ K b₂)
    (hI : I (.stmt (.expr (.mk (.comma (.mk (.assign lhs₁ rhs₁) ty₁ cat₁ loc₁) (.mk (.assign lhs₂ rhs₂) ty₂ cat₂ loc₂))
      ty cat loc)) k a stk m, log))
    (h : I (.stmt .null k a stk (setMem (setMem m b₁ off₁ bs₁) b₂ off₂ bs₂), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (setMem (setMem m b₁ off₁ bs₁) b₂ off₂ bs₂), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.comma (.mk (.assign lhs₁ rhs₁) ty₁ cat₁ loc₁)
      (.mk (.assign lhs₂ rhs₂) ty₂ cat₂ loc₂)) ty cat loc)) k a stk m, log) := by
  have hF := commaForms (A := .mk (.assign lhs₁ rhs₁) ty₁ cat₁ loc₁) (B := .mk (.assign lhs₂ rhs₂) ty₂ cat₂ loc₂)
    (ty := ty) (cat := cat) (loc := loc) (ha₁.forms (ty := ty₁) (cat := cat₁) (loc := loc₁))
    (ha₂.forms (ty := ty₂) (cat := cat₂) (loc := loc₂))
    (fun h hd => by obtain ⟨fp, rfl, -⟩ := h.done_inv hd; exact ⟨_, _, rfl⟩)
    (fun h hd => by obtain ⟨fp, rfl, rfl⟩ := h.done_inv hd; exact .src)
    (fun h hd => by obtain ⟨fp, rfl, -⟩ := h.done_inv hd; exact ⟨_, _, rfl⟩)
    (fun h => by cases h; exact ⟨_, _, rfl⟩)
  refine reach_formsStmt hIK hF (.src .src)
    (fun _ _ h hd => by obtain ⟨v, fp, fp', g, rfl, -⟩ := h.done_inv hd; exact ⟨_, _, rfl⟩)
    (CmF.kept (fun _ _ h => h.kept hK₁) fun _ _ h => (Kept.setMem hK₁ _ _).trans (h.kept hK₂)) hI
    fun _ _ hf hd hI' => ?_
  obtain ⟨v, fp, fp', g, rfl, hB⟩ := hf.done_inv hd
  obtain ⟨fp'', -, rfl⟩ := hB.done_inv rfl
  exact h hI'

end
end


/-! ### Over the frame -/

section
variable {L : Linked} {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- **A store into a pointer slot**: the slot holds the pointer stored. -/
theorem FrB.storePtr (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) (hlay : s.lay = .ptr)
    (q : Ptr) (hq : AmbJoin M (BytesAmb (ptrFrags q)) := by amb_none) :
    FrB heap L m₀ A (upd S x (.ptr q)) (storePtrMem M s.b 0 q) := by
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hsl : SlotAt M s.b 0 8 8 := by
    have := (hF.base.slots s (by simpa [flat] using hs)).val; rw [hlay] at this; exact this.slotAt
  exact hF.setMem hl 0 _ (by rw [hlay]; exact ⟨ptrCellAt_storePtrMem hsl.readAt q, slotAt_storePtrMem hsl⟩) hq

/-- **`p += n`, `p -= n` on a pointer slot's variable**: the premises of
`exec_ptrCompound` from the slot. -/
theorem FrB.pcpd (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) (hlay : s.lay = .ptr)
    {q : Ptr} (hv : s.v = .ptr q) {t : QualType} (hlo : LayOK L A t .ptr) (hvt : t.quals.volatile = false)
    {l : SrcPos} {rhs : Ast.Expr} {y : Int} (hy : VerifiedCC.Logic.pureVal ⟨L, A⟩ M rhs = some y) {sub : Bool} {sz : Nat} {q' : Ptr}
    (hadd : addPtr M q (cpdBy sub y sz) = some q') :
    PCpd ⟨L, A⟩ M (.mk (.var (.local x)) t .lvalue l) rhs sub sz s.b 8 q y q' := by
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay, hv] at hva
  exact ⟨⟨.local s.x, t, l, rfl, hok.loc, hok.vol, hvt, hlo.2⟩, hva.1, hva.2, hy, hadd⟩

/-- **An assignment to an integer slot's variable**, through its lvalue
(`AsgL`). -/
theorem FrB.asgLInt (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) {t : QualType} (hlo : LayOK L A t (.int n sg al)) {l : SrcPos}
    {rhs : Ast.Expr} {v : Int} (hv : VerifiedCC.Logic.pureVal ⟨L, A⟩ M rhs = some v) :
    AsgL ⟨L, A⟩ M (.mk (.var (.local x)) t .lvalue l) rhs s.b 0 (.int n sg) al (.int v)
      ((bytesOfInt n v).map VerifiedCC.C.AByte.int) := by
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay] at hva
  exact asgL_int (locVal_var hok.loc) (volFree_local hok.vol) hlo.1 hlo.2 (slotAt_of_cellAt hva.cellAt) hv

/-- **An assignment to a pointer slot's variable**, through its lvalue
(`AsgL`). -/
theorem FrB.asgLPtr (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) (hlay : s.lay = .ptr)
    {t : QualType} (hlo : LayOK L A t .ptr) {l : SrcPos} {rhs : Ast.Expr} {q : Ptr}
    (hv : VerifiedCC.Logic.ptrVal ⟨L, A⟩ M rhs = some q) :
    AsgL ⟨L, A⟩ M (.mk (.var (.local x)) t .lvalue l) rhs s.b 0 .ptr 8 (.ptr q) (ptrFrags q) := by
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay] at hva
  exact asgL_ptr (locVal_var hok.loc) (volFree_local hok.vol) hlo.1 hlo.2 hva.slotAt hv

end

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`p += n;`, `p -= n;`** for a pointer slot `p` holding a pointer into
a block, or an ambiguity committed to its upper block: its move (`addPtr`,
C17 6.5.6p8) a premise. -/
theorem reach_vcg_ptrCompoundStmt (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x : String} {s : Slot}
    (hl : look S x = some s) (hlay : s.lay = .ptr) {q : Ptr}
    (hv : s.v = .ptr q) {bq : BlockId} {off : Nat} {ps : PtrSub} (hlit : litC M q = .blk bq off ps) {t : QualType}
    {l : SrcPos} (hlo : LayOK L A t .ptr)
    (hvt : t.quals.volatile = false) {rhs : Ast.Expr} {y : Int} (hy : pureVal ⟨L, A⟩ M rhs = some y) {sub : Bool}
    {sz : Nat}
    (hadd : addPtr M q (cpdBy sub y sz) = some (.blk bq (((off : Int) + cpdBy sub y sz).toNat) ps))
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.ptrCompoundAssign (.mk (.var (.local x)) t .lvalue l) rhs sz sub) ty cat loc)) k A
      stk M, log))
    (h : ∀ M', FrB heap L m₀ A (upd S x (.ptr (.blk bq (((off : Int) + cpdBy sub y sz).toNat) ps))) M' →
      KeptOut [s.b] M M' →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.ptrCompoundAssign (.mk (.var (.local x)) t .lvalue l) rhs sz sub) ty cat loc)) k A stk M,
        log) :=
  reach_ptrCompoundStmt hIK (hF.pcpd hl hlay hv hlo hvt hy hadd) (hF.notK hK hl) hI (h _ (hF.storePtr hl hlay _) (keptOut_setMem _ _ _ _))

/-- **The end of a pass through a `for` body whose step is `p += n`** for
a pointer slot `p`: the step, back to the loop head. -/
theorem reach_vcg_nullForPtrCompound (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x : String} {s : Slot}
    (hl : look S x = some s) (hlay : s.lay = .ptr) {bq : BlockId} {off : Nat} {ps : PtrSub}
    (hv : s.v = .ptr (.blk bq off ps)) {t : QualType} {l : SrcPos} (hlo : LayOK L A t .ptr)
    (hvt : t.quals.volatile = false) {rhs : Ast.Expr} {y : Int} (hy : pureVal ⟨L, A⟩ M rhs = some y) {sub : Bool}
    {sz : Nat}
    (hadd : addPtr M (.blk bq off ps) (cpdBy sub y sz) = some (.blk bq (((off : Int) + cpdBy sub y sz).toNat) ps))
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {c : Option Ast.Expr} {body : Stmt} {i : ForInit}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt .null (.loopFor c (some (.mk (.ptrCompoundAssign (.mk (.var (.local x)) t .lvalue l) rhs sz sub)
      ty cat loc)) body i k) A stk M, log))
    (h : ∀ M', FrB heap L m₀ A (upd S x (.ptr (.blk bq (((off : Int) + cpdBy sub y sz).toNat) ps))) M' →
      KeptOut [s.b] M M' →
      I (.stmt (.for c (some (.mk (.ptrCompoundAssign (.mk (.var (.local x)) t .lvalue l) rhs sz sub) ty cat loc))
        body i) k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (.for c (some (.mk (.ptrCompoundAssign (.mk (.var (.local x)) t .lvalue l) rhs
        sz sub) ty cat loc)) body i) k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt .null (.loopFor c (some (.mk (.ptrCompoundAssign (.mk (.var (.local x)) t .lvalue l) rhs sz sub) ty cat
        loc)) body i k) A stk M, log) :=
  reach_nullForPtrCompound hIK (hF.pcpd hl hlay hv hlo hvt hy hadd) (hF.notK hK hl) hI (h _ (hF.storePtr hl hlay _) (keptOut_setMem _ _ _ _))

/-- **`p += n;`, `p -= n;` for a static pointer variable** `p` of the
unit (`.global sym none`), its block `b` below the entry memory's `next`
(processnode's `fmptr -= 2*M`): its cell and slot are premises, as is
that `b` is not protected and not shared; the frame's entry memory has
the store too (`Fr.setMem_lt`). -/
theorem reach_vcg_ptrCompoundStatic (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {sym : String} {b : BlockId}
    (hres : L.resolve A.unit sym = some b) (hdv : declVol ⟨L, A⟩ (.global sym none) = false) {t : QualType}
    {l : SrcPos} (hvt : t.quals.volatile = false)
    (hacc : accessOf L.target (L.enums A.unit) t = some (.ptr, 8)) {q : Ptr}
    (hc : ptrCellAt M b 0 8 = some q) {bq : BlockId} {off : Nat} {ps : PtrSub} (hlit : litC M q = .blk bq off ps)
    (hs : SlotAt M b 0 8 8) (hb : b < m₀.next)
    (hsh : ∀ blk, M.blocks b = some blk → blk.shared = false) {rhs : Ast.Expr} {y : Int}
    (hy : pureVal ⟨L, A⟩ M rhs = some y) {sub : Bool} {sz : Nat}
    (hadd : addPtr M q (cpdBy sub y sz) = some (.blk bq (((off : Int) + cpdBy sub y sz).toNat) ps))
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.ptrCompoundAssign (.mk (.var (.global sym none)) t .lvalue l) rhs sz sub) ty cat
      loc)) k A stk M, log))
    (h : FrB heap L (storePtrMem m₀ b 0 (.blk bq (((off : Int) + cpdBy sub y sz).toNat) ps)) A S
        (storePtrMem M b 0 (.blk bq (((off : Int) + cpdBy sub y sz).toNat) ps)) →
      (∀ b', K b' → b' < (storePtrMem m₀ b 0 (.blk bq (((off : Int) + cpdBy sub y sz).toNat) ps)).next) →
      I (.stmt .null k A stk (storePtrMem M b 0 (.blk bq (((off : Int) + cpdBy sub y sz).toNat) ps)), log) →
      Reach (openLTS L E) I W Q
        (.stmt .null k A stk (storePtrMem M b 0 (.blk bq (((off : Int) + cpdBy sub y sz).toNat) ps)), log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.ptrCompoundAssign (.mk (.var (.global sym none)) t .lvalue l) rhs sz sub) ty cat loc)) k A
        stk M, log) :=
  reach_ptrCompoundStmt hIK ⟨⟨.global sym none, t, l, rfl, hres, hdv, hvt, hacc⟩, hc, hs, hy, hadd⟩ hKb hI
    (h (hF.setMem_lt hb hsh 0 _) (by simpa using hK))

/-- **The end of a pass through a `for` body whose step is `++i, p += n`**
(densenauty's `++i, gi += m`) for an integer slot `i` and a pointer slot
`p`: the increment's premises as `reach_vcg_nullForInc`'s, then `p`'s
over the frame the increment's store leaves (`n`'s value `hy` there,
which `c_val` computes from that frame). -/
theorem reach_vcg_nullForIncPtrCompound (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x : String}
    {s : Slot} (hl : look S x = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) {z : Int} (hv : s.v = .int z) {t : QualType} {l : SrcPos}
    (hlo : LayOK L A t (.int n sg al)) {kl : IntKind} (hkl : t.ty = .int kl) {pre inc : Bool} {kd : ArithKind}
    {ct : QualType} {fe : Bool} {kc : IntKind} {sg' : Bool} {w : Nat} {r : Int} (hct : ct.ty = .int kc)
    (hkd : arithIntOf kd = some (sg', w)) {z' : Int} (hzc : convInt L.target kc z = z')
    (har : intArith (if inc then .add else .sub) sg' w z' 1 = some r) {r' : Int} (hrc : convInt L.target kl r = r')
    {v' : Int} (hw : wrapInt sg n r' = v') {ty₁ : QualType} {cat₁ : ValueCat} {loc₁ : SrcPos}
    {xp : String} {sp : Slot} (hlp : look (upd S x (.int v')) xp = some sp) (hlayp : sp.lay = .ptr) {bq : BlockId}
    {off : Nat} {ps : PtrSub} (hvp : sp.v = .ptr (.blk bq off ps)) {tp : QualType} {lp : SrcPos}
    (hlop : LayOK L A tp .ptr) (hvtp : tp.quals.volatile = false) {rhs : Ast.Expr} {y : Int}
    (hy : ∀ M₁, FrB heap L m₀ A (upd S x (.int v')) M₁ → KeptOut [s.b] M M₁ → pureVal ⟨L, A⟩ M₁ rhs = some y) {sub : Bool} {sz : Nat}
    (hadd : addPtr M (.blk bq off ps) (cpdBy sub y sz) = some (.blk bq (((off : Int) + cpdBy sub y sz).toNat) ps))
    {ty₂ : QualType} {cat₂ : ValueCat} {loc₂ : SrcPos} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {c : Option Ast.Expr} {body : Stmt} {i : ForInit}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt .null (.loopFor c (some (.mk (.comma
      (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty₁ cat₁ loc₁)
      (.mk (.ptrCompoundAssign (.mk (.var (.local xp)) tp .lvalue lp) rhs sz sub) ty₂ cat₂ loc₂)) ty cat loc)) body i k)
      A stk M, log))
    (h : ∀ M', FrB heap L m₀ A (upd (upd S x (.int v')) xp (.ptr (.blk bq (((off : Int) + cpdBy sub y sz).toNat) ps))) M' →
      KeptOut [s.b, sp.b] M M' →
      I (.stmt (.for c (some (.mk (.comma
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty₁ cat₁ loc₁)
        (.mk (.ptrCompoundAssign (.mk (.var (.local xp)) tp .lvalue lp) rhs sz sub) ty₂ cat₂ loc₂)) ty cat loc)) body i)
        k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (.for c (some (.mk (.comma
        (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty₁ cat₁ loc₁)
        (.mk (.ptrCompoundAssign (.mk (.var (.local xp)) tp .lvalue lp) rhs sz sub) ty₂ cat₂ loc₂)) ty cat loc)) body i)
        k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt .null (.loopFor c (some (.mk (.comma
      (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty₁ cat₁ loc₁)
      (.mk (.ptrCompoundAssign (.mk (.var (.local xp)) tp .lvalue lp) rhs sz sub) ty₂ cat₂ loc₂)) ty cat loc)) body i k)
      A stk M, log) := by
  subst hzc hrc
  have hnk := hF.notK hK hl
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay, hv] at hva
  have hF₁ : FrB _ _ _ _ _ _ := hw ▸ hF.store hl hlay (convInt L.target kl r)
  have ha := hF₁.pcpd (l := lp) hlp hlayp hvp hlop hvtp (hy _ hF₁ (keptOut_storeMem _ _ _ _)) (by rw [storeMem_eq_setMem, addPtr_setMem]; exact hadd)
  exact reach_nullForIncPtrCompound hIK
    ⟨⟨.local s.x, t, l, rfl, hok.loc, hlo.1, hok.vol, hlo.2, hkl⟩, hva.2, kc, sg', w, hct, hkd, har⟩ ha hnk
    (hF₁.notK hK hlp) hI (h _ (hF₁.storePtr hlp hlayp _)
      ((keptOut_storeMem _ _ _ _).trans (keptOut_setMem _ _ _ _) (Nat.le_of_eq storeMem_next.symm)))

/-- **`p = e;`** for a pointer slot `p` and a pure pointer expression `e`. -/
theorem reach_vcg_assignPtr (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x : String} {s : Slot}
    (hl : look S x = some s) (hlay : s.lay = .ptr) {t : QualType} {l : SrcPos} (hlo : LayOK L A t .ptr)
    {rhs : Ast.Expr} {q : Ptr} (hv : VerifiedCC.Logic.ptrVal ⟨L, A⟩ M rhs = some q) {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.var (.local x)) t .lvalue l) rhs) ty cat loc)) k A stk M, log))
    (h : ∀ M', FrB heap L m₀ A (upd S x (.ptr q)) M' → KeptOut [s.b] M M' → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign (.mk (.var (.local x)) t .lvalue l) rhs) ty cat loc)) k A stk M, log) :=
  reach_assignLStmt hIK (hF.asgLPtr hl hlay hlo hv) (hF.notK hK hl) hI
    (h _ (hF.storePtr hl hlay q (hF.base.ok.ambJoin_ptr (ptrVal_held _ hv))) (keptOut_setMem _ _ _ _))

/-- **`i = e₁, p = e₂;`** (densenauty's for-init `i = 0, gi = g`) for an
integer slot `i`, a pure integer `e₁`, a pointer slot `p` and a pure
pointer expression `e₂`, whose value (`hq`) is over the frame `i`'s
store leaves. -/
theorem reach_vcg_asgIntPtr (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x : String} {s : Slot}
    (hl : look S x = some s) {n : Nat} {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) {t : QualType}
    {l : SrcPos} (hlo : LayOK L A t (.int n sg al)) {rhs₁ : Ast.Expr} {v : Int}
    (hv : pureVal ⟨L, A⟩ M rhs₁ = some v) {v' : Int} (hw : wrapInt sg n v = v') {ty₁ : QualType} {cat₁ : ValueCat}
    {loc₁ : SrcPos} {xp : String} {sp : Slot} (hlp : look (upd S x (.int v')) xp = some sp) (hlayp : sp.lay = .ptr)
    {tp : QualType} {lp : SrcPos} (hlop : LayOK L A tp .ptr) {rhs₂ : Ast.Expr} {q : Ptr}
    (hq : ∀ M₁, FrB heap L m₀ A (upd S x (.int v')) M₁ → KeptOut [s.b] M M₁ →
      VerifiedCC.Logic.ptrVal ⟨L, A⟩ M₁ rhs₂ = some q)
    {ty₂ : QualType} {cat₂ : ValueCat} {loc₂ : SrcPos} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.comma (.mk (.assign (.mk (.var (.local x)) t .lvalue l) rhs₁) ty₁ cat₁ loc₁)
      (.mk (.assign (.mk (.var (.local xp)) tp .lvalue lp) rhs₂) ty₂ cat₂ loc₂)) ty cat loc)) k A stk M, log))
    (h : ∀ M', FrB heap L m₀ A (upd (upd S x (.int v')) xp (.ptr q)) M' → KeptOut [s.b, sp.b] M M' →
      I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.comma (.mk (.assign (.mk (.var (.local x)) t .lvalue l) rhs₁) ty₁ cat₁ loc₁)
        (.mk (.assign (.mk (.var (.local xp)) tp .lvalue lp) rhs₂) ty₂ cat₂ loc₂)) ty cat loc)) k A stk M, log) := by
  have hnk := hF.notK hK hl
  have hF₁ : FrB _ _ _ _ _ _ := hw ▸ hF.store hl hlay v
  have ha₂ := hF₁.asgLPtr (l := lp) hlp hlayp hlop (hq _ hF₁ (keptOut_storeMem _ _ _ _))
  rw [storeMem_eq_setMem] at ha₂
  exact reach_asgAsgStmt hIK (hF.asgLInt hl hlay hlo hv) ha₂ hnk (hF₁.notK hK hlp) hI
    (h _ (by rw [← storeMem_eq_setMem]
             exact hF₁.storePtr hlp hlayp q (hF₁.base.ok.ambJoin_ptr (ptrVal_held _ (hq _ hF₁ (keptOut_storeMem _ _ _ _)))))
      (by rw [← storeMem_eq_setMem]
          exact (keptOut_storeMem _ _ _ _).trans (keptOut_setMem _ _ _ _) (Nat.le_of_eq storeMem_next.symm)))

end

attribute [c_stmt] reach_vcg_ptrCompoundStmt reach_vcg_nullForPtrCompound reach_vcg_ptrCompoundStatic
  reach_vcg_nullForIncPtrCompound reach_vcg_assignPtr reach_vcg_asgIntPtr

end VerifiedCC.Logic.VCG
