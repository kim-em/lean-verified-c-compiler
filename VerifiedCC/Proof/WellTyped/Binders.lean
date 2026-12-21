/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.WellTyped.Locals

/-!
# `Typed` from `WellTyped`: the objects of a function's blocks are distinct

`Typed.func` asks that the parameters and the objects of the blocks of a
body (`Typed.blockVars`, each occurrence) have distinct names. The
judgement asks that each local be bound at most once in the body
(`bodyBinders`, `FunctionBodyWT.bindersUnique`: the binders have no
duplicates; a local no block binds is not among them), whose binders include the blocks'
(`grows_S`), and that a block bind no object in scope (`BlockLocalsOK`),
the parameters among them (`fresh_of`).

Owner: lane T (totality).
-/

namespace VerifiedCC.Proof.WellTyped

open LeanCFrontend LeanCFrontend.Ast LeanCFrontend.Check VerifiedCC.Frontend

/-- `L` is contained in `A`, up to order, with multiplicities. -/
def Sub (L A : List String) : Prop := ∃ R, A.Perm (L ++ R)

theorem sub_nil (A : List String) : Sub [] A := ⟨A, List.Perm.refl _⟩

theorem sub_append {L L' A A' : List String} (h : Sub L A) (h' : Sub L' A') : Sub (L ++ L') (A' ++ A) := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨R', hR'⟩ := h'
  refine ⟨R ++ R', ?_⟩
  rw [List.perm_iff_count] at hR hR' ⊢
  intro a; have := hR a; have := hR' a; simp only [List.count_append] at *; omega

theorem Sub.nodup {L A : List String} (h : Sub L A) (hA : A.Nodup) : L.Nodup := by
  obtain ⟨R, hR⟩ := h
  exact (List.nodup_append.1 (hR.nodup_iff.1 hA)).1

/-- The binders `r` extend `acc`: by locals that include `L` (up to
order), and by labels. -/
def Grows (acc r : List String × List String) (L : List String) : Prop :=
  ∃ A B, r = (A ++ acc.1, B ++ acc.2) ∧ Sub L A

theorem Grows.refl (acc : List String × List String) : Grows acc acc [] :=
  ⟨[], [], rfl, sub_nil _⟩

theorem Grows.trans {acc r r' : List String × List String} {L L' : List String} (h : Grows acc r L)
    (h' : Grows r r' L') : Grows acc r' (L ++ L') := by
  obtain ⟨A, B, rfl, hA⟩ := h
  obtain ⟨A', B', rfl, hA'⟩ := h'
  exact ⟨A' ++ A, B' ++ B, by simp, sub_append hA hA'⟩

theorem Grows.nil {acc r : List String × List String} {L : List String} (h : Grows acc r L) : Grows acc r [] := by
  obtain ⟨A, B, rfl, -⟩ := h
  exact ⟨A, B, rfl, sub_nil _⟩

theorem Grows.trans0 {acc r r' : List String × List String} {L : List String} (h : Grows acc r [])
    (h' : Grows r r' L) : Grows acc r' L := by
  simpa using h.trans h'

theorem Grows.trans0' {acc r r' : List String × List String} {L : List String} (h : Grows acc r L)
    (h' : Grows r r' []) : Grows acc r' L := by
  simpa using h.trans h'

mutual
theorem grows_E : ∀ (e : Expr) (acc : List String × List String), Grows acc (bindersE acc e) []
  | .mk n _ _ _, acc => grows_N n acc

theorem grows_N : ∀ (n : ExprNode) (acc : List String × List String), Grows acc (bindersN acc n) []
  | .var _, acc | .intConst _, acc | .floatConst _, acc | .complexConst .., acc | .stringLit _, acc
  | .sizeofType .., acc | .alignofType .., acc | .atomicFence _, acc | .atomicSignalFence _, acc
  | .labelAddr .., acc => by
    simp only [bindersN]; exact Grows.refl acc
  | .vlaSizeof _ e, acc | .conv _ e _ _ _, acc | .unary _ _ e, acc | .logNot e, acc | .deref e _, acc
  | .addrOf e, acc | .member e _ _, acc | .bitField e _ _, acc | .complexPart _ e, acc
  | .incDec _ _ e _ _ _, acc | .ptrIncDec _ _ e _, acc | .vaArg e, acc | .atomicLoad e _ _, acc => by
    simp only [bindersN]; exact grows_E e acc
  | .arith _ _ a b _, acc | .cmp _ _ a b _, acc | .ptrAdd a b _ _, acc | .ptrDiff a b _, acc
  | .logAnd a b, acc | .logOr a b, acc | .comma a b, acc | .assign a b, acc
  | .compoundAssign _ _ a b _ _ _ _, acc | .ptrCompoundAssign a b _ _, acc | .intPtrAddAssign a b _ _, acc
  | .atomicStore a b _ _, acc | .atomicExchange a b _ _, acc | .atomicRMW _ a b _ _, acc
  | .vlaBoundExpr _ a b, acc | .vmPtrIncDec _ _ a b, acc => by
    simp only [bindersN]; exact (grows_E a acc).trans0 (grows_E b _)
  | .cond a b c, acc | .atomicCompareExchange a b c _ _ _ _ _, acc | .vmPtrAdd a b c _, acc
  | .vmPtrDiff a b c, acc | .vmPtrCompoundAssign a b c _, acc => by
    simp only [bindersN]; exact ((grows_E a acc).trans0 (grows_E b _)).trans0 (grows_E c _)
  | .call f ⟨args⟩ _ _, acc => by simp only [bindersN]; exact (grows_E f acc).trans0 (grows_Es args _)
  | .builtin _ ⟨args⟩ _ _, acc => by simp only [bindersN]; exact grows_Es args acc
  | .compoundLit _ ⟨steps⟩, acc => by simp only [bindersN]; exact grows_Is steps acc
  | .stmtExpr ls ⟨body⟩ v, acc => by
    simp only [bindersN]
    have h0 : Grows acc (ls.toList ++ acc.1, acc.2) [] := ⟨ls.toList, [], rfl, sub_nil _⟩
    exact (h0.trans0 (grows_Ss body _).nil).trans0 (grows_O v _)

theorem grows_O : ∀ (v : Option Expr) (acc : List String × List String), Grows acc (bindersO acc v) []
  | none, acc => Grows.refl acc
  | some e, acc => grows_E e acc

theorem grows_Es : ∀ (es : List Expr) (acc : List String × List String), Grows acc (bindersEs acc es) []
  | [], acc => Grows.refl acc
  | e :: es, acc => (grows_E e acc).trans0 (grows_Es es _)

theorem grows_Is : ∀ (ss : List InitStep) (acc : List String × List String), Grows acc (bindersIs acc ss) []
  | [], acc => Grows.refl acc
  | .store _ v :: ss, acc => (grows_E v acc).trans0 (grows_Is ss _)
  | .zero _ :: ss, acc => grows_Is ss acc
  | .string .. :: ss, acc => grows_Is ss acc

/-- **The binders of a statement include the objects of its blocks.** -/
theorem grows_S : ∀ (s : Stmt) (acc : List String × List String), Grows acc (bindersS acc s) (Typed.blockVars s)
  | .expr e, acc => by simp only [bindersS, Typed.blockVars]; exact grows_E e acc
  | .init _ ⟨steps⟩, acc => by simp only [bindersS, Typed.blockVars]; exact grows_Is steps acc
  | .block ls ⟨body⟩, acc => by
    simp only [bindersS, Typed.blockVars, Typed.blockVarsArr]
    obtain ⟨A, B, h, hA⟩ := grows_Ss body (ls.toList ++ acc.1, acc.2)
    refine ⟨A ++ ls.toList, B, by rw [h]; simp, ?_⟩
    obtain ⟨R, hR⟩ := hA
    refine ⟨R, ?_⟩
    rw [List.perm_iff_count] at hR ⊢; intro a; have := hR a; simp only [List.count_append] at *; omega
  | .ite c a b, acc => by
    simp only [bindersS, Typed.blockVars]
    exact ((grows_E c acc).trans0 (grows_S a _)).trans (grows_S b _)
  | .while c b, acc | .switch c b, acc => by
    simp only [bindersS, Typed.blockVars]; exact (grows_E c acc).trans0 (grows_S b _)
  | .doWhile b c, acc => by
    simp only [bindersS, Typed.blockVars]; exact (grows_S b acc).trans0' (grows_E c _)
  | .for c st b _, acc => by
    simp only [bindersS, Typed.blockVars]
    exact ((grows_O c acc).trans0 (grows_O st _)).trans0 (grows_S b _)
  | .case _ _ b, acc | .default b, acc => by simp only [bindersS, Typed.blockVars]; exact grows_S b acc
  | .label n b, acc => by
    simp only [bindersS, Typed.blockVars]
    have h0 : Grows acc (acc.1, n :: acc.2) [] := ⟨[], [n], rfl, sub_nil _⟩
    exact h0.trans0 (grows_S b _)
  | .ret e, acc => by simp only [bindersS, Typed.blockVars]; exact grows_O e acc
  | .goto _, acc | .break, acc | .continue, acc | .null, acc | .vlaFree _, acc | .vmDecl _, acc
  | .vmStatic .., acc | .pragma _, acc => by simp only [bindersS, Typed.blockVars]; exact Grows.refl acc
  | .vlaBound _ e, acc | .computedGoto e, acc => by simp only [bindersS, Typed.blockVars]; exact grows_E e acc
  | .vlaAlloc n e _, acc => by
    simp only [bindersS, Typed.blockVars]
    have h0 : Grows acc (n :: acc.1, acc.2) [] := ⟨[n], [], rfl, sub_nil _⟩
    exact h0.trans0 (grows_E e _)
  | .vlaExit _ j, acc => by simp only [bindersS, Typed.blockVars]; exact grows_S j acc
  | .asm _ ⟨outs⟩ ⟨ins⟩, acc => by
    simp only [bindersS, Typed.blockVars]; exact (grows_Es outs acc).trans0 (grows_Es ins _)

theorem grows_Ss : ∀ (ss : List Stmt) (acc : List String × List String),
    Grows acc (bindersSs acc ss) (Typed.blockVarsList ss)
  | [], acc => by simp only [bindersSs, Typed.blockVarsList]; exact Grows.refl acc
  | s :: ss, acc => by
    simp only [bindersSs, Typed.blockVarsList]; exact (grows_S s acc).trans (grows_Ss ss _)
end

mutual
/-- **A well-typed statement's blocks bind no object in scope around it.** -/
theorem fresh_of : ∀ (s : Stmt) {Γ : Env}, StmtWT Γ s → ∀ x ∈ Typed.blockVars s, x ∉ Γ.scope
  | .block xs ⟨ss⟩, Γ, hw, x, hx => by
    cases hw with
    | block hb h =>
      simp only [Typed.blockVars, Typed.blockVarsArr, List.mem_append] at hx
      rcases hx with hx | hx
      · exact (hb.2 x hx).1
      · intro hs
        exact (freshList_of ss h x hx :) (List.mem_append_right _ hs)
  | .ite _ t e, _, hw, x, hx => by
    cases hw with
    | ite _ _ ht he =>
      simp only [Typed.blockVars, List.mem_append] at hx
      exact hx.elim ((fresh_of t ht :) x) ((fresh_of e he :) x)
  | .while _ b, _, hw, x, hx => by
    cases hw with
    | «while» _ _ hb => simp only [Typed.blockVars] at hx; exact (fresh_of b hb :) x hx
  | .doWhile b _, _, hw, x, hx => by
    cases hw with
    | doWhile _ _ hb => simp only [Typed.blockVars] at hx; exact (fresh_of b hb :) x hx
  | .for _ _ b _, _, hw, x, hx => by
    cases hw with
    | «for» _ _ _ hb => simp only [Typed.blockVars] at hx; exact (fresh_of b hb :) x hx
  | .switch _ b, _, hw, x, hx => by
    cases hw with
    | switch _ _ _ _ hb => simp only [Typed.blockVars] at hx; exact (fresh_of b hb :) x hx
  | .case _ _ b, _, hw, x, hx => by
    cases hw with
    | case _ _ _ _ hb => simp only [Typed.blockVars] at hx; exact (fresh_of b hb :) x hx
  | .default b, _, hw, x, hx => by
    cases hw with
    | default _ hb => simp only [Typed.blockVars] at hx; exact (fresh_of b hb :) x hx
  | .label _ b, _, hw, x, hx => by
    cases hw with
    | label hb => simp only [Typed.blockVars] at hx; exact (fresh_of b hb :) x hx
  | .vlaExit _ j, _, hw, x, hx => by
    cases hw with
    | vlaExit _ _ _ hj => simp only [Typed.blockVars] at hx; exact (fresh_of j hj :) x hx
  | .expr _, _, _, _, hx | .init .., _, _, _, hx | .goto _, _, _, _, hx | .break, _, _, _, hx
  | .continue, _, _, _, hx | .ret _, _, _, _, hx | .null, _, _, _, hx | .vlaBound .., _, _, _, hx
  | .vlaAlloc .., _, _, _, hx | .vlaFree _, _, _, _, hx | .vmDecl _, _, _, _, hx
  | .vmStatic .., _, _, _, hx | .asm .., _, _, _, hx | .pragma _, _, _, _, hx | .computedGoto _, _, _, _, hx => by
    simp [Typed.blockVars] at hx

theorem freshList_of : ∀ (ss : List Stmt) {Γ : Env}, StmtsWT Γ ss → ∀ x ∈ Typed.blockVarsList ss, x ∉ Γ.scope
  | [], _, _, _, hx => by simp [Typed.blockVarsList] at hx
  | s :: ss, _, hw, x, hx => by
    simp only [Typed.blockVarsList, List.mem_append] at hx
    cases hw
    case cons h1 h2 => exact hx.elim ((fresh_of s h1 :) x) ((freshList_of ss h2 :) x)
    case free => simp [Typed.blockVars, Typed.blockVarsList] at hx
    all_goals
      rcases hx with hx | hx
      · simp [Typed.blockVars] at hx
      · exact (freshList_of ss ‹_› :) x hx
end

/-- **The parameters and the objects of the blocks of a well-typed
function body have distinct names** (`Typed.func`). -/
theorem names_nodup {t : Target} {p : Program} {f : FunctionDecl} {b : FunctionBody}
    (h : FunctionBodyWT t p f b) :
    (b.params.toList.map (·.var.name) ++ Typed.blockVars b.body).Nodup := by
  have hn := h.namesUnique
  simp only [Env.ofFunction, List.map_append, List.map_map] at hn
  obtain ⟨A, B, hAB, hA⟩ := grows_S b.body ([], [])
  have hb : (Typed.blockVars b.body).Nodup := by
    have := h.bindersUnique.1
    unfold bodyBinders at this
    rw [hAB] at this
    simp only [List.append_nil] at this
    exact hA.nodup this
  refine List.nodup_append.2 ⟨(List.nodup_append.1 hn).1, hb, ?_⟩
  intro x hx y hy hxy
  subst hxy
  exact fresh_of b.body h.body x hy (by simpa [Env.ofFunction] using hx)

end VerifiedCC.Proof.WellTyped
