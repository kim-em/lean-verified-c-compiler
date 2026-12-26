/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.FrameTrack

/-!
# The tracked frame: a callee's new block through the caller's later work

* `mk(); x = 1;`: the callee `mk` allocates a block `p` (above the call's
  `next`) holding `7`; after the caller's assignment to its own slot `x`,
  the postcondition still names `p` and its `7` (`reach_vcgT_callGStmt`,
  then `reach_vcg_assign` lifted by `FrT.keptOut`).
* `wr();` after it: a second callee writes the tracked block (`p` in its
  footprint), and the frame's ghost is its return memory, so the caller
  sees `9`.
* `fr();`: a callee frees the tracked block; the frame says the block is
  dead, never that it is alive. `FrT.free` drops a block a statement may
  change.
-/

namespace VerifiedCC.Logic.VCG.Examples

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody} {fty : FunType} {bg : BlockId}
  {f : Ast.Expr} {gen : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos} {k : Cont} {stk : List Frame}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {es : Array Ast.Expr} {vs : List Val}
  {Pre : List Event → List Val → Mem → Prop}

/-- **`mk(); x = 1;`**: the block `mk` created, holding `7`, still holds
it after the caller's own work. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) (hK : ∀ b, K b → b < m₀.next)
    (hS : OpenSpec L E I W u d b Pre fun _ _ m w _ M' => KeepsOn m M' [] [] ∧ ScalarVal w ∧
      ∃ p, m.next ≤ p ∧ p < M'.next ∧ (M'.blocks p).isSome ∧ cellValAt M' p 0 4 true 4 = some 7)
    (hstk : Internal stk) (hk : CallOK L A u sym d b fty bg es vs M) (hpre : Pre log vs M)
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    {s : Slot} (hl : look S "x" = some s) {n : Nat} {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al)
    {t : QualType} {lt : SrcPos} (hlo : LayOK L A t (.int n sg al)) {rhs : Ast.Expr}
    (hrhs : ∀ M, pureVal ⟨L, A⟩ M rhs = some 1) {ty' : QualType} {cat' : ValueCat} {loc : SrcPos}
    (hI : I (.stmt (.expr (callGE f es fty gen ty cat l))
      (.seq [.expr (.mk (.assign (.mk (.var (.local "x")) t .lvalue lt) rhs) ty' cat' loc)] k) A stk M, log))
    (hfin : ∀ log' M'' p, M.next ≤ p → cellValAt M'' p 0 4 true 4 = some 7 →
      I (.stmt .null (.seq [] k) A stk M'', log') → Reach (openLTS L E) I W Q (.stmt .null (.seq [] k) A stk M'', log')) :
    Reach (openLTS L E) I W Q (.stmt (.expr (callGE f es fty gen ty cat l))
      (.seq [.expr (.mk (.assign (.mk (.var (.local "x")) t .lvalue lt) rhs) ty' cat' loc)] k) A stk M, log) := by
  refine reach_vcgT_callGStmt (FrT.ofFrB hF M) hS hstk hk hIK hK hI hpre (fun _ _ _ hpo => hpo.2.1) hfs hv []
    (fun _ _ _ hpo => ⟨[], hpo.1⟩) fun w log' M' cs hpo hC hT _ hI' => ?_
  obtain ⟨-, -, p, hp1, hp2, hp3, hp7⟩ := hpo
  have hpT : p ∈ [] ++ newBlocks M M' := by simpa using mem_newBlocks.mpr ⟨hp1, hp2, hp3⟩
  refine reach_nullSeq hIK hI' fun hI₂ => ?_
  have hl' : look (forget S []) "x" = some (forgetSlot [] s) := by rw [look_forget, hl]; rfl
  refine reach_vcg_assign hIK hT.fr hl' (by simpa using hlay) hlo (hrhs _) rfl (by simpa using hK) hI₂
    fun M'' hF'' hko hI'' => ?_
  have hT'' := hT.keptOut hF'' hko (fun b hb e => by
      have := hT.noSlot b hb (forgetSlot [] s) ((lookL_mem hl').1)
      exact this (List.mem_singleton.mp e).symm |>.elim)
    rfl fun b hb => flat_upd_b (hT.noSlot b hb)
  exact hfin log' M'' p hp1 (by rw [hT''.cellValAt hpT]; exact hp7) hI''

/-- **A second call writing the tracked block** `p`: its footprint
names `p`, and the frame's ghost becomes its return memory, so the
caller reads what it left. -/
example (hIK : IKeep I K) {G : Mem} {T : List BlockId} (hT : FrT true L m₀ A S M G T) {p : BlockId} (hp : p ∈ T)
    (hK : ∀ b, K b → b < m₀.next)
    (hS : OpenSpec L E I W u d b Pre fun _ _ m w _ M' => KeepsOn m M' [p] [] ∧ ScalarVal w ∧
      cellValAt M' p 0 4 true 4 = some 9)
    (hstk : Internal stk) (hk : CallOK L A u sym d b fty bg es vs M) (hpre : Pre log vs M)
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    (hI : I (.stmt (.expr (callGE f es fty gen ty cat l)) k A stk M, log))
    (hfin : ∀ log' M' G' T', FrT true L (overlay m₀ M' [p] []) A (forget S [p]) M' G' T' → p ∈ T' →
      cellValAt G' p 0 4 true 4 = some 9 → I (.stmt .null k A stk M', log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log')) :
    Reach (openLTS L E) I W Q (.stmt (.expr (callGE f es fty gen ty cat l)) k A stk M, log) :=
  reach_vcgT_callGStmt hT hS hstk hk hIK hK hI hpre (fun _ _ _ hpo => hpo.2.1) hfs hv [p]
    (fun _ _ _ hpo => ⟨[], hpo.1⟩) fun w log' M' cs hpo hC hT' _ hI' => by
      have hcs : cs = [] := List.append_cancel_right (hC.cons.symm.trans hpo.1.cons)
      subst hcs
      exact hfin log' M' M' _ hT' (List.mem_append_left _ hp) hpo.2.2 hI'

/-- **A call freeing the tracked block** `p`: after it the frame's ghost
is the return memory, where `p` is dead. -/
example (hIK : IKeep I K) {G : Mem} {T : List BlockId} (hT : FrT true L m₀ A S M G T) {p : BlockId} (hp : p ∈ T)
    (hK : ∀ b, K b → b < m₀.next)
    (hS : OpenSpec L E I W u d b Pre fun _ _ m w _ M' => KeepsOn m M' [p] [] ∧ ScalarVal w ∧
      ∃ blk, M'.blocks p = some blk ∧ blk.alive = false)
    (hstk : Internal stk) (hk : CallOK L A u sym d b fty bg es vs M) (hpre : Pre log vs M)
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    (hI : I (.stmt (.expr (callGE f es fty gen ty cat l)) k A stk M, log))
    (hfin : ∀ log' M', (∃ blk, M'.blocks p = some blk ∧ blk.alive = false) → I (.stmt .null k A stk M', log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log')) :
    Reach (openLTS L E) I W Q (.stmt (.expr (callGE f es fty gen ty cat l)) k A stk M, log) :=
  reach_vcgT_callGStmt hT hS hstk hk hIK hK hI hpre (fun _ _ _ hpo => hpo.2.1) hfs hv [p]
    (fun _ _ _ hpo => ⟨[], hpo.1⟩) fun w log' M' cs hpo hC hT' _ hI' => by
      obtain ⟨blk, hb, ha⟩ := hpo.2.2
      exact hfin log' M' ⟨blk, by rw [hT'.blocks (List.mem_append_left _ hp)]; exact hb, ha⟩ hI'

/-- **A statement that may change the tracked block `p` alone** (a
caller's `free(p)`): the frame keeps tracking the others. -/
example {heap : Bool} {G : Mem} {T : List BlockId} (hT : FrT heap L m₀ A S M G T) {M' : Mem}
    (hF' : FrB heap L m₀ A S M') {p : BlockId} (hk : KeptOut [p] M M') {q : BlockId} (hq : q ∈ T) (hqp : q ≠ p) :
    FrT heap L m₀ A S M' G (T.filter (· ≠ p)) ∧ M'.blocks q = G.blocks q := by
  have h := hT.free hF' hk rfl hT.noSlot
  exact ⟨h, h.blocks (List.mem_filter.mpr ⟨hq, by simpa using hqp⟩)⟩

end

end VerifiedCC.Logic.VCG.Examples
