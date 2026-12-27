/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.FrameTrack

/-!
# The tracked frame: a callee's new block through the caller's later work

* `mk(); x = 1;`: the callee `mk` allocates a block `p` (at or above the
  call's `next`) holding `7`; after the caller's assignment to its own slot
  `x`, the postcondition still names `p` and its `7` (`reach_vcgT_callGStmt`,
  then `reach_vcg_assign` lifted by `FrT.keptOut`). `x = mk();` is the same
  through `reach_vcgT_asgCallGStmt`.
* A call writing a tracked block (`p` in its footprint), from a supplied
  tracked frame: the frame's ghost is its return memory, so the caller sees
  `9`, and a tracked block outside the footprint is as in the old ghost.
  `mk(); wr();` composes the two calls, `mk` publishing its block in a
  static that `wr` writes through; `x = wr();` is the same through
  `reach_vcgT_asgCallGStmt`.
* A call returning with a tracked block dead (it freed it): the frame
  tracks it dead, never alive. `FrT.free` drops a block a statement may
  change; a caller's store into a tracked heap block writes the ghost too
  (`FrT.setMem`).
-/

namespace VerifiedCC.Logic.VCG.Examples

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- A literal is a pure value in every memory (the first example's `hrhs`). -/
theorem rhs_one {X : Ctx} {t : QualType} {cat : ValueCat} {l : SrcPos} :
    ∀ M, pureVal X M (.mk (.intConst 1) t cat l) = some 1 := fun _ => by simp [pureVal]

/-- A relation that is a function of the memory names one block at most
(the composed example's `hR`, for `R p M := f M = some p`). -/
theorem functional_unique (f : Mem → Option BlockId) :
    ∀ p p' m, f m = some p → f m = some p' → p = p' := fun _ _ _ h h' => Option.some.inj (h.symm.trans h')

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody} {fty : FunType} {bg : BlockId}
  {f : Ast.Expr} {gen : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos} {k : Cont} {stk : List Frame}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {es : Array Ast.Expr} {vs : List Val}
  {Pre : List Event → List Val → Mem → Prop}

-- Premises satisfiable: `hS` by a callee `mk` whose body is `int *q = malloc(4); if (q) *q = 7;`
-- on a successful `malloc` (its new block is at or above the call's `next`, `KeepsOn … [] []` as it
-- writes no caller block); `hk`, `hpre`, `hfs`, `hv` are the call's ordinary premises at `M`;
-- `hrhs` by a literal (`rhs_one` below); `hl`, `hlay`, `hlo` by `int x;` declared in the frame.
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

-- Premises satisfiable: `hT` with `p`, `q` tracked by two allocating calls (the first example's
-- frame); `hS` by a callee `*gp = 9;` for a static `gp` pointing to `p`, whose footprint is `[p]`.
/-- **A second call writing the tracked block** `p`, from a frame that
already tracks `p` and `q`: `p` is in the call's footprint, and the
frame's ghost becomes its return memory, so the caller reads what it
left; `q`, outside the footprint, is as it was in the old ghost. -/
example (hIK : IKeep I K) {G : Mem} {T : List BlockId} (hT : FrT true L m₀ A S M G T) {p q : BlockId} (hp : p ∈ T)
    (hq : q ∈ T) (hqp : q ≠ p) (hK : ∀ b, K b → b < m₀.next)
    (hS : OpenSpec L E I W u d b Pre fun _ _ m w _ M' => KeepsOn m M' [p] [] ∧ ScalarVal w ∧
      cellValAt M' p 0 4 true 4 = some 9)
    (hstk : Internal stk) (hk : CallOK L A u sym d b fty bg es vs M) (hpre : Pre log vs M)
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    (hI : I (.stmt (.expr (callGE f es fty gen ty cat l)) k A stk M, log))
    (hfin : ∀ log' M' G' T', FrT true L (overlay m₀ M' [p] []) A (forget S [p]) M' G' T' → p ∈ T' → q ∈ T' →
      cellValAt G' p 0 4 true 4 = some 9 → M'.blocks q = G.blocks q → I (.stmt .null k A stk M', log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log')) :
    Reach (openLTS L E) I W Q (.stmt (.expr (callGE f es fty gen ty cat l)) k A stk M, log) :=
  reach_vcgT_callGStmt hT hS hstk hk hIK hK hI hpre (fun _ _ _ hpo => hpo.2.1) hfs hv [p]
    (fun _ _ _ hpo => ⟨[], hpo.1⟩) fun w log' M' cs hpo hC hT' hold hI' => by
      have hcs : cs = [] := List.append_cancel_right (hC.cons.symm.trans hpo.1.cons)
      subst hcs
      exact hfin log' M' M' _ hT' (List.mem_append_left _ hp) (List.mem_append_left _ hq) hpo.2.2
        (hold q hq (by simpa using hqp)) hI'

-- Premises satisfiable: `hT` with `p` tracked by an allocating call; `hS` by a callee `free(gp);`
-- for a static `gp` pointing to `p` (malloc's block, live at the call), its footprint `[p]`
-- (`BlkShape` lets a heap block die).
/-- **A call returning with the tracked block `p` dead** (it freed it):
the frame still tracks `p`, its ghost the return memory, where `p` is a
dead block, so the frame never claims it alive. -/
example (hIK : IKeep I K) {G : Mem} {T : List BlockId} (hT : FrT true L m₀ A S M G T) {p : BlockId} (hp : p ∈ T)
    (hK : ∀ b, K b → b < m₀.next)
    (hS : OpenSpec L E I W u d b Pre fun _ _ m w _ M' => KeepsOn m M' [p] [] ∧ ScalarVal w ∧
      ∃ blk, M'.blocks p = some blk ∧ blk.alive = false)
    (hstk : Internal stk) (hk : CallOK L A u sym d b fty bg es vs M) (hpre : Pre log vs M)
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    (hI : I (.stmt (.expr (callGE f es fty gen ty cat l)) k A stk M, log))
    (hfin : ∀ log' M' G' T', FrT true L (overlay m₀ M' [p] []) A (forget S [p]) M' G' T' → p ∈ T' →
      (∃ blk, G'.blocks p = some blk ∧ blk.alive = false) → I (.stmt .null k A stk M', log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log')) :
    Reach (openLTS L E) I W Q (.stmt (.expr (callGE f es fty gen ty cat l)) k A stk M, log) :=
  reach_vcgT_callGStmt hT hS hstk hk hIK hK hI hpre (fun _ _ _ hpo => hpo.2.1) hfs hv [p]
    (fun _ _ _ hpo => ⟨[], hpo.1⟩) fun w log' M' cs hpo hC hT' _ hI' => by
      have hcs : cs = [] := List.append_cancel_right (hC.cons.symm.trans hpo.1.cons)
      subst hcs
      exact hfin log' M' M' _ hT' (List.mem_append_left _ hp) hpo.2.2 hI'

-- Premises satisfiable: `hS` by `mk` as in the first example, returning `5`; the rest as there.
/-- **`x = mk();`**: the result stored in the caller's slot `x`, and the
block `mk` created, holding `7`, tracked at the post-store frame
(`reach_vcgT_asgCallGStmt`). -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) (hK : ∀ b, K b → b < m₀.next)
    {s : Slot} (hl : look S "x" = some s) {n : Nat} {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al)
    {t : QualType} {lt : SrcPos} (hlo : LayOK L A t (.int n sg al)) {tyg : QualType} {catg : ValueCat}
    {lg loc : SrcPos}
    (hS : OpenSpec L E I W u d b Pre fun _ _ m w _ M' => KeepsOn m M' [] [] ∧ w = .int 5 ∧
      ∃ p, m.next ≤ p ∧ p < M'.next ∧ (M'.blocks p).isSome ∧ cellValAt M' p 0 4 true 4 = some 7)
    (hstk : Internal stk) (hk : CallOK L A u sym d b fty bg es vs M) (hpre : Pre log vs M)
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    (hI : I (.stmt (.expr (asgGE (.mk (.var (.local "x")) t .lvalue lt) f es fty gen tyg catg lg ty cat loc)) k A stk M,
      log))
    (hfin : ∀ log' M' p, M.next ≤ p → cellValAt (storeMem M' s.b n 5) p 0 4 true 4 = some 7 →
      cellVal (storeMem M' s.b n 5) s.b n sg al = some (wrapInt sg n 5) →
      I (.stmt .null k A stk (storeMem M' s.b n 5), log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (storeMem M' s.b n 5), log')) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (asgGE (.mk (.var (.local "x")) t .lvalue lt) f es fty gen tyg catg lg ty cat loc)) k A stk M,
        log) :=
  reach_vcgT_asgCallGStmt (FrT.ofFrB hF M) hl hlay hlo hS hstk hk hIK hK hI hpre (fun _ _ _ hpo => ⟨5, hpo.2.1⟩)
    hfs hv [] (fun _ _ _ hpo => ⟨[], hpo.1⟩) fun z log' M' cs hpo hC hT _ hI' => by
      have hz : z = 5 := by simpa using hpo.2.1
      subst hz
      obtain ⟨-, -, p, hp1, hp2, hp3, hp7⟩ := hpo
      have hpT : p ∈ [] ++ newBlocks M M' := by simpa using mem_newBlocks.mpr ⟨hp1, hp2, hp3⟩
      have hc : CellAt M' s.b n al := by
        have := hF.slot_overwrite hC (lookL_mem hl).1; rw [hlay] at this; exact this.cellAt
      exact hfin log' M' p hp1 (by rw [hT.cellValAt hpT]; exact hp7) (cellVal_storeMem' hc 5) hI'

-- Premises satisfiable: `hT` with `p` tracked by an allocating call; `ha` by `*gp = 3;` through a
-- static `gp` pointing to `p`; `hh` as `p` is `malloc`'s (an environment heap block); `hst` as its
-- bytes are integers (`StoreOK.ints`).
/-- **A caller's store through a pointer to the tracked block `p`**
(`reach_vcg_assignHeap`, then `FrT.setMem`): the ghost is written too, so
`p` stays tracked and the frame reads the new bytes from the ghost. -/
example (hIK : IKeep I K) {G : Mem} {T : List BlockId} (hT : FrT true L m₀ A S M G T) {p : BlockId} (hp : p ∈ T)
    {lhs rhs : Ast.Expr} {off : Nat} {c : Chunk} {al : Nat} {w : Val} {bs : List AByte}
    (ha : AsgL ⟨L, A⟩ M lhs rhs p off c al w bs) (hh : HeapBlock M p) (hst : StoreOK M p bs)
    {ty' : QualType} {cat' : ValueCat} {loc : SrcPos} (hKb : ¬ K p) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign lhs rhs) ty' cat' loc)) k A stk M, log))
    (hfin : ∀ G', FrT true L (VerifiedCC.Logic.setMem m₀ p off bs) A S (VerifiedCC.Logic.setMem M p off bs) G' T →
      G' = VerifiedCC.Logic.setMem G p off bs →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem M p off bs), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (VerifiedCC.Logic.setMem M p off bs), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign lhs rhs) ty' cat' loc)) k A stk M, log) :=
  reach_vcg_assignHeap hIK hT.fr ha hh hst hKb hK hI fun hF' _ hI' => by
    have hT' := hT.setMem hF'
    have : (VerifiedCC.Logic.setMem M p off bs).blocks p = (VerifiedCC.Logic.setMem G p off bs).blocks p := hT'.blocks hp
    exact hfin _ hT' rfl hI'

-- Premises satisfiable: `mk` is `gp = malloc(4); if (gp) *gp = 7;` for a static `int *gp` (block
-- `g`), on a successful `malloc`; `R p M` is "`gp` holds a pointer to `p`", a function of `M`
-- (`functional_unique` below gives `hR`); `mk` keeps the function blocks, so `wr`'s `CallOK`,
-- `FnG` and `argVals` (no arguments) hold at its return memory; `wr` is `*gp = 9;`.
/-- **`mk(); wr();` composed, through a static**: `mk` creates `p`
holding `7` and publishes it in the static `g` (its footprint `[g]`;
`R p M` is "`g` points to `p` in `M`", one block at most, `hR`), and its
return memory is one where `wr` may be called (`CallOK`, its function
designator, its arguments and precondition, facts a real `mk` keeps);
`wr` writes `9` into the block `g` points to (its footprint that block).
The second call starts from the first call's tracked frame, and the
caller reads `9`. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) {g : BlockId}
    {u₂ : Nat} {sym₂ : String} {d₂ : FunctionDecl} {b₂ : FunctionBody} {fty₂ : FunType} {bg₂ : BlockId}
    {f₂ : Ast.Expr} {es₂ : Array Ast.Expr} {vs₂ : List Val} {gen₂ : Bool} {ty₂ : QualType} {cat₂ : ValueCat}
    {l₂ : SrcPos} {Pre₂ : List Event → List Val → Mem → Prop} {R : BlockId → Mem → Prop}
    (hR : ∀ p p' m, R p m → R p' m → p = p')
    (hS : OpenSpec L E I W u d b Pre fun _ _ m w lg M' => KeepsOn m M' [g] [] ∧ ScalarVal w ∧
      (∃ p, m.next ≤ p ∧ p < M'.next ∧ (M'.blocks p).isSome ∧ cellValAt M' p 0 4 true 4 = some 7 ∧ R p M') ∧
      CallOK L A u₂ sym₂ d₂ b₂ fty₂ bg₂ es₂ vs₂ M' ∧ Pre₂ lg vs₂ M' ∧ FnG ⟨L, A⟩ M' bg₂ f₂ (.src f₂) ∧
      argVals ⟨L, A⟩ M' es₂.toList = some vs₂)
    (hstk : Internal stk) (hk : CallOK L A u sym d b fty bg es vs M) (hpre : Pre log vs M)
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    (hS₂ : OpenSpec L E I W u₂ d₂ b₂ Pre₂ fun _ _ m w _ M' => ∃ p, R p m ∧ KeepsOn m M' [p] [] ∧ ScalarVal w ∧
      cellValAt M' p 0 4 true 4 = some 9)
    (hI : I (.stmt (.expr (callGE f es fty gen ty cat l)) (.seq [.expr (callGE f₂ es₂ fty₂ gen₂ ty₂ cat₂ l₂)] k)
      A stk M, log))
    (hfin : ∀ log' M'' p, M.next ≤ p → cellValAt M'' p 0 4 true 4 = some 9 →
      I (.stmt .null (.seq [] k) A stk M'', log') → Reach (openLTS L E) I W Q (.stmt .null (.seq [] k) A stk M'', log')) :
    Reach (openLTS L E) I W Q (.stmt (.expr (callGE f es fty gen ty cat l))
      (.seq [.expr (callGE f₂ es₂ fty₂ gen₂ ty₂ cat₂ l₂)] k) A stk M, log) := by
  refine reach_vcgT_callGStmt (FrT.ofFrB hF M) hS hstk hk hIK hK hI hpre (fun _ _ _ hpo => hpo.2.1) hfs hv [g]
    (fun _ _ _ hpo => ⟨[], hpo.1⟩) fun w log' M' cs hpo hC hT _ hI' => ?_
  obtain ⟨-, -, ⟨p, hp1, hp2, hp3, -, hRp⟩, hk₂, hpre₂, hfs₂, hv₂⟩ := hpo
  have hpT : p ∈ [] ++ newBlocks M M' := by simpa using mem_newBlocks.mpr ⟨hp1, hp2, hp3⟩
  refine reach_nullSeq hIK hI' fun hI₂ => ?_
  refine reach_vcgT_callGStmt hT hS₂ hstk hk₂ hIK (by simpa using hK) hI₂ hpre₂
    (fun _ _ _ hpo => by obtain ⟨_, _, _, h, _⟩ := hpo; exact h) hfs₂ hv₂ [p]
    (fun _ _ _ hpo => by
      obtain ⟨p', hR', hC', -⟩ := hpo
      exact ⟨[], hR p' p _ hR' hRp ▸ hC'⟩)
    fun w₂ log'' M'' cs₂ hpo₂ hC₂ hT₂ _ hI'' => ?_
  obtain ⟨p', hR', -, -, h9⟩ := hpo₂
  obtain rfl := hR p' p _ hR' hRp
  exact hfin log'' M'' p' hp1 (by rw [hT₂.cellValAt (List.mem_append_left _ hpT)]; exact h9) hI''

-- Premises satisfiable: `hT` as in the second example; `hS` by `wr` = `*gp = 9; return 5;`.
/-- **`x = wr();` from a frame tracking `p` and `q`**: the call writes
`p` (its footprint) and returns `5`; the continuation, at the memory with
`5` stored in `x`, reads `p`'s new `9` from the ghost, `q` as in the old
ghost, and `x`'s result (`reach_vcgT_asgCallGStmt` over tracked blocks). -/
example (hIK : IKeep I K) {G : Mem} {T : List BlockId} (hT : FrT true L m₀ A S M G T) {p q : BlockId} (hp : p ∈ T)
    (hq : q ∈ T) (hqp : q ≠ p) (hK : ∀ b, K b → b < m₀.next)
    {s : Slot} (hl : look S "x" = some s) {n : Nat} {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al)
    {t : QualType} {lt : SrcPos} (hlo : LayOK L A t (.int n sg al)) {tyg : QualType} {catg : ValueCat}
    {lg loc : SrcPos}
    (hS : OpenSpec L E I W u d b Pre fun _ _ m w _ M' => KeepsOn m M' [p] [] ∧ w = .int 5 ∧
      cellValAt M' p 0 4 true 4 = some 9)
    (hstk : Internal stk) (hk : CallOK L A u sym d b fty bg es vs M) (hpre : Pre log vs M)
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    (hI : I (.stmt (.expr (asgGE (.mk (.var (.local "x")) t .lvalue lt) f es fty gen tyg catg lg ty cat loc)) k A stk M,
      log))
    (hfin : ∀ log' M', cellValAt (storeMem M' s.b n 5) p 0 4 true 4 = some 9 →
      (storeMem M' s.b n 5).blocks q = G.blocks q →
      cellVal (storeMem M' s.b n 5) s.b n sg al = some (wrapInt sg n 5) →
      I (.stmt .null k A stk (storeMem M' s.b n 5), log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (storeMem M' s.b n 5), log')) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (asgGE (.mk (.var (.local "x")) t .lvalue lt) f es fty gen tyg catg lg ty cat loc)) k A stk M,
        log) :=
  reach_vcgT_asgCallGStmt hT hl hlay hlo hS hstk hk hIK hK hI hpre (fun _ _ _ hpo => ⟨5, hpo.2.1⟩)
    hfs hv [p] (fun _ _ _ hpo => ⟨[], hpo.1⟩) fun z log' M' cs hpo hC hT' hold hI' => by
      have hz : z = 5 := by simpa using hpo.2.1
      subst hz
      have hc : CellAt M' s.b n al := by
        have := hT.fr.slot_overwrite hC (lookL_mem hl).1
        have hns : s.b ∉ [p] := by
          simpa using fun e => hT.noSlot p hp s (lookL_mem hl).1 e
        simp only [forgetSlot, hns, ↓reduceIte, hlay] at this
        exact this.cellAt
      exact hfin log' M' (by rw [hT'.cellValAt (List.mem_append_left _ hp)]; exact hpo.2.2)
        (by rw [hT'.blocks (List.mem_append_left _ hq)]; exact hold q hq (by simpa using hqp))
        (cellVal_storeMem' hc 5) hI'

/-- **A statement that may change the tracked block `p` alone** (a
caller's `free(p)`): the frame keeps tracking the others. -/
example {heap : Bool} {G : Mem} {T : List BlockId} (hT : FrT heap L m₀ A S M G T) {M' : Mem}
    (hF' : FrB heap L m₀ A S M') {p : BlockId} (hk : KeptOut [p] M M') {q : BlockId} (hq : q ∈ T) (hqp : q ≠ p) :
    FrT heap L m₀ A S M' G (T.filter (· ≠ p)) ∧ M'.blocks q = G.blocks q := by
  have h := hT.free hF' hk rfl fun t ht _ => hT.noSlot t ht
  exact ⟨h, h.blocks (List.mem_filter.mpr ⟨hq, by simpa using hqp⟩)⟩

end

end VerifiedCC.Logic.VCG.Examples
