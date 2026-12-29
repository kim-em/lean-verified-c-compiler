/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CallFrame
import TrackerTheorems.VCG.ReachStore
import TrackerTheorems.VCG.CallNest

/-!
# The blocks a callee created, tracked across the caller's later work

After a call (`FrB.overwrite`) the caller's frame is over the overlay
`overlay m₀ Mc bs cs`, whose `next` is the entry memory's: the blocks the
callee created (a `malloc`'d scratch array, say) are above the frame's
base, so no fact of the frame ties them to the return memory `Mc`, and a
postcondition naming them (nauty's `DynsAt S M n d'`) could not be proved
after more of the caller's work. They cannot join the base either: the
caller's own scope blocks are pushed after the base and below them
(`ChainB.push`).

**The tracked frame** `FrT heap L m₀ A S M G T` is the frame `FrB heap L
m₀ A S M` with a list `T` of tracked blocks whose blocks in `M` are those
of a ghost memory `G`. The tracked blocks are above the base's `next`, are
no slot's, and are blocks of `G`. `FrT.ofFrB` gives `T = []`, so `FrB` and
its rules are unchanged; a tracked frame is carried through a statement by

* `FrT.keptOut`: a rule whose continuation gives `KeptOut X M M'` for an
  `X` apart from `T` (an assignment to a slot or a static, say)
  keeps the tracked blocks, with the ghost unchanged;
* `FrT.setMem`: a write of the same bytes on both sides of the frame (a
  store into a heap block, `reach_vcg_assignHeap`, perhaps a tracked one)
  is a write into the ghost too;
* `FrT.free`: a statement that may change one tracked block (`free`)
  drops it from `T`;
* `FrT.overwrite`, at a call (`reach_vcgT_callGStmt`,
  `reach_vcgT_asgCallGStmt`, and `reach_vcgT_nestG` for a call nested in
  an expression): the ghost becomes the return memory `Mc`,
  `T` gains the blocks the callee created (`newBlocks`), and the
  continuation knows that every tracked block outside the call's footprint
  `bs` is as it was in the old ghost. A later call may write tracked
  blocks (it reaches them through statics or arguments): they are in its
  `bs`, and the ghost `Mc` holds what the callee left in them, a dead block
  included if it freed one.

`FrT.blocks` reads a tracked block of `M` from the ghost.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable {heap : Bool} {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- **The tracked frame** (module documentation). -/
structure FrT (heap : Bool) (L : Linked) (m₀ : Mem) (A : Act) (S : List Scope) (M : Mem) (G : Mem)
    (T : List BlockId) : Prop where
  fr : FrB heap L m₀ A S M
  trk : ∀ b ∈ T, M.blocks b = G.blocks b
  ge : ∀ b ∈ T, m₀.next ≤ b
  noSlot : ∀ b ∈ T, ∀ s ∈ flat S, s.b ≠ b
  some : ∀ b ∈ T, (G.blocks b).isSome

/-- The frame tracks no block. -/
theorem FrT.ofFrB (hF : FrB heap L m₀ A S M) (G : Mem) : FrT heap L m₀ A S M G [] :=
  ⟨hF, by simp, by simp, by simp, by simp⟩

/-- A tracked block of `M` is the ghost's. -/
theorem FrT.blocks {G : Mem} {T : List BlockId} (h : FrT heap L m₀ A S M G T) {b : BlockId} (hb : b ∈ T) :
    M.blocks b = G.blocks b :=
  h.trk b hb

/-- A tracked block is below the memory's `next`. -/
theorem FrT.lt {G : Mem} {T : List BlockId} (h : FrT heap L m₀ A S M G T) {b : BlockId} (hb : b ∈ T) :
    b < M.next := by
  refine Nat.lt_of_not_le fun hle => ?_
  have hs := h.some b hb
  rw [← h.trk b hb, h.fr.base.ok.fresh b hle] at hs
  cases hs

/-- An integer read of a tracked block is the ghost's. -/
theorem FrT.cellValAt {G : Mem} {T : List BlockId} (h : FrT heap L m₀ A S M G T) {b : BlockId} (hb : b ∈ T)
    (off n : Nat) (s : Bool) (al : Nat) : cellValAt M b off n s al = cellValAt G b off n s al :=
  cellValAt_eqB (h.trk b hb) off n s al

/-- Fewer tracked blocks. -/
theorem FrT.sub {G : Mem} {T T' : List BlockId} (h : FrT heap L m₀ A S M G T) (hT : ∀ b ∈ T', b ∈ T) :
    FrT heap L m₀ A S M G T' :=
  ⟨h.fr, fun b hb => h.trk b (hT b hb), fun b hb => h.ge b (hT b hb), fun b hb => h.noSlot b (hT b hb),
    fun b hb => h.some b (hT b hb)⟩

/-- **A statement that keeps the blocks outside `X`** (`KeptOut`), `X`
apart from the tracked blocks: the frame after it (the rule's
continuation) tracks them, with the ghost unchanged. The new entry memory
has the old `next`, and the new slots are no tracked block's. -/
theorem FrT.keptOut {G : Mem} {T : List BlockId} (h : FrT heap L m₀ A S M G T) {m₀' : Mem} {A' : Act}
    {S' : List Scope} {M' : Mem} (hF' : FrB heap L m₀' A' S' M') {X : List BlockId} (hk : KeptOut X M M')
    (hX : ∀ b ∈ T, b ∉ X) (hn : m₀'.next = m₀.next) (hS : ∀ b ∈ T, ∀ s ∈ flat S', s.b ≠ b) :
    FrT heap L m₀' A' S' M' G T :=
  ⟨hF', fun b hb => by rw [hk.blocks b (h.lt hb) (hX b hb)]; exact h.trk b hb, fun b hb => hn ▸ h.ge b hb, hS,
    h.some⟩

/-- `upd` keeps the slots' blocks. -/
theorem flat_upd_b {S : List Scope} {x : String} {v : SV} {b : BlockId}
    (h : ∀ s ∈ flat S, s.b ≠ b) : ∀ s ∈ flat (upd S x v), s.b ≠ b := by
  intro s hs e
  rw [flat_upd] at hs
  have : b ∈ (flat S).map Slot.b := by
    rw [← updL_map_b (flat S) x v]; exact List.mem_map.mpr ⟨s, hs, e⟩
  obtain ⟨s₀, hs₀, e₀⟩ := List.mem_map.mp this
  exact h s₀ hs₀ e₀

/-- **A write of the same bytes on both sides of the frame** (into a heap
block, `FrB.setMem_heap`, `reach_vcg_assignHeap`): the ghost is written
too, so a tracked block written stays tracked. -/
theorem FrT.setMem {G : Mem} {T : List BlockId} (h : FrT heap L m₀ A S M G T) {b : BlockId} {off : Nat}
    {bs : List AByte}
    (hF' : FrB heap L (VerifiedCC.Logic.setMem m₀ b off bs) A S (VerifiedCC.Logic.setMem M b off bs)) :
    FrT heap L (VerifiedCC.Logic.setMem m₀ b off bs) A S (VerifiedCC.Logic.setMem M b off bs)
      (VerifiedCC.Logic.setMem G b off bs) T := by
  refine ⟨hF', fun t ht => ?_, fun t ht => by simpa using h.ge t ht, h.noSlot, fun t ht => ?_⟩
  · rw [setMem_blocks, setMem_blocks]
    split
    · next e => subst e; rw [h.trk t ht]
    · exact h.trk t ht
  · rw [setMem_blocks]
    split
    · next e => subst e; simpa using h.some t ht
    · exact h.some t ht

/-- **A statement that may change the tracked block `b` alone** (a
`free` of it, say, which kills it): the frame tracks the others. -/
theorem FrT.free {G : Mem} {T : List BlockId} (h : FrT heap L m₀ A S M G T) {m₀' : Mem} {A' : Act}
    {S' : List Scope} {M' : Mem} (hF' : FrB heap L m₀' A' S' M') {b : BlockId} (hk : KeptOut [b] M M')
    (hn : m₀'.next = m₀.next) (hS : ∀ t ∈ T, t ≠ b → ∀ s ∈ flat S', s.b ≠ t) :
    FrT heap L m₀' A' S' M' G (T.filter (· ≠ b)) :=
  (h.sub fun t ht => (List.mem_filter.mp ht).1).keptOut hF' hk
    (fun t ht => by
      have := (List.mem_filter.mp ht).2
      simp only [decide_eq_true_eq] at this
      simpa using this)
    hn fun t ht => hS t (List.mem_filter.mp ht).1 (by simpa using (List.mem_filter.mp ht).2)

/-- **The blocks a call created**: those of the return memory `Mc` from
the caller's `next` on. -/
def newBlocks (M Mc : Mem) : List BlockId :=
  (List.range' M.next (Mc.next - M.next)).filter fun b => (Mc.blocks b).isSome

theorem mem_newBlocks {M Mc : Mem} {b : BlockId} :
    b ∈ newBlocks M Mc ↔ M.next ≤ b ∧ b < Mc.next ∧ (Mc.blocks b).isSome := by
  simp only [newBlocks, List.mem_filter, List.mem_range'_1]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by bomega, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by bomega⟩, h3⟩

/-- **The tracked frame after a call** (module documentation): the
ghost is the return memory `Mc`, the tracked blocks gain those the call
created; the tracked blocks the call did not write are as they were. -/
theorem FrT.overwrite {G : Mem} {T : List BlockId} (h : FrT true L m₀ A S M G T) {Mc : Mem}
    {bs : List BlockId} {cs : List PlaceCon} (hC : KeepsOn M Mc bs cs) (hok : MemOK Mc) :
    FrT true L (overlay m₀ Mc bs cs) A (forget S bs) Mc Mc (T ++ newBlocks M Mc) ∧
      ∀ b ∈ T, b ∉ bs → Mc.blocks b = G.blocks b := by
  have hS : ∀ b ∈ T ++ newBlocks M Mc, ∀ s ∈ flat (forget S bs), s.b ≠ b := by
    intro b hb s' hs'
    rw [flat_forget] at hs'
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
    rw [forgetSlot_b]
    rcases List.mem_append.mp hb with hb | hb
    · exact h.noSlot b hb s hs
    · have := h.fr.base.slot_lt hs; have := (mem_newBlocks.mp hb).1; bomega
  refine ⟨⟨h.fr.overwrite hC hok, fun b _ => rfl, fun b hb => ?_, hS, fun b hb => ?_⟩, fun b hb hn => ?_⟩
  · rcases List.mem_append.mp hb with hb | hb
    · exact h.ge b hb
    · have := (mem_newBlocks.mp hb).1; have := h.fr.base.chain.next_le; simp; bomega
  · rcases List.mem_append.mp hb with hb | hb
    · have hs := h.some b hb
      rw [← h.trk b hb] at hs
      by_cases hm : b ∈ bs
      · have hsh := hC.shape b hm (h.lt hb)
        cases hblk : M.blocks b with
        | none => rw [hblk] at hs; cases hs
        | some o =>
          rw [hblk] at hsh
          obtain ⟨blk, e, -⟩ := hsh
          rw [e]; rfl
      · rw [hC.old b (h.lt hb) hm]; exact hs
    · exact (mem_newBlocks.mp hb).2.2
  · rw [hC.old b (h.lt hb) hn]; exact h.trk b hb

end

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {u : Nat} {sym : String}
  {d : FunctionDecl} {b : FunctionBody} {fty : FunType} {bg : BlockId} {es : Array Ast.Expr} {vs : List Val}
  {f : Ast.Expr} {gen : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos} {k : Cont} {stk : List Frame}
  {I W Q : State × List Event → Prop} {K : BlockId → Prop} {Pre : List Event → List Val → Mem → Prop}
  {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
  {m₀ : Mem} {A : Act} {S : List Scope} {M G : Mem} {T : List BlockId}

/-- **`f(…);` over the tracked frame** (`reach_vcg_callGStmt`): the
continuation's frame tracks the blocks the call created too, over the
return memory as the ghost, and knows the tracked blocks outside the
footprint `bs` as they were. -/
theorem reach_vcgT_callGStmt (hF : FrT true L m₀ A S M G T) (hS : OpenSpec L E I W u d b Pre Post)
    (hstk : Internal stk) (hk : CallOK L A u sym d b fty bg es vs M) (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (callGE f es fty gen ty cat l)) k A stk M, log))
    (hpre : Pre log vs M) (hsc : ∀ w log' M', Post log vs M w log' M' → ScalarVal w)
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    (bs : List BlockId) (hPK : ∀ w log' M', Post log vs M w log' M' → ∃ cs, KeepsOn M M' bs cs)
    (h : ∀ w log' M' cs, Post log vs M w log' M' → KeepsOn M M' bs cs →
      FrT true L (overlay m₀ M' bs cs) A (forget S bs) M' M' (T ++ newBlocks M M') →
      (∀ b ∈ T, b ∉ bs → M'.blocks b = G.blocks b) → I (.stmt .null k A stk M', log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log')) :
    Reach (openLTS L E) I W Q (.stmt (.expr (callGE f es fty gen ty cat l)) k A stk M, log) :=
  reach_callGStmt hS hstk hk hIK (fun b hb => Nat.lt_of_lt_of_le (hK b hb) hF.fr.base.chain.next_le) hI hpre hsc
    hfs hv fun w log' M' hpo hok hI' => by
      obtain ⟨cs, hC⟩ := hPK w log' M' hpo
      obtain ⟨hT, hold⟩ := hF.overwrite hC hok
      exact h w log' M' cs hpo hC hT hold hI'

/-- **`x = f(…);` over the tracked frame**, for an integer slot `x`
(`reach_vcg_asgCallGStmt`): as `reach_vcgT_callGStmt`, at the memory
with the result stored in `x`'s cell, which is no tracked block. -/
theorem reach_vcgT_asgCallGStmt (hF : FrT true L m₀ A S M G T) {x : String} {s : Slot} (hl : look S x = some s)
    {n : Nat} {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) {t : QualType} (hlo : LayOK L A t (.int n sg al))
    {lx : SrcPos} {tyg : QualType} {catg : ValueCat} {lg loc : SrcPos} (hS : OpenSpec L E I W u d b Pre Post)
    (hstk : Internal stk)
    (hk : CallOK L A u sym d b fty bg es vs M) (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (asgGE (.mk (.var (.local x)) t .lvalue lx) f es fty gen tyg catg lg ty cat loc)) k A stk M,
      log))
    (hpre : Pre log vs M) (hint : ∀ w log' M', Post log vs M w log' M' → ∃ z : Int, w = .int z)
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    (bs : List BlockId) (hPK : ∀ w log' M', Post log vs M w log' M' → ∃ cs, KeepsOn M M' bs cs)
    (h : ∀ (z : Int) log' M' cs, Post log vs M (.int z) log' M' → KeepsOn M M' bs cs →
      FrT true L (overlay m₀ M' bs cs) A (upd (forget S bs) x (.int (wrapInt sg n z))) (storeMem M' s.b n z) M'
        (T ++ newBlocks M M') →
      (∀ b ∈ T, b ∉ bs → M'.blocks b = G.blocks b) →
      I (.stmt .null k A stk (storeMem M' s.b n z), log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (storeMem M' s.b n z), log')) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (asgGE (.mk (.var (.local x)) t .lvalue lx) f es fty gen tyg catg lg ty cat loc)) k A stk M,
        log) :=
  by
  have hnk := hF.fr.notK hK hl
  obtain ⟨hs, hx⟩ := lookL_mem hl
  have hOK := hF.fr.base.slots s hs
  have hvar : ∃ r t' l', (Ast.Expr.mk (.var (.local x)) t .lvalue lx) = .mk (.var r) t' .lvalue l' ∧
      refBlock ⟨L, A⟩ r = some s.b ∧ intTy t' = true ∧ declVol ⟨L, A⟩ r = false ∧
      accessOf L.target (L.enums A.unit) t' = some (.int n sg, al) :=
    ⟨_, _, _, rfl, hx ▸ hOK.loc, hlo.1, hx ▸ hOK.vol, hlo.2⟩
  have hcl : CellAt M s.b n al := by have := hOK.val; rw [hlay] at this; exact this.cellAt
  refine reach_asgCallGStmt hS hstk hk hIK (fun b hb => Nat.lt_of_lt_of_le (hK b hb) hF.fr.base.chain.next_le) hnk
    hI hpre hint hfs hv ⟨hvar, hcl⟩ ?_ ?_
  · intro w log' M' hpo
    obtain ⟨cs, hC⟩ := hPK w log' M' hpo
    have := hF.fr.slot_overwrite hC hs
    rw [hlay] at this
    exact ⟨hvar, this.cellAt⟩
  · intro z log' M' hpo hok hI'
    obtain ⟨cs, hC⟩ := hPK _ log' M' hpo
    obtain ⟨hT, hold⟩ := hF.overwrite hC hok
    have hl' : look (forget S bs) x = some (forgetSlot bs s) := by rw [look_forget, hl]; rfl
    have hF' := hT.fr.store hl' (show (forgetSlot bs s).lay = .int n sg al by simpa using hlay) z
    simp only [forgetSlot_b] at hF'
    have hsT : ∀ b ∈ T ++ newBlocks M M', s.b ≠ b := fun b hb => by
      have := hT.noSlot b hb (forgetSlot bs s) (by
        rw [flat_forget]; exact List.mem_map.mpr ⟨s, hs, rfl⟩)
      simpa [forgetSlot_b] using this
    refine h z log' M' cs hpo hC (hT.keptOut hF' (keptOut_storeMem M' s.b n z)
      (fun b hb e => hsT b hb (List.mem_singleton.mp e).symm) rfl
      (fun b hb => flat_upd_b (hT.noSlot b hb))) hold hI'

end


section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {a : Act}
  {m₀ : Mem} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool}
  {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {bg : BlockId} {vs : List Val}
  {Pre : List Event → List Val → Mem → Prop}
  {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
  {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody}

/-- **A call nested in an expression over the tracked frame**
(`reach_vcg_nestG`; `if (!putbyte(e)) return 1;`, canonio.c:84, :87):
the continuation's frame tracks the blocks the call created too, over
the return memory as the ghost, and knows the tracked blocks outside
the footprint `bs` as they were (`FrT.overwrite`). -/
theorem reach_vcgT_nestG {m₀' G : Mem} {T : List BlockId} {S : List Scope} {e : Ast.Expr} {wr : Wrap}
    {c : ExprCont} {kk : Cont} {stk : List Frame} {log : List Event}
    (hc : NotAsm c) (hw : wr.PendFree) (hO : OneCall (callGE f es fty gen tyg catg lg) e)
    (hsib : NestSibs ⟨L, a⟩ m₀ (callGE f es fty gen tyg catg lg) e) (ha : AsgFree e = true)
    (R : CallRun L a m₀ f es fty gen tyg catg lg bg vs)
    (hF : ∀ M₁, R.Rel M₁ → FrT true L m₀' a S M₁ G T)
    (hS : OpenSpec L E I W u d b Pre Post) (hstk : Internal stk)
    (hk : ∀ M₁, R.Rel M₁ → CallOK L a u sym d b fty bg es vs M₁)
    (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀'.next)
    (hI : I (.expr (wr.plug (.src e)) c kk a stk m₀, log))
    (hpre : ∀ M₁, R.Rel M₁ → Pre log vs M₁)
    (hsc : ∀ M₁ w log' M, R.Rel M₁ → Post log vs M₁ w log' M → ScalarVal w)
    (hst₀ : ∀ M₁, R.Rel M₁ → NestStable ⟨L, a⟩ m₀ M₁ (callGE f es fty gen tyg catg lg) e)
    (hstab : ∀ M₁ w log' M, R.Rel M₁ → Post log vs M₁ w log' M →
      NestStable ⟨L, a⟩ m₀ M (callGE f es fty gen tyg catg lg) e)
    (hdef : ∀ M₁ w log' M, R.Rel M₁ → Post log vs M₁ w log' M →
      ∃ v M', NestVal ⟨L, a⟩ m₀ M (callGE f es fty gen tyg catg lg) e w v M')
    (bs : List BlockId) (hPK : ∀ M₁ w log' M, R.Rel M₁ → Post log vs M₁ w log' M → ∃ cs, KeepsOn M₁ M bs cs)
    (h : ∀ M₁ w log' M v fp cs, R.Rel M₁ → Post log vs M₁ w log' M → KeepsOn M₁ M bs cs →
      FrT true L (overlay m₀' M bs cs) a (forget S bs) M M (T ++ newBlocks M₁ M) →
      (∀ b ∈ T, b ∉ bs → M.blocks b = G.blocks b) → Reads fp →
      NestVal ⟨L, a⟩ m₀ M (callGE f es fty gen tyg catg lg) e w v M →
      I (.expr (wr.settleCall.plug (.val v fp)) c kk a stk M, log') →
      Reach (openLTS L E) I W Q (.expr (wr.settleCall.plug (.val v fp)) c kk a stk M, log')) :
    Reach (openLTS L E) I W Q (.expr (wr.plug (.src e)) c kk a stk m₀, log) :=
  reach_nestG hc hw hO hsib ha R hS hstk hk hIK
    (fun M₁ hrel b hb => Nat.lt_of_lt_of_le (hK b hb) (hF M₁ hrel).fr.base.chain.next_le) hI hpre hsc hst₀ hstab
    hdef fun M₁ w log' M v M' fp hrel hpo hok hfp hv hI' => by
      cases hv.mem
      obtain ⟨cs, hC⟩ := hPK M₁ w log' M hrel hpo
      obtain ⟨hT, hold⟩ := (hF M₁ hrel).overwrite hC hok
      exact h M₁ w log' M v fp cs hrel hpo hC hT hold hfp hv hI'

end

end VerifiedCC.Logic.VCG
