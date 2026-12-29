/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.AssignChain
import VerifiedCCLogic.AssignLv
import VerifiedCCLogic.IncAsg
import TrackerTheorems.VCG.AssignChainLt
import TrackerTheorems.VCG.FrameStore
import TrackerTheorems.VCG.RdAsgCmp
import TrackerTheorems.VCG.ReachStore
import TrackerTheorems.VCG.HeapDest

/-!
# A chained assignment whose head is an lvalue

`lhs = x₁ = … = xₖ = e;` (naugraph.c:272 and 426, `count[i] = bmin =
bmax = cnt;`): the tail `x₁ = … = e` a chain of `AsgChain`
(`AssignChain.lean`, variables of their own blocks `B`, every link
storing `bs`), and the head `lhs` an lvalue that `locVal` locates at
offset `off` of a block `b ∉ B` (`*(count + i)`), without side effects.
The evaluations of the outer assignment's two operands, the designator
`lhs` and the tail, are unsequenced, and the outer store follows the
value computations of both (C17 6.5.16p3): the head's location may be
computed before, between or after the tail's stores, and a tail store
left pending (`Red.defer`) may be lifted past the head's node
(`Red.pendLift`).

The head is located in the literal view `hview m E` of the start
memory (`HeapIte.lean`): `E` the pointer cells the view rewrites, each
read as the literal pointer to its block (a cell holding an ambiguous
`malloc` result `.amb b₁ b₂ j` is read as the pointer to its upper
block). With `E = []` the view is the identity. A head of the heap
fragment (`HFrag`) is related to the view's by `RRel` and steps with it
(`RRel.step_avoid`); with no cells, any head the pure layer evaluates
(`PE`) is read in the memory itself instead, and its steps leave the
memory as it is (`HdRel`; a literal head of any form, `count[q - p]`
among them, is this case). A pointer step of the head may commit an
ambiguity class (`Mem.commitAdd`), so the tail's forms are taken at
memories that are the tail's stores from the start memory with its
choices replaced by ones from a set containing those the head can make
(`HChoice`: those `HInv` admits; with no cells, the start memory's own).
Once the head's store has fired (`HdF.fired`), the memory has that
store as well. The tail's forms are taken with that choice set
(`AsgChain.formsQ`), closed under it, and the tail's innermost operand
reads the same in the start memory with any of those choices put in
(`hcm`; not in the memories after the stores).

These premises rule out the conflicts of 6.5p2 and keep the head's
evaluation fixed: no lvalue the head reads designates a block of `B`
(`LinkG.avoid`, `LoadsAvoid`), and the head's subexpressions have the
same values in the view of every memory `M` with `StoresIn B m M`
(`LinkG.agree`, `ValsAgree`), so its forms are those of the start
view (`PE.agree`) and its accesses are off `B` (`red_PE_avoid`). The
store itself is defined by the writable-slot premise at the head's
location (`HdAt.slot`, `SlotAt`).

* `HdAt`, `LinkG`: the head's premises.
* `HdAt.red_val`, `HdAt.red_node`, `HdAt.red_exists`,
  `HdAt.not_redUB`, `HdAt.inert_node`: the head's node.
* `HdF`, `ChainForms.assignG`: the forms of `lhs = rhs` over the tail's
  (`ChainForms`, with the choices `HChoice`), themselves a link's:
  `b :: B`, ending at the tail's end with the head's store, at `off`.
* `reach_assignChainG`: the statement, at the memory with the choices
  the run made (`HInv`).
* `reach_vcg_assignChainMixed`: over the frame, the tail's variables the
  frame's integer slots (`FrB.store`) and the head's block a heap
  destination (`HeapDest`).

*Scope*: every link stores `bs` (no conversion between links); the
head's value is not used (the chain is a statement).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### The real memories of the run -/

/-- **The choices the tail's forms admit** from `m`, a set containing
those the head can make: `HInv`'s, and, with no cells, `m`'s own (the
head is then read in the memory itself, `HdRel`, and commits nothing).
`HInv` bounds the commits; it may admit one the head never makes. -/
abbrev HChoice (m : Mem) (E : List HCell) : (Nat → Option Bool) → Prop :=
  fun g => HInv m E { m with ambChoice := g } ∧ (E = [] → g = m.ambChoice)

theorem setMem_ambRep (M : Mem) (b off : Nat) (bs : List AByte) : (setMem M b off bs).ambRep = M.ambRep := by
  unfold setMem; split <;> rfl

theorem setMem_ambChoice (M : Mem) (b off : Nat) (bs : List AByte) :
    (setMem M b off bs).ambChoice = M.ambChoice := by
  unfold setMem; split <;> rfl

section
variable {m M Mt : Mem} {E : List HCell} {B : List BlockId}

theorem _root_.VerifiedCC.Logic.StoresIn.ambRep (h : StoresIn B m M) : M.ambRep = m.ambRep := by
  induction h with
  | refl => rfl
  | set _ _ ih => rw [setMem_ambRep, ih]

theorem _root_.VerifiedCC.Logic.StoresIn.ambChoice (h : StoresIn B m M) : M.ambChoice = m.ambChoice := by
  induction h with
  | refl => rfl
  | set _ _ ih => rw [setMem_ambChoice, ih]

/-- The choices `HInv` admits from `m` it admits from any memory with
`m`'s classes and choices. -/
theorem HInv.transfer {g : Nat → Option Bool} (h : HInv m E { m with ambChoice := g }) {m' : Mem}
    (hr : m'.ambRep = m.ambRep) (hc : m'.ambChoice = m.ambChoice) : HInv m' E { m' with ambChoice := g } where
  eq := ⟨g, rfl⟩
  frame :=
    { blocks := fun _ _ => rfl, alive := fun _ => rfl, size := fun _ => rfl, rep := rfl
      choice := fun i => by
        have := h.frame.choice i
        simpa only [Mem.choiceOf, hr, hc] using this }
  choices := fun j => by
    rcases h.choices j with e | ⟨cl, hcl, b₁, b₂, i, s, hq, hj⟩
    · left; simpa only [Mem.choiceOf, hr, hc] using e
    · right; exact ⟨cl, hcl, b₁, b₂, i, s, hq, by rw [hr]; exact hj⟩

/-- A memory of the tail's forms, its stores made from `m` with the
choices `g`: `m`'s stores, with `g` for choices. -/
theorem _root_.VerifiedCC.Logic.StoresIn.base {g : Nat → Option Bool} (h : StoresIn B { m with ambChoice := g } M) :
    StoresIn B m { M with ambChoice := m.ambChoice } ∧ M = { { M with ambChoice := m.ambChoice } with ambChoice := g } := by
  refine ⟨h.withChoice m.ambChoice, ?_⟩
  have hc := h.ambChoice
  cases M; simp only at hc; subst hc; rfl

/-- **Stores into `B` write only `B`** (`HeapFrame`). -/
theorem HeapFrame.storesIn (h : StoresIn B m M) : HeapFrame m M B := by
  induction h with
  | refl => exact (HeapFrame.refl _).mono fun _ h => by cases h
  | @set M b off bs _ hb ih =>
    have h₁ : HeapFrame M (setMem M b off bs) [b] := by
      cases hM : M.blocks b with
      | none => simpa [setMem, hM] using (HeapFrame.refl M).mono (Y := [b]) (by simp)
      | some blk => simpa [setMem, hM] using HeapFrame.update hM (blk' := Mem.setBytes blk off bs) rfl rfl
    exact ih.trans' h₁ fun x hx => by
      rcases hx with hx | hx
      · exact hx
      · simp only [List.mem_singleton] at hx; subst hx; exact hb

/-- The cells after stores into blocks other than their slots. -/
theorem HCells.storesIn (hE : HCells m E) (hEB : ∀ c ∈ E, c.sb ∉ B) (hS : StoresIn B m Mt) : HCells Mt E := by
  have hH := HeapFrame.storesIn hS
  intro c hc
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hE c hc
  refine ⟨?_, h₂.heapFrame hH h₄, by rw [hH.alive]; exact h₃, by rw [hH.size]; exact h₄⟩
  simp only [ptrCellAt, hS.blocks (hEB c hc)]; exact h₁

theorem litC_congr {m₁ m₂ : Mem} (h : ∀ i, m₁.choiceOf i = m₂.choiceOf i) (p : Ptr) : litC m₁ p = litC m₂ p := by
  cases p <;> simp [litC, h]

/-- **A real memory of the run, against its base**: from a memory of
the tail's forms, stores from `m` with the choices `g`, the base `Mt`
(those stores from `m` itself) and `HInv` there. -/
theorem HInv.ofStores {g : Nat → Option Bool} (hg : HChoice m E g) (hS : StoresIn B { m with ambChoice := g } M) :
    StoresIn B m { M with ambChoice := m.ambChoice } ∧ HInv { M with ambChoice := m.ambChoice } E M := by
  obtain ⟨hS', he⟩ := hS.base
  refine ⟨hS', ?_⟩
  have := hg.1.transfer (m' := { M with ambChoice := m.ambChoice }) hS'.ambRep hS'.ambChoice
  rwa [← he] at this

end

/-! ### The head -/

/-- No access recorded in `r` is to a block of `B`. -/
def TAvoidB (B : List BlockId) (r : RExpr) : Prop := ∀ bx ∈ B, TAvoid bx r

/-- **The head's real tree against its view tree**: related by `RRel`
(the head of the fragment, `HFrag`), or, with no cells, the same tree:
the view is then the memory itself, and the head any expression the pure
layer evaluates (`PE`), its steps leaving the memory as it is
(`red_PE`). -/
def HdRel (E : List HCell) (kl klv : RExpr) : Prop := RRel E kl klv ∨ (E = [] ∧ kl = klv)

theorem HdRel.done_of {E : List HCell} {kl klv : RExpr} (h : HdRel E kl klv) (hd : kl.done.isSome) :
    klv.done.isSome := by
  rcases h with h | ⟨-, rfl⟩
  · exact h.done_of hd
  · exact hd

theorem HdRel.loc_inv {E : List HCell} {kl : RExpr} {q : Ptr} {fp : Footprint} (h : HdRel E kl (.loc q fp)) :
    ∃ p, kl = .loc p fp ∧ LeafRel E p q := by
  rcases h with h | ⟨-, rfl⟩
  · cases h with | loc hl => exact ⟨_, rfl, hl⟩
  · exact ⟨q, rfl, .refl E q⟩

theorem HdRel.not_pend {X : Ctx} {V : Mem} {e : Ast.Expr} {E : List HCell} {kl klv : RExpr} (h : HdRel E kl klv)
    (hpl : PE X V e klv) {st : PendStore} {k : RExpr} : kl ≠ .pend st k := by
  rcases h with h | ⟨-, rfl⟩
  · exact h.not_pend
  · rintro rfl; exact PE.not_pend hpl

theorem hdRel_src {E : List HCell} {lhs : Ast.Expr} (h : E ≠ [] → HFrag lhs) : HdRel E (.src lhs) (.src lhs) := by
  by_cases hE : E = []
  · exact .inr ⟨hE, rfl⟩
  · exact .inl (.src (h hE))

set_option hygiene false in
/-- Closes a goal impossible for the head's real tree `hrl : HdRel E kl klv`
against `hpl : PE … lhs klv`: by its relation, or, with no cells, by `PE`. -/
local macro "hdrel_close" : tactic => `(tactic| (rcases hrl with (hrl | ⟨-, he⟩) <;> first
  | (cases hrl; done)
  | (cases hrl with | op hn _ => exact (not_hnode hn (fun _ _ _ hf => by cases hf)).elim)
  | (subst he; cases hpl; done)))

/-- **The head at a base memory `m₀`**, of the fragment when there are
cells (`E ≠ []`), possibly reading through the cells `E` of `m₀`: the view locates it at a pointer
whose literal is offset `off` of block `b`, a slot there, not volatile,
accessed with chunk `c` at alignment `al`, an integer type other than
`_Bool` or a pointer type; `bs` encodes `w` at `c`. -/
structure HdAt (X : Ctx) (m₀ : Mem) (E : List HCell) (lhs : Ast.Expr) (b off : Nat) (c : Chunk) (al : Nat)
    (w : Val) (bs : List AByte) : Prop where
  frag : E ≠ [] → HFrag lhs
  loc : ∃ pv, locVal X (hview m₀ E) lhs = some pv ∧ litC (hview m₀ E) pv = .blk b off .whole
  vol : volFree X lhs = true
  acc : accessOf X.L.target (X.L.enums X.act.unit) lhs.ty = some (c, al)
  slot : SlotAt m₀ b off c.size al
  cells : HCells m₀ E
  enc : Mem.encode c w = some bs
  len : bs.length = c.size
  ty : lhs.ty.quals.volatile = false ∧ ((∃ k, lhs.ty.ty = .int k ∧ k ≠ .bool) ∨ ∃ q, lhs.ty.ty = .pointer q)

/-- **The head of a chain**, `lhs`, over a tail storing into the blocks
`B` from `m`: `HdAt` at `m`; `b ∉ B`, and no cell's slot in `B`. No
lvalue it reads in the view designates a block of `B` (`avoid`), and its
subexpressions have the same values in the view of every memory the
tail's stores leave (`agree`). -/
structure LinkG (X : Ctx) (m : Mem) (E : List HCell) (B : List BlockId) (lhs : Ast.Expr) (b off : Nat)
    (c : Chunk) (al : Nat) (w : Val) (bs : List AByte) : Prop extends HdAt X m E lhs b off c al w bs where
  notB : b ∉ B
  cellsB : ∀ cl ∈ E, cl.sb ∉ B
  avoid : ∀ bx ∈ B, LoadsAvoid X (hview m E) bx lhs
  agree : ∀ M, StoresIn B m M → ∀ e₀, Sub e₀ lhs → ValsAgree X (hview M E) (hview m E) e₀

section
variable {X : Ctx} {m₀ m M Mt : Mem} {E : List HCell} {B : List BlockId} {lhs rhs : Ast.Expr} {b off : Nat}
  {c : Chunk} {al : Nat} {w : Val} {bs : List AByte} {ty : QualType}

theorem hview_choiceOf_stores (hS : StoresIn B m Mt) (i : Nat) :
    (hview Mt E).choiceOf i = (hview m E).choiceOf i := by
  rw [hview_choiceOf, hview_choiceOf]; simp only [Mem.choiceOf, hS.ambRep, hS.ambChoice]

/-- **The head at a base the tail's stores leave.** -/
theorem LinkG.at (h : LinkG X m E B lhs b off c al w bs) (hS : StoresIn B m Mt) : HdAt X Mt E lhs b off c al w bs where
  frag := h.frag
  loc := by
    obtain ⟨pv, hpv, hlit⟩ := h.loc
    exact ⟨pv, by rw [(h.agree Mt hS lhs .refl).2.2]; exact hpv,
      by rw [litC_congr (hview_choiceOf_stores hS)]; exact hlit⟩
  vol := h.vol
  acc := h.acc
  slot := by obtain ⟨blk, hb, h'⟩ := h.slot; exact ⟨blk, (hS.blocks h.notB).trans hb, h'⟩
  cells := h.cells.storesIn h.cellsB hS
  enc := h.enc
  len := h.len
  ty := h.ty

theorem HdAt.slotAt (h : HdAt X m₀ E lhs b off c al w bs) (hI : HInv m₀ E m) : SlotAt m b off c.size al := by
  obtain ⟨blk, hb, hok, hw⟩ := h.slot
  exact ⟨blk, by rw [hI.blocks]; exact hb, hok, hw⟩

/-- The head evaluated: a real location related to the view's, whose
literal is the object's. -/
theorem HdAt.lhs_done (h : HdAt X m₀ E lhs b off c al w bs) {kl klv : RExpr} (hrel : HdRel E kl klv)
    (hk : PE X (hview m₀ E) lhs klv) (hd : kl.done.isSome) :
    ∃ p pv fp, Reads fp ∧ kl = .loc p fp ∧ LeafRel E p pv ∧ litC (hview m₀ E) pv = .blk b off .whole := by
  obtain ⟨pv, hpv, hlit⟩ := h.loc
  obtain ⟨q, fp, hq, hf, rfl⟩ := hk.done_loc (hrel.done_of hd) (by simp [hpv])
  rw [hpv] at hq; cases hq
  obtain ⟨p, rfl, hl⟩ := hrel.loc_inv
  exact ⟨_, _, fp, hf, rfl, hl, hlit⟩

/-- The real location, once evaluated, points to the object. -/
theorem HdAt.ptrTo (h : HdAt X m₀ E lhs b off c al w bs) (hI : HInv m₀ E m) {kl klv : RExpr}
    (hrl : HdRel E kl klv) (hpl : PE X (hview m₀ E) lhs klv) : ∀ p f, kl = .loc p f → PtrTo m p b off := by
  rintro p f rfl
  obtain ⟨p', pv, f', -, he, hl, hlit⟩ := h.lhs_done hrl hpl (by simp [RExpr.done])
  cases he
  exact (leafRel_ptrTo h.cells hI hl hlit).1

/-- Reads off `B` and writes into `B` do not conflict, either way. -/
theorem not_conflict_avoidB {f g : Footprint} (hf : Reads f) (ha : ∀ t ∈ f, t.blk ∉ B) (hg : WritesIn B g) :
    ¬ Conflict f g ∧ ¬ Conflict g f := by
  constructor
  · rintro ⟨x, hx, y, hy, hs, hw⟩
    rcases hw with hw | hw
    · rw [hf x hx] at hw; cases hw
    · exact ha x hx (hs.2.2.1 ▸ hg y hy hw)
  · rintro ⟨y, hy, x, hx, hs, hw⟩
    rcases hw with hw | hw
    · exact ha x hx (hs.2.2.1.symm ▸ hg y hy hw)
    · rw [hf x hx] at hw; cases hw

theorem writesIn_reads_append {f g : Footprint} (hf : Reads f) (hg : WritesIn B g) : WritesIn B (f ++ g) := by
  intro x hx hw
  rcases List.mem_append.1 hx with hx | hx
  · rw [hf x hx] at hw; cases hw
  · exact hg x hx hw

theorem TAvoidB.loc {fl : Footprint} {p : Ptr} (h : TAvoidB B (.loc p fl)) : ∀ t ∈ fl, t.blk ∉ B :=
  fun t ht hB => h _ hB t (by simpa [RExpr.touched] using ht) rfl

/-- **The node with its operands evaluated has a step**, in a memory
where the head is a slot the real location points to, when the tail's
writes are into `B` and the head's reads are off it. -/
theorem HdAt.red_exists (h : HdAt X m₀ E lhs b off c al w bs) {kl klv : RExpr} (hrl : HdRel E kl klv)
    (hpl : PE X (hview m₀ E) lhs klv) (hdl : kl.done.isSome) (hav : TAvoidB B kl) (hnB : b ∉ B) {f : Footprint}
    (hf : WritesIn B f) {m₁ : Mem} (hs : SlotAt m₁ b off c.size al) (hP : ∀ p fl, kl = .loc p fl → PtrTo m₁ p b off) :
    ∃ r' m', Red X (.op (.assign lhs rhs) ty [kl, .val w f]) m₁ r' m' := by
  obtain ⟨p, pv, fl, hfl, rfl, -, -⟩ := h.lhs_done hrl hpl hdl
  obtain ⟨h₁, h₂⟩ := not_conflict_avoidB hfl hav.loc hf
  exact ⟨_, _, .assign h.ty.1 h.acc (noConflict_pair h₁ h₂) (store_ptrTo hs (hP _ _ rfl) h.enc)
    (not_writeClash_writesIn (writesIn_reads_append hfl hf) (by simpa [asgLTouch] using hnB))⟩

/-- The steps of the node with its operands evaluated that make a value:
the store through the real location, in the memory with it committed. -/
theorem HdAt.red_val (h : HdAt X m₀ E lhs b off c al w bs) (hI : HInv m₀ E m) {kl klv k : RExpr}
    (hrl : HdRel E kl klv) (hpl : PE X (hview m₀ E) lhs klv) (hv : k.done.isSome → ∃ f, k = .val w f)
    {v' : Val} {fp' : Footprint} {m' : Mem} (hred : Red X (.op (.assign lhs rhs) ty [kl, k]) m (.val v' fp') m') :
    ∃ p fl f, Reads fl ∧ kl = .loc p fl ∧ k = .val w f ∧ v' = w ∧ MStep E m (m.commit p true) ∧
      m' = setMem (m.commit p true) b off bs ∧ fp' = fl ++ f ++ [asgLTouch m lhs b off c] := by
  obtain ⟨htv, hty⟩ := h.ty
  have ha := h.acc
  have hs := h.slotAt hI
  cases hred
  all_goals first
    | (rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp_all [Ast.Expr.ty]; done)
    | hdrel_close
    | skip
  have hacc := ‹accessOf X.L.target (X.L.enums X.act.unit) _ = some _›
  have hst := ‹m.Store _ _ _ _ _ _ _›
  rw [ha] at hacc
  simp only [Option.some.injEq, Prod.mk.injEq] at hacc
  obtain ⟨rfl, rfl⟩ := hacc
  obtain ⟨p, pv, f₁, hf₁, hkl, hl, hlit⟩ := h.lhs_done hrl hpl (by simp [RExpr.done])
  cases hkl
  obtain ⟨f, hf⟩ := hv (by simp [RExpr.done])
  cases hf
  obtain ⟨hP, hms⟩ := leafRel_ptrTo h.cells hI hl hlit
  obtain ⟨rfl, rfl, rfl⟩ := store_ptrTo_inv hs hP h.enc hst
  exact ⟨_, _, _, hf₁, rfl, rfl, rfl, hms, rfl, rfl⟩

/-- **The steps of the head's node**: a pending store of the tail lifted
past it, or the store, made (the location committed) or deferred (a store
is deferred only when its location commits nothing, `Red.defer`). -/
theorem HdAt.red_node (h : HdAt X m₀ E lhs b off c al w bs) (hI : HInv m₀ E m) {kl klv k : RExpr}
    (hrl : HdRel E kl klv) (hpl : PE X (hview m₀ E) lhs klv) (hv : k.done.isSome → ∃ f, k = .val w f)
    {r' : RExpr} {m' : Mem} (hred : Red X (.op (.assign lhs rhs) ty [kl, k]) m r' m') :
    (∃ st k₀, k = .pend st k₀ ∧ r' = .pend st (.op (.assign lhs rhs) ty [kl, k₀]) ∧ m' = m) ∨
      ∃ p fl f, Reads fl ∧ kl = .loc p fl ∧ k = .val w f ∧
        ((r' = .val w (fl ++ f ++ [asgLTouch m lhs b off c]) ∧ MStep E m (m.commit p true) ∧
            m' = setMem (m.commit p true) b off bs) ∨
          (r' = .pend (asgLPend b off bs) (.val w (fl ++ f ++ [asgLTouch m lhs b off c])) ∧ m' = m)) := by
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨p, fl, f, hfl, rfl, rfl, rfl, hms, rfl, rfl⟩ := h.red_val hI hrl hpl hv hred
    exact .inr ⟨p, fl, f, hfl, rfl, rfl, .inl ⟨rfl, hms, rfl⟩⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f₀ ks m₁ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨p', fl, f, hfl, hkl, hk', rfl, -, rfl, rfl⟩ := h.red_val hI hrl hpl hv hin
      cases hkl; subst hk'
      rw [hcm] at hb₂ ⊢
      obtain ⟨blk, hb, -⟩ := h.slotAt hI
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq] at hlast
      subst hlast
      simp only [asgLTouch] at hb₁ hb₂ ⊢
      rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
      rw [setMem_blocks_self hb] at hb₂
      have hbe := Option.some.inj hb₂; subst hbe
      refine .inr ⟨_, _, _, hfl, rfl, rfl, .inr ⟨?_, ?_⟩⟩
      · have := getBytes_setBytes_at blk off bs
        rw [h.len] at this
        simp [asgLPend, this, rmwNode]
      · rw [← h.len]; exact setMem_revert hb rfl
    | @pendLift n' ty' kids i st' k₀ m₀ hl' hki =>
      match i, hki with
      | 0, hki => simp at hki; subst hki; exact (hrl.not_pend hpl rfl).elim
      | 1, hki => simp at hki; subst hki; exact .inl ⟨_, _, rfl, rfl, rfl⟩
  | .src _, hred => cases hred <;> (first | hdrel_close | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .loc _ _, hred => cases hred <;> (first | hdrel_close | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .op _ _ _, hred => cases hred <;> (first | hdrel_close | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | hdrel_close | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | hdrel_close | (simp [compoundLhs, vmStride] at *; done) | skip)

end

section
variable {L : Linked} {a : Act} {m₀ m : Mem} {E : List HCell} {B : List BlockId} {lhs rhs : Ast.Expr}
  {b off : Nat} {c : Chunk} {al : Nat} {w : Val} {bs : List AByte} {ty : QualType}

/-- **The head's node is not undefined**: its right operand, once done,
is the value `w` with writes into `B`, and its left operand's reads are
off `B`. -/
theorem HdAt.not_redUB (h : HdAt ⟨L, a⟩ m₀ E lhs b off c al w bs) (hI : HInv m₀ E m) {kl klv k : RExpr}
    (hrl : HdRel E kl klv) (hpl : PE ⟨L, a⟩ (hview m₀ E) lhs klv) (hav : TAvoidB B kl) (hnB : b ∉ B)
    (hv : k.done.isSome → ∃ f, k = .val w f ∧ WritesIn B f) :
    ¬ RedUB ⟨L, a⟩ (.op (.assign lhs rhs) ty [kl, k]) m := by
  obtain ⟨htv, hty⟩ := h.ty
  have hs := h.slotAt hI
  have hP := h.ptrTo hI hrl hpl
  intro hu
  cases hu with
  | placed hrm hsl hn =>
    obtain ⟨f, rfl, hf⟩ := hv (hsl.1 k (by simp))
    exact hn (h.red_exists hrl hpl (hsl.1 kl (by simp)) hav hnB hf (slotAt_revealMore hrm hs)
      fun p f e => (hP p f e).shape (Shape.revealMore hrm))
  | picked _ hrc =>
    obtain ⟨_, _, _, _, hrt, -⟩ := hrc
    simp [readTarget] at hrt
  | volObj hacc htv' hen hva hres hb₁ hvt hs' =>
    obtain ⟨p, f₁, v₀, f₂, rfl, rfl, he⟩ := accessed_assign hacc
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨blk, hb, hok, -⟩ := hs
    obtain ⟨rfl, rfl⟩ := (hP _ _ rfl).resolve_inv (by simp [Mem.aliveB, hb, hok.2.1]) hres
    exact not_volTouch (by simpa using namedObj_volFree h.vol) ((h.slotAt hI).nonvol hb₁) hvt
  | volCplxStore hvol => simp [htv] at hvol
  | nullptrAccess hn =>
    cases kl <;> cases k <;> simp only [NullptrRedex] at hn <;>
      (rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp_all)
  | bitField _ hbf =>
    cases hbf
    rcases hrl with hrl | ⟨-, he⟩
    · cases hrl with
      | op hn _ => exact not_hnode hn (fun _ _ _ hf => by cases hf)
    · subst he; cases hpl
  | volBitField hba =>
    rcases hrl with hrl | ⟨-, he⟩
    · obtain ⟨_, _, _, _, _, rfl⟩ := bfAccessed_assign hba
      cases hrl with
      | op hn _ => exact not_hnode hn (fun _ _ _ hf => by cases hf)
    · subst he
      cases kl <;> cases k <;> first | (simp [bfAccessed] at hba; done) | (cases hpl <;> simp_all [bfAccessed])
  | volAgg hacc _ _ htc =>
    obtain ⟨p, f₁, v₀, f₂, rfl, rfl, he⟩ := accessed_assign hacc
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl, -⟩ := he
    rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp_all
  | earlyRead hl' => simp [compoundLhs] at hl'
  | earlyVolObj hl' => simp [compoundLhs] at hl'
  | volVa hva => simp [vaAccessed] at hva

/-- **The head's node is inert.** -/
theorem HdAt.inert_node (h : HdAt ⟨L, a⟩ m₀ E lhs b off c al w bs) (hI : HInv m₀ E m) {kl klv k : RExpr}
    (hrl : HdRel E kl klv) (hpl : PE ⟨L, a⟩ (hview m₀ E) lhs klv) (hav : TAvoidB B kl) (hnB : b ∉ B)
    (hv : k.done.isSome → ∃ f, k = .val w f ∧ WritesIn B f) :
    Inert L a m (.op (.assign lhs rhs) ty [kl, k]) := by
  obtain ⟨htv, hty⟩ := h.ty
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by
      intro _ _ _ _ hv
      cases hv with
      | store hvol => simp [htv] at hvol
    notVolRedex := by cases kl <;> cases k <;> simp [VolRedex, htv]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp [AggNodeIn, *] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := h.not_redUB hI hrl hpl hav hnB hv
    slice := fun hsl => by
      obtain ⟨f, rfl, hf⟩ := hv (hsl.1 k (by simp))
      exact h.red_exists hrl hpl (hsl.1 kl (by simp)) hav hnB hf (h.slotAt hI) (h.ptrTo hI hrl hpl) }

end

/-! ### A step of the head's operand, its accesses kept off `B` -/

section
variable {L : Linked} {a : Act} {m₀ m : Mem} {E : List HCell} {B : List BlockId}

/-- **`RRel.step`, the view tree's accesses kept off `B`** when no
lvalue the operand reads in the view designates a block of `B`. -/
theorem RRel.step_avoid (hE : HCells m₀ E) (hI : HInv m₀ E m) {e : Ast.Expr} {r rv : RExpr}
    (hrel : RRel E r rv) (hpe : PE ⟨L, a⟩ (hview m₀ E) e rv) (hav : TAvoidB B rv)
    (hla : ∀ bx ∈ B, LoadsAvoid ⟨L, a⟩ (hview m₀ E) bx e) {r₀ x r' : RExpr} (hp : Plug r r₀ x r')
    {m' : Mem} (hr : Red ⟨L, a⟩ r₀ m x m') :
    ∃ rv', PE ⟨L, a⟩ (hview m₀ E) e rv' ∧ RRel E r' rv' ∧ W rv' < W rv ∧ MStep E m m' ∧ TAvoidB B rv' := by
  obtain ⟨rv₀, h₀, ex, back⟩ := hrel.plugE hp
  obtain ⟨_, hpa⟩ := ex rv₀
  obtain ⟨e₀, he₀, -⟩ := plug_PE hpa hpe
  obtain ⟨xv, hrv, hx, hm⟩ := hred hE hI he₀ h₀ hr
  obtain ⟨rv', hpb, hr'⟩ := back hx
  obtain ⟨e₁, he₁, bk⟩ := plug_PE hpb hpe
  obtain ⟨-, hx₁, hw⟩ := red_PE he₁ hrv
  refine ⟨rv', bk hx₁, hr', plug_W hpb hw, ?_, fun bx hb => red_PE_avoid hpe (hav bx hb) (hla bx hb) hpb hrv⟩
  rcases hm with rfl | ⟨cl, hcl, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨cl, hcl, rfl⟩

theorem TAvoidB.of_rrel {kl klv : RExpr} (hrl : RRel E kl klv) (h : TAvoidB B klv) : TAvoidB B kl := by
  intro bx hb t ht; rw [hrl.touched_eq] at ht; exact h bx hb t ht

theorem TAvoidB.of_hdRel {kl klv : RExpr} (hrl : HdRel E kl klv) (h : TAvoidB B klv) : TAvoidB B kl := by
  rcases hrl with hrl | ⟨-, rfl⟩
  · exact h.of_rrel hrl
  · exact h

theorem HdRel.reads {e : Ast.Expr} {kl klv : RExpr} (hrl : HdRel E kl klv) (hpe : PE ⟨L, a⟩ (hview m₀ E) e klv) :
    Reads kl.touched := by
  rcases hrl with hrl | ⟨-, rfl⟩
  · exact hrl.reads hpe
  · exact hpe.reads

theorem HdRel.not_exprConflict {e : Ast.Expr} {kl klv : RExpr} (hrl : HdRel E kl klv)
    (hpe : PE ⟨L, a⟩ (hview m₀ E) e klv) : ¬ ExprConflict kl := by
  rcases hrl with hrl | ⟨-, rfl⟩
  · exact hrl.not_exprConflict hpe
  · exact hpe.not_exprConflict

end

/-! ### The forms of the head over the tail -/

/-- The forms of `lhs = rhs` over the forms `FB` of the tail `rhs`
(module documentation), an invariant of the forms the statement reaches:
at `node`, the head's operand a real tree related to one of the view of
`m`, the view tree's accesses off `B` (`TAvoidB`); at `fired` and
`deferred`, the head's reads (`fl`) are only required to be reads. The
tail's memories' choices (`HChoice`) bound the commits the head makes:
they contain them, and may contain more. -/
inductive HdF (X : Ctx) (m : Mem) (E : List HCell) (B : List BlockId) (lhs rhs : Ast.Expr) (ty : QualType)
    (cat : ValueCat) (loc : SrcPos) (b off : Nat) (bs : List AByte) (w : Val) (FB : RExpr → Mem → Prop) :
    RExpr → Mem → Prop
  | src {M} : FB (.src rhs) M → HdF X m E B lhs rhs ty cat loc b off bs w FB (.src (.mk (.assign lhs rhs) ty cat loc)) M
  | node {P kl klv k M} : HdRel E kl klv → PE X (hview m E) lhs klv → TAvoidB B klv → FB (wrapP P k) M →
      HdF X m E B lhs rhs ty cat loc b off bs w FB (wrapP P (.op (.assign lhs rhs) ty [kl, k])) M
  | fired {P fl f g M} : FB (wrapP P (.val w f)) M → Reads fl → WritesIn [b] g →
      HdF X m E B lhs rhs ty cat loc b off bs w FB (wrapP P (.val w (fl ++ f ++ g))) (setMem M b off bs)
  | deferred {P fl f g M} : FB (wrapP P (.val w f)) M → Reads fl → WritesIn [b] g →
      HdF X m E B lhs rhs ty cat loc b off bs w FB (wrapP P (.pend (asgLPend b off bs) (.val w (fl ++ f ++ g)))) M

section
variable {L : Linked} {a : Act} {FB : RExpr → Mem → Prop} {μB : RExpr → Nat} {m : Mem} {E : List HCell}
  {B : List BlockId} {w : Val} {Mf : Mem} {lhs rhs : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
  {b off : Nat} {c : Chunk} {al : Nat} {bs : List AByte}

/-- A memory of the tail's forms: `Mt`, stores from `m`, with choices `HChoice` admits (`HInv`'s,
and with no cells `m`'s own). -/
theorem _root_.VerifiedCC.Logic.ChainForms.base (hB : ChainForms L a FB μB m (HChoice m E) B w Mf) {r : RExpr} {M : Mem} (hF : FB r M) :
    ∃ Mt g, StoresIn B m Mt ∧ HChoice m E g ∧ M = { Mt with ambChoice := g } := by
  obtain ⟨g, hg, hS⟩ := hB.stores hF
  obtain ⟨hS', he⟩ := hS.base
  exact ⟨_, g, hS', hg, he⟩

theorem hinv_base {Mt : Mem} (hS : StoresIn B m Mt) {g : Nat → Option Bool} (hg : HChoice m E g) :
    HInv Mt E { Mt with ambChoice := g } :=
  hg.1.transfer hS.ambRep hS.ambChoice

/-- A memory of the tail's forms with its own choices is its base. -/
theorem withChoice_base {Mt : Mem} (hS : StoresIn B m Mt) : { Mt with ambChoice := m.ambChoice } = Mt := by
  rw [← hS.ambChoice]

/-- **The tail's forms after a step of the head** (`MStep`): in the
same memory, or in one with a class of a cell committed, a real memory
of the run (the forms' closure, `hC`). -/
theorem tail_move (hC : ∀ {r M g}, FB r M → HChoice m E g → FB r { M with ambChoice := g }) {Mt : Mem}
    (hS : StoresIn B m Mt) {r : RExpr} {g : Nat → Option Bool} (hg : HChoice m E g)
    (hF : FB r { Mt with ambChoice := g }) {M' : Mem} (hms : MStep E { Mt with ambChoice := g } M') : FB r M' := by
  rcases hms with rfl | ⟨cl, hcl, rfl⟩
  · exact hF
  · have hI := MStep.hInv (hinv_base hS hg) (.inr ⟨cl, hcl, rfl⟩)
    obtain ⟨f, e⟩ := hI.eq
    rw [e] at hI ⊢
    exact hC (M := { Mt with ambChoice := g }) hF
      ⟨hI.transfer (m' := m) hS.ambRep.symm hS.ambChoice.symm, fun hE => by subst hE; cases hcl⟩

theorem not_kidsConflict_hd {kl k : RExpr} (hr : Reads kl.touched) (hav : TAvoidB B kl)
    (hk : WritesIn B k.touched) : ¬ KidsConflict [kl, k] := by
  obtain ⟨h₁, h₂⟩ := not_conflict_avoidB hr (fun t ht hB => hav _ hB t ht rfl) hk
  rintro ⟨i, j, ki, kj, hij, hi, hj, hcf⟩
  match i, j, hi, hj with
  | 0, 1, hi, hj => simp at hi hj; subst hi hj; exact h₁ hcf
  | 1, 0, hi, hj => simp at hi hj; subst hi hj; exact h₂ hcf
  | 0, 0, _, _ => exact hij rfl
  | 1, 1, _, _ => exact hij rfl

theorem hd_nc (hB : ChainForms L a FB μB m (HChoice m E) B w Mf) (hW : ∀ {r M}, FB r M → WritesIn B r.touched)
    {r : RExpr} {M : Mem} (h : HdF ⟨L, a⟩ m E B lhs rhs ty cat loc b off bs w FB r M) (hd : r.done = none) :
    ¬ ExprConflict r := by
  intro hc
  cases h with
  | src => exact not_exprConflict_src hc
  | @node P kl klv k M hrl hl hav hF =>
    obtain ⟨n', ty', kids, r', e', hp, hc⟩ := exprConflict_wrapP hc
    rcases plug_pair hp with ⟨he, -⟩ | ⟨kl', hp', -⟩ | ⟨k', hp', -⟩
    · cases he
      have hk := hW hF; rw [touched_wrapP] at hk
      exact not_kidsConflict_hd (hrl.reads hl) (hav.of_hdRel hrl) hk hc.of_unseq
    · exact hrl.not_exprConflict hl ⟨n', ty', kids, _, _, hp', hc⟩
    · cases hdk : (wrapP P k).done with
      | none => exact hB.forms.nc hF hdk (exprConflict_wrapP_of ⟨n', ty', kids, _, _, hp', hc⟩)
      | some _ =>
        obtain ⟨-, f, rfl, -⟩ := hB.kid_done hF (by simp [hdk])
        cases (plug_val hp').1
  | fired => obtain ⟨_, _, _, _, _, hp, -⟩ := exprConflict_wrapP hc; cases (plug_val hp).1
  | deferred => exact not_exprConflict_pend (exprConflict_wrapP hc)

/-- The head's view facts at the base of a memory of the tail's forms. -/
theorem LinkG.view_at (ha : LinkG ⟨L, a⟩ m E B lhs b off c al w bs) {Mt : Mem} (hS : StoresIn B m Mt) :
    (∀ {klv}, PE ⟨L, a⟩ (hview m E) lhs klv → PE ⟨L, a⟩ (hview Mt E) lhs klv) ∧
      (∀ {klv}, PE ⟨L, a⟩ (hview Mt E) lhs klv → PE ⟨L, a⟩ (hview m E) lhs klv) ∧
      ∀ bx ∈ B, LoadsAvoid ⟨L, a⟩ (hview Mt E) bx lhs :=
  ⟨fun h => h.agree (ha.agree _ hS), fun h => h.agree fun e₀ hs => (ha.agree _ hS e₀ hs).symm,
    fun bx hb => (ha.avoid bx hb).agree (ha.agree _ hS)⟩

theorem hd_inert (hB : ChainForms L a FB μB m (HChoice m E) B w Mf) (ha : LinkG ⟨L, a⟩ m E B lhs b off c al w bs)
    {r : RExpr} {M : Mem} (h : HdF ⟨L, a⟩ m E B lhs rhs ty cat loc b off bs w FB r M)
    {r₀ x r' : RExpr} (hp : Plug r r₀ x r') : Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | @node P kl klv k M hrl hl hav hF =>
    obtain ⟨Mt, g, hS, hg, rfl⟩ := hB.base hF
    have hI := hinv_base hS hg
    have hA := ha.at hS
    obtain ⟨hto, -, -⟩ := ha.view_at hS
    rcases plug_wrapP hp with ⟨P₁, st, P₂, rfl, rfl, -⟩ | ⟨e', hp', -⟩
    · exact hB.forms.pend_inert hF _
    rcases plug_pair hp' with ⟨rfl, -⟩ | ⟨kl', hp'', -⟩ | ⟨k', hp'', -⟩
    · exact hA.inert_node hI hrl (hto hl) (hav.of_hdRel hrl) ha.notB (hB.kid hF)
    · rcases hrl with hrl | ⟨hE, he⟩
      · exact hrl.inert_at hA.cells hI (hto hl) hp''
      · subst he hE
        obtain rfl := hg.2 rfl
        rw [withChoice_base hS]
        exact PE.inert_agree (M := Mt) (ha.agree _ hS) hl hp''
    · cases hdk : (wrapP P k).done with
      | none => exact hB.forms.inert hF hdk (plug_wrapP_in hp'')
      | some _ =>
        obtain ⟨-, f, rfl, -⟩ := hB.kid_done hF (by simp [hdk])
        obtain ⟨rfl, -⟩ := plug_val hp''; exact inert_val
  | @fired P fl f g M hF hfl hg =>
    rcases plug_wrapP hp with ⟨P₁, st, P₂, rfl, rfl, -⟩ | ⟨e', hp', -⟩
    · obtain ⟨blk, hb, hal⟩ := (hB.forms.pend_inert hF (.val .void [])).pend_alive
      have hne : st.blk ≠ b := fun he => ha.notB (he ▸ hB.kid_root hF (by simp))
      exact inert_pend_alive ⟨blk, by rw [setMem_blocks_ne hne]; exact hb, hal⟩
    · obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
  | @deferred P fl f g M hF hfl hg =>
    obtain ⟨Mt, g', hS, hg', rfl⟩ := hB.base hF
    rcases plug_wrapP hp with ⟨P₁, st, P₂, rfl, rfl, -⟩ | ⟨e', hp', -⟩
    · exact hB.forms.pend_inert hF _
    cases hp' with
    | here =>
      obtain ⟨blk, hb, hok, -⟩ := (ha.at hS).slotAt (hinv_base hS hg')
      exact inert_pend_alive ⟨blk, by simpa [asgLPend] using hb, hok.2.1⟩
    | pend hp'' => obtain ⟨rfl, -⟩ := plug_val hp''; exact inert_val

theorem hd_step (hB : ChainForms L a FB μB m (HChoice m E) B w Mf)
    (hC : ∀ {r M g}, FB r M → HChoice m E g → FB r { M with ambChoice := g })
    (ha : LinkG ⟨L, a⟩ m E B lhs b off c al w bs)
    {r : RExpr} {M : Mem} (h : HdF ⟨L, a⟩ m E B lhs rhs ty cat loc b off bs w FB r M)
    {r₀ x r' : RExpr} {M' : Mem} (hp : Plug r r₀ x r') (hred : Red ⟨L, a⟩ r₀ M x M') :
    HdF ⟨L, a⟩ m E B lhs rhs ty cat loc b off bs w FB r' M' ∧ lkW μB lhs rhs r' < lkW μB lhs rhs r := by
  cases h with
  | src hF =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk =>
      simp [kidsOf] at hk; subst hk
      obtain ⟨pv, hpv, -⟩ := ha.loc
      refine ⟨.node (P := []) (hdRel_src ha.frag) (.src (good_of_locVal hpv)) (fun _ _ => TAvoid.src) hF, ?_⟩
      have := lkW_node (μB := μB) (lhs := lhs) (rhs := rhs) (P := []) (nd := .assign lhs rhs) (ty := ty)
        (kl := .src lhs) (k := .src rhs)
      simp only [wrapP_nil, List.length_nil] at this
      simp only [List.map, lkW_src, this]; omega
    | vmUnfold hk => simp [vmKids] at hk
  | @node P kl klv k M hrl hl hav hF =>
    have hlen := hB.kid_len hF
    obtain ⟨Mt, g, hS, hg, rfl⟩ := hB.base hF
    have hI := hinv_base hS hg
    have hA := ha.at hS
    obtain ⟨hto, hfro, hla⟩ := ha.view_at hS
    rcases plug_wrapP hp with ⟨P₁, st, P₂, rfl, rfl, rfl⟩ | ⟨e', hp', rfl⟩
    · obtain ⟨rfl, hF', hlt⟩ := hB.forms.pend_step hF hred
      have hlen' := hB.kid_len hF'
      refine ⟨by rw [← wrapP_append]; exact .node hrl hl hav hF', ?_⟩
      rw [← wrapP_append, lkW_node, lkW_node]
      simp at hlen hlen' ⊢; omega
    rcases plug_pair hp' with ⟨rfl, rfl⟩ | ⟨kl', hp'', rfl⟩ | ⟨k', hp'', rfl⟩
    · rcases hA.red_node hI hrl (hto hl) (fun hd => (hB.kid hF hd).imp fun _ h => h.1) hred with
        ⟨st, k₀, rfl, rfl, rfl⟩ | ⟨p, fl, f, hfl, rfl, rfl, ⟨rfl, hms, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have e₁ : wrapP P (.pend st k₀) = wrapP (P ++ [st]) k₀ := by simp [wrapP_append]
        rw [e₁] at hF hlen
        refine ⟨by rw [show wrapP P (.pend st (.op (.assign lhs rhs) ty [kl, k₀])) =
          wrapP (P ++ [st]) (.op (.assign lhs rhs) ty [kl, k₀]) by simp [wrapP_append]]; exact .node hrl hl hav hF, ?_⟩
        rw [show wrapP P (.pend st (.op (.assign lhs rhs) ty [kl, k₀])) =
          wrapP (P ++ [st]) (.op (.assign lhs rhs) ty [kl, k₀]) by simp [wrapP_append], lkW_node, lkW_node, e₁]
        have hlen2 := hB.kid_len hF
        simp only [List.length_append, List.length_singleton] at hlen2 ⊢
        omega
      · refine ⟨.fired (tail_move hC hS hg hF hms) hfl (by simp [WritesIn, asgLTouch]), ?_⟩
        rw [lkW_val, lkW_node]; omega
      · refine ⟨.deferred hF hfl (by simp [WritesIn, asgLTouch]), ?_⟩
        rw [lkW_pend, lkW_node]; omega
    · rcases hrl with hrl | ⟨hE, he⟩
      · obtain ⟨klv', hpl', hrl', hlt, hms, hav'⟩ := hrl.step_avoid hA.cells hI (hto hl) hav hla hp'' hred
        refine ⟨.node (.inl hrl') (hfro hpl') hav' (tail_move hC hS hg hF hms), ?_⟩
        have h₁ := hrl.W_eq
        have h₂ := hrl'.W_eq
        rw [lkW_node, lkW_node]; omega
      · -- No cells: the head is read in the memory itself, which its steps leave as it is.
        subst he hE
        obtain rfl := hg.2 rfl
        rw [withChoice_base hS] at hred hF
        have hag := ha.agree _ hS
        have hM : PE ⟨L, a⟩ Mt lhs kl := hl.agree hag
        obtain ⟨e₀, he₀, back⟩ := plug_PE hp'' hM
        obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
        have := plug_W hp'' hw
        refine ⟨.node (.inr ⟨rfl, rfl⟩) ((back hx).agree fun e₁ hs => (hag e₁ hs).symm)
          (fun bx hbx => red_PE_avoid hM (hav bx hbx) ((ha.avoid bx hbx).agree hag) hp'' hred) hF, ?_⟩
        rw [lkW_node, lkW_node]; omega
    · cases hdk : (wrapP P k).done with
      | none =>
        obtain ⟨hF', hlt⟩ := hB.forms.step hF hdk (plug_wrapP_in hp'') hred
        have hlen' := hB.kid_len hF'
        refine ⟨.node hrl hl hav hF', ?_⟩
        rw [lkW_node, lkW_node]; omega
      | some _ =>
        obtain ⟨-, f, rfl, -⟩ := hB.kid_done hF (by simp [hdk])
        obtain ⟨rfl, rfl⟩ := plug_val hp''; cases hred
  | @fired P fl f g M hF hfl hg =>
    rcases plug_wrapP hp with ⟨P₁, st, P₂, rfl, rfl, rfl⟩ | ⟨e', hp', rfl⟩
    · have hne : st.blk ≠ b := fun he => ha.notB (he ▸ hB.kid_root hF (by simp))
      obtain ⟨rfl, M'', hr', rfl⟩ := red_pend_setMem hred hne
      obtain ⟨-, hF', -⟩ := hB.forms.pend_step hF hr'
      refine ⟨by rw [← wrapP_append]; exact .fired hF' hfl hg, ?_⟩
      rw [← wrapP_append, lkW_val, lkW_val]; simp
    · obtain ⟨rfl, rfl⟩ := plug_val hp'; cases hred
  | @deferred P fl f g M hF hfl hg =>
    rcases plug_wrapP hp with ⟨P₁, st, P₂, rfl, rfl, rfl⟩ | ⟨e', hp', rfl⟩
    · obtain ⟨rfl, hF', -⟩ := hB.forms.pend_step hF hred
      refine ⟨by rw [← wrapP_append]; exact .deferred hF' hfl hg, ?_⟩
      rw [← wrapP_append, lkW_pend, lkW_pend]; simp
    cases hp' with
    | here =>
      cases hred with
      | pendFire hb hal =>
        obtain ⟨Mt, g', hS, hg', rfl⟩ := hB.base hF
        obtain ⟨blk, hb', -⟩ := (ha.at hS).slotAt (hinv_base hS hg')
        simp only [asgLPend] at hb ⊢
        have e := hb'.symm.trans hb
        simp only [Option.some.injEq] at e; subst e
        have : Mem.update { Mt with ambChoice := g' } b (Mem.setBytes blk off bs) =
            setMem { Mt with ambChoice := g' } b off bs := by
          unfold setMem; split <;> simp_all
        rw [this]
        exact ⟨.fired hF hfl hg, by rw [lkW_val, lkW_pend]; omega⟩
    | pend hp'' => obtain ⟨rfl, rfl⟩ := plug_val hp''; cases hred

theorem hd_ex (hB : ChainForms L a FB μB m (HChoice m E) B w Mf) (ha : LinkG ⟨L, a⟩ m E B lhs b off c al w bs)
    {r : RExpr} {M : Mem} (h : HdF ⟨L, a⟩ m E B lhs rhs ty cat loc b off bs w FB r M)
    (hd : r.done = none) : ∃ r₀ x r' M', Plug r r₀ x r' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node P kl klv k M hrl hl hav hF =>
    obtain ⟨Mt, g, hS, hg, rfl⟩ := hB.base hF
    have hI := hinv_base hS hg
    have hA := ha.at hS
    obtain ⟨hto, -, -⟩ := ha.view_at hS
    cases hdl : kl.done with
    | none =>
      rcases hrl with hrl | ⟨hE, he⟩
      · obtain ⟨r₀, x, r', m', hp, hb, hred⟩ := hrl.exists_red hA.cells hI (hto hl) hdl
        exact ⟨_, _, _, _, plug_wrapP_in (.kid (i := 0) rfl hp), hred, hb⟩
      · subst he hE
        obtain rfl := hg.2 rfl
        rw [withChoice_base hS]
        have hM : PE ⟨L, a⟩ Mt lhs kl := hl.agree (ha.agree _ hS)
        obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hM hdl
        exact ⟨_, _, _, _, plug_wrapP_in (.kid (i := 0) rfl hp), hred, he₀.not_builtin⟩
    | some _ =>
      cases hdk : (wrapP P k).done with
      | none =>
        obtain ⟨r₀, x, r', M', hp, hred, hb⟩ := hB.forms.ex hF hdk
        rcases plug_wrapP hp with ⟨P₁, st, P₂, rfl, rfl, -⟩ | ⟨e', hp', -⟩
        · exact ⟨_, _, _, _, plug_wrapP_at P₁ st P₂ _ _, (red_pend_swap hred _).2, rfl⟩
        · exact ⟨_, _, _, _, plug_wrapP_in (.kid (i := 1) rfl hp'), hred, hb⟩
      | some _ =>
        obtain ⟨rfl, f, rfl, hf⟩ := hB.kid_done hF (by simp [hdk])
        obtain ⟨r', m', hred⟩ := hA.red_exists (rhs := rhs) (ty := ty) hrl (hto hl) (by simp [hdl])
          (hav.of_hdRel hrl) ha.notB hf (hA.slotAt hI) (hA.ptrTo hI hrl (hto hl))
        exact ⟨_, _, _, _, .here, hred, rfl⟩
  | @fired P fl f g M hF hfl hg =>
    cases P with
    | nil => simp [RExpr.done] at hd
    | cons st P =>
      obtain ⟨blk, hb, hal⟩ := (hB.forms.pend_inert (P₁ := []) hF (.val .void [])).pend_alive
      have hne : st.blk ≠ b := fun he => ha.notB (he ▸ hB.kid_root hF (by simp))
      exact ⟨_, _, _, _, .here, .pendFire (by rw [setMem_blocks_ne hne]; exact hb) hal, rfl⟩
  | @deferred P fl f g M hF hfl hg =>
    obtain ⟨Mt, g', hS, hg', rfl⟩ := hB.base hF
    obtain ⟨blk, hb, hok, -⟩ := (ha.at hS).slotAt (hinv_base hS hg')
    exact ⟨_, _, _, _, plug_wrapP_in .here, .pendFire (by simpa [asgLPend] using hb) hok.2.1, rfl⟩

end

section
variable {L : Linked} {a : Act} {FB : RExpr → Mem → Prop} {μB : RExpr → Nat} {m : Mem} {E : List HCell}
  {B : List BlockId} {w : Val} {Mf : Mem} {lhs rhs : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
  {b off : Nat} {c : Chunk} {al : Nat} {bs : List AByte}

/-- **The forms of `lhs = rhs`** over the forms of the tail `rhs`, whose
accesses write only into `B` (`hW`): a link's forms, with `b :: B`,
ending at the tail's end with the head's store at `off`. -/
theorem _root_.VerifiedCC.Logic.ChainForms.assignG (hB : ChainForms L a FB μB m (HChoice m E) B w Mf)
    (hW : ∀ {r M}, FB r M → WritesIn B r.touched)
    (hC : ∀ {r M g}, FB r M → HChoice m E g → FB r { M with ambChoice := g })
    (ha : LinkG ⟨L, a⟩ m E B lhs b off c al w bs) :
    ChainForms L a (HdF ⟨L, a⟩ m E B lhs rhs ty cat loc b off bs w FB) (lkW μB lhs rhs) m (HChoice m E) (b :: B) w
      (setMem Mf b off bs) where
  forms := {
    nc := fun h hd => hd_nc hB hW h hd
    inert := by intro _ _ h _ _ _ _ hp; exact hd_inert hB ha h hp
    inertRet := by
      intro _ _ h _ _ _ _ hp
      obtain ⟨_, hp'⟩ := plugRet_toPlug hp
      exact hd_inert hB ha h hp'
    step := by intro _ _ h _ _ _ _ _ hp hred; exact hd_step hB hC ha h hp hred
    ex := fun h hd => hd_ex hB ha h hd }
  stores := by
    intro r M h
    have hm : ∀ b' ∈ B, b' ∈ b :: B := fun _ h => List.mem_cons_of_mem _ h
    cases h with
    | src hF => obtain ⟨g, hg, hS⟩ := hB.stores hF; exact ⟨g, hg, hS.mono hm⟩
    | node _ _ _ hF => obtain ⟨g, hg, hS⟩ := hB.stores hF; exact ⟨g, hg, hS.mono hm⟩
    | fired hF _ _ =>
      obtain ⟨g, hg, hS⟩ := hB.stores hF; exact ⟨g, hg, .set (hS.mono hm) (List.mem_cons_self ..)⟩
    | deferred hF _ _ => obtain ⟨g, hg, hS⟩ := hB.stores hF; exact ⟨g, hg, hS.mono hm⟩
  val := by
    intro r M h hd
    cases h with
    | src => simp [pendCore, RExpr.done] at hd
    | node =>
      rw [pendCore_wrapP (e := .op _ _ _) trivial] at hd ⊢; simp [RExpr.done] at hd
    | @fired P fl f g M hF hfl hg =>
      rw [pendCore_wrapP (e := .val _ _) trivial]
      obtain ⟨f', hf', hw⟩ := hB.val hF (by rw [pendCore_wrapP (e := .val _ _) trivial]; rfl)
      rw [pendCore_wrapP (e := .val _ _) trivial] at hf'; cases hf'
      exact ⟨_, rfl, (writesIn_reads_append hfl (hw.mono (fun _ h => List.mem_cons_of_mem _ h))).append
        (hg.mono (by simp))⟩
    | @deferred P fl f g M hF hfl hg =>
      rw [show wrapP P (.pend (asgLPend b off bs) (.val w (fl ++ f ++ g))) =
        wrapP (P ++ [asgLPend b off bs]) (.val w (fl ++ f ++ g)) by simp [wrapP_append],
        pendCore_wrapP (e := .val _ _) trivial]
      obtain ⟨f', hf', hw⟩ := hB.val hF (by rw [pendCore_wrapP (e := .val _ _) trivial]; rfl)
      rw [pendCore_wrapP (e := .val _ _) trivial] at hf'; cases hf'
      exact ⟨_, rfl, (writesIn_reads_append hfl (hw.mono (fun _ h => List.mem_cons_of_mem _ h))).append
        (hg.mono (by simp))⟩
  pends := by
    intro r M h st hst
    cases h with
    | src => simp [pendRoots] at hst
    | node _ _ _ hF =>
      rw [pendRoots_wrapP (e := .op _ _ _) trivial] at hst
      exact List.mem_cons_of_mem _ (hB.kid_root hF hst)
    | fired hF _ _ =>
      rw [pendRoots_wrapP (e := .val _ _) trivial] at hst
      exact List.mem_cons_of_mem _ (hB.kid_root hF hst)
    | deferred hF _ _ =>
      rw [pendRoots_wrapP', List.mem_append] at hst
      rcases hst with hst | hst
      · exact List.mem_cons_of_mem _ (hB.kid_root hF hst)
      · simp [pendRoots] at hst; subst hst; simp [asgLPend]
  len := by
    intro r M h
    cases h with
    | src => simp [pendRoots]
    | node _ _ _ hF =>
      rw [pendRoots_wrapP (e := .op _ _ _) trivial, lkW_node]
      have := hB.kid_len hF; omega
    | fired => rw [pendRoots_wrapP (e := .val _ _) trivial, lkW_val]; exact Nat.le_refl _
    | deferred => rw [pendRoots_wrapP', lkW_pend]; simp [pendRoots]
  fin := by
    intro r M h hd
    cases h with
    | src => simp [RExpr.done] at hd
    | node => have := (wrapP_done' hd).2; simp [RExpr.done] at this
    | @fired P fl f g M hF hfl hg =>
      obtain rfl := wrapP_done hd
      obtain ⟨g, hg, rfl⟩ := hB.fin hF (by simp [RExpr.done])
      exact ⟨g, hg, setMem_withChoice ..⟩
    | deferred => have := (wrapP_done' hd).2; simp [RExpr.done] at this

end

/-! ### The statement, over the frame -/

/-- `S` with the slots named `xs` holding `v`, the last first. -/
def updAll (S : List Scope) : List String → SV → List Scope
  | [], _ => S
  | x :: xs, v => upd (updAll S xs v) x v

theorem look_updAll_ne {S : List Scope} {xs : List String} {v : SV} {y : String} {s : Slot} (hy : y ∉ xs)
    (h : look S y = some s) : look (updAll S xs v) y = some s := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at hy
    exact look_upd_ne hy.1 (ih hy.2)

theorem setMems_blocks_notin {M : Mem} {B : List BlockId} {bs : List AByte} {b : BlockId} (hb : b ∉ B) :
    (setMems M B bs).blocks b = M.blocks b := by
  induction B with
  | nil => rfl
  | cons b' B ih =>
    simp only [List.mem_cons, not_or] at hb
    rw [setMems_cons, setMem_blocks_ne hb.1, ih hb.2]

section
variable {heap : Bool} {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- **The frame after the tail's stores** into integer slots of the
frame, the slots named `xs` holding the value. -/
theorem FrB.storeAll (hF : FrB heap L m₀ A S M) {n : Nat} {sg : Bool} {al : Nat} (v : Int) :
    ∀ (xs : List (String × Slot)), (∀ p ∈ xs, look S p.1 = some p.2 ∧ p.2.lay = .int n sg al) →
      (xs.map (·.1)).Nodup →
      FrB heap L m₀ A (updAll S (xs.map (·.1)) (.int (wrapInt sg n v)))
        (setMems M (xs.map (·.2.b)) ((bytesOfInt n v).map VerifiedCC.C.AByte.int))
  | [], _, _ => hF
  | p :: xs, hxs, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ih := FrB.storeAll hF v xs (fun q hq => hxs q (List.mem_cons_of_mem _ hq)) hnd.2
    obtain ⟨hl, hlay⟩ := hxs p (List.mem_cons_self ..)
    have := ih.store (look_updAll_ne hnd.1 hl) hlay v
    simpa [updAll, storeMem_eq_setMem] using this

end

theorem setMems_withChoice (M : Mem) (B : List BlockId) (bs : List AByte) (g : Nat → Option Bool) :
    setMems { M with ambChoice := g } B bs = { setMems M B bs with ambChoice := g } := by
  induction B with
  | nil => rfl
  | cons b B ih => rw [setMems_cons, setMems_cons, ih, setMem_withChoice]

theorem _root_.VerifiedCC.Logic.StoresIn.setMems (M : Mem) (B : List BlockId) (bs : List AByte) :
    StoresIn B M (setMems M B bs) := by
  induction B with
  | nil => exact .refl
  | cons b B ih => exact .set (ih.mono fun _ h => List.mem_cons_of_mem _ h) (List.mem_cons_self ..)

theorem HeapDest.setMems {m₀ M : Mem} {b : BlockId} (h : HeapDest m₀ M b) (B : List BlockId) (bs : List AByte) :
    HeapDest m₀ (setMems M B bs) b := by
  rcases h with hh | hb
  · left
    induction B with
    | nil => exact hh
    | cons b' B ih => exact ih.setMem b' 0 bs
  · exact .inr hb

section
variable {heap : Bool} {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {c : Chunk}
  {w : Val} {bs : List AByte} {lhs rhs : Ast.Expr} {B : List BlockId} {b off al : Nat} {E : List HCell}

/-- **`lhs = x₁ = … = xₖ = e;`** (module documentation), the blocks not
protected (`¬ K b`): in every allowed order of the stores, including a
tail store that fires after the head's, the statement ends in the memory
`setMem (setMems M₁ B bs) b off bs`, for `M₁` the memory with the
choices the run made, a real memory of the run (`HInv`), where the
continuation runs. The tail's innermost operand has the same values in
every such memory (`hcm`). -/
theorem reach_assignChainG (hIK : IKeep I K) (hch : AsgChain ⟨L, A⟩ M c w bs rhs B)
    (hcm : ∀ M₁, HInv M E M₁ → ∀ e₀, Sub e₀ (chainCore rhs B) → ValsAgree ⟨L, A⟩ M₁ M e₀)
    (ha : LinkG ⟨L, A⟩ M E B lhs b off c al w bs) (hKb : ∀ b' ∈ b :: B, ¬ K b') {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} (hI : I (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log))
    (h : ∀ M₁, HInv M E M₁ → I (.stmt .null k A stk (setMem (setMems M₁ B bs) b off bs), log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk (setMem (setMems M₁ B bs) b off bs), log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log) := by
  obtain ⟨F, μ, hC, h0, hW, hCl⟩ := hch.formsQ (Q := HChoice M E) ⟨HInv.refl M E, fun _ => rfl⟩ fun g hg => hcm _ hg.1
  have hC' := hC.assignG (ty := ty) (cat := cat) (loc := loc) (rhs := rhs) hW hCl ha
  refine reach_formsStmt hIK hC'.forms (.src h0) (fun r M' hr hd => ?_)
    (fun r M' hr => by
      obtain ⟨g, -, hS⟩ := hC'.stores hr
      have hk := hS.kept hKb
      exact ⟨hk.new_or_old, hk.old, hk.next_le⟩) hI ?_
  · obtain ⟨f, rfl⟩ := hC'.done_val hr hd; exact ⟨w, f, rfl⟩
  · intro r M' hr hd hI'
    obtain ⟨g, hg, rfl⟩ := hC'.fin hr hd
    have e : { setMem (setMems M B bs) b off bs with ambChoice := g } =
        setMem (setMems { M with ambChoice := g } B bs) b off bs := by
      rw [setMems_withChoice M B bs g, setMem_withChoice (setMems M B bs) g]
    rw [e] at hI' ⊢
    exact h _ hg.1 hI'

/-- **`lhs = x₁ = … = xₖ = e;` over the frame**, the head through the
view of the cells `E` (module documentation): the tail's variables the
frame's integer slots `xs` (distinct, of one layout), the head's block a
destination (`HeapDest`). The continuation is given, as for
`reach_vcg_assignHDestInt`, the memory `M₁` with the choices the run
made, the frame there with the tail's slots holding the value and the
head's store made on both sides, the destination, and the cells after
the stores when the head's block holds none. -/
theorem reach_vcg_assignChainMixed (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (hE : HCells M E)
    {n : Nat} {sg : Bool} {al al' : Nat} {v : Int} {xs : List (String × Slot)}
    (hxs : ∀ p ∈ xs, look S p.1 = some p.2 ∧ p.2.lay = .int n sg al') (hnd : (xs.map (·.1)).Nodup)
    (hch : AsgChain ⟨L, A⟩ M (.int n sg) (.int v) ((bytesOfInt n v).map AByte.int) rhs (xs.map (·.2.b)))
    (hcm : ∀ M₁, HInv M E M₁ → ∀ e₀, Sub e₀ (chainCore rhs (xs.map (·.2.b))) → ValsAgree ⟨L, A⟩ M₁ M e₀)
    (hl : E ≠ [] → HFrag lhs) {pv : Ptr} (hloc : locVal ⟨L, A⟩ (hview M E) lhs = some pv)
    (hlit : litC (hview M E) pv = .blk b off .whole) (hvol : volFree ⟨L, A⟩ lhs = true)
    (hacc : accessOf L.target (L.enums A.unit) lhs.ty = some (.int n sg, al)) (hit : intTy lhs.ty = true)
    (hs : SlotAt M b off n al) (hd : HeapDest m₀ M b)
    (hav : ∀ bx ∈ xs.map (·.2.b), LoadsAvoid ⟨L, A⟩ (hview M E) bx lhs)
    (hag : ∀ Mt, StoresIn (xs.map (·.2.b)) M Mt → ∀ e₀, Sub e₀ lhs →
      ValsAgree ⟨L, A⟩ (hview Mt E) (hview M E) e₀)
    (hEB : ∀ c ∈ E, c.sb ∉ xs.map (·.2.b))
    (hKb : ¬ K b) (hKB : ∀ b' ∈ xs.map (·.2.b), ¬ K b') (hK : ∀ b', K b' → b' < m₀.next) {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} (hI : I (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log))
    (h : ∀ m₀' M₁, FrB heap L m₀' A S M₁ → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HInv M E M₁ →
      (∃ f, M₁ = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f }) →
      FrB heap L (setMem m₀' b off ((bytesOfInt n v).map AByte.int)) A
        (updAll S (xs.map (·.1)) (.int (wrapInt sg n v)))
        (setMem (setMems M₁ (xs.map (·.2.b)) ((bytesOfInt n v).map AByte.int)) b off
          ((bytesOfInt n v).map AByte.int)) →
      (∀ b', K b' → b' < (setMem m₀' b off ((bytesOfInt n v).map AByte.int)).next) →
      HeapDest (setMem m₀' b off ((bytesOfInt n v).map AByte.int))
        (setMem (setMems M₁ (xs.map (·.2.b)) ((bytesOfInt n v).map AByte.int)) b off
          ((bytesOfInt n v).map AByte.int)) b →
      ((∀ c ∈ E, c.sb ≠ b) → HCells (setMem (setMems M₁ (xs.map (·.2.b)) ((bytesOfInt n v).map AByte.int)) b off
          ((bytesOfInt n v).map AByte.int)) E) →
      I (.stmt .null k A stk (setMem (setMems M₁ (xs.map (·.2.b)) ((bytesOfInt n v).map AByte.int)) b off
          ((bytesOfInt n v).map AByte.int)), log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk (setMem (setMems M₁ (xs.map (·.2.b))
        ((bytesOfInt n v).map AByte.int)) b off ((bytesOfInt n v).map AByte.int)), log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log) := by
  have hnB : b ∉ xs.map (·.2.b) := by
    intro hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
    have hmem : p.2 ∈ flat S := by
      obtain ⟨hs', -⟩ := lookL_mem (hxs p hp).1; simpa [flat] using hs'
    rcases hd with hh | hlt
    · exact hF.heap_ne hh p.2 hmem rfl
    · exact absurd hlt (Nat.not_lt.2 (hF.slot_ge hmem))
  obtain ⟨k₀, hk₀, hkb, hkv⟩ := intTy_ty hit
  have ha : LinkG ⟨L, A⟩ M E (xs.map (·.2.b)) lhs b off (.int n sg) al (.int v)
      ((bytesOfInt n v).map AByte.int) :=
    { frag := hl, loc := ⟨pv, hloc, hlit⟩, vol := hvol, acc := hacc, slot := by simpa [Chunk.size] using hs,
      cells := hE, enc := encode_int n sg v, len := encode_length (encode_int n sg v) (.inl ⟨n, sg, v, rfl, rfl⟩),
      ty := ⟨hkv, .inl ⟨k₀, hk₀, hkb⟩⟩, notB := hnB, cellsB := hEB, avoid := hav, agree := hag }
  refine reach_assignChainG hIK hch hcm ha
    (fun b' hb' => (List.mem_cons.1 hb').elim (fun e => e ▸ hKb) (hKB b')) hI
    fun M₁ hI₁ hI' => ?_
  obtain ⟨m₀', hF', hm, hn, hq⟩ := hF.heapInv hI₁
  have hT := hF'.storeAll v xs hxs hnd
  have hd₂ : HeapDest m₀' (setMems M₁ (xs.map (·.2.b)) ((bytesOfInt n v).map AByte.int)) b :=
    (hd.heapInv hI₁ hn).setMems _ _
  exact h m₀' M₁ hF' hm hn hI₁ hq (hT.setMemDest hd₂ _ off) (by simpa [hn] using hK) (hd₂.setMem b off _)
    (fun hne => (((hI₁.cells hE).storesIn hEB (StoresIn.setMems ..))).setMem hne) hI'

end

end VerifiedCC.Logic.VCG
