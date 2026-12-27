import TrackerTheorems.VCG.Examples.PermsetOpen
import TrackerTheorems.VCG.AmbRestack
import TrackerTheorems.VCG.AmbCall
import TrackerTheorems.VCG.AmbFrame
import TrackerTheorems.VCG.Examples.AmbToy

/-!
# `permset` over pointer arguments (untrusted)

`permset_openP`: `permset_open` (PermsetOpen.lean) for arguments that
designate `set1`, `set2` and `perm` as lvcc-nauty-proofs' `PtrTo` does
(`PtrToM`, AmbPost.lean), each a literal pointer or an ambiguity of
`malloc`'s (`ArgP`). The postcondition is `permset_open`'s.

The proof runs `permset_body`, with no frames beneath, in the view that
commits the arguments' classes (`ambIds`) to their upper candidates
(`viewMem`), where they are the literal pointers (`ArgP.lit`,
`ps_litArgs`), and the view's entry memory is the view's memory with
those pushed (`viewMem_pushArgs`). The entry's progress invariants with
no frames come from the caller's memory (`entry_inv_nil`,
AmbRestack.lean). The derivation is moved back to the real states by
`reach_of_view'` (AmbKeepRun.lean), along `SimRK`, and then under the
caller's frames by `reach_restack`. The invariant `I`, kept by the
protected blocks (`IKeep`), holds of a real state iff of the view's
(`simRK_iff`): the protected blocks hold no fragment of an ambiguity
in range (`noAmbK`), so the related memories have them alike. The real return
memory's facts come from the view's:
* the cells and the bytes the view keeps through `MRel`. The blocks below
  the caller's `next` other than `set2`'s are the caller's exactly
  (`MRel.block_exact`), and so are
  `set2`'s bytes outside its row (`keptOutside_of_view`), as a fragment
  real memory holds below the caller's `next` is the caller's (`FragKeep`,
  from `RK`) and any other byte is the view's (`byte_exact`);
* the frame (`keepsOn_of_view`) with the ambiguity state only grown
  (`AmbMono`, from `AMK`);
* `MemOK` through `memOK_of_view`;
* no frames along the run through `StkK`, which `reach_restack` needs.

The theorem's premises beyond `permset_open`'s:
* `UnitsAt` and the flags of the simulation;
* the memory facts (`PsPreP`): of the memory with the parameter cells
  pushed, no empty live block (`noEmpty`) and `MemOK` (`entryOK`); of the
  caller's memory, no fragment of an ambiguity in range in the protected
  blocks (`noAmbK`).

Fixtures: `permset_openP_lit` (literal arguments, `Kc = []`), `FixP`
(an uncommitted `.amb` `set2` at offset 0 with a literal `set1`, at an
explicit memory) and `FixC` (a protected block holding a literal
pointer's fragments, which `noAmbK` allows).
-/

namespace VerifiedCC.Logic.VCG.Examples
open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.NautyCanonIO TrackerTheorems.Run
open VerifiedCC.Proof.Progress (UnitsAt SInvAt)

/-! ### The view of a call's entry memory -/

section
variable {Kc : List Nat}


theorem litPtr_congr {m m' : Mem} (h : m'.ambRep = m.ambRep) : litPtr Kc m' = litPtr Kc m := by
  funext p; cases p <;> simp only [litPtr, inKc, h]; congr

theorem litAt_congr {m m' : Mem} (h : m'.ambRep = m.ambRep) : litAt Kc m' = litAt Kc m := by
  funext blk j; unfold litAt; rw [litPtr_congr h]

theorem litBlk_congr {m m' : Mem} (h : m'.ambRep = m.ambRep) : litBlk Kc m' = litBlk Kc m := by
  funext blk; simp only [litBlk, litAt_congr h]

/-- A block of bytes none of which is a fragment is its own literal form. -/
theorem litBlk_nofrag {m : Mem} {blk : Block} (h : ∀ j p k, blk.contents j ≠ .frag p k) : litBlk Kc m blk = blk := by
  simp only [litBlk]; congr 1; funext j; simp only [litAt]; split
  · exact absurd ‹_› (h _ _ _)
  · rfl

theorem viewMem_update (m : Mem) (b : BlockId) (blk : Block) :
    viewMem Kc (m.update b blk) = (viewMem Kc m).update b (litBlk Kc m blk) := by
  rw [show viewMem Kc (m.update b blk) = { m.update b blk with
      blocks := fun b' => ((m.update b blk).blocks b').map (litBlk Kc m),
      ambChoice := fun r => if Kc.any (fun i => decide (r = m.ambRep i)) then some true else m.ambChoice r } from by
    simp only [viewMem, litBlk_congr (m := m) (m' := m.update b blk) rfl]; rfl]
  simp only [viewMem, Mem.update]; congr 1; funext b'; split <;> rfl

theorem viewMem_alloc (m : Mem) (size align : Nat) (ty : DeclTy) (kind : BlockKind) (owner : Owner) (regLike : Bool) :
    viewMem Kc (m.alloc size align ty kind owner regLike).1 = ((viewMem Kc m).alloc size align ty kind owner regLike).1 := by
  have e : ∀ X : Mem, viewMem Kc { X with next := m.next + 1, clock := m.clock + 1 } =
      { viewMem Kc X with next := m.next + 1, clock := m.clock + 1 } := fun X => by
    simp only [viewMem, litBlk_congr (m := X) (m' := { X with next := m.next + 1, clock := m.clock + 1 }) rfl]
  simp only [Mem.alloc]; rw [e, viewMem_update, litBlk_nofrag (fun _ _ _ e => by cases e)]; rfl

theorem viewMem_setMem {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (off : Nat)
    (bs : List AByte) :
    viewMem Kc (setMem m b off bs) = (viewMem Kc m).update b (litBlk Kc m (Mem.setBytes blk off bs)) := by
  simp only [setMem, hb]; exact viewMem_update _ _ _

theorem setMem_viewMem {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (off : Nat)
    (bs : List AByte) :
    setMem (viewMem Kc m) b off bs = (viewMem Kc m).update b (Mem.setBytes (litBlk Kc m blk) off bs) := by
  have : (viewMem Kc m).blocks b = some (litBlk Kc m blk) := by simp [viewMem_blocks, hb]
  simp only [setMem, this]

/-- The block a push allocates. -/
abbrev newBlk (m : Mem) (size align : Nat) (ty : DeclTy) : Block :=
  { size, align, contents := fun _ => .undef, alive := true, addr := none, exposed := false, born := m.clock,
    died := none, kind := .object true, owner := .unit, ty, eff := fun _ => none, regLike := false }

theorem alloc_blocks_next (m : Mem) (size align : Nat) (ty : DeclTy) :
    (m.alloc size align ty (.object true) .unit false).1.blocks m.next = some (newBlk m size align ty) := by
  simp [Mem.alloc, Mem.update]

theorem litBlk_newInts {m m' : Mem} (size align : Nat) (ty : DeclTy) (xs : List (BitVec 8)) :
    litBlk Kc m' (Mem.setBytes (newBlk m size align ty) 0 (xs.map AByte.int)) =
      Mem.setBytes (newBlk m size align ty) 0 (xs.map AByte.int) := by
  refine litBlk_nofrag fun j p k => ?_
  simp only [Mem.setBytes]; split
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases xs[j - 0]? <;> simp
  · simp

theorem litBlk_newPtr {m m' : Mem} (ty : DeclTy) (q : Ptr) :
    litBlk Kc m' (Mem.setBytes (newBlk m 8 8 ty) 0 (ptrFrags q)) =
      Mem.setBytes (newBlk m 8 8 ty) 0 (ptrFrags (litPtr Kc m' q)) := by
  have key : ∀ j, litAt Kc m' (Mem.setBytes (newBlk m 8 8 ty) 0 (ptrFrags q)) j =
      (Mem.setBytes (newBlk m 8 8 ty) 0 (ptrFrags (litPtr Kc m' q))).contents j := by
    intro j
    by_cases hj : j < 8
    · have hc : (Mem.setBytes (newBlk m 8 8 ty) 0 (ptrFrags q)).contents j = .frag q j := by
        simp [Mem.setBytes, ptrFrags, hj]
      have hw : Mem.getBytes (Mem.setBytes (newBlk m 8 8 ty) 0 (ptrFrags q)) 0 8 = ptrFrags q := by
        simp [Mem.getBytes, Mem.setBytes, ptrFrags, range8]
      have hr : ReadableW (Mem.setBytes (newBlk m 8 8 ty) 0 (ptrFrags q)) 0 := fun i hi =>
        ⟨rfl, rfl, by simpa [Mem.setBytes] using hi⟩
      have hc' : (Mem.setBytes (newBlk m 8 8 ty) 0 (ptrFrags (litPtr Kc m' q))).contents j = .frag (litPtr Kc m' q) j := by
        simp [Mem.setBytes, ptrFrags, hj]
      rw [hc']; unfold litAt; rw [hc]; simp only
      split
      · rfl
      · rename_i hn
        exact absurd ⟨hj, Nat.le_refl _, by simpa using hr, by simp only [Nat.sub_self]; rw [hw]; exact wholePtr_frags q⟩ hn
    · have hc : (Mem.setBytes (newBlk m 8 8 ty) 0 (ptrFrags q)).contents j = .undef := by
        simp [Mem.setBytes, ptrFrags]; omega
      have hc' : (Mem.setBytes (newBlk m 8 8 ty) 0 (ptrFrags (litPtr Kc m' q))).contents j = .undef := by
        simp [Mem.setBytes, ptrFrags]; omega
      rw [hc']; unfold litAt; rw [hc]
  simp only [litBlk]
  rw [show litAt Kc m' (Mem.setBytes (newBlk m 8 8 ty) 0 (ptrFrags q)) =
    (Mem.setBytes (newBlk m 8 8 ty) 0 (ptrFrags (litPtr Kc m' q))).contents from funext key]
  rfl

theorem pushVal_ambRep (m : Mem) (n : Nat) (ty : DeclTy) (v : Val) : (pushVal m n ty v).ambRep = m.ambRep := by
  cases v <;> simp only [pushVal, pushCell, pushPtr, storePtrMem, storeMem_eq_setMem, setMem, Mem.alloc,
    Mem.update] <;> (try split) <;> rfl

theorem litVal_congr {m m' : Mem} (h : m'.ambRep = m.ambRep) : litVal Kc m' = litVal Kc m := by
  funext v; cases v <;> simp only [litVal, litPtr_congr h]

theorem newBlk_nofrag {m' : Mem} (m : Mem) (size align : Nat) (ty : DeclTy) :
    litBlk Kc m' (newBlk m size align ty) = newBlk m size align ty :=
  litBlk_nofrag fun _ _ _ e => by cases e

/-- **A push in the view**: the view of a memory with a cell pushed is the
view's memory with the literal value pushed. -/
theorem viewMem_pushVal (m : Mem) (n : Nat) (ty : DeclTy) (v : Val) :
    viewMem Kc (pushVal m n ty v) = pushVal (viewMem Kc m) n ty (litVal Kc m v) := by
  cases v with
  | int x =>
    simp only [pushVal, litVal, pushCell, storeMem_eq_setMem]
    rw [viewMem_setMem (alloc_blocks_next m n n ty), ← viewMem_alloc, show (viewMem Kc m).next = m.next from rfl,
      setMem_viewMem (alloc_blocks_next m n n ty), litBlk_newInts, newBlk_nofrag]
  | ptr q =>
    simp only [pushVal, litVal, pushPtr, storePtrMem]
    rw [viewMem_setMem (alloc_blocks_next m 8 8 ty), ← viewMem_alloc, show (viewMem Kc m).next = m.next from rfl,
      setMem_viewMem (alloc_blocks_next m 8 8 ty), litBlk_newPtr, newBlk_nofrag,
      litPtr_congr (m := m) (m' := (m.alloc 8 8 ty (.object true) .unit false).1) rfl]
  | _ => rfl

/-- **The view of a call's entry memory** is the view's memory with the
literal arguments pushed. -/
theorem viewMem_pushArgs (dt : QualType → DeclTy) :
    ∀ (m : Mem) (ps : List Param) (vs : List Val),
      viewMem Kc (pushArgs dt m ps vs) = pushArgs dt (viewMem Kc m) ps (vs.map (litVal Kc m))
  | m, p :: ps, v :: vs => by
    rw [pushArgs, viewMem_pushArgs dt _ ps vs, viewMem_pushVal, litVal_congr (pushVal_ambRep _ _ _ _)]; rfl
  | _, [], _ => rfl
  | _, _ :: _, [] => rfl

end

/-! ### The real return memory, from the view's -/

section post
variable {K : KG} {Kc : List Nat} {m M' V' : Mem}

/-- **A real byte against the literal entry byte, exactly**: a fragment
the real memory holds is the entry memory's (`hf`, from `FragKeep`); any
other byte is the view's, which is the entry byte, as the literal form of
a fragment is a fragment. -/
theorem byte_exact {M₁ : Mem} {blk₀ blk₁ : Block} {cs : Nat → AByte} {j : Nat}
    (hr : ByteRelAt K M₁ blk₁ cs j) (hcs : cs j = litAt Kc m blk₀ j)
    (hf : ∀ p k, blk₁.contents j = .frag p k → blk₀.contents j = .frag p k) :
    blk₁.contents j = blk₀.contents j := by
  by_cases hfr : ∃ p k, blk₁.contents j = .frag p k
  · obtain ⟨p, k, e⟩ := hfr; rw [e, hf p k e]
  · have hnf : ∀ p k, blk₁.contents j ≠ .frag p k := fun p k e => hfr ⟨p, k, e⟩
    have e : blk₁.contents j = cs j := by
      rcases hr with (⟨e, -⟩ | ⟨p, pv, k, e, -⟩) | ⟨-, e⟩
      · exact e
      · exact absurd e (hnf p k)
      · exact e
    rw [e, hcs]
    rcases litAt_cases (Kc := Kc) (m := m) blk₀ j with e' | ⟨p, k, -, e', -⟩
    · exact e'
    · rw [hcs, e'] at e; exact absurd e (hnf _ _)

/-- **A block the view leaves as it was is the entry memory's exactly**,
below the bound of `FragKeep`. -/
theorem _root_.VerifiedCC.Logic.VCG.MRel.block_exact {B : Nat} (h₁ : MRel K M' V') {b : BlockId} (hv : V'.blocks b = (viewMem Kc m).blocks b)
    (hk : FragKeep B m M') (hb : b < B) : M'.blocks b = m.blocks b := by
  cases h0 : m.blocks b with
  | none => exact (h₁.block_kept hv).1 h0
  | some blk₀ =>
    obtain ⟨c, hc, hr⟩ := (h₁.block_kept hv).2 blk₀ h0
    have e : c = blk₀.contents := funext fun j => byte_exact (blk₁ := { blk₀ with contents := c }) (hr j) rfl
      (fun p k e => by
        obtain ⟨blk, hb', e'⟩ := hk b _ hb hc j p k e
        rw [h0] at hb'; cases hb'; exact e')
    rw [hc, e]

theorem changesOnly_of_view (h₁ : MRel K M' V') (hk : FragKeep m.next m M') {bs : List BlockId}
    (hc : ChangesOnly (viewMem Kc m) V' bs) : ChangesOnly m M' bs := by
  have hn : M'.next = V'.next := by have := congrArg Mem.next h₁.rest; simpa using this.symm
  refine ⟨by rw [hn]; exact hc.1, fun b hb hnb => ?_⟩
  exact h₁.block_exact (hc.2 b hb hnb) hk hb

theorem keptOutside_of_view (h₁ : MRel K M' V') (hk : FragKeep m.next m M') {b : BlockId} {off len : Nat}
    (hb : b < m.next) (hko : KeptOutside (viewMem Kc m) V' b off len) : KeptOutside m M' b off len := by
  intro blk₀ blk₁ h0 h1 i hi
  obtain ⟨cs, hv, hr, -⟩ := h₁.blocks_some h1
  have e := hko (litBlk Kc m blk₀) _ (by rw [viewMem_blocks, h0]; rfl) hv i hi
  exact byte_exact (hr i) e (fun p k e => by
    obtain ⟨blk, hb', e'⟩ := hk b _ hb h1 i p k e
    rw [h0] at hb'; cases hb'; exact e')

theorem liveAt_of_view (h₁ : MRel K M' V') {b : BlockId} {sz al : Nat} (h : LiveAt V' b sz al) : LiveAt M' b sz al := by
  obtain ⟨blkv, hv, ha, ho, hs, hal⟩ := h
  obtain ⟨blk, cs, hb, rfl, -⟩ := h₁.blocks_some' hv
  exact ⟨blk, hb, ha, ho, hs, hal⟩

theorem cellsAt_of_view (h₁ : MRel K M' V') {b : BlockId} {off w : Nat} {sg : Bool} {cs : List Int}
    (h : CellsAt V' b off w sg cs) : CellsAt M' b off w sg cs :=
  ⟨liveAt_of_view h₁ h.1, fun i hi => h₁.cellValAt_of_view (h.2 i hi)⟩

/-- **The real frame of the call, from the view's** (`KeepsOn`): the blocks
the view leaves exact (`MRel.block_exact`), the attributes the view's, the
ambiguity state grown only (`AmbMono`), with its new comparisons. -/
theorem keepsOn_of_view (h₁ : MRel K M' V') (hk : FragKeep m.next m M') (ha : AmbMono m M') (hok : MemOK M')
    {bs : List BlockId} {cs : List PlaceCon} (hko : KeepsOn (viewMem Kc m) V' bs cs) : ∃ cs', KeepsOn m M' bs cs' := by
  have hn : M'.next = V'.next := by have := congrArg Mem.next h₁.rest; simpa using this.symm
  have hcl : M'.clock = V'.clock := by have := congrArg Mem.clock h₁.rest; simpa using this.symm
  have han : M'.ambNext = V'.ambNext := by have := congrArg Mem.ambNext h₁.rest; simpa using this.symm
  obtain ⟨cs', hcs⟩ := ha.cons
  refine ⟨cs', ⟨by rw [hn]; exact hko.next_le, fun b hb hnb => h₁.block_exact (hko.old b hb hnb) hk hb,
    fun b hb hlt => ?_, fun b blk hb hM => ?_, fun b blk hb hM => ?_, hok.fresh,
    by rw [hcl]; exact hko.clock_le, by rw [han]; exact hko.ambNext_le, ha.choice, ha.rep, ha.choiceKept, hcs, ?_⟩⟩
  · have hs := hko.shape b hb hlt
    rw [viewMem_blocks] at hs
    cases h0 : m.blocks b with
    | none =>
      rw [h0] at hs
      rcases h₁.blocks b with ⟨e, -⟩ | ⟨blk, blkv, -, hv, -⟩
      · exact e
      · rw [hv] at hs; cases hs
    | some o =>
      rw [h0] at hs
      obtain ⟨blkv, hv, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀⟩ := hs
      obtain ⟨blk, cs₁, hb₁, rfl, -⟩ := h₁.blocks_some' hv
      exact ⟨blk, hb₁, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀⟩
  · obtain ⟨cs₁, hv, -⟩ := h₁.blocks_some hM
    rcases hko.dead b _ hb hv with e | ⟨e₁, d, e₂, e₃⟩
    · exact .inl e
    · exact .inr ⟨e₁, d, e₂, by rw [hcl]; exact e₃⟩
  · obtain ⟨cs₁, hv, -⟩ := h₁.blocks_some hM
    have := hko.priv b _ hb hv; exact this
  · calc callRest m M' = { callRest (viewMem Kc m) V' with blocks := m.blocks, ambChoice := m.ambChoice } := by
          rw [← h₁.rest]; rfl
      _ = { viewMem Kc m with blocks := m.blocks, ambChoice := m.ambChoice } := by rw [hko.rest]
      _ = m := rfl

end post

/-! ### `permset`'s precondition in the view -/

section view
variable {Kc : List Nat} {m : Mem}

theorem liveAt_viewMem {b : BlockId} {sz al : Nat} (h : LiveAt m b sz al) : LiveAt (viewMem Kc m) b sz al := by
  obtain ⟨blk, hb, h₁⟩ := h
  exact ⟨litBlk Kc m blk, by rw [viewMem_blocks, hb]; rfl, h₁⟩

theorem cellsAt_viewMem {b : BlockId} {off w : Nat} {sg : Bool} {cs : List Int} (h : CellsAt m b off w sg cs) :
    CellsAt (viewMem Kc m) b off w sg cs :=
  ⟨liveAt_viewMem h.1, fun i hi => (cellValAt_viewMem b _ w sg w).trans (h.2 i hi)⟩

theorem writable_viewMem {b : BlockId} {sz : Nat} (h : Writable m b sz) : Writable (viewMem Kc m) b sz := by
  intro blk hb
  rw [viewMem_blocks] at hb
  cases h0 : m.blocks b with
  | none => rw [h0] at hb; cases hb
  | some o => rw [h0] at hb; cases hb; exact h o h0

/-- **`PsPre` holds of the view's memory**: the view changes only bytes
that are pointer fragments, and none of `PsPre`'s integer cells. -/
theorem PsPre.view {L : Linked} {u : Nat} {K : BlockId → Prop} {n : Nat} {ws : List (BitVec 64)} {ps : List Nat}
    {b1 b2 bp bl bb : BlockId} {o1 o2 : Nat} {cb : List BlockId} (h : PsPre L u K m n ws ps b1 b2 bp bl bb o1 o2 cb) :
    PsPre L u K (viewMem Kc m) n ws ps b1 b2 bp bl bb o1 o2 cb := by
  obtain ⟨bbk, hbb, hb⟩ := h.bitLive
  obtain ⟨lbk, hlb, hl⟩ := h.lbBlk
  exact { h with
    bitLive := ⟨litBlk Kc m bbk, by rw [viewMem_blocks, hbb]; rfl, hb⟩
    bitV := fun i hi => (cellValAt_viewMem _ _ _ _ _).trans (h.bitV i hi)
    lbBlk := ⟨litBlk Kc m lbk, by rw [viewMem_blocks, hlb]; rfl, hl⟩
    lbV := fun j hj => (cellValAt_viewMem _ _ _ _ _).trans (h.lbV j hj)
    cbLt := h.cbLt
    set1 := cellsAt_viewMem h.set1
    perm := cellsAt_viewMem h.perm
    live2 := liveAt_viewMem h.live2
    wr2 := writable_viewMem h.wr2 }

end view

/-! ### The pointer arguments -/

/-- The identifier of an ambiguous pointer. -/
def ambId : Ptr → Option Nat
  | .amb _ _ j _ => some j
  | _ => none

/-- **The classes the view commits**: the identifiers of the ambiguous
pointers among the arguments. -/
def ambIds (qs : List Ptr) : List Nat := qs.filterMap ambId

/-- **A pointer argument to offset `off` of block `b`**: it points there
(`PtrToM`, lvcc-nauty-proofs' `PtrTo`); if it is an ambiguity, it is not
committed to its lower candidate, its upper candidate is alive, both
candidates are below `next` and are what `UpperOK` asks. -/
def ArgP (m : Mem) (q : Ptr) (b : BlockId) (off : Nat) : Prop :=
  PtrToM m q b off ∧ ∀ b₁ b₂ j s, q = .amb b₁ b₂ j s →
    m.choiceOf j ≠ some false ∧ m.aliveB b₂ = true ∧ UpperOK m b₁ b₂ ∧ b₁ < m.next ∧ b₂ < m.next

/-- **An argument made literal is the pointer it designates**, when the
view commits its class. -/
theorem ArgP.lit {Kc : List Nat} {m : Mem} {q : Ptr} {b : BlockId} {off : Nat} (h : ArgP m q b off)
    (hK : ∀ j, ambId q = some j → j ∈ Kc) : litPtr Kc m q = .blk b off .whole := by
  obtain ⟨hp, ha⟩ := h
  cases q with
  | amb b₁ b₂ j s =>
    obtain ⟨hc, hal, -⟩ := ha b₁ b₂ j s rfl
    have hin : inKc Kc m j = true := List.any_eq_true.2 ⟨j, hK j rfl, by simp⟩
    simp only [litPtr, hin, ↓reduceIte]
    rcases hp with e | ⟨rfl, b₁', i, -, e, -⟩
    · simp only [Mem.norm] at e
      revert e hc
      cases Mem.choiceOf m j with
      | some c => cases c <;> intro hc e <;> first | exact absurd rfl hc | (cases e; rfl)
      | none =>
        intro _ e
        simp only [hal, ↓reduceIte] at e
        split at e <;> cases e; rfl
    · cases e; rfl
  | _ =>
    rcases hp with e | ⟨-, b₁', i, -, e, -⟩
    · simp only [Mem.norm] at e; rw [e]; rfl
    · cases e

theorem toList_four {α : Type} [Inhabited α] (a : Array α) (h : a.size = 4) :
    a.toList = [a[0]!, a[1]!, a[2]!, a[3]!] := by
  obtain ⟨l⟩ := a
  match l, h with
  | [_, _, _, _], _ => rfl

/-- `permset`'s arguments fit its parameters. -/
theorem ps_fit (q1 q2 qp : Ptr) (x : Int) (hx : Fits true 4 x) :
    ArgsFit Target.x86_64_linux psBody.params.toList [.ptr q1, .ptr q2, .int x, .ptr qp] := by
  rw [toList_four _ (by decide)]
  exact .ptr (PtrParam.x86 (t := .mk (.int .ulong) { const := true } (some "set")) (an := none) (by decide) (by decide) (by decide))
    (.ptr (PtrParam.x86 (t := .mk (.int .ulong) {} (some "set")) (an := none) (by decide) (by decide) (by decide))
      (.int (IntParam.x86 (k := .int) (an := none) (by decide) (by decide) (by decide) (by decide)) hx
        (.ptr (PtrParam.x86 (t := .mk (.int .int) {} none) (an := none) (by decide) (by decide) (by decide)) .nil)))

theorem ps_defBody : defBody? nautil "permset" = some psBody := rfl

/-- The entry memory of `permset`'s call. -/
abbrev psM (L : Linked) (u : Nat) (m : Mem) (q1 q2 qp : Ptr) (n : Nat) : Mem :=
  pushArgs (L.declTy u) m psBody.params.toList [.ptr q1, .ptr q2, .int (TrackerTheorems.Graphs.words n), .ptr qp]

section entry
variable {L : Linked} {u : Nat} {m : Mem} {q1 q2 qp : Ptr} {n : Nat} {b1 b2 bp : BlockId} {o1 o2 : Nat}

theorem psM_amb :
    (psM L u m q1 q2 qp n).ambChoice = m.ambChoice ∧ (psM L u m q1 q2 qp n).ambRep = m.ambRep := by
  have h := stepRest_pushArgs (L.declTy u) m psBody.params.toList
    [.ptr q1, .ptr q2, .int (TrackerTheorems.Graphs.words n), .ptr qp]
  have h₁ := congrArg Mem.ambChoice h
  have h₂ := congrArg Mem.ambRep h
  simp only [stepRest] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- A pointer argument's cell, at the entry, for `entry_simR_of_call`. -/
theorem psM_cell (hx : Fits true 4 (TrackerTheorems.Graphs.words n)) {k : Nat} {q : Ptr} {b : BlockId} {off : Nat}
    (hk : k < 4) (hv : [Val.ptr q1, .ptr q2, .int (TrackerTheorems.Graphs.words n), .ptr qp][k] = .ptr q)
    (h : ArgP m q b off) {b₁ b₂ i : Nat} {s : PtrSub} (hq : q = .amb b₁ b₂ i s) :
    ∃ b off al b₁ b₂ j sb, ptrCellAt (psM L u m q1 q2 qp n) b off al = some (.amb b₁ b₂ j sb) ∧
      (psM L u m q1 q2 qp n).ambRep j = (psM L u m q1 q2 qp n).ambRep i ∧
      (psM L u m q1 q2 qp n).choiceOf j ≠ some false ∧ UpperOK (psM L u m q1 q2 qp n) b₁ b₂ := by
  have hfit := ps_fit q1 q2 qp _ hx
  obtain ⟨hch, hrep⟩ := psM_amb (L := L) (u := u) (m := m) (q1 := q1) (q2 := q2) (qp := qp) (n := n)
  obtain ⟨hc, -, hup, hb₁, hb₂⟩ := h.2 b₁ b₂ i s hq
  have hcell := (pushArgs_ptr (dt := L.declTy u) hfit m k (by simpa using hk) hv).1
  rw [hq] at hcell
  refine ⟨_, 0, 8, b₁, b₂, i, s, hcell, rfl, by simpa [Mem.choiceOf, hch, hrep] using hc, fun blk₁ blk₂ e₁ e₂ => ?_⟩
  rw [pushArgs_blocks_lt hfit hb₁] at e₁
  rw [pushArgs_blocks_lt hfit hb₂] at e₂
  exact hup blk₁ blk₂ e₁ e₂

theorem ps_hcells (hx : Fits true 4 (TrackerTheorems.Graphs.words n)) (h1 : ArgP m q1 b1 o1) (h2 : ArgP m q2 b2 o2)
    (hp : ArgP m qp bp 0) :
    ∀ i ∈ ambIds [q1, q2, qp], ∃ b off al b₁ b₂ j sb, ptrCellAt (psM L u m q1 q2 qp n) b off al = some (.amb b₁ b₂ j sb) ∧
      (psM L u m q1 q2 qp n).ambRep j = (psM L u m q1 q2 qp n).ambRep i ∧
      (psM L u m q1 q2 qp n).choiceOf j ≠ some false ∧ UpperOK (psM L u m q1 q2 qp n) b₁ b₂ := by
  intro i hi
  rw [ambIds, List.mem_filterMap] at hi
  obtain ⟨q, hq, hqi⟩ := hi
  cases q with
  | amb b₁ b₂ j s =>
    simp only [ambId, Option.some.injEq] at hqi; subst hqi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with e | e | e
    · exact psM_cell hx (k := 0) (by decide) (by rw [e]; rfl) (e ▸ h1) rfl
    · exact psM_cell hx (k := 1) (by decide) (by rw [e]; rfl) (e ▸ h2) rfl
    · exact psM_cell hx (k := 3) (by decide) (by rw [e]; rfl) (e ▸ hp) rfl
  | _ => simp [ambId] at hqi

/-- **The view's arguments are the literal pointers.** -/
theorem ps_litArgs (h1 : ArgP m q1 b1 o1) (h2 : ArgP m q2 b2 o2) (hp : ArgP m qp bp 0) (x : Int) :
    [Val.ptr q1, .ptr q2, .int x, .ptr qp].map (litVal (ambIds [q1, q2, qp]) m) =
      [.ptr (.blk b1 o1 .whole), .ptr (.blk b2 o2 .whole), .int x, .ptr (.blk bp 0 .whole)] := by
  have hK : ∀ q, q ∈ [q1, q2, qp] → ∀ j, ambId q = some j → j ∈ ambIds [q1, q2, qp] :=
    fun q hq j hj => List.mem_filterMap.2 ⟨q, hq, hj⟩
  simp only [List.map_cons, List.map_nil, litVal]
  rw [h1.lit (hK q1 (by simp)), h2.lit (hK q2 (by simp)), hp.lit (hK qp (by simp))]

end entry

/-! ### `permset` over pointer arguments -/

/-- **`permset`'s precondition over pointer arguments** (module
documentation): `PsPre` at the blocks and offsets the arguments designate
(`ArgP`), and the entry memory's ambiguity facts `entry_simR_of_call`
asks. -/
structure PsPreP (L : Linked) (u : Nat) (K : BlockId → Prop) (m : Mem) (n : Nat) (ws : List (BitVec 64))
    (ps : List Nat) (q1 q2 qp : Ptr) (b1 b2 bp bl bb : BlockId) (o1 o2 : Nat) (cb : List BlockId) : Prop where
  pre : PsPre L u K m n ws ps b1 b2 bp bl bb o1 o2 cb
  arg1 : ArgP m q1 b1 o1
  arg2 : ArgP m q2 b2 o2
  argp : ArgP m qp bp 0
  noEmpty : NoEmptyLive (psM L u m q1 q2 qp n)
  /-- The memory at the entry, with the parameter cells. -/
  entryOK : MemOK (psM L u m q1 q2 qp n)
  /-- **No byte in range of a protected block is a fragment of an
  ambiguity** (`NoAmbK`): a fragment of any other pointer (as `stdout`'s
  `FILE *` holds) is the same byte in the view, so the invariant, kept by
  the protected blocks, holds of the real states iff of the view's
  (`simRK_iff`). It is of the caller's memory `m`, while `noEmpty` and
  `entryOK` are of the memory with the parameter cells pushed. A program
  whose protected startup blocks are objects (as nauty's constant blocks
  are) discharges it from its startup memory (`InitMem`, whose objects'
  bytes in range hold no ambiguity) and `Kept K` from startup, which keeps
  a protected block's size and bytes in range, whatever ambiguities
  `malloc` (`MallocRet`) or a conversion (`IntToPtr`) made since; the
  call's contract must carry that to the call. -/
  noAmbK : NoAmbK K m

theorem words_fits {n : Nat} (h : n ≤ 2 ^ 23) : Fits true 4 (TrackerTheorems.Graphs.words n : Int) := by
  simp only [Fits, ↓reduceIte, TrackerTheorems.Graphs.words]; omega

/-- **`permset` meets its open specification over pointer arguments**:
`permset_open`'s, for arguments that designate `set1`, `set2` and `perm`
(`ArgP`), each literal or an ambiguity of `malloc`'s, run with no frames
in the view that commits their classes to the upper candidates
(`viewMem`), moved back to the real states (`reach_of_view'`), and then
under the caller's frames (`reach_restack`). The invariant holds of a
real state iff of the view's (`simRK_iff`, by `noAmbK`). -/
theorem permset_openP {fl vo va am : Bool} {L : Linked} {E : EnvSpec} {u : Nat} {I W : State × List Event → Prop}
    {K : BlockId → Prop} (hIK : IKeep I K) (hU : UnitsAt ⟨fl, vo, va, am⟩ L)
    (hvv : va = true → vo = false ∧ am = false)
    {n : Nat} {ws : List (BitVec 64)} {ps : List Nat} {q1 q2 qp : Ptr} {b1 b2 bp bl bb : BlockId}
    {cb : List BlockId} {o1 o2 : Nat} :
    OpenSpec L E I W u psDecl psBody
      (fun _ args m => args = [.ptr q1, .ptr q2, .int (TrackerTheorems.Graphs.words n), .ptr qp] ∧
        PsPreP L u K m n ws ps q1 q2 qp b1 b2 bp bl bb o1 o2 cb)
      (fun log _ m r log' M => r = .void ∧ log' = log ∧ ChangesOnly m M [b2] ∧ (∃ cs, KeepsOn m M [b2] cs) ∧
        KeptOutside m M b2 o2 (8 * TrackerTheorems.Graphs.words n) ∧
        CellsAt M b2 o2 8 false ((permsetModel n (TrackerTheorems.Graphs.words n) (ws.map BitVec.toNat) ps).map Int.ofNat)) := by
  intro log Q m stk args hstk hI hm hpre hk
  obtain ⟨hargs, hP⟩ := hpre
  subst hargs
  have hx := words_fits hP.pre.nMax
  have hfit := ps_fit q1 q2 qp _ hx
  have hdef : L.funDefIn u "permset" = some (psDecl, psBody) := by
    rw [Linked.funDefIn, hP.pre.unit]; rfl
  have hS := entry_inv_nil hU hvv hdef (by decide) (by rfl) (by decide) hm (by rw [hP.pre.target]; exact hfit)
    (by rw [psBody_size]; rfl)
  have hnK : NoAmbK K m := hP.noAmbK
  have hlt : ∀ b, K b → b < m.next := fun b hb => hP.pre.cbLt b (hP.pre.hKc b hb)
  -- the simulation at the entry with no frames
  have hsim : SimRK ⟨fl, vo, va, am⟩ L m.next m [] (entryState L u psDecl psBody m
      [.ptr q1, .ptr q2, .int (TrackerTheorems.Graphs.words n), .ptr qp] [], log)
      (viewAt (ambIds [q1, q2, qp]) (entryState L u psDecl psBody m
        [.ptr q1, .ptr q2, .int (TrackerTheorems.Graphs.words n), .ptr qp] [], log)) := by
    refine ⟨?_, rk_entryState hfit, sStoreS_entry ps_defBody leaves_store_ok_io.2.1, amk_entryState,
      stkK_entryState trivial, szK_entryState hfit⟩
    unfold entryState at hS ⊢
    exact entry_simR_of_call hP.pre.target (by simpa [Act.start] using hP.pre.unit) ps_defBody (by simp [Act.start])
      leaves_ok_io.2.1 hS.1 hS.2 hP.noEmpty (EAmbFresh.of_memOK hP.entryOK) (EAdj.of_memOK hP.entryOK)
      hP.entryOK.cons (ps_hcells hx hP.arg1 hP.arg2 hP.argp)
  -- the view's run: `permset_body` on the literal arguments
  have e : viewAt (ambIds [q1, q2, qp]) (entryState L u psDecl psBody m
      [.ptr q1, .ptr q2, .int (TrackerTheorems.Graphs.words n), .ptr qp] [], log) =
      (.stmt psBody.body (.endBlock (List.range' (viewMem (ambIds [q1, q2, qp]) m).next 4) .stop)
        (psAct u (viewMem (ambIds [q1, q2, qp]) m).next) []
        (pushArgs (L.declTy u) (viewMem (ambIds [q1, q2, qp]) m) psBody.params.toList
          [.ptr (.blk b1 o1 .whole), .ptr (.blk b2 o2 .whole), .int (TrackerTheorems.Graphs.words n),
            .ptr (.blk bp 0 .whole)]), log) := by
    unfold entryState; rw [psBody_size, psBody_names]; simp only [viewAt]
    rw [viewMem_pushArgs, ps_litArgs hP.arg1 hP.arg2 hP.argp]; rfl
  have hI₀ : I (entryState L u psDecl psBody m
      [.ptr q1, .ptr q2, .int (TrackerTheorems.Graphs.words n), .ptr qp] [], log) :=
    hIK _ _ _ _ _ rfl rfl (Kept.refl _) hI
  have hIv := (simRK_iff hIK hnK hlt hsim).1 hI₀
  have hview : Reach (openLTS L E) I (fun _ => False)
      (fun c => ∃ a' M', c = (.stmt .null .stop a' [] M', log) ∧ a'.fn = psDecl ∧ a'.unit = u ∧
        ChangesOnly (viewMem (ambIds [q1, q2, qp]) m) M' [b2] ∧
        (∃ cs, KeepsOn (viewMem (ambIds [q1, q2, qp]) m) M' [b2] cs) ∧
        KeptOutside (viewMem (ambIds [q1, q2, qp]) m) M' b2 o2 (8 * TrackerTheorems.Graphs.words n) ∧
        CellsAt M' b2 o2 8 false
          ((permsetModel n (TrackerTheorems.Graphs.words n) (ws.map BitVec.toNat) ps).map Int.ofNat) ∧
        MemOK M' ∧ I c)
      (viewAt (ambIds [q1, q2, qp]) (entryState L u psDecl psBody m
        [.ptr q1, .ptr q2, .int (TrackerTheorems.Graphs.words n), .ptr qp] [], log)) := by
    rw [e] at hIv ⊢
    exact permset_body hIK (hP.pre.view.args (memOK_viewMem hm))
      (fun a' M' hfn hu hc hKO hKt hC hok hI' => .done ⟨a', M', rfl, hfn, hu, hc, hKO, hKt, hC, hok, hI'⟩) hIv
  -- back to the real states with no frames
  have hreal := reach_of_view' hU hvv (fun _ h => h) (fun c ⟨a', M', e, _⟩ => by rw [e]; trivial) hview _ hsim
  -- and under the caller's frames
  have hrs := reach_restack hstk (fun c ⟨_, _, h⟩ => h)
    (fun c ⟨cv, hr, a', M', e, _⟩ => by
      obtain ⟨⟨G, ⟨-, hst⟩, -⟩, -⟩ := hr
      exact hst.live (by rw [e]; trivial))
    (fun c ⟨cv, hr, _⟩ => simRK_nil hr) hreal (entryState L u psDecl psBody m
      [.ptr q1, .ptr q2, .int (TrackerTheorems.Graphs.words n), .ptr qp] stk, log) ⟨rfl, rfl⟩
  have hb2 : b2 < m.next := by
    obtain ⟨blk, hb, -⟩ := hP.pre.live2
    exact Nat.lt_of_not_le fun hle => by rw [hm.fresh b2 hle] at hb; cases hb
  refine (hrs.weaken (fun c ⟨c₀, hr₀, cv, hr, hi⟩ => (restackR_iff hIK hr₀
      (let ⟨⟨_, ⟨_, hst⟩, _⟩, _⟩ := hr; hst.up stk)).2 ((simRK_iff hIK hnK hlt hr).2 hi))
    (fun c ⟨_, _, _, _, h⟩ => h.elim)).bind ?_
  rintro c ⟨c₀, hr₀, cv, hr, a', V', rfl, hfn, hu, hc, ⟨cs, hko⟩, hKO, hC, hok, hIv'⟩
  have hIc₀ := (simRK_iff hIK hnK hlt hr).2 hIv'
  obtain ⟨c₁, t⟩ := c₀
  obtain ⟨⟨K', ⟨ht, hst⟩, -⟩, hrk, -, hab, hsk, -⟩ := hr
  simp only at ht hst hrk hab hsk hIc₀
  subst t
  cases hst with
  | stmt hM =>
    rename_i stk' M'
    obtain rfl := hsk.2 _ rfl
    have hIc := (restackR_iff hIK hr₀ (.inl trivial)).2 hIc₀
    obtain ⟨c₂, t₂⟩ := c
    obtain ⟨ht₂, e₂⟩ := hr₀
    simp only at ht₂ e₂; subst ht₂ e₂
    have hfk : FragKeep m.next m M' := (hrk.1 M' rfl).1
    have ham : AmbMono m M' := hab M' rfl
    have hokR : MemOK M' := memOK_of_view hM hok
    refine Only.reachSame hIK only_nullStop rfl rfl hIc fun hI'' => ?_
    exact hk .stop M' a' .void _ hI'' hfn hu (by simpa [Cont.scopes, Mem.freeAll] using hokR)
      (by
        simp only [Cont.scopes, Mem.freeAll]
        exact ⟨trivial, trivial, changesOnly_of_view hM hfk hc, keepsOn_of_view hM hfk ham hokR hko,
          keptOutside_of_view hM hfk hb2 hKO, cellsAt_of_view hM hC⟩)

/-! ### Fixture (a): literal arguments, `permset_open`'s case -/

/-- A literal pointer designates its block and offset. -/
theorem argP_blk (m : Mem) (b : BlockId) (off : Nat) : ArgP m (.blk b off .whole) b off :=
  ⟨.inl rfl, fun _ _ _ _ e => by cases e⟩

theorem ambIds_blk (b1 b2 bp : BlockId) (o1 o2 : Nat) :
    ambIds [.blk b1 o1 .whole, .blk b2 o2 .whole, .blk bp 0 .whole] = [] := rfl

/-- **`permset_open`'s arguments, as `permset_openP`'s `Kc = []` instance**:
on the literal pointers the view commits no class (`ambIds_blk`), and
`ArgP` holds of each (`argP_blk`). -/
theorem permset_openP_lit {fl vo va am : Bool} {L : Linked} {E : EnvSpec} {u : Nat} {I W : State × List Event → Prop}
    {K : BlockId → Prop} (hIK : IKeep I K) (hU : UnitsAt ⟨fl, vo, va, am⟩ L)
    (hvv : va = true → vo = false ∧ am = false)
    {n : Nat} {ws : List (BitVec 64)} {ps : List Nat} {b1 b2 bp bl bb : BlockId}
    {cb : List BlockId} {o1 o2 : Nat} :
    OpenSpec L E I W u psDecl psBody
      (fun _ args m => args = [.ptr (.blk b1 o1 .whole), .ptr (.blk b2 o2 .whole),
          .int (TrackerTheorems.Graphs.words n), .ptr (.blk bp 0 .whole)] ∧
        PsPre L u K m n ws ps b1 b2 bp bl bb o1 o2 cb ∧
        NoEmptyLive (psM L u m (.blk b1 o1 .whole) (.blk b2 o2 .whole) (.blk bp 0 .whole) n) ∧
        MemOK (psM L u m (.blk b1 o1 .whole) (.blk b2 o2 .whole) (.blk bp 0 .whole) n) ∧ NoAmbK K m)
      (fun log _ m r log' M => r = .void ∧ log' = log ∧ ChangesOnly m M [b2] ∧ (∃ cs, KeepsOn m M [b2] cs) ∧
        KeptOutside m M b2 o2 (8 * TrackerTheorems.Graphs.words n) ∧
        CellsAt M b2 o2 8 false ((permsetModel n (TrackerTheorems.Graphs.words n) (ws.map BitVec.toNat) ps).map Int.ofNat)) :=
  (permset_openP (q1 := .blk b1 o1 .whole) (q2 := .blk b2 o2 .whole) (qp := .blk bp 0 .whole) hIK hU hvv).mono
    (fun _ _ m ⟨h, hp, hne, hok, hc⟩ =>
      ⟨h, ⟨hp, argP_blk m b1 o1, argP_blk m b2 o2, argP_blk m bp 0, hne, hok, hc⟩⟩)
    (fun _ _ _ _ _ _ _ h => h)

/-! ### Fixture (b): an ambiguous `set2`, explicitly -/

namespace FixP
open AmbToy

/-- `set1`'s row: 16 bytes of the unit's, at block `2`. -/
def blkS1 : Block :=
  { size := 16, align := 16, contents := fun _ => .undef, alive := true, addr := none, exposed := false,
    born := 2, died := none, kind := .object true, owner := .unit, ty := .untyped }

/-- `malloc`'s two adjacent candidates `0` and `1` (`AmbToy`'s), not yet
committed, and `set1`'s block `2`. -/
def mP : Mem :=
  { Mem.empty with
    blocks := (fun b => if b = 0 then some blkLo else if b = 1 then some blkHi else if b = 2 then some blkS1 else none)
    next := 3
    clock := 3
    ambNext := 1 }

/-- `set2`: the uncommitted ambiguity of the two candidates. -/
abbrev q2 : Ptr := .amb 0 1 0 .whole

/-- **`set2` designates the upper candidate's start**, `PtrTo`'s
ambiguous case. -/
theorem arg2 : ArgP mP q2 1 0 := by
  refine ⟨.inr ⟨rfl, 0, 0, by decide, rfl, by decide⟩, fun b₁ b₂ j s e => ?_⟩
  cases e
  refine ⟨by decide, by decide, fun blk₁ blk₂ h₁ h₂ => ?_, by decide, by decide⟩
  simp only [mP, Option.some.injEq, reduceIte, Nat.one_ne_zero] at h₁ h₂
  subst h₁ h₂
  decide

theorem arg1 : ArgP mP (.blk 2 8 .whole) 2 8 := argP_blk _ _ _

/-- The class the view commits is `set2`'s. -/
theorem kc : ambIds [.blk 2 8 .whole, q2, .blk 2 0 .whole] = [0] := rfl

/-- **The view's arguments are literal**: `set2` is the upper candidate's
start. -/
theorem lit (x : Int) :
    [Val.ptr (.blk 2 8 .whole), .ptr q2, .int x, .ptr (.blk 2 0 .whole)].map (litVal [0] mP) =
      [.ptr (.blk 2 8 .whole), .ptr (.blk 1 0 .whole), .int x, .ptr (.blk 2 0 .whole)] :=
  ps_litArgs arg1 arg2 (argP_blk _ _ _) x

/-- **The cells premise of `entry_simR_of_call`** holds at the fixture's
entry memory: `set2`'s parameter cell holds the ambiguity. -/
theorem hcells (L : Linked) (u : Nat) :
    ∀ i ∈ [0], ∃ b off al b₁ b₂ j sb,
      ptrCellAt (psM L u mP (.blk 2 8 .whole) q2 (.blk 2 0 .whole) 64) b off al = some (.amb b₁ b₂ j sb) ∧
      (psM L u mP (.blk 2 8 .whole) q2 (.blk 2 0 .whole) 64).ambRep j =
        (psM L u mP (.blk 2 8 .whole) q2 (.blk 2 0 .whole) 64).ambRep i ∧
      (psM L u mP (.blk 2 8 .whole) q2 (.blk 2 0 .whole) 64).choiceOf j ≠ some false ∧
      UpperOK (psM L u mP (.blk 2 8 .whole) q2 (.blk 2 0 .whole) 64) b₁ b₂ :=
  ps_hcells (words_fits (by decide)) arg1 arg2 (argP_blk _ _ _)

end FixP

/-! ### Fixture (c): a protected block holding a pointer's bytes -/

namespace FixC

/-- A block of eight bytes (protected, as a constant one is) holding the representation of a
literal pointer to block `1` (as `stdout`'s `FILE *` does). -/
def blkC : Block :=
  Mem.setBytes { FixP.blkS1 with size := 8, born := 0 } 0 (ptrFrags (.blk 1 0 .whole))

/-- The memory with the constant block `0`. -/
def mC : Mem :=
  { Mem.empty with blocks := fun b => if b = 0 then some blkC else none, next := 2, clock := 2 }

/-- The constant block does hold a pointer's fragment. -/
theorem frag0 : blkC.contents 0 = .frag (.blk 1 0 .whole) 0 := by decide

/-- **`PsPreP.noAmbK` holds of a protected block holding a literal
pointer's fragments**: they are fragments of no ambiguity. -/
theorem noAmbK : NoAmbK (· = 0) mC := by
  intro b hb blk h j _ b₁ b₂ i s k
  subst hb
  simp only [mC, reduceIte, Option.some.injEq] at h; subst h
  simp only [blkC, Mem.setBytes, ptrFrags]
  intro e
  by_cases hj : j < 8
  · simp [hj] at e
  · simp [hj, FixP.blkS1] at e

/-! The range boundary: an ambiguity's fragment just past the block's
bytes is allowed, one at its last byte is not. -/

/-- An eight-byte block with byte `j` an ambiguity's fragment. -/
def blkAmbAt (j : Nat) : Block :=
  Mem.setBytes { FixP.blkS1 with size := 8, born := 0 } j [.frag (.amb 0 1 0 .whole) 0]

/-- The memory with block `0` the block `blk`. -/
def mOf (blk : Block) : Mem :=
  { Mem.empty with blocks := fun b => if b = 0 then some blk else none, next := 2, clock := 2 }

/-- **At `j = size`, past the block's bytes, `NoAmbK` holds.** -/
theorem noAmbK_atSize : NoAmbK (· = 0) (mOf (blkAmbAt 8)) := by
  intro b hb blk h j hj b₁ b₂ i s k
  subst hb
  simp only [mOf, reduceIte, Option.some.injEq] at h; subst h
  have hj' : j < 8 := hj
  simp only [blkAmbAt, Mem.setBytes]
  intro e
  simp [show ¬ (8 ≤ j ∧ j < 8 + 1) by omega, FixP.blkS1] at e

/-- **At `j = size - 1`, the block's last byte, `NoAmbK` fails.** -/
theorem not_noAmbK_last : ¬ NoAmbK (· = 0) (mOf (blkAmbAt 7)) :=
  fun h => h 0 rfl _ rfl 7 (by decide) 0 1 0 .whole 0 (by decide)

end FixC

end VerifiedCC.Logic.VCG.Examples
