/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.IncLAmb
import TrackerTheorems.VCG.AmbOps

/-!
# `++pa[0]` through an uncommitted ambiguity

`++*(pa + i);` with `i`'s value scaled by the element size 0 (the shape of `++bucket[0]`),
`pa`'s value an uncommitted ambiguity `.amb b₁ b₂ j .whole` whose upper block `b₂` is a live
object (`AddZ`). Adding 0 leaves the memory as it is (`Mem.commitAdd`). The pointer it makes is
the ambiguity's `Mem.norm`: the ambiguity itself when both its blocks are alive
(`PtrAdd.ambZero`), else (`b₁` dead) the start of `b₂`. The read through it (`Mem.Load`)
commits the class when it is still an ambiguity. A literal pointer commits nothing, and the
class stays uncommitted. So the run's memory after the increment is the store into
`zM m q = m.commit (m.norm q) true` (`ZP`), and the rule gives no fact about `q`'s class. The
increment's premises (`IncZ.post`) are stated in the hypothetical memory `m.commit q true`,
which agrees with `zM m q` on every block's bytes.

* `ZP`: the pointers adding 0 makes; `load_zp_inv`, `loadV_zp_inv`, `loadV_zp`,
  `store_zp`, `store_zp_inv`: the read and the write through one.
* `AddZ`: `pa + i`'s facts, the offset 0; `AddZ.red_add`, `AddZ.red_add_exists`,
  `AddZ.inert_add`.
* `IncZ`, `ZF`, `IncZ.forms`, `reach_incLAmb0`: the evaluation.
* `reach_vcg_incLAmb0`: over the frame, into a destination (`HeapDest`: a block of the
  environment's heap, or one below the entry memory's `next`), with the choices-only fact
  (`FrB.commit_choices`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### The pointer adding 0 makes -/

/-- **A pointer adding 0 to an uncommitted ambiguity into `b` makes**: the start of `b`, or an
ambiguity of upper block `b`, uncommitted, with both its blocks alive. -/
def ZP (m : Mem) (p : Ptr) (b : BlockId) : Prop :=
  p = .blk b 0 .whole ∨ ∃ b₁ j, p = .amb b₁ b j .whole ∧ m.choiceOf j = none ∧ m.aliveB b₁ = true ∧ m.aliveB b = true

section
variable {m : Mem} {p : Ptr} {b : BlockId}

theorem ZP.norm (h : ZP m p b) : m.norm p = p := by
  rcases h with rfl | ⟨b₁, j, rfl, hj, h₁, h₂⟩
  · rfl
  · simp [Mem.norm, hj, h₁, h₂]

theorem ZP.resolve_inv (h : ZP m p b) {n al b' off' : Nat} (hr : m.Resolve p n al b' off') : b' = b ∧ off' = 0 := by
  rcases h with rfl | ⟨b₁, j, rfl, -⟩
  · exact resolve_at_inv hr
  · cases hr; exact ⟨rfl, rfl⟩

theorem ZP.resolve (h : ZP m p b) {blk : Block} {n al : Nat} (hb : m.blocks b = some blk) (hok : ReadOK blk 0 n al) :
    m.Resolve p n al b 0 := by
  rcases h with rfl | ⟨b₁, j, rfl, -⟩
  · exact resolve_at hb hok
  · have := resolve_at (ps := .whole) hb hok
    cases this with
    | blk hb' hal hob hsz hal' => exact .amb hb' hal hob (by omega) hal'

theorem ZP.revealMore (h : ZP m p b) {m' : Mem} (hrm : Mem.RevealMore m m') : ZP m' p b := by
  rcases h with rfl | ⟨b₁, j, rfl, hj, h₁, h₂⟩
  · exact .inl rfl
  · have hc := choice_revealMore hrm
    have halive : ∀ x, m.aliveB x = true → m'.aliveB x = true := by
      intro x hx
      rcases (shapeLE_revealMore hrm x).core with ⟨-, h0⟩ | ⟨blk₁, blk, h₁', h₂', -, -, e3, -⟩
      · simp [Mem.aliveB, h0] at hx
      · simp only [Mem.aliveB, h₂', h₁'] at hx ⊢; rw [e3]; exact hx
    exact .inr ⟨b₁, j, rfl, by simp only [Mem.choiceOf, hc.1, hc.2]; exact hj, halive _ h₁, halive _ h₂⟩

theorem ZP.norm_commit (h : ZP m p b) : (m.commit p true).norm p = .blk b 0 .whole := by
  rcases h with rfl | ⟨b₁, j, rfl, hj, -, -⟩
  · rfl
  · simp [Mem.norm, PtrTo.choiceOf_commit_self hj]

theorem ZP.commit_commit (h : ZP m p b) : (m.commit p true).commit p true = m.commit p true := by
  rcases h with rfl | ⟨b₁, j, rfl, hj, -, -⟩
  · rfl
  · exact commit_chosen (PtrTo.choiceOf_commit_self hj)

end

/-! ### Reads and writes through such a pointer -/

section
variable {m : Mem} {p : Ptr} {b : BlockId} {n : Nat} {s : Bool} {al : Nat} {x : Int}

theorem slotAt_commit {q : Ptr} {c : Bool} {off : Nat} :
    SlotAt (m.commit q c) b off n al ↔ SlotAt m b off n al := by
  obtain ⟨f, e⟩ := commit_eta m q c
  rw [e]; rfl

/-- **A read through a pointer adding 0 makes** reads the cell, in the memory `m.commit p true`
the run reaches: a choice is recorded only when `p` is still an ambiguity. -/
theorem load_zp_inv (hz : ZP m p b) (hc : cellValAt m b 0 n s al = some x) {b' off' : Nat} {m' : Mem}
    {v' : Val} (hl : m.Load (.int n s) al p b' off' m' v') :
    b' = b ∧ off' = 0 ∧ m' = m.commit p true ∧ v' = .int x := by
  obtain ⟨blk, ints, hb, hok, hi, rfl⟩ := cellValAt_some hc
  cases hl with
  | mk hr hb' hd =>
    rw [hz.norm] at hr
    obtain ⟨rfl, rfl⟩ := hz.resolve_inv hr
    rw [hb] at hb'; cases hb'
    simp only [Chunk.size] at hd
    cases hd with
    | int he hbytes =>
      obtain rfl := exposeFrags_ints hi he
      rw [intBytes_of_ints _ hi] at hbytes; cases hbytes
      exact ⟨rfl, rfl, rfl, rfl⟩
    | indet _ _ he hbytes =>
      obtain rfl := exposeFrags_ints hi he
      rw [intBytes_of_ints _ hi] at hbytes; cases hbytes

theorem loadV_zp_inv (hz : ZP m p b) (h : cellValAt m b 0 n s al = some x) {b' off' : Nat} {m' : Mem}
    {v' : Val} (hl : m.LoadV (.int n s) al p b' off' m' v') :
    b' = b ∧ off' = 0 ∧ m' = m.commit p true ∧ v' = .int x := by
  cases hl with
  | char hc =>
    cases hc with
    | load hl _ => exact load_zp_inv hz h hl
    | regLike hl => exact absurd (load_zp_inv hz h hl).2.2.2 (by simp)
    | undef hl => exact absurd (load_zp_inv hz h hl).2.2.2 (by simp)
    | pick hl => exact absurd (load_zp_inv hz h hl).2.2.2 (by simp)
  | wide _ hl hx hp _ =>
    obtain ⟨rfl, rfl, -, -⟩ := load_zp_inv hz h hl
    cases hp with
    | mk hb _ _ hex =>
      obtain ⟨i, hi, hu⟩ := hex
      obtain ⟨x, hx'⟩ := cellValAt_byte h hb (i := i) (by simpa [hx, Chunk.size] using hi)
      rw [hx'] at hu; cases hu
  | other _ hl => exact load_zp_inv hz h hl

theorem loadV_zp (hz : ZP m p b) (hc : cellValAt m b 0 n s al = some x) :
    m.LoadV (.int n s) al p b 0 (m.commit p true) (.int x) := by
  obtain ⟨blk, ints, hb, hok, hi, rfl⟩ := cellValAt_some hc
  exact Mem.LoadV.ofLoad (.mk (by rw [hz.norm]; exact hz.resolve hb hok) hb
    (.int (exposeFrags_of_ints _ hi) (intBytes_of_ints _ hi))) (by simp)

theorem store_zp (hz : ZP m p b) {c : Chunk} {w : Val} {bs : List AByte} (hs : SlotAt m b 0 c.size al)
    (he : Mem.encode c w = some bs) :
    (m.commit p true).Store c al p w b 0 (setMem (m.commit p true) b 0 bs) := by
  obtain ⟨blk, hb, hok, hw⟩ := (slotAt_commit (q := p) (c := true)).mpr hs
  have := Mem.Store.mk (c := c) (v := w) (p := p) (by rw [hz.norm_commit]; exact resolve_at hb hok) hb hw he
  rw [hz.commit_commit] at this
  simpa [setMem, hb] using this

theorem store_zp_inv (hz : ZP m p b) {c : Chunk} {w : Val} {bs : List AByte} (hs : SlotAt m b 0 c.size al)
    (he : Mem.encode c w = some bs) {b' off' : Nat} {m' : Mem}
    (hst : (m.commit p true).Store c al p w b' off' m') : b' = b ∧ off' = 0 ∧ m' = setMem (m.commit p true) b 0 bs := by
  obtain ⟨blk, hb, hok, -⟩ := (slotAt_commit (q := p) (c := true)).mpr hs
  cases hst with
  | mk hr hb' _ he' =>
    rw [hz.norm_commit] at hr
    obtain ⟨rfl, rfl⟩ := resolve_at_inv hr
    rw [hb] at hb'; cases hb'
    rw [he] at he'; cases he'
    refine ⟨rfl, rfl, ?_⟩
    rw [hz.commit_commit]
    simp [setMem, hb]

end

/-! ### The addition of 0 -/

/-- **`pa + i`, `pa` an uncommitted ambiguity into `b`, the offset 0**: `pa`'s value is
`.amb b₁ b j .whole`, its class `j` uncommitted, `b` a live object; `i`'s value `y` scaled by
`sz` is 0. -/
structure AddZ (X : Ctx) (m : Mem) (pa i : Ast.Expr) (sz : Nat) (q : Ptr) (y : Int) (b : BlockId) : Prop where
  pv : ptrVal X m pa = some q
  iv : pureVal X m i = some y
  hz : y * sz = 0
  amb : ∃ b₁ j blk, q = .amb b₁ b j .whole ∧ m.choiceOf j = none ∧ m.blocks b = some blk ∧ blk.alive = true ∧
    blk.isObject = true

section
variable {L : Linked} {a : Act} {m : Mem} {pa i : Ast.Expr} {sz : Nat} {q : Ptr} {y : Int} {b : BlockId}
  {rty : QualType} {rcat : ValueCat} {rloc : SrcPos} {sb : Bool} {lty : QualType} {lloc : SrcPos}

theorem AddZ.ptrVal₁ (h : AddZ ⟨L, a⟩ m pa i sz q y b) :
    ptrVal ⟨L, a⟩ (m.commit q true) (upR pa i sz rty rcat rloc) = some (.blk b 0 .whole) := by
  obtain ⟨b₁, j, blk, rfl, hj, hb, hal, hob⟩ := h.amb
  have hLE := liveLE_commit m (.amb b₁ b j .whole) true
  have hp₁ := (vals_liveLE_all (X := ⟨L, a⟩) hLE).2.2 _ _ h.pv
  have hi₁ := (vals_liveLE_all (X := ⟨L, a⟩) hLE).1 _ _ h.iv
  have hc : (m.commit (.amb b₁ b j .whole) true).choiceOf j = some true := PtrTo.choiceOf_commit_self hj
  have hb₁ : (m.commit (.amb b₁ b j .whole) true).blocks b = some blk := by rw [PtrTo.commit_blocks]; exact hb
  have hz := h.hz
  simp only [ptrVal, hp₁, hi₁, Bool.false_eq_true, ↓reduceIte]
  rw [addPtr_amb, ite_eq_left hc]
  simp only [addPtr, hb₁]
  rw [ite_eq_left (by refine ⟨hal, hob, Nat.zero_le _, ?_, ?_⟩ <;> simp [hz])]
  simp [hz]

theorem AddZ.pe₁ (h : AddZ ⟨L, a⟩ m pa i sz q y b) {kr : RExpr} (hu : UPre ⟨L, a⟩ m pa i sz rty rcat rloc kr) :
    PE ⟨L, a⟩ (m.commit q true) (upR pa i sz rty rcat rloc) kr := by
  have hv : (ptrVal ⟨L, a⟩ (m.commit q true) (upR pa i sz rty rcat rloc)).isSome := by simp [h.ptrVal₁]
  cases hu with
  | src => exact .src (.inr (.inr (.inl hv)))
  | node ha hi => exact .ptrAdd hv (ha.liveLE (liveLE_commit m q true)) (hi.liveLE (liveLE_commit m q true))

theorem AddZ.dpe₁ (h : AddZ ⟨L, a⟩ m pa i sz q y b) {kk : RExpr}
    (hk : DPre ⟨L, a⟩ m pa i sz rty rcat rloc sb lty lloc kk) :
    PE ⟨L, a⟩ (m.commit q true) (dLhs pa i sz rty rcat rloc sb lty lloc) kk := by
  have hv : (ptrVal ⟨L, a⟩ (m.commit q true) (upR pa i sz rty rcat rloc)).isSome := by simp [h.ptrVal₁]
  cases hk with
  | src => exact .src (good_of_locVal (q := .blk b 0 .whole) (by simp only [locVal]; exact h.ptrVal₁))
  | node hu => exact .deref hv (h.pe₁ hu)

/-- The pointer adding 0 makes is one of `ZP`. -/
theorem AddZ.zp (h : AddZ ⟨L, a⟩ m pa i sz q y b) : ZP m (m.norm q) b := by
  obtain ⟨b₁, j, blk, rfl, hj, hb, hal, -⟩ := h.amb
  have ha : m.aliveB b = true := by simp [Mem.aliveB, hb, hal]
  simp only [Mem.norm, hj, ha, ↓reduceIte]
  split
  · rename_i h₁; exact .inr ⟨b₁, j, rfl, hj, h₁, ha⟩
  · exact .inl rfl

/-- Adding 0 to an uncommitted ambiguity, its upper block a live object, makes its `norm`. -/
theorem ptrAdd_zero_inv {m : Mem} {b₁ b : BlockId} {j : Nat} (hj : m.choiceOf j = none) {blk : Block}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) {p : Ptr}
    (h : m.PtrAdd (m.norm (.amb b₁ b j .whole)) 0 p) : p = m.norm (.amb b₁ b j .whole) := by
  have ha : m.aliveB b = true := by simp [Mem.aliveB, hb, hal]
  simp only [Mem.norm, hj, ha, ↓reduceIte] at h ⊢
  split at h
  · rename_i h₁; simp only [h₁, ↓reduceIte]
    cases h with
    | ambZero => rfl
    | ambUp => omega
    | ambDown => omega
  · rename_i h₁; simp only [h₁, Bool.false_eq_true, ↓reduceIte]
    cases h with
    | blk => simp

theorem ptrAdd_zero_exists {m : Mem} {b₁ b : BlockId} {j : Nat} (hj : m.choiceOf j = none) {blk : Block}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (hob : blk.isObject = true) :
    m.PtrAdd (m.norm (.amb b₁ b j .whole)) 0 (m.norm (.amb b₁ b j .whole)) := by
  have ha : m.aliveB b = true := by simp [Mem.aliveB, hb, hal]
  simp only [Mem.norm, hj, ha, ↓reduceIte]
  split
  · exact .ambZero ⟨blk, hb, hal⟩
  · have := PtrAdd.blk (m := m) (off := 0) (s := .whole) (k := 0) hb hal hob (Nat.zero_le _) (by simp) (by simp)
    simpa using this

/-- **The steps of the addition's node** in the first memory: the memory as it is, the
pointer `m.norm q`. -/
theorem AddZ.red_add (h : AddZ ⟨L, a⟩ m pa i sz q y b) {ka ki : RExpr} (ha : PE ⟨L, a⟩ m pa ka)
    (hi : PE ⟨L, a⟩ m i ki) {r' : RExpr} {m' : Mem}
    (hr : Red ⟨L, a⟩ (.op (.ptrAdd pa i sz false) rty [ka, ki]) m r' m') :
    m' = m ∧ ∃ fp, r' = .val (.ptr (m.norm q)) fp ∧ Reads fp := by
  obtain ⟨b₁, j, blk, rfl, hj, hb, hal, hob⟩ := h.amb
  have hz := h.hz
  cases hr
  case ptrAdd =>
    rename_i q₀ n₀ f₁ f₂ p' _ hpa
    obtain ⟨hq', hf₁⟩ := ha.ptr_inv
    obtain ⟨hn', hf₂⟩ := hi.int_inv
    rw [h.pv] at hq'; cases hq'
    rw [h.iv] at hn'; cases hn'
    simp only [Bool.false_eq_true, ↓reduceIte, hz] at hpa ⊢
    obtain rfl := ptrAdd_zero_inv hj hb hal hpa
    exact ⟨by simp [Mem.commitAdd], _, rfl, reads_append hf₁ hf₂⟩
  all_goals simp_all [storeLhs, compoundLhs, liftThrough, vmStride]
  all_goals exact (getElem_pair_pend ha hi ‹_›).elim

theorem AddZ.red_add_exists (h : AddZ ⟨L, a⟩ m pa i sz q y b) {ka ki : RExpr} (ha : PE ⟨L, a⟩ m pa ka)
    (hi : PE ⟨L, a⟩ m i ki) (hda : ka.done.isSome) (hdi : ki.done.isSome) {m₁ : Mem}
    (hsh : ∀ b', ShapeLE m₁ m b')
    (hch : m₁.ambChoice = m.ambChoice ∧ m₁.ambRep = m.ambRep) :
    ∃ r' m', Red ⟨L, a⟩ (.op (.ptrAdd pa i sz false) rty [ka, ki]) m₁ r' m' := by
  obtain ⟨b₁, j, blk, rfl, hj, hb, hal, hob⟩ := h.amb
  obtain ⟨q₀, fa, hq₀, hfa, rfl⟩ := ha.done_ptr hda (by simp [h.pv])
  obtain ⟨n₀, fi, hn₀, hfi, rfl⟩ := hi.done_val hdi (by simp [h.iv])
  rw [h.pv] at hq₀; cases hq₀
  rw [h.iv] at hn₀; cases hn₀
  have hj₁ : m₁.choiceOf j = none := by simp only [Mem.choiceOf, hch.1, hch.2]; exact hj
  rcases (hsh b).core with ⟨-, h₂⟩ | ⟨blk₁, blk', h₁, h₂, e1, -, e3, e4, -, -⟩
  · rw [hb] at h₂; cases h₂
  · rw [hb] at h₂; cases h₂
    have hal₁ : blk₁.alive = true := by rw [e3]; exact hal
    have hob₁ : blk₁.isObject = true := by simpa [Block.isObject, e4] using hob
    exact ⟨_, _, .ptrAdd (noConflict_reads (by simp [hfa, hfi]))
      (by simpa [h.hz] using ptrAdd_zero_exists (b₁ := b₁) hj₁ h₁ hal₁ hob₁)⟩

theorem AddZ.inert_add (h : AddZ ⟨L, a⟩ m pa i sz q y b) {ka ki : RExpr} (ha : PE ⟨L, a⟩ m pa ka)
    (hi : PE ⟨L, a⟩ m i ki) : Inert L a m (.op (.ptrAdd pa i sz false) rty [ka, ki]) :=
  have hI := (PE.ptrAdd (cat := .rvalue) (loc := default)
    (by simp [h.ptrVal₁ (rty := rty) (rcat := .rvalue) (rloc := default)])
    (ha.liveLE (liveLE_commit m q true)) (hi.liveLE (liveLE_commit m q true))).inert
  { hI with
    notUB := by
      intro hu
      cases hu with
      | placed hrm hs hn =>
        exact hn (h.red_add_exists ha hi (hs.1 _ (by simp)) (hs.1 _ (by simp)) (shapeLE_revealMore hrm)
          (choice_revealMore hrm))
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | nullptrAccess hn => cases ka <;> cases ki <;> simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | earlyRead hl' => simp [compoundLhs] at hl'
      | earlyVolObj hl' => simp [compoundLhs] at hl'
      | volObj hacc => simp [accessed] at hacc
      | volAgg hacc => simp [accessed] at hacc
      | volBitField hba => simp [bfAccessed] at hba
      | volVa hva => simp [vaAccessed] at hva
    slice := fun hs => h.red_add_exists ha hi (hs.1 _ (by simp)) (hs.1 _ (by simp)) (fun _ => .refl _ _) ⟨rfl, rfl⟩ }

theorem AddZ.inert_deref (h : AddZ ⟨L, a⟩ m pa i sz q y b) {kr : RExpr}
    (hu : UPre ⟨L, a⟩ m pa i sz rty rcat rloc kr) :
    Inert L a m (.op (.deref (upR pa i sz rty rcat rloc) sb) lty [kr]) :=
  have hI := (PE.deref (sb := sb) (t := lty) (l := default)
    (by simp [h.ptrVal₁ (rty := rty) (rcat := rcat) (rloc := rloc)]) (h.pe₁ hu)).inert
  have hnd : ¬ kr.done.isSome := by simp [hu.not_done]
  { hI with
    notUB := by
      intro hu'
      cases hu' with
      | placed _ hs _ => exact hnd (hs.1 _ (by simp))
      | picked _ _ _ hs _ => exact hnd (hs.1 _ (by simp))
      | bitField _ hbf _ => cases hbf
      | _ => cases hu <;> simp_all [NullptrRedex, accessed, bfAccessed, vaAccessed]
    slice := fun hs => absurd (hs.1 _ (by simp)) hnd }

end

/-! ### The nodes after the addition -/

section
variable {L : Linked} {a : Act} {m : Mem}

theorem not_exprConflict_one {nd : ExprNode} {ty : QualType} {kk : RExpr} (h : ¬ ExprConflict kk) :
    ¬ ExprConflict (.op nd ty [kk]) := by
  rintro ⟨n', ty', kids, r', e', hp, hc⟩
  rcases plug_single hp with ⟨he, -⟩ | ⟨kk', hp', -⟩
  · cases he; exact not_kidsConflict_one hc
  · exact h ⟨n', ty', kids, _, _, hp', hc⟩

theorem not_exprConflict_val {v : Val} {fp : Footprint} : ¬ ExprConflict (.val v fp) := by
  rintro ⟨n', ty', kids, r', e', hp, -⟩; cases (plug_val hp).1

theorem not_exprConflict_loc {p : Ptr} {fp : Footprint} : ¬ ExprConflict (.loc p fp) := by
  rintro ⟨n', ty', kids, r', e', hp, -⟩; cases hp

/-- `*e` with its operand a pointer value reduces to a location carrying that pointer (whether
an access through it is valid is checked separately). -/
theorem red_deref_val {X : Ctx} {e : Ast.Expr} {sb : Bool} {ty : QualType} {p : Ptr} {fp : Footprint} {r' : RExpr}
    {m' : Mem} (h : Red X (.op (.deref e sb) ty [.val (.ptr p) fp]) m r' m') : r' = .loc p fp ∧ m' = m := by
  cases h
  case deref => exact ⟨rfl, rfl⟩
  case pendLift hk => cases getElem_singleton_pend hk
  all_goals simp_all [storeLhs, compoundLhs, liftThrough, vmStride]

theorem inert_deref_val {e : Ast.Expr} {sb : Bool} {ty : QualType} {p : Ptr} {fp : Footprint} :
    Inert L a m (.op (.deref e sb) ty [.val (.ptr p) fp]) where
  notBuiltin := rfl
  notCall := by intro _ _ _ _ _ _ he; cases he
  notVol := by intro _ _ _ _ hv; cases hv
  notVolRedex := by simp [VolRedex]
  notAtomic := by intro _ _ _ _ _ h; cases h
  notAtomicVol := by intro _ _ _ _ _ h; cases h
  notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
  notAtomicUBSome := by intro _ _ h; cases h
  notAgg := by intro _ _ _ he; cases he; simp [AggNodeIn]
  notStmtExpr := by intros; simp
  notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
  notVolRMWRedex := by simp [VolRMWRedex]
  notUB := by
    intro hu
    cases hu with
    | placed _ _ hno => exact hno ⟨_, _, .deref⟩
    | picked _ _ _ _ hno => exact hno ⟨_, _, .deref⟩
    | nullptrAccess _ _ hno => exact hno ⟨_, _, .deref⟩
    | bitField _ hbf => cases hbf
    | _ => simp_all [accessed, bfAccessed, vaAccessed]
  slice := fun _ => ⟨_, _, .deref⟩

/-- `++`/`--` over a `*e` not yet designated is inert. -/
theorem inert_incDec_deref {pre inc : Bool} {l : Ast.Expr} {k : ArithKind} {ct : QualType} {fe : Bool}
    {ty : QualType} {e : Ast.Expr} {sb : Bool} {t : QualType} {ks : List RExpr} :
    Inert L a m (.op (.incDec pre inc l k ct fe) ty [.op (.deref e sb) t ks]) where
  notBuiltin := rfl
  notCall := by intros; simp
  notVol := by intro _ _ _ _ hv; cases hv
  notVolRedex := by simp [VolRedex]
  notAtomic := by intro _ _ _ _ _ h; cases h
  notAtomicVol := by intro _ _ _ _ _ h; cases h
  notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
  notAtomicUBSome := by intro _ _ h; cases h
  notAgg := by
    intro _ _ _ he hagg
    cases he
    simp [AggNodeIn] at hagg
  notStmtExpr := by intros; simp
  notVolRMW := by intro _ _ _ _ _ _ _ h; cases h <;> simp_all
  notVolRMWRedex := by simp [VolRMWRedex]
  notUB := by
    intro hu
    cases hu with
    | placed _ hs _ => have := hs.1 (.op (.deref e sb) t ks) (by simp); simp [RExpr.done] at this
    | picked _ _ _ hs _ => have := hs.1 (.op (.deref e sb) t ks) (by simp); simp [RExpr.done] at this
    | bitField _ hbf _ => cases hbf
    | _ => simp_all [NullptrRedex, accessed, bfAccessed, vaAccessed]
  slice := fun hs => by have := hs.1 (.op (.deref e sb) t ks) (by simp); simp [RExpr.done] at this

end

/-! ### The increment -/

/-- **`++*(pa + i)`, `pa` an uncommitted ambiguity into `b`, the offset 0**: the addition's
facts (`AddZ`), and the increment's (`IncL`) in the hypothetical memory `m.commit q true`,
where the lvalue designates the start of `b`; the run's memory is `zM m q`, which agrees with it
on the bytes. -/
structure IncZ (X : Ctx) (m : Mem) (pa i : Ast.Expr) (sz : Nat) (rty : QualType) (rcat : ValueCat) (rloc : SrcPos)
    (sb : Bool) (lty : QualType) (lloc : SrcPos) (q : Ptr) (y : Int) (inc : Bool) (k : ArithKind) (ct : QualType)
    (b n : Nat) (s : Bool) (al : Nat) (x r : Int) (kl : IntKind) : Prop where
  add : AddZ X m pa i sz q y b
  post : IncL X (m.commit q true) (dLhs pa i sz rty rcat rloc sb lty lloc) inc k ct b 0 n s al x r kl

/-- The run's memory after the read: `m` with the pointer adding 0 makes committed, which is
`m` itself when that pointer is a literal (`b₁` dead). -/
abbrev zM (m : Mem) (q : Ptr) : Mem := m.commit (m.norm q) true

section
variable {X : Ctx} {m : Mem} {pa i : Ast.Expr} {sz : Nat} {q : Ptr} {y : Int}
  {rty : QualType} {rcat : ValueCat} {rloc : SrcPos} {sb : Bool} {lty : QualType} {lloc : SrcPos}
  {inc : Bool} {k : ArithKind} {ct : QualType} {b n : Nat} {s : Bool} {al : Nat} {x r : Int} {kl : IntKind}

theorem IncZ.slot (h : IncZ X m pa i sz rty rcat rloc sb lty lloc q y inc k ct b n s al x r kl) :
    SlotAt m b 0 n al := slotAt_commit.mp h.post.slot

theorem IncZ.cell (h : IncZ X m pa i sz rty rcat rloc sb lty lloc q y inc k ct b n s al x r kl) :
    cellValAt m b 0 n s al = some x := by rw [← h.post.cell, cellValAt_commit]

/-- **The step of the node over the designated cell that makes a value**: the read (in the run's
memory, committing the pointer only if it is still an ambiguity), the arithmetic and the store. -/
theorem IncZ.red_val (h : IncZ X m pa i sz rty rcat rloc sb lty lloc q y inc k ct b n s al x r kl)
    {m' : Mem} (hz : ZP m' (m.norm q) b) (hsl : SlotAt m' b 0 n al) (hc : cellValAt m' b 0 n s al = some x)
    {pre fe : Bool} {ty : QualType} {fp : Footprint} {v' : Val} {fp' : Footprint} {m'' : Mem}
    (hred : Red X (.op (.incDec pre inc (dLhs pa i sz rty rcat rloc sb lty lloc) k ct fe) ty
      [.loc (m.norm q) fp]) m' (.val v' fp') m'') :
    v' = .int (incVal X.L.target pre kl x r) ∧
      m'' = setMem (m'.commit (m.norm q) true) b 0 (cpdLBytes n (convInt X.L.target kl r)) ∧
      fp'.getLast? = some (cpdLTouch m' (dLhs pa i sz rty rcat rloc sb lty lloc) b 0 n s) := by
  obtain ⟨kc, sg, w, hct, hk, har⟩ := h.post.arith
  obtain ⟨htv, -⟩ := h.post.ty
  cases hred
  case incDec =>
    have hacc := ‹accessOf X.L.target (X.L.enums X.act.unit) (dLhs pa i sz rty rcat rloc sb lty lloc).ty = some _›
    have hload := ‹m'.LoadV _ _ _ _ _ _ _›
    have hst := ‹Mem.Store _ _ _ _ _ _ _ _›
    have htl := ‹intKindIn (X.L.enums X.act.unit) (dLhs pa i sz rty rcat rloc sb lty lloc).ty.ty = _›
    have hctk := ‹ct.ty = _›
    have hk' := ‹arithIntOf k = _›
    have har' := ‹intArith _ _ _ _ _ = _›
    rw [h.post.acc] at hacc; cases hacc
    obtain ⟨rfl, rfl, rfl, hx⟩ := loadV_zp_inv hz hc hload
    cases hx
    rw [h.post.kind] at htl; cases htl
    rw [hct] at hctk; cases hctk
    rw [hk] at hk'; cases hk'
    rw [har] at har'; cases har'
    obtain ⟨-, -, rfl⟩ := store_zp_inv hz (by simpa [Chunk.size] using hsl) (encode_int n s _) hst
    exact ⟨rfl, rfl, by simp [cpdLTouch, Chunk.size]⟩
  case fincDec => cases k <;> simp_all [arithIntOf, arithFltOf]
  all_goals simp_all [Ast.Expr.ty, storeLhs, compoundLhs, liftThrough, vmStride]

theorem IncZ.red_exists (h : IncZ X m pa i sz rty rcat rloc sb lty lloc q y inc k ct b n s al x r kl)
    {m' : Mem} (hz : ZP m' (m.norm q) b) (hsl : SlotAt m' b 0 n al) (hc : cellValAt m' b 0 n s al = some x)
    {pre fe : Bool} {ty : QualType} {fp : Footprint} (hf : Reads fp) :
    ∃ v fp' m'', Red X (.op (.incDec pre inc (dLhs pa i sz rty rcat rloc sb lty lloc) k ct fe) ty
      [.loc (m.norm q) fp]) m' (.val v fp') m'' := by
  obtain ⟨kc, sg, w, hct, hk, har⟩ := h.post.arith
  obtain ⟨htv, -⟩ := h.post.ty
  have htl : intKindIn (X.L.enums X.act.unit) (dLhs pa i sz rty rcat rloc sb lty lloc).ty.ty = some kl := by
    rw [h.post.kind]; rfl
  exact ⟨_, _, _, .incDec htv h.post.acc htl hct hk (loadV_zp hz hc) har
    (store_zp hz (by simpa [Chunk.size] using hsl) (encode_int n s _)) (not_writeClash_reads hf _)⟩

/-- **The steps of the node over the designated cell**: the store, made or deferred, into the
memory after the read. -/
theorem IncZ.red_node (h : IncZ X m pa i sz rty rcat rloc sb lty lloc q y inc k ct b n s al x r kl)
    {pre fe : Bool} {ty : QualType} {fp : Footprint} {r' : RExpr} {m' : Mem}
    (hred : Red X (.op (.incDec pre inc (dLhs pa i sz rty rcat rloc sb lty lloc) k ct fe) ty
      [.loc (m.norm q) fp]) m r' m') :
    (∃ fp', r' = .val (.int (incVal X.L.target pre kl x r)) fp' ∧
        m' = setMem (zM m q) b 0 (cpdLBytes n (convInt X.L.target kl r))) ∨
      (∃ fp', r' = .pend (cpdLPend b 0 n (convInt X.L.target kl r)) (.val (.int (incVal X.L.target pre kl x r)) fp') ∧
        m' = zM m q) := by
  have hz := h.add.zp
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨rfl, rfl, -⟩ := h.red_val hz h.slot h.cell hred
    exact .inl ⟨fp', rfl, rfl⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f ks m₀ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨rfl, rfl, hl'⟩ := h.red_val hz h.slot h.cell hin
      rw [hl'] at hlast
      cases hlast
      obtain ⟨blk, hb, -⟩ := h.slot
      have hb' : (zM m q).blocks b = some blk := by rw [PtrTo.commit_blocks]; exact hb
      simp only [cpdLTouch] at hb₁ hb₂ ⊢
      rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
      rw [setMem_blocks_self hb'] at hb₂
      have hbe := Option.some.inj hb₂; subst hbe
      have hlen := cpdLBytes_length n (convInt X.L.target kl r)
      refine .inr ⟨fp₀, ?_, setMem_revert hb' hlen⟩
      have := getBytes_setBytes_at blk 0 (cpdLBytes n (convInt X.L.target kl r))
      rw [hlen] at this
      simp [rmwNode, cpdLPend, this]
    | pendLift _ hk => exact absurd (getElem_singleton_pend hk) (by simp)
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> simp_all [compoundLhs, vmStride, storeLhs, liftThrough]
  | .op _ _ _, hred => cases hred <;> simp_all [compoundLhs, vmStride, storeLhs, liftThrough]
  | .seqd _ _ _ _, hred => cases hred <;> simp_all [compoundLhs, vmStride, storeLhs, liftThrough]
  | .hole _, hred => cases hred <;> simp_all [compoundLhs, vmStride, storeLhs, liftThrough]

end

section
variable {L : Linked} {a : Act} {m : Mem} {pa i : Ast.Expr} {sz : Nat} {q : Ptr} {y : Int}
  {rty : QualType} {rcat : ValueCat} {rloc : SrcPos} {sb : Bool} {lty : QualType} {lloc : SrcPos}
  {inc : Bool} {k : ArithKind} {ct : QualType} {b n : Nat} {s : Bool} {al : Nat} {x r : Int} {kl : IntKind}

/-- **The node over the designated cell is inert.** -/
theorem IncZ.inert_loc (h : IncZ ⟨L, a⟩ m pa i sz rty rcat rloc sb lty lloc q y inc k ct b n s al x r kl)
    {pre fe : Bool} {ty : QualType} {fp : Footprint} (hf : Reads fp) :
    Inert L a m (.op (.incDec pre inc (dLhs pa i sz rty rcat rloc sb lty lloc) k ct fe) ty [.loc (m.norm q) fp]) := by
  obtain ⟨htv, -⟩ := h.post.ty
  have hz := h.add.zp
  have hcell := h.cell
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      simp [AggNodeIn] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h <;> simp_all
    notVolRMWRedex := by simp [VolRMWRedex, htv]
    notUB := by
      intro hu
      cases hu with
      | placed hrm hs hn =>
        obtain ⟨v, fp', m', hred⟩ := h.red_exists (pre := pre) (fe := fe) (ty := ty) (hz.revealMore hrm)
          (slotAt_revealMore hrm h.slot) (cellValAt_revealMore hrm hcell) hf
        exact hn ⟨_, _, hred⟩
      | picked hrm hrc hpk =>
        obtain ⟨t', p, c', al', hrt, ha', -, hsz, hres⟩ := hrc
        simp only [readTarget, Option.some.injEq, Prod.mk.injEq] at hrt
        obtain ⟨rfl, rfl⟩ := hrt
        rw [h.post.acc] at ha'
        simp only [Option.some.injEq, Prod.mk.injEq] at ha'
        obtain ⟨rfl, rfl⟩ := ha'
        have hz' := hz.revealMore hrm
        rw [hz'.norm] at hres
        obtain ⟨rfl, rfl⟩ := hz'.resolve_inv hres
        have hc := cellValAt_revealMore hrm hcell
        obtain ⟨blk, ints, hblk, hok, -, -⟩ := cellValAt_some hc
        cases hpk with
        | mk hb₀ _ _ hex =>
          obtain ⟨i, hi, hu⟩ := hex
          rw [hblk] at hb₀; cases hb₀
          obtain ⟨x', hx'⟩ := cellValAt_byte hc hblk (i := i) (by simp only [Chunk.size] at hsz; omega)
          rw [hx'] at hu; cases hu
      | volObj hacc htv' hen hva hres hb₁ hvt hs =>
        simp only [accessed, Option.some.injEq, Prod.mk.injEq] at hacc
        obtain ⟨rfl, rfl, rfl⟩ := hacc
        rw [hz.norm] at hres
        obtain ⟨rfl, rfl⟩ := hz.resolve_inv hres
        exact not_volTouch (by simpa using namedObj_volFree h.post.vol) (h.slot.nonvol hb₁) hvt
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc _ _ htc =>
        simp only [accessed, Option.some.injEq, Prod.mk.injEq] at hacc
        obtain ⟨rfl, rfl, rfl⟩ := hacc
        simp [h.post.kind] at htc
      | volVa hva => simp [vaAccessed] at hva
    slice := fun _ => by
      obtain ⟨_, _, _, hred⟩ := h.red_exists (pre := pre) (fe := fe) (ty := ty) hz h.slot hcell hf
      exact ⟨_, _, hred⟩ }

/-- The forms of the evaluation: the source, the node with its operand before the addition
fires, then over the pointer adding 0 makes and the cell it designates, all in `m`; then the
pending store in `zM m q`; then the value, with the store made, in `setMem (zM m q) b 0 _`. -/
inductive ZF (X : Ctx) (m : Mem) (q : Ptr) (pa i : Ast.Expr) (sz : Nat) (rty : QualType) (rcat : ValueCat)
    (rloc : SrcPos) (sb : Bool) (lty : QualType) (lloc : SrcPos) (pre inc : Bool) (k : ArithKind) (ct : QualType)
    (fe : Bool) (ty : QualType) (cat : ValueCat) (loc : SrcPos) (b n : Nat) (v w : Int) : RExpr → Mem → Prop
  | src : ZF X m q pa i sz rty rcat rloc sb lty lloc pre inc k ct fe ty cat loc b n v w
      (.src (.mk (.incDec pre inc (dLhs pa i sz rty rcat rloc sb lty lloc) k ct fe) ty cat loc)) m
  | pre {kk} : DPre X m pa i sz rty rcat rloc sb lty lloc kk →
      ZF X m q pa i sz rty rcat rloc sb lty lloc pre inc k ct fe ty cat loc b n v w
        (.op (.incDec pre inc (dLhs pa i sz rty rcat rloc sb lty lloc) k ct fe) ty [kk]) m
  | deref {fp} : Reads fp →
      ZF X m q pa i sz rty rcat rloc sb lty lloc pre inc k ct fe ty cat loc b n v w
        (.op (.incDec pre inc (dLhs pa i sz rty rcat rloc sb lty lloc) k ct fe) ty
          [.op (.deref (upR pa i sz rty rcat rloc) sb) lty [.val (.ptr (m.norm q)) fp]]) m
  | loc {fp} : Reads fp →
      ZF X m q pa i sz rty rcat rloc sb lty lloc pre inc k ct fe ty cat loc b n v w
        (.op (.incDec pre inc (dLhs pa i sz rty rcat rloc sb lty lloc) k ct fe) ty [.loc (m.norm q) fp]) m
  | pend {fp} : ZF X m q pa i sz rty rcat rloc sb lty lloc pre inc k ct fe ty cat loc b n v w
      (.pend (cpdLPend b 0 n w) (.val (.int v) fp)) (zM m q)
  | done {fp} : ZF X m q pa i sz rty rcat rloc sb lty lloc pre inc k ct fe ty cat loc b n v w
      (.val (.int v) fp) (setMem (zM m q) b 0 (cpdLBytes n w))

variable {pre fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}

/-- **The increment's node is inert** in the first memory before the addition fires. -/
theorem IncZ.inert_pre (h : IncZ ⟨L, a⟩ m pa i sz rty rcat rloc sb lty lloc q y inc k ct b n s al x r kl)
    {kk : RExpr} (hk : DPre ⟨L, a⟩ m pa i sz rty rcat rloc sb lty lloc kk) :
    Inert L a m (.op (.incDec pre inc (dLhs pa i sz rty rcat rloc sb lty lloc) k ct fe) ty [kk]) :=
  have hI := h.post.inert_node (pre := pre) (fe := fe) (ty := ty) (h.add.dpe₁ hk)
  have hnd : ¬ kk.done.isSome := by simp [hk.not_done]
  { hI with
    notUB := by
      intro hu'
      cases hu' with
      | placed _ hs _ => exact hnd (hs.1 _ (by simp))
      | picked _ hrc _ =>
        obtain ⟨_, _, _, _, hrt, -⟩ := hrc
        cases hk <;> simp [readTarget] at hrt
      | volObj hacc => cases hk <;> simp [accessed] at hacc
      | volAgg hacc => cases hk <;> simp [accessed] at hacc
      | nullptrAccess hn => cases hk <;> simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf; cases hk
      | volBitField hba => exact bfAccessed_incDec_PE (h.add.dpe₁ hk) hba
      | volVa hva => cases hk <;> simp [vaAccessed] at hva
    slice := fun hs => absurd (hs.1 _ (by simp)) hnd }

/-- **The forms of the evaluation** (`ZF`). -/
theorem IncZ.forms (h : IncZ ⟨L, a⟩ m pa i sz rty rcat rloc sb lty lloc q y inc k ct b n s al x r kl) :
    Forms L a (ZF ⟨L, a⟩ m q pa i sz rty rcat rloc sb lty lloc pre inc k ct fe ty cat loc b n
      (incVal L.target pre kl x r) (convInt L.target kl r)) (incW (dLhs pa i sz rty rcat rloc sb lty lloc)) where
  nc := by
    intro e M hF hd
    cases hF with
    | src => exact not_exprConflict_src
    | pre hk => exact not_exprConflict_single (h.add.dpe₁ hk)
    | deref => exact not_exprConflict_one (not_exprConflict_one not_exprConflict_val)
    | loc => exact not_exprConflict_one not_exprConflict_loc
    | pend => exact not_exprConflict_pend
    | done => simp [RExpr.done] at hd
  inert := by
    intro e M hF hd r₀ x' r' hp
    cases hF with
    | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
    | pre hk =>
      rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
      · exact h.inert_pre hk
      · cases hk with
        | src => obtain ⟨rfl, -⟩ := plug_src hp'; exact inert_src (by intros; simp)
        | node hu =>
          rcases plug_single hp' with ⟨rfl, -⟩ | ⟨_, hp'', -⟩
          · exact h.add.inert_deref hu
          · cases hu with
            | src => obtain ⟨rfl, -⟩ := plug_src hp''; exact inert_src (by intros; simp)
            | node ha hi =>
              rcases plug_pair hp'' with ⟨rfl, -⟩ | ⟨_, hp₃, -⟩ | ⟨_, hp₃, -⟩
              · exact h.add.inert_add ha hi
              · obtain ⟨_, he₀, -⟩ := plug_PE hp₃ ha; exact he₀.inert
              · obtain ⟨_, he₀, -⟩ := plug_PE hp₃ hi; exact he₀.inert
    | deref =>
      rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
      · exact inert_incDec_deref
      · rcases plug_single hp' with ⟨rfl, -⟩ | ⟨_, hp'', -⟩
        · exact inert_deref_val
        · obtain ⟨rfl, -⟩ := plug_val hp''; exact inert_val
    | loc hf =>
      rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
      · exact h.inert_loc hf
      · obtain ⟨rfl, -⟩ := plug_loc hp'; exact VerifiedCC.Logic.inert_loc
    | pend =>
      cases hp with
      | here => exact slot_inert_pend (slotAt_commit.mpr h.slot)
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    | done => simp [RExpr.done] at hd
  inertRet := by
    intro e M hF hd r₀ x' r' hp
    cases hF with
    | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
    | pre hk =>
      rcases plugRet_single hp with rfl | ⟨_, hp'⟩
      · exact h.inert_pre hk
      · cases hk with
        | src => obtain ⟨rfl, -⟩ := plugRet_src hp'; exact inert_src (by intros; simp)
        | node hu =>
          rcases plugRet_single hp' with rfl | ⟨_, hp''⟩
          · exact h.add.inert_deref hu
          · cases hu with
            | src => obtain ⟨rfl, -⟩ := plugRet_src hp''; exact inert_src (by intros; simp)
            | node ha hi =>
              rcases plugRet_pair hp'' with rfl | ⟨_, hp₃⟩ | ⟨_, hp₃⟩
              · exact h.add.inert_add ha hi
              · obtain ⟨_, he₀⟩ := plugRet_PE hp₃ ha; exact he₀.inert
              · obtain ⟨_, he₀⟩ := plugRet_PE hp₃ hi; exact he₀.inert
    | deref =>
      rcases plugRet_single hp with rfl | ⟨_, hp'⟩
      · exact inert_incDec_deref
      · rcases plugRet_single hp' with rfl | ⟨_, hp''⟩
        · exact inert_deref_val
        · obtain ⟨rfl, -⟩ := plugRet_val hp''; exact inert_val
    | loc hf =>
      rcases plugRet_single hp with rfl | ⟨_, hp'⟩
      · exact h.inert_loc hf
      · obtain ⟨rfl, -⟩ := plugRet_loc hp'; exact VerifiedCC.Logic.inert_loc
    | pend =>
      cases hp with
      | here => exact slot_inert_pend (slotAt_commit.mpr h.slot)
      | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    | done => simp [RExpr.done] at hd
  step := by
    intro e M hF hd r₀ x r' M' hp hred
    cases hF with
    | src =>
      obtain ⟨rfl, rfl⟩ := plug_src hp
      cases hred with
      | unfold hk =>
        simp [kidsOf] at hk; subst hk
        exact ⟨.pre .src, by simp [incW, Wl, W]⟩
      | vmUnfold hk => simp [vmKids] at hk
    | @pre kk hk =>
      rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨kk', hp', rfl⟩
      · exact absurd (red_single_done hk.not_pend (by cases hk <;> simp) hred (.inl ⟨_, _, _, _, _, _, rfl⟩))
          (by simp [hk.not_done])
      · cases hk with
        | src =>
          obtain ⟨rfl, rfl⟩ := plug_src hp'
          cases hred with
          | unfold hk =>
            simp [kidsOf] at hk; subst hk
            exact ⟨.pre (.node .src), by simp [incW, Wl, W, ew]⟩
          | vmUnfold hk => simp [vmKids] at hk
        | @node kr hu =>
          rcases plug_single hp' with ⟨rfl, rfl⟩ | ⟨kr', hp'', rfl⟩
          · exact absurd (red_single_done hu.not_pend (by cases hu <;> simp) hred (.inr ⟨_, _, rfl⟩))
              (by simp [hu.not_done])
          · cases hu with
            | src =>
              obtain ⟨rfl, rfl⟩ := plug_src hp''
              cases hred with
              | unfold hk =>
                simp [kidsOf] at hk; subst hk
                exact ⟨.pre (.node (.node (.src (.inr (.inr (.inl (by simp [h.add.pv])))))
                  (.src (.inl (by simp [h.add.iv]))))), by simp [incW, Wl, W, ew]⟩
              | vmUnfold hk => simp [vmKids] at hk
            | @node ka ki ha hi =>
              rcases plug_pair hp'' with ⟨rfl, rfl⟩ | ⟨ka', hp₃, rfl⟩ | ⟨ki', hp₃, rfl⟩
              · obtain ⟨rfl, fp, rfl, hfp⟩ := h.add.red_add ha hi hred
                exact ⟨.deref hfp, by simp [incW, Wl, W]⟩
              · obtain ⟨e₀, he₀, back⟩ := plug_PE hp₃ ha
                obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
                have := plug_W hp₃ hw
                exact ⟨.pre (.node (.node (back hx) hi)), by simp [incW, Wl, W]; omega⟩
              · obtain ⟨e₀, he₀, back⟩ := plug_PE hp₃ hi
                obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
                have := plug_W hp₃ hw
                exact ⟨.pre (.node (.node ha (back hx))), by simp [incW, Wl, W]; omega⟩
    | @deref fp hf =>
      rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨kk', hp', rfl⟩
      · exact absurd (red_single_done (by simp) (by simp) hred (.inl ⟨_, _, _, _, _, _, rfl⟩)) (by simp [RExpr.done])
      · rcases plug_single hp' with ⟨rfl, rfl⟩ | ⟨kr', hp'', rfl⟩
        · obtain ⟨rfl, rfl⟩ := red_deref_val hred
          exact ⟨.loc hf, by simp [incW, Wl, W]⟩
        · obtain ⟨rfl, rfl⟩ := plug_val hp''; cases hred
    | @loc fp hf =>
      rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨kk', hp', rfl⟩
      · rcases h.red_node hred with ⟨fp', rfl, rfl⟩ | ⟨fp', rfl, rfl⟩
        · exact ⟨.done, by simp [incW]⟩
        · exact ⟨.pend, by simp [incW]⟩
      · cases hp'; cases hred
    | pend =>
      cases hp with
      | here =>
        obtain ⟨rfl, rfl⟩ := slot_red_pend (slotAt_commit.mpr h.slot) hred
        exact ⟨.done, by simp [incW]⟩
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
    | done => simp [RExpr.done] at hd
  ex := by
    intro e M hF hd
    cases hF with
    | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
    | @pre kk hk =>
      cases hk with
      | src => exact ⟨_, _, _, _, .kid (i := 0) rfl .here, .unfold rfl, rfl⟩
      | @node kr hu =>
        cases hu with
        | src => exact ⟨_, _, _, _, .kid (i := 0) rfl (.kid (i := 0) rfl .here), .unfold rfl, rfl⟩
        | @node ka ki ha hi =>
          cases hda : ka.done with
          | none =>
            obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red ha hda
            exact ⟨_, _, _, _, .kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl hp)), hred,
              he₀.not_builtin⟩
          | some _ =>
            cases hdi : ki.done with
            | none =>
              obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hi hdi
              exact ⟨_, _, _, _, .kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 1) rfl hp)), hred,
                he₀.not_builtin⟩
            | some _ =>
              obtain ⟨r', m', hred⟩ := h.add.red_add_exists (rty := rty) ha hi (by simp [hda]) (by simp [hdi])
                (fun _ => .refl _ _) ⟨rfl, rfl⟩
              exact ⟨_, _, _, _, .kid (i := 0) rfl (.kid (i := 0) rfl .here), hred, rfl⟩
    | deref => exact ⟨_, _, _, _, .kid (i := 0) rfl .here, .deref, rfl⟩
    | loc hf =>
      obtain ⟨_, _, _, hred⟩ := h.red_exists (pre := pre) (fe := fe) (ty := ty) h.add.zp h.slot h.cell hf
      exact ⟨_, _, _, _, .here, hred, rfl⟩
    | pend =>
      obtain ⟨blk, hb, hok, -⟩ := (slotAt_commit (m := m) (q := m.norm q) (c := true)).mpr h.slot
      exact ⟨_, _, _, _, .here, .pendFire (by simpa [cpdLPend] using hb) hok.2.1, rfl⟩
    | done => simp [RExpr.done] at hd

theorem ZF.done_inv {v w : Int} {e : RExpr} {M : Mem}
    (h : ZF ⟨L, a⟩ m q pa i sz rty rcat rloc sb lty lloc pre inc k ct fe ty cat loc b n v w e M)
    (hd : e.done.isSome) : ∃ fp, e = .val (.int v) fp ∧ M = setMem (zM m q) b 0 (cpdLBytes n w) := by
  cases h with
  | done => exact ⟨_, rfl, rfl⟩
  | _ => simp [RExpr.done] at hd

end

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {a : Act} {m : Mem} {pa i : Ast.Expr} {sz : Nat} {q : Ptr} {y : Int}
  {rty : QualType} {rcat : ValueCat} {rloc : SrcPos} {sb : Bool} {lty : QualType} {lloc : SrcPos}
  {inc : Bool} {kd : ArithKind} {ct : QualType} {b n : Nat} {s : Bool} {al : Nat} {x r : Int} {kl : IntKind}
  {pre fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {k : Cont} {stk : List Frame}

/-- **`++*(pa + i);` with `pa` an uncommitted ambiguity and the offset 0** (`IncZ`)
evaluates silently, the new value's bytes written into the memory after the read (`zM`),
into a block not protected. -/
theorem reach_incLAmb0 (hIK : IKeep I K)
    (h : IncZ ⟨L, a⟩ m pa i sz rty rcat rloc sb lty lloc q y inc kd ct b n s al x r kl) (hK : ¬ K b)
    (hI : I (.stmt (.expr (.mk (.incDec pre inc (dLhs pa i sz rty rcat rloc sb lty lloc) kd ct fe) ty cat loc)) k a
      stk m, log))
    (hk : I (.stmt .null k a stk (setMem (zM m q) b 0 (cpdLBytes n (convInt L.target kl r))), log) →
      Reach (openLTS L E) I W Q
        (.stmt .null k a stk (setMem (zM m q) b 0 (cpdLBytes n (convInt L.target kl r))), log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.incDec pre inc (dLhs pa i sz rty rcat rloc sb lty lloc) kd ct fe) ty cat loc)) k a stk m,
        log) :=
  reach_formsStmt hIK (h.forms (pre := pre) (fe := fe) (ty := ty) (cat := cat) (loc := loc)) .src
    (fun _ _ hF hd => by obtain ⟨fp, rfl, -⟩ := hF.done_inv hd; exact ⟨_, _, rfl⟩)
    (fun _ _ hF => by
      have e : (zM m q).blocks = m.blocks := PtrTo.commit_blocks m _ true
      have hc : Kept K m (zM m q) :=
        ⟨fun b blk' hb => .inr ⟨blk', by rw [← e]; exact hb, rfl, fun _ => rfl⟩,
          fun b blk hb => ⟨blk, by rw [e]; exact hb⟩, Nat.le_of_eq (commit_next m _ true).symm⟩
      cases hF with
      | pend => exact hc
      | done => exact Kept.trans hc (Kept.setMem hK _ _)
      | _ => exact Kept.refl _)
    hI (fun _ _ hF hd hI' => by obtain ⟨fp, rfl, rfl⟩ := hF.done_inv hd; exact hk hI')

variable {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- **`++*(pa + i);` into a destination block, `pa` an uncommitted ambiguity, the offset 0**
(the shape of `++bucket[0];` with the class not yet committed): `b` a block of the environment's
heap or one below the entry memory's `next` (`HeapDest`). The continuation gets the frame after
the read, which commits the pointer adding 0 makes (`M.norm q`: the ambiguity, both its blocks
alive, else the start of `b`, which commits nothing) at both its ends, and the store
(`FrB.setMemDest`); and the choices-only fact for the memory just before the store
(`FrB.commit_choices`: `zM M q` and the committed entry memory are `M` and `m₀` with one new
choice table `f` that keeps `m₀`'s recorded choices). No fact about `q`'s own class: it is
committed to `b` or still uncommitted. -/
theorem reach_vcg_incLAmb0 (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    (h : IncZ ⟨L, A⟩ M pa i sz rty rcat rloc sb lty lloc q y inc kd ct b n s al x r kl) (hd : HeapDest m₀ M b)
    (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.incDec pre inc (dLhs pa i sz rty rcat rloc sb lty lloc) kd ct fe) ty cat loc)) k A
      stk M, log))
    (hc : FrB heap L (VerifiedCC.Logic.setMem (m₀.commit (M.norm q) true) b 0 (cpdLBytes n (convInt L.target kl r))) A
        S (VerifiedCC.Logic.setMem (zM M q) b 0 (cpdLBytes n (convInt L.target kl r))) →
      (∃ f, zM M q = { M with ambChoice := f } ∧ m₀.commit (M.norm q) true = { m₀ with ambChoice := f } ∧
        ∀ i v, m₀.ambChoice i = some v → f i = some v) →
      (∀ b', K b' → b' < (m₀.commit (M.norm q) true).next) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem (zM M q) b 0 (cpdLBytes n (convInt L.target kl r))), log) →
      Reach (openLTS L E) I W Q
        (.stmt .null k A stk (VerifiedCC.Logic.setMem (zM M q) b 0 (cpdLBytes n (convInt L.target kl r))), log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.incDec pre inc (dLhs pa i sz rty rcat rloc sb lty lloc) kd ct fe) ty cat loc)) k A stk M,
        log) :=
  reach_incLAmb0 hIK h hKb hI fun hI' => hc
    ((hF.commit _ true).setMemDest (hd.congr (PtrTo.commit_blocks M _ true) (commit_next m₀ _ true)) _ _)
    (hF.commit_choices _ true) (by simpa [commit_next] using hK) hI'

end

end VerifiedCC.Logic.VCG
