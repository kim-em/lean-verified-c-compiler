/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.AssignLv

/-!
# Declarations of local arrays and aggregates

Two declarations of a local object that is not a scalar:

* (Sketch; the definition is normative.) **No initialiser**, `unsigned data[8];`: an array of scalars is no
  aggregate of structures (`holdsComp` false), so `exec_initNone`
  applies as for a scalar, with the array's size; the object's bytes are
  kept as they are or reset to indeterminate (`ResetOf`; C17 6.7.9p10
  makes its initial value indeterminate), and its slots stay slots
  (`slotAt_resetOf`).
* (Sketch; the definition is normative.) **`= {0}`**, `struct rec recs[6] = {0};`, for a structure, union or
  array of them (`holdsComp`) whose elaboration is a store of the
  integer `0` into a first scalar that is a non-bit-field integer other
than `_Bool` (`intTy`, an `.int` access chunk; a `_Bool`, enumeration
or bit-field first member is not covered) and ordinary zero steps
  (`ZeroStepOK`) for the rest (C17 6.7.9p10, p21), in a live object
  block of sufficient size with no volatile range (so not
  `volatile struct S { int n; } s = {0};`, 6.7.3p7) whose recorded
  alignment and the first scalar's offset suit its access (`ReadOK`):
  `Step.initAgg` first
  sets every byte of the object to zero, padding included (the model's
  prefill: C17 6.7.9p10, p21 already make the padding of an implicitly
  initialized subaggregate zero bits, and the model also zeroes the
  padding of the explicitly initialized object, which 6.2.6.1p6 leaves
  unspecified, and the bytes belonging only to a union's members other
  than the one initialized, which 6.2.6.1p7 leaves unspecified), the
  store writes a zero, and each zero step zero bytes within the object,
  so every execution ends with the object all zero bytes (`zeroMem`), on
  each of the semantics' paths it may take: the store's value evaluated
  in its turn (`Step.initStore` starts the evaluation, `Step.initV`
  writes the bytes) or, when at least two steps remain, evaluated early
  and held for its turn (`Step.initEarly`; C17 6.7.9p19, p23)
  (`exec_initZeroAgg`). Arrays
  of scalars (`unsigned a[3] = {0};`, `holdsComp` false) and a first
  scalar that is a pointer are not covered.
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- `n` zero bytes. -/
abbrev zeroBytes (n : Nat) : List AByte := List.replicate n (.int 0)

/-- The memory with the first `n` bytes of block `b` zero. -/
abbrev zeroMem (m : Mem) (b : BlockId) (n : Nat) : Mem := setMem m b 0 (zeroBytes n)

theorem bytesOfInt_zero (n : Nat) : (bytesOfInt n 0).map VerifiedCC.Spike.AByte.int = zeroBytes n := by
  apply List.ext_getElem (by simp [bytesOfInt])
  intro i h1 h2
  simp [bytesOfInt]

section
variable {m : Mem} {b : BlockId}

theorem setBytes_zero_idem (blk : Block) {n off k : Nat} (h : off + k ≤ n) :
    Mem.setBytes (Mem.setBytes blk 0 (zeroBytes n)) off (zeroBytes k) = Mem.setBytes blk 0 (zeroBytes n) := by
  cases blk
  simp only [Mem.setBytes, Block.mk.injEq, and_true, true_and]
  funext j
  simp only [List.length_replicate]
  by_cases h1 : off ≤ j ∧ j < off + k
  · have h2 : 0 ≤ j ∧ j < 0 + n := ⟨Nat.zero_le _, by omega⟩
    simp [h1, h2, List.getD_eq_getElem?_getD, show j - off < k by omega,
      show j < n by omega]
  · simp [h1]

/-- **A zero write inside an all-zero prefix changes nothing.** -/
theorem setMem_zeroMem {n off k : Nat} (h : off + k ≤ n) :
    setMem (zeroMem m b n) b off (zeroBytes k) = zeroMem m b n := by
  cases hb : m.blocks b with
  | none => simp [setMem, hb]
  | some blk =>
    simp only [setMem, hb, Mem.update]
    simp only [ite_true, setBytes_zero_idem blk h]
    congr 1
    funext b'
    split <;> simp_all

theorem zeroMem_blocks_self {n : Nat} {blk : Block} (hb : m.blocks b = some blk) :
    (zeroMem m b n).blocks b = some (Mem.setBytes blk 0 (zeroBytes n)) :=
  setMem_blocks_self hb

/-- An initialisation of an integer subobject at offset `off`. -/
theorem initialise_intAt {off al n : Nat} {s : Bool} (h : ReadAt m b off n al) (v : Int) :
    m.Initialise (.int n s) al (.blk b off) (.int v) b off
      (setMem m b off ((bytesOfInt n v).map VerifiedCC.Spike.AByte.int)) := by
  obtain ⟨blk, hb, hok⟩ := h
  have := Mem.Initialise.mk (c := .int n s) (v := .int v) (p := .blk b off) (resolve_at hb hok) hb (encode_int n s v)
  simpa [setMem, hb, Mem.commit] using this

theorem initialise_intAt_inv {off al n : Nat} {s : Bool} (h : ReadAt m b off n al) {x : Int} {b' off' : Nat}
    {m' : Mem} (hs : m.Initialise (.int n s) al (.blk b off) (.int x) b' off' m') :
    m' = setMem m b off ((bytesOfInt n x).map VerifiedCC.Spike.AByte.int) := by
  obtain ⟨blk, hb, hok⟩ := h
  cases hs with
  | mk hr hb' he =>
    obtain ⟨rfl, rfl⟩ := resolve_at_inv hr
    rw [hb] at hb'; cases hb'
    rw [encode_int] at he; cases he
    simp [setMem, hb, Mem.commit]

/-- A slot stays one when the object's bytes are reset. -/
theorem slotAt_resetOf {n off k al : Nat} {m' : Mem} (h : SlotAt m b off k al) (hr : ResetOf m b n m') :
    SlotAt m' b off k al := by
  rcases hr with rfl | ⟨blk, hb, -, -, rfl⟩
  · exact h
  · simpa [setMem, hb] using slotAt_setMem (b := b) (off := 0) (bs := List.replicate n .undef) h
end

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop}

/-- **An integer initialiser's value stored** into a subobject at offset
`off` (`Step.initV`), with any continuation. -/
theorem exec_initValIntAt {k a stk m} {b : BlockId} {off : Nat} {ty : QualType} {n : Nat} {s : Bool} {al : Nat}
    {v : Int} {fp : Footprint} (hcomp : holdsComp ty.ty = false) (hacc : accessOf L.target ty = some (.int n s, al))
    (hvol : ty.quals.volatile = false) (hc : ReadAt m b off n al)
    (h : Exec L E log Q (.stmt .null k a stk (setMem m b off ((bytesOfInt n v).map VerifiedCC.Spike.AByte.int)))) :
    Exec L E log Q (.expr (.val (.int v) fp) (.init b off ty) k a stk m) := by
  have hinit := initialise_intAt (s := s) hc v
  refine Exec.det (.initV hacc hvol hinit) ?_ h
  intro l st hs
  cases hs
  all_goals first | (exfalso; val_generic) | skip
  case initV =>
    rename_i c' al' m'' hacc' _ hin
    rw [hacc] at hacc'; cases hacc'
    exact ⟨rfl, by rw [initialise_intAt_inv hc hin]⟩
  all_goals exfalso
  case initAggUB => simp_all [holdsComp]
  all_goals (have hnp : ty.ty = .nullptr := ‹_›; simp [accessOf, chunkOf, hnp] at hacc)

/-- A zero step of `ZeroStepOK`: its subobject, of `k` bytes at offset
`off`, inside the object's first `n` bytes, not a bit-field, and with
`hasVolatile` false of its type (the type's own qualifier, through
array element types; members of a structure or union are not inspected,
as the slice has no `volatile` member). -/
def ZeroStepOK (L : Linked) (a : Act) (ty : QualType) (n : Nat) (s : InitStep) : Prop :=
  ∃ path off sty k, s = .zero path ∧ subobject L.target (L.comps a.unit) ty path.toList = some (off, sty) ∧
    hasVolatile sty = false ∧ objSize L.target (L.comps a.unit) sty.ty = some k ∧ off + k ≤ n ∧
    bfSubobject L.target (L.comps a.unit) ty path.toList = none

theorem not_store_of_zeros {L : Linked} {a : Act} {ty : QualType} {n : Nat} {ss : List InitStep}
    (hz : ∀ s ∈ ss, ZeroStepOK L a ty n s) {pre post : List InitStep} {path : Array SubobjectStep} {e : Ast.Expr}
    (he : ss = pre ++ .store path e :: post) : False := by
  obtain ⟨_, _, _, _, h, -⟩ := hz (.store path e) (by simp [he])
  cases h

/-- **Zero steps on an all-zero object** leave it all zero. -/
theorem exec_zeroSteps {a stk} {b : BlockId} {blk : Block} {ty : QualType} {n : Nat} {m : Mem}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (hn : n ≤ blk.size) :
    ∀ {ss : List InitStep} {k : Cont}, (∀ s ∈ ss, ZeroStepOK L a ty n s) →
      Exec L E log Q (.stmt .null k a stk (zeroMem m b n)) →
      Exec L E log Q (.stmt .null (.initRest b ty ss k) a stk (zeroMem m b n))
  | [], k, _, h => Exec.det .initNil (by intro l st hs; cases hs <;> simp_all) h
  | s :: ss, k, hz, h => by
    obtain ⟨path, off, sty, kz, rfl, hsub, hvol, hsz, hle, hbf⟩ := hz s (by simp)
    have hz' : ∀ s ∈ ss, ZeroStepOK L a ty n s := fun s hs => hz s (by simp [hs])
    have hsv : sty.quals.volatile = false := by
      cases sty with
      | mk t q an =>
        unfold hasVolatile at hvol
        simp only [Bool.or_eq_false_iff] at hvol
        exact hvol.1
    have hb' := zeroMem_blocks_self (n := n) hb
    have hle' : off + kz ≤ (Mem.setBytes blk 0 (zeroBytes n)).size := by simp [Mem.setBytes]; omega
    refine Exec.det (.initZero hsub hvol hsz hb' (by simpa [Mem.setBytes] using hal) hle') ?_ ?_
    · intro l st hs
      cases hs with
      | initZero hsub' _ hsz' hb₂ =>
        rw [hsub] at hsub'; cases hsub'
        rw [hb'] at hb₂; cases hb₂
        rw [hsz] at hsz'; cases hsz'
        exact ⟨rfl, rfl⟩
      | initZeroVol hsub' hv' => rw [hsub] at hsub'; cases hsub'; simp [hsv] at hv'
      | initZeroVolUB hsub' hv' => rw [hsub] at hsub'; cases hsub'; simp [hsv] at hv'
      | initZeroSplit hsub' _ hv' => rw [hsub] at hsub'; cases hsub'; simp [hvol] at hv'
      | initZeroBF hbf' => rw [hbf] at hbf'; cases hbf'
      | initZeroBFUB hbf' => rw [hbf] at hbf'; cases hbf'
      | initEarly heq => exact absurd heq (fun heq => not_store_of_zeros hz heq)
    · have hz0 : (zeroMem m b n).update b (Mem.setBytes (Mem.setBytes blk 0 (zeroBytes n)) off (zeroBytes kz)) =
          zeroMem m b n := by
        have := setMem_zeroMem (m := m) (b := b) hle
        unfold setMem at this
        rw [hb'] at this
        exact this
      rw [hz0]
      exact exec_zeroSteps hb hal hn hz' h

theorem not_store_of_zeroSlots {L : Linked} {a : Act} {ty : QualType} {n : Nat} {ss : List InitStep}
    (hz : ∀ s ∈ ss, ZeroStepOK L a ty n s) {pre post : List InitSlot} {path : Array SubobjectStep} {e : Ast.Expr}
    (he : ss.map .step = pre ++ .step (.store path e) :: post) : False := by
  have hm : InitSlot.step (.store path e) ∈ ss.map InitSlot.step := by simp [he]
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hm
  cases hxe
  obtain ⟨_, _, _, _, h, -⟩ := hz _ hx
  cases h

theorem not_store_of_heldZeroSlots {L : Linked} {a : Act} {ty : QualType} {n : Nat} {ss : List InitStep}
    (hz : ∀ s ∈ ss, ZeroStepOK L a ty n s) {h₀ : InitSlot} (hh : ∀ p e, h₀ ≠ .step (.store p e))
    {pre post : List InitSlot} {path : Array SubobjectStep} {e : Ast.Expr}
    (he : h₀ :: ss.map .step = pre ++ .step (.store path e) :: post) : False := by
  have hm : InitSlot.step (.store path e) ∈ h₀ :: ss.map InitSlot.step := by rw [he]; simp
  rcases List.mem_cons.mp hm with h | hm
  · exact hh _ _ h.symm
  · obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hm
    cases hxe
    obtain ⟨_, _, _, _, h, -⟩ := hz _ hx
    cases h

/-- **Zero steps as initialisation slots** (after a store evaluated
early) on an all-zero object leave it all zero. -/
theorem exec_zeroSlots {a stk} {b : BlockId} {blk : Block} {ty : QualType} {n : Nat} {m : Mem}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (hn : n ≤ blk.size) :
    ∀ {ss : List InitStep} {k : Cont}, (∀ s ∈ ss, ZeroStepOK L a ty n s) →
      Exec L E log Q (.stmt .null k a stk (zeroMem m b n)) →
      Exec L E log Q (.stmt .null (.initSlots b ty (ss.map .step) k) a stk (zeroMem m b n))
  | [], k, _, h => Exec.det .initSlotsNil (by intro l st hs; cases hs <;> simp_all) h
  | s :: ss, k, hz, h => by
    have hz' : ∀ s ∈ ss, ZeroStepOK L a ty n s := fun s hs => hz s (by simp [hs])
    have hrest := exec_zeroSlots hb hal hn hz' h
    simp only [List.map_cons]
    generalize hsl : ss.map InitSlot.step = sl at hrest
    refine Exec.det .initSlotsStep ?_ ?_
    · intro l st hs
      cases hs with
      | initSlotsStep => exact ⟨rfl, rfl⟩
      | initSlotsEarly heq =>
        rw [← hsl] at heq
        exact (not_store_of_zeroSlots (ss := s :: ss) hz (by simpa using heq)).elim
      | initSlotsSplit hsub' _ hv' =>
        obtain ⟨path, off, sty, kz, he, hsub, hvol, -⟩ := hz _ List.mem_cons_self
        cases he
        rw [hsub] at hsub'; cases hsub'; simp [hvol] at hv'
    · exact exec_zeroSteps hb hal hn (ss := [s]) (fun s' hs' => hz s' (by simp at hs'; simp [hs'])) hrest

theorem notAsm_initHold {b ty pre path e post} : NotAsm (.initHold b ty pre path e post) := by
  intro _ _ _ _ _ h; cases h

/-- **A declaration `T x = {0};` of a local structure, union or array of
them** (`holdsComp`; not an array of scalars): steps a store of `0` into
a non-bit-field subobject satisfying `intTy` with an `.int` access
chunk (the first scalar) and zero steps (`ZeroStepOK`) for the rest, in
a live block of at least `n` bytes whose bytes at the first scalar are a
nonvolatile, aligned read (`ReadOK`: no volatile range in the block, so
not `volatile struct S { int n; } s = {0};`, C17 6.7.3p7). Every execution leaves the object's `n` bytes zero
(`zeroMem`), padding included by `Step.initAgg`'s zero prefill (zero
bits for an implicitly initialized subaggregate's padding, C17 6.7.9p10,
p21, and the model's choice for the explicitly initialized object's
padding, which 6.2.6.1p6 leaves unspecified, and for bytes belonging only
to a union's members other than the one initialized, which 6.2.6.1p7
leaves unspecified), on the in-turn path (`Step.initStore`, then
`Step.initV`) and, whenever its premises hold (at least two remaining
steps), the held-value path (`Step.initEarly`). (Sketch; the definition is normative.) -/
theorem exec_initZeroAgg {x : String} {steps : Array InitStep} {path : Array SubobjectStep} {e : Ast.Expr}
    {zs : List InitStep} {k : Cont} {a : Act} {stk : List Frame} {m : Mem} {b : BlockId} {lv : LocalVar}
    {n : Nat} {blk : Block} {off : Nat} {sty : QualType} {kk : Nat} {sg : Bool} {al : Nat}
    (hb : a.locals x = some b) (hlv : a.localVar x = some lv) (hcomp : holdsComp lv.type.ty = true)
    (hsteps : steps.toList = .store path e :: zs) (hw : wholeInit steps = false)
    (hn : objSize L.target (L.comps a.unit) lv.type.ty = some n) (hblk : m.blocks b = some blk)
    (hal : blk.alive = true) (hsz : n ≤ blk.size)
    (hsub : subobject L.target (L.comps a.unit) lv.type path.toList = some (off, sty))
    (hbf : bfSubobject L.target (L.comps a.unit) lv.type path.toList = none) (hint : intTy sty = true)
    (hacc : accessOf L.target sty = some (.int kk sg, al)) (hok : ReadOK blk off kk al) (hkn : off + kk ≤ n)
    (hv : pureVal ⟨L, a⟩ (zeroMem m b n) e = some 0) (hz : ∀ s ∈ zs, ZeroStepOK L a lv.type n s)
    (h : Exec L E log Q (.stmt .null k a stk (zeroMem m b n))) :
    Exec L E log Q (.stmt (.init x steps) k a stk m) := by
  obtain ⟨ik, htk, -, hsv⟩ := intTy_ty hint
  have hscomp : holdsComp sty.ty = false := by simp [htk, holdsComp]
  have hnc : ∀ c, sty.ty = .composite c → volAbove (L.comps a.unit) lv.type path.toList = false := by
    intro c hc; rw [htk] at hc; cases hc
  have hzm : m.update b (Mem.setBytes blk 0 (List.replicate n (.int 0))) = zeroMem m b n := by
    show _ = setMem m b 0 (zeroBytes n)
    simp only [setMem, hblk]
  have hra : ReadAt (zeroMem m b n) b off kk al :=
    ⟨_, zeroMem_blocks_self hblk, by simpa [ReadOK, Block.isObject, Mem.setBytes, blockVolFree] using hok⟩
  have hstore : setMem (zeroMem m b n) b off ((bytesOfInt kk 0).map VerifiedCC.Spike.AByte.int) = zeroMem m b n := by
    rw [bytesOfInt_zero]; exact setMem_zeroMem hkn
  -- The store's value, then its initialisation, then `rest`.
  have hval : ∀ (c' : Cont), (Exec L E log Q (.stmt .null c' a stk (zeroMem m b n))) →
      Exec L E log Q (.expr (.src e) (.init b off sty) c' a stk (zeroMem m b n)) := by
    intro c' hc'
    refine (exec_pure notAsm_init (by simp [hv])).bind ?_
    rintro _ ⟨v', fp, hv', -, rfl⟩
    rw [hv] at hv'; cases hv'
    exact exec_initValIntAt hscomp hacc hsv hra (by rw [hstore]; exact hc')
  refine Exec.det (.initAgg hb hlv hcomp hw hn hblk hal hsz) ?_ ?_
  · intro l st hs
    cases hs with
    | initS hb' hlv' hc' =>
      rw [hlv] at hlv'; cases hlv'; simp [hcomp, hw] at hc'
    | initAgg hb' hlv' _ _ hn' hblk' =>
      rw [hb] at hb'; cases hb'; rw [hlv] at hlv'; cases hlv'; rw [hn] at hn'; cases hn'
      rw [hblk] at hblk'; cases hblk'; exact ⟨rfl, rfl⟩
    | initIndet => simp at hsteps
  rw [hzm, hsteps]
  refine .step ⟨_, .initStore hsub hnc⟩ (by intro l st hs; cases hs <;> rfl) ?_
  intro st hs
  cases hs with
  | initStore hsub' =>
    rw [hsub] at hsub'; cases hsub'
    exact hval _ (exec_zeroSteps hblk hal hsz hz h)
  | initStoreBF hbf' => rw [hbf] at hbf'; cases hbf'
  | initEarly heq =>
    rename_i s₁ rest pre path' e' post _ _ _
    cases pre with
    | cons p₀ pre =>
      simp only [List.cons_append] at heq
      exact (not_store_of_zeros hz (List.cons.inj heq).2).elim
    | nil =>
      simp only [List.nil_append, List.cons.injEq, InitStep.store.injEq] at heq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      refine (exec_pure notAsm_initHold (by simp [hv])).bind ?_
      rintro _ ⟨v', fp, hv', -, rfl⟩
      rw [hv] at hv'; cases hv'
      refine Exec.det .initHoldV ?_ ?_
      · intro l st hs
        cases hs
        all_goals first | (exact ⟨rfl, rfl⟩) | (exfalso; val_generic)
      simp only [List.map_nil, List.nil_append]
      refine Exec.det (.initSlotsHeld hsub hnc) ?_ ?_
      · intro l st hs
        cases hs with
        | initSlotsHeld hsub' => rw [hsub] at hsub'; cases hsub'; exact ⟨rfl, rfl⟩
        | initSlotsHeldBF hbf' => rw [hbf] at hbf'; cases hbf'
        | initSlotsEarly heq => exact (not_store_of_heldZeroSlots hz (by intro _ _ h; cases h) heq).elim
      exact exec_initValIntAt hscomp hacc hsv hra (by rw [hstore]; exact exec_zeroSlots hblk hal hsz hz h)

end

end VerifiedCC.Logic
