/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AllocStatic
import TrackerTheorems.VCG.HeapAssignPtr
import TrackerTheorems.VCG.HeapIte
import TrackerTheorems.VCG.CondOp
import TrackerTheorems.VCG.CallAsgL
import TrackerTheorems.VCG.LibcStmt
import VerifiedCCLogic.SubVals

/-!
# Two allocator tests joined by `||`, the second through the first's block

nauty.c:576–579 (`firstpathnode0`) and 736–739 (`othernode0`):

    if ((x = (T *)malloc(n₁)) == NULL || (x->f = (U *)malloc(n₂)) == NULL) t else e

`x` a local pointer slot of the frame, `f` a pointer member of the
structure `x` points to.

* `arrowE`: `x->f` as the frontend gives it; `AsgHL.arrow`: it is a target
  read through the one cell of `x`'s slot (`HCell`), holding the pointer
  the first `malloc` returned; `valsAgree_arrow`: its values depend only
  on that slot and the block it points to.
* `reach_vcg_iteAllocNullOr`: the `if` statement over the heap mode's
  frame. `||` (`reach_orG`) evaluates the first test
  (`OpReach.allocNull`, no cell), then, the first's store made, the
  second (`OpReach.allocNull` through the cell, its hub the memory after
  the first test). A successful return of `malloc` under its contract
  (the memory-enough premises of the calls) is a non-null pointer, so with
  both sizes nonzero both tests are false (`NullFacts`), and every
  execution in which both calls return so takes the `else` branch (a run
  may also wait in the environment at either call): the continuation gets
  both blocks (`HeapLive`, the second also `HeapBlk`), both pointers
  stored, both addresses `mallocLive` and apart from the recorded address
  of every older live block of the environment's heap of positive size,
  and the frame.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### `x->f` -/

/-- `x->f`: member `j` of `c` through the local pointer `x`, read. -/
abbrev arrowE (x : String) (tx dt tm : QualType) (lr ld lm : SrcPos) (c : CompositeId) (j : Nat) : Ast.Expr :=
  .mk (.member (.mk (.deref (.mk (.conv .lvalue (.mk (.var (.local x)) tx .lvalue lr) false false []) tx .rvalue lr)
    false) dt .lvalue ld) c j) tm .lvalue lm

section
variable {L : Linked} {A : Act} {m m' : Mem} {x : String} {tx dt tm : QualType} {lr ld lm : SrcPos}
  {c : CompositeId} {j : Nat}

theorem volFree_arrow : volFree ⟨L, A⟩ (arrowE x tx dt tm lr ld lm c j) = true := by
  simp [volFree, namedObj, ptrObj]

theorem HFrag.arrow : HFrag (arrowE x tx dt tm lr ld lm c j) := .member (.deref (.conv (.inl rfl) .var))

/-- **`x->f` is a target read through `x`'s cell** (`AsgHL`): `x` a local pointer whose slot
`sb` holds `q`, which points to the start of block `b`; the member at offset `mb.offset` of `b`.
This lemma only needs the offset within the structure's `sz` bytes (`mb.offset ≤ sz`); the
pointer-sized slot at that offset (`mb.offset + 8 ≤ sz`, inside the allocation) is the caller's
(`reach_vcg_iteAllocNullOr`'s `hmo`, with `HeapLive.slotAt`). -/
theorem AsgHL.arrow {sb b : BlockId} {q : Ptr} {mb : Member} {sz : Nat}
    (hb : A.locals x = some sb) (hdv : declVol ⟨L, A⟩ (.local x) = false) (hlo : LayOK L A tx .ptr)
    (hsl : SlotAt m sb 0 8 8) (hcs : HCells m [⟨sb, 0, q, b, 0⟩])
    (hmb : memberOf (L.comps A.unit) c j = some mb) (hsz : compSize (L.comps A.unit) c = some sz)
    (hmo : mb.offset ≤ sz)
    (hbk : ∀ blk, m.blocks b = some blk → blk.alive = true ∧ blk.isObject = true ∧ sz ≤ blk.size)
    (hmt : accessOf L.target (L.enums A.unit) tm = some (.ptr, 8)) (hs : SlotAt m b mb.offset 8 8) :
    AsgHL ⟨L, A⟩ m [⟨sb, 0, q, b, 0⟩] (arrowE x tx dt tm lr ld lm c j) b mb.offset .ptr 8 := by
  refine ⟨HFrag.arrow, ⟨.blk b mb.offset .whole, ?_, rfl⟩, volFree_arrow, hmt, by simpa [Chunk.size] using hs, hcs⟩
  have hrd : ptrCellAt (hview m [⟨sb, 0, q, b, 0⟩]) sb 0 8 = some (.blk b 0 .whole) :=
    ptrCellAt_storePtrMem hsl.readAt _
  obtain ⟨blk, hbb, -⟩ := hs
  obtain ⟨hal, hob, hle⟩ := hbk blk hbb
  have hvb : (hview m [⟨sb, 0, q, b, 0⟩]).blocks b = some (wblk [⟨sb, 0, q, b, 0⟩] b blk) := by
    rw [hview_blocks, hbb]; rfl
  have hadd : (addPtr (hview m [⟨sb, 0, q, b, 0⟩]) (.blk b 0 .whole) sz).isSome := by
    simp only [Block.isObject] at hob
    simp [addPtr, hvb, wblk, hal, hob, hle, Block.isObject]
  simp [locVal, VerifiedCC.Logic.ptrVal, readPtr, hlo.1, hdv, refBlock, hb, hlo.2, hrd, memberPtr, hmb, hsz, hmo,
    hadd]

/-- **`x->f` has the same values in two memories** whose blocks agree on `x`'s slot `sb` and
the block `b` it points to. -/
theorem valsAgree_arrow {sb b : BlockId} (hb : A.locals x = some sb) (hdv : declVol ⟨L, A⟩ (.local x) = false)
    (hlo : LayOK L A tx .ptr) (hrd : ptrCellAt m sb 0 8 = some (.blk b 0 .whole))
    (hsb : m'.blocks sb = m.blocks sb) (hbb : m'.blocks b = m.blocks b) :
    AllSub (ValsAgree ⟨L, A⟩ m' m) (arrowE x tx dt tm lr ld lm c j) := by
  have hrd' : ptrCellAt m' sb 0 8 = some (.blk b 0 .whole) := by rw [ptrCellAt_eqB hsb]; exact hrd
  have ha : ∀ k, addPtr m' (.blk b 0 .whole) k = addPtr m (.blk b 0 .whole) k := fun k => by
    simp only [addPtr, hbb]
  refine allSub_member ?_ (allSub_deref ?_ (allSub_conv ?_ (allSub_var ?_)))
  · refine ⟨by simp [pureVal], by simp [VerifiedCC.Logic.ptrVal], ?_⟩
    simp [locVal, VerifiedCC.Logic.ptrVal, readPtr, refBlock, hb, hdv, hlo.1, hlo.2, hrd, hrd', memberPtr, ha]
  · refine ⟨by simp [pureVal], by simp [VerifiedCC.Logic.ptrVal], ?_⟩
    simp [locVal, VerifiedCC.Logic.ptrVal, readPtr, refBlock, hb, hdv, hlo.1, hlo.2, hrd, hrd']
  · refine ⟨?_, ?_, by simp [locVal]⟩
    · simp [pureVal, readVal, refBlock, hb, hlo.2]
    · simp [VerifiedCC.Logic.ptrVal, readPtr, refBlock, hb, hdv, hlo.1, hlo.2, hrd, hrd']
  · exact ⟨by simp [pureVal], by simp [VerifiedCC.Logic.ptrVal], by simp [locVal]⟩

end

/-! ### Memory facts -/

/-- A live block of the environment's heap has a writable, 8-aligned, pointer-sized slot at
any offset aligned to 8 with 8 bytes inside the block (its bytes may all be `.undef`). -/
theorem HeapLive.slotAt {M : Mem} {b : BlockId} {n p off : Nat} (h : HeapLive M b n p) (hn : off + 8 ≤ n)
    (ho : 8 ∣ off) (hp : 8 ∣ p) : SlotAt M b off 8 8 := by
  obtain ⟨blk, hb, hal, hsz, hk, ho', ha, he, hsh, hty⟩ := h
  refine ⟨blk, hb, ⟨by omega, hal, by simp [Block.isObject, hk], by omega, .inr ⟨p, ha, hp⟩, ho, by omega, ?_⟩, ?_⟩
  · simp [blockVolFree, hty, tyVolFree]
  · simp [Block.WritableBytes, Block.WritableAt, Block.isWritable, Block.ConstAt, hk, hty]

theorem HeapLive.of_blocks {M M' : Mem} {b : BlockId} {n p : Nat} (h : HeapLive M b n p)
    (hb : M'.blocks b = M.blocks b) : HeapLive M' b n p := by
  obtain ⟨blk, hb', rest⟩ := h; exact ⟨blk, hb.trans hb', rest⟩

theorem HeapLive.heapBlock {M : Mem} {b : BlockId} {n p : Nat} (h : HeapLive M b n p) : HeapBlock M b := by
  obtain ⟨blk, hb, -, -, -, ho, -, he, hsh, -⟩ := h; exact ⟨blk, hb, ho, hsh, he⟩

/-- A byte write keeps each block's liveness, size, object status (`isObject`), exposure,
sharing and owner. -/
theorem setMem_blk {m : Mem} {b x : BlockId} {off : Nat} {bs : List AByte} {blk' : Block}
    (h : (VerifiedCC.Logic.setMem m b off bs).blocks x = some blk') :
    ∃ blk, m.blocks x = some blk ∧ blk'.alive = blk.alive ∧ blk'.size = blk.size ∧ blk'.isObject = blk.isObject ∧
      blk'.exposed = blk.exposed ∧ blk'.shared = blk.shared ∧ blk'.owner = blk.owner := by
  by_cases e : x = b
  · subst e
    cases hb : m.blocks x with
    | none => simp [VerifiedCC.Logic.setMem, hb] at h
    | some blk =>
      rw [setMem_blocks_self hb] at h; cases h
      exact ⟨blk, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [setMem_blocks_ne e] at h; exact ⟨_, h, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem NoEmptyExposed.setMem {M : Mem} (h : NoEmptyExposed M) (b : BlockId) (off : Nat) (bs : List AByte) :
    NoEmptyExposed (VerifiedCC.Logic.setMem M b off bs) := by
  intro x blk' hx hal ho he
  obtain ⟨blk, hb, e1, e2, e3, e4, -⟩ := setMem_blk hx
  rw [e2]; exact h x blk hb (e1 ▸ hal) (e3 ▸ ho) (e4 ▸ he)

/-- The fields of the memory after `malloc` the call leaves as they were, and those it moves. -/
theorem mallocMem_fields (M : Mem) (h : Nat) (c : ExtCall) (n p : Nat) :
    (mallocMem M h c n p).ambChoice = M.ambChoice ∧ (mallocMem M h c n p).ambRep = M.ambRep ∧
    (mallocMem M h c n p).ambNext = M.ambNext + 1 ∧ (mallocMem M h c n p).next = M.next + 1 ∧
    (mallocMem M h c n p).constraints = M.constraints := by
  simp [mallocMem, envAlloc, Mem.alloc, Mem.update, Mem.recordExt, Mem.pushView, Mem.popView, Mem.bumpAmb]

/-- **An identifier not yet issued keeps no choice** through the commits of the cells' classes,
each issued (`AmbFresh.rep`). -/
theorem HInv.choiceOf_fresh {m₀ m : Mem} {E : List HCell} (h : HInv m₀ E m) (hok : MemOK m₀)
    (hE : ∀ c ∈ E, ∀ b₁ b₂ i s, c.q = .amb b₁ b₂ i s → i < m₀.ambNext) {k : Nat} (hk : m₀.ambNext ≤ k) :
    m.choiceOf k = m₀.choiceOf k := by
  rcases h.choices k with e | ⟨c, hc, b₁, b₂, i, s, hq, hr⟩
  · exact e
  · have hi := hE c hc b₁ b₂ i s hq
    exact absurd hr.symm (hok.ambFresh.rep k hk i (by omega))

theorem setMem_aliveB (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) (x : BlockId) :
    (VerifiedCC.Logic.setMem m b off bs).aliveB x = m.aliveB x := by
  cases h : (VerifiedCC.Logic.setMem m b off bs).blocks x with
  | none =>
    have : m.blocks x = none := by
      by_cases e : x = b
      · subst e; cases hb : m.blocks x with
        | none => rfl
        | some blk => rw [setMem_blocks_self hb] at h; cases h
      · rw [setMem_blocks_ne e] at h; exact h
    simp [Mem.aliveB, h, this]
  | some blk' =>
    obtain ⟨blk, hb, e1, -⟩ := setMem_blk h
    simp [Mem.aliveB, h, hb, e1]

theorem setMem_blockSize (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) (x : BlockId) :
    (VerifiedCC.Logic.setMem m b off bs).blockSize x = m.blockSize x := by
  cases h : (VerifiedCC.Logic.setMem m b off bs).blocks x with
  | none =>
    have : m.blocks x = none := by
      by_cases e : x = b
      · subst e; cases hb : m.blocks x with
        | none => rfl
        | some blk => rw [setMem_blocks_self hb] at h; cases h
      · rw [setMem_blocks_ne e] at h; exact h
    simp [Mem.blockSize, h, this]
  | some blk' =>
    obtain ⟨blk, hb, -, e2, -⟩ := setMem_blk h
    simp [Mem.blockSize, h, hb, e2]

/-- **A pointer stays one to its block** through a byte write and added constraints. -/
theorem PtrTo.setMem_addCons {m : Mem} {q : Ptr} {b : BlockId} {off : Nat} (h : PtrTo m q b off) (x : BlockId)
    (o : Nat) (bs : List AByte) (cs : List PlaceCon) :
    PtrTo (addCons (VerifiedCC.Logic.setMem m x o bs) cs) q b off := by
  have ha : ∀ y, (addCons (VerifiedCC.Logic.setMem m x o bs) cs).aliveB y = m.aliveB y :=
    fun y => setMem_aliveB m x o bs y
  have hs : ∀ y, (addCons (VerifiedCC.Logic.setMem m x o bs) cs).blockSize y = m.blockSize y :=
    fun y => setMem_blockSize m x o bs y
  have hc : ∀ i, (addCons (VerifiedCC.Logic.setMem m x o bs) cs).choiceOf i = m.choiceOf i :=
    fun i => setMem_choiceOf m x o bs i
  exact h.mono (fun _ _ i _ _ => hc i) (fun h' => (ha b).trans h') (hs b)
    (fun b₁ b₂ _ _ _ => ⟨fun h' => (ha b₁).trans h', fun h' => (ha b₂).trans h'⟩)

/-! ### The second test -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {A : Act}

/-- **`(x->f = (T *)malloc(n)) == NULL` is an operand**, from the memory `M₁` (`OpReach.allocNull`
through `x`'s cell): `x`'s slot `sb` holds `q₁`, which points to the start of the live heap block
`bh`, `f` within it. The call's premises (`hc`, `hIr`) at each memory of the run from `M₁`. -/
theorem OpReach.allocNullArrow {S₂ : ANS} {m₁ M₁ : Mem} {S' : List Scope} {log₁ : List Event} {x : String}
    {tx dt tm : QualType} {lr ld lm : SrcPos} {c : CompositeId} {j : Nat} {mb : Member} {sz : Nat}
    {sb bh : BlockId} {q₁ : Ptr} {n₁ p₁ : Nat} {n₂ : BitVec 64} {tv₂ : QualType} {vs₂ : List Val} {bg : BlockId}
    (hIK : IKeep I K) (hE : E.contract "malloc" = Libc.malloc) (hlhs : S₂.lhs = arrowE x tx dt tm lr ld lm c j)
    (hF₁ : FrB true L m₁ A S' M₁) (hK₁ : ∀ b, K b → b < M₁.next)
    (hKb₁ : ∀ b blk, K b → M₁.blocks b = some blk → blk.alive = true ∧ 0 < blk.size)
    (hfa₁ : ∀ i, M₁.ambNext ≤ i → M₁.choiceOf i = none) (hz₁ : NoEmptyExposed M₁)
    (hb : A.locals x = some sb) (hdv : declVol ⟨L, A⟩ (.local x) = false) (hlo : LayOK L A tx .ptr)
    (hsl : SlotAt M₁ sb 0 8 8) (hrd : ptrCellAt M₁ sb 0 8 = some q₁) (hq : HeapPtr M₁ q₁ bh)
    (hqc : ∀ b₁ b₂ i s, q₁ = .amb b₁ b₂ i s → b₁ < M₁.next ∧ b₂ < M₁.next ∧ i < M₁.ambNext)
    (hhl : HeapLive M₁ bh n₁ p₁) (hp₁ : 8 ∣ p₁)
    (hmb : memberOf (L.comps A.unit) c j = some mb) (hcs : compSize (L.comps A.unit) c = some sz)
    (hmo : mb.offset + 8 ≤ sz) (hma : mb.offset % 8 = 0) (hsn : sz ≤ n₁)
    (hmt : LayOK L A tm .ptr) (hmv : tm.quals.volatile = false) (hkx : ¬ K bh)
    (hc : ∀ M₂, HInv M₁ [⟨sb, 0, q₁, bh, 0⟩] M₂ →
      ExtOK L E A "malloc" S₂.fty bg S₂.es vs₂ M₂ ∧ FnG ⟨L, A⟩ M₂ bg S₂.f (.src S₂.f) ∧
      argVals ⟨L, A⟩ M₂ S₂.es.toList = some vs₂ ∧ AllSub (ValsAgree ⟨L, A⟩ M₂ M₁) S₂.f ∧
      (∀ e₀ ∈ S₂.es.toList, AllSub (ValsAgree ⟨L, A⟩ M₂ M₁) e₀) ∧
      ∀ abis, ToAbiList L.target (L.comps A.unit) (L.enums A.unit) M₂ ((argTys S₂.es).zip vs₂) M₂ abis →
        abis = [.mk 64 n₂])
    (hn₂ : n₂ ≠ 0) (hrt₂ : S₂.fty.ret.ty.nonAtomic = .pointer tv₂) (hvd₂ : fromVoidPtr (.pointer tv₂) = true)
    (hvg₂ : fromVoidPtr S₂.tyg.ty = true) (htC₂ : ∃ t, S₂.tC.ty = .pointer t) (hN₂ : NullE S₂.N)
    (hIc : ∀ st sp, I (st, log₁) → I (st, log₁ ++ [.extCall "malloc" [.mk 64 n₂] sp]))
    (hIr : ∀ M₂ st sp hh p, HInv M₁ [⟨sb, 0, q₁, bh, 0⟩] M₂ → MallocAddr n₂ p →
      (n₂ ≠ 0 → MallocPlaced (E.area (log₁ ++ [.extCall "malloc" [.mk 64 n₂] sp]))
        (callMem L A M₂ "malloc" hh S₂.fty S₂.es vs₂) n₂.toNat p.toNat) →
      I (st, log₁) → I (st, log₁ ++ mallocEvs n₂ p sp))
    (hW : ∀ c', MallocW c' → W c') :
    OpReach L E I W Q A S₂.E (fun M log => M = M₁ ∧ log = log₁)
      (ANOut L E K A S₂ M₁ log₁ [⟨sb, 0, q₁, bh, 0⟩] n₂ vs₂ bh mb.offset) := by
  have hok₁ := hF₁.base.ok
  have hsb₁ : sb < M₁.next := by
    obtain ⟨blk, hb', -⟩ := hsl
    rcases Nat.lt_or_ge sb M₁.next with h' | h'
    · exact h'
    · rw [hok₁.fresh sb h'] at hb'; cases hb'
  have hbh₁ : bh < M₁.next := by
    obtain ⟨blk, hb', -⟩ := hhl
    rcases Nat.lt_or_ge bh M₁.next with h' | h'
    · exact h'
    · rw [hok₁.fresh bh h'] at hb'; cases hb'
  have hn₁ : 0 < n₁ := by omega
  have hcells : HCells M₁ [⟨sb, 0, q₁, bh, 0⟩] := by
    intro c' hc'
    simp only [List.mem_singleton] at hc'; subst hc'
    obtain ⟨blk, hb', hal, hsz, -⟩ := hhl
    exact ⟨hrd, hq, by simp [Mem.aliveB, hb', hal], by simp [Mem.blockSize, hb', hsz]; omega⟩
  have hbk : ∀ {M' : Mem}, HeapLive M' bh n₁ p₁ →
      ∀ blk, M'.blocks bh = some blk → blk.alive = true ∧ blk.isObject = true ∧ sz ≤ blk.size := by
    rintro M' ⟨blk', hb', hal, hsz, hk, -⟩ blk hb''
    rw [hb'] at hb''; cases hb''
    exact ⟨hal, by simp [Block.isObject, hk], by omega⟩
  have hma' : 8 ∣ mb.offset := Nat.dvd_of_mod_eq_zero hma
  have hmo' : mb.offset ≤ sz := by omega
  have hmn : mb.offset + 8 ≤ n₁ := by omega
  have hlv₁ : AsgHL ⟨L, A⟩ M₁ [⟨sb, 0, q₁, bh, 0⟩] S₂.lhs bh mb.offset .ptr 8 := by
    rw [hlhs]
    exact AsgHL.arrow hb hdv hlo hsl hcells hmb hcs hmo' (hbk hhl) hmt.2
      (hhl.slotAt hmn hma' hp₁)
  have hty : S₂.lhs.ty.quals.volatile = false ∧ ∃ t, S₂.lhs.ty.ty = .pointer t := by
    rw [hlhs]; obtain ⟨q, hq', -⟩ := ptrTy_ty hmt.1; exact ⟨hmv, q, hq'⟩
  refine OpReach.allocNull (al := 8) hIK hE (fun M₂ hm => (hc M₂ hm.hInv).1) hrt₂ hvd₂ hvg₂ htC₂
    (fun M₂ hm => (hc M₂ hm.hInv).2.2.2.2.2) hn₂ (fun M₂ hm => ?_) (fun M₂ hm => ?_)
    (fun M₂ hm b blk hb' => hz₁ b blk (hm.hInv.blocks ▸ hb')) hK₁
    (fun M₂ hm b blk hb' => hKb₁ b blk hb' ∘ fun h => hm.hInv.blocks ▸ h) hIc
    (fun M₂ st sp hh p hm => hIr M₂ st sp hh p hm.hInv) hW (fun M₂ hm => (hc M₂ hm.hInv).2.1)
    (fun M₂ hm => (hc M₂ hm.hInv).2.2.1) (fun M₂ hm => (hc M₂ hm.hInv).2.2.2.1)
    (fun M₂ hm => (hc M₂ hm.hInv).2.2.2.2.1) hlv₁ hty hkx hN₂ ?_
  · obtain ⟨m', hF₂, -⟩ := hF₁.heapInv hm.hInv
    exact hF₂.base.ok
  · have hI := hm.hInv
    have hn : M₂.ambNext = M₁.ambNext := by obtain ⟨f, rfl⟩ := hI.eq; rfl
    rw [hn, hI.choiceOf_fresh hok₁ (fun c' hc' b₁ b₂ i s hq' => by
      simp only [List.mem_singleton] at hc'; subst hc'; exact (hqc _ _ _ _ hq').2.2) (Nat.le_refl _)]
    exact hfa₁ _ (Nat.le_refl _)
  · intro sp hh p q M₂ Mr hm hret hpl hokM hjn hKt
    have hI₂ := hm.hInv
    obtain ⟨m₂, hF₂, -⟩ := hF₁.heapInv hI₂
    have hF₃ := hF₂.mallocRet hret hokM
    have hret' := hret
    rcases hret with ⟨rfl, -⟩ | ⟨-, hp0, -, ⟨q', hq', hhp, hit, hqf⟩, hhb, hbo, hM⟩
    · exact absurd rfl hn₂
    cases hq'
    have hn₂' : M₂.next = M₁.next := hI₂.next
    have hblk : ∀ b, b < M₁.next → Mr.blocks b = M₁.blocks b := fun b hb' =>
      (hbo b (by rw [hn₂']; exact Nat.ne_of_lt hb')).trans (congrFun hI₂.blocks b)
    have hfl := mallocMem_fields M₂ hh ⟨A.unit, S₂.fty, argTys S₂.es, vs₂⟩ n₂.toNat p.toNat
    rw [← hM] at hfl
    obtain ⟨hch, hrep, -, -, -⟩ := hfl
    have hsbr := hblk sb hsb₁
    have hbhr := hblk bh hbh₁
    have hhlr : HeapLive Mr bh n₁ p₁ := hhl.of_blocks hbhr
    have hcellsr : HCells Mr [⟨sb, 0, q₁, bh, 0⟩] := by
      intro c' hc'
      simp only [List.mem_singleton] at hc'; subst hc'
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hI₂.cells hcells _ (List.mem_singleton.mpr rfl)
      have hbhr' : Mr.blocks bh = M₂.blocks bh := hbhr.trans (congrFun hI₂.blocks bh).symm
      refine ⟨by rw [ptrCellAt_eqB (hsbr.trans (congrFun hI₂.blocks sb).symm)]; exact h₁, ?_,
        by simp only [Mem.aliveB, hbhr'] at h₃ ⊢; exact h₃, by simp only [Mem.blockSize, hbhr'] at h₄ ⊢; exact h₄⟩
      refine h₂.mono (fun _ _ _ _ _ => by simp [Mem.choiceOf, hch, hrep]) (fun h => by
        simpa [Mem.aliveB, hbhr'] using h) (by simp [Mem.blockSize, hbhr']) (fun b₁ b₂ i s' he => ?_)
      obtain ⟨hb₁, hb₂, -⟩ := hqc b₁ b₂ i s' he
      have e₁ : Mr.blocks b₁ = M₂.blocks b₁ := (hblk b₁ hb₁).trans (congrFun hI₂.blocks b₁).symm
      have e₂ : Mr.blocks b₂ = M₂.blocks b₂ := (hblk b₂ hb₂).trans (congrFun hI₂.blocks b₂).symm
      exact ⟨fun h => by simpa [Mem.aliveB, e₁] using h, fun h => by simpa [Mem.aliveB, e₂] using h⟩
    have hlv : AsgHL ⟨L, A⟩ Mr [⟨sb, 0, q₁, bh, 0⟩] S₂.lhs bh mb.offset .ptr 8 := by
      rw [hlhs]
      exact AsgHL.arrow hb hdv hlo (by obtain ⟨blk, hb', r⟩ := hsl; exact ⟨blk, hsbr.trans hb', r⟩) hcellsr hmb hcs
        hmo' (hbk hhlr) hmt.2 (hhlr.slotAt hmn hma' hp₁)
    refine ⟨⟨hlv, hty, hN₂, hvg₂, htC₂, fun m hm' => ?_⟩, fun kxv hpe => ?_⟩
    · have hIm := hm'.hInv
      obtain ⟨m', hFm, -⟩ := hF₃.heapInv hIm
      have hhlm : HeapLive m bh n₁ p₁ := hhlr.of_blocks (congrFun hIm.blocks bh)
      have hjm : AmbJoin m (BytesAmb (ptrFrags q)) := by obtain ⟨f, rfl⟩ := hIm.eq; exact hjn
      have hst : StoreOK m bh (ptrFrags q) := StoreOK.ptr_of_placed fun b₀ hb₀ =>
        KeepsPlaced.hInv hIm b₀ (MallocRet.shareable hokM hret' b₀ hb₀)
      have hokS : MemOK (storePtrMem m bh mb.offset q) :=
        (hFm.setMem_heap hhlm.heapBlock hst mb.offset hjm).base.ok
      have hne : bh ≠ M₂.next := by rw [hn₂']; exact Nat.ne_of_lt hbh₁
      rcases hqf with rfl | ⟨b₁, hne₁, rfl⟩
      · obtain ⟨⟨blk, hb', hal, -, -, -, ha', -⟩, -⟩ := hhb
        have hb'' : m.blocks M₂.next = some blk := (congrFun hIm.blocks _).trans hb'
        have hna : ∀ x, blk.addr = some x → x ≠ 0 := by
          intro x hx h0; rw [ha'] at hx; cases hx
          exact hp0 (BitVec.eq_of_toNat_eq (by simpa using h0))
        exact ⟨NullFacts.blk hb'' hal hna, NullFacts.blk ((setMem_blocks_ne hne.symm).trans hb'') hal hna⟩
      · obtain ⟨⟨blk₂, hb₂, hal₂, -⟩, -⟩ := hhb
        have h₂ : m.isAlive M₂.next := ⟨blk₂, (congrFun hIm.blocks _).trans hb₂, hal₂⟩
        have h₁ : m.isAlive b₁ := by
          have : Mr.isAlive b₁ := by
            subst hM
            cases hit with
            | two _ hc₁ _ _ _ => obtain ⟨hb₁, hal₁, -⟩ := hc₁; exact ⟨_, hb₁, hal₁⟩
          obtain ⟨blk, hb₁, hal₁⟩ := this
          exact ⟨blk, (congrFun hIm.blocks _).trans hb₁, hal₁⟩
        exact ⟨NullFacts.amb hFm.base.ok h₁ h₂, NullFacts.amb hokS (isAlive_setMem h₁) (isAlive_setMem h₂)⟩
    · rw [hlhs] at hpe ⊢
      refine hpe.agree (valsAgree_arrow hb hdv hlo (ptrCellAt_storePtrMem hsl.readAt _) ?_ ?_)
      · show (hview Mr _).blocks sb = (hview M₁ _).blocks sb
        rw [hview_blocks, hview_blocks, hsbr]
      · show (hview Mr _).blocks bh = (hview M₁ _).blocks bh
        rw [hview_blocks, hview_blocks, hbhr]

end

/-! ### The stores of the tests -/

/-- **The test's store, made**: pending and then fired, or made before the end, the memory is
the store's with the observation added. -/
theorem obs_fired {ps : List PendStore} {m M' M₁ : Mem} {b off : Nat} {q : Ptr}
    (hps : (ps = [anSt b off q] ∧ Observed m M') ∨ (ps = [] ∧ Observed (storePtrMem m b off q) M'))
    (hpf : PendsFired ps M' M₁) : Observed (storePtrMem m b off q) M₁ := by
  rcases hps with ⟨rfl, ho⟩ | ⟨rfl, ho⟩
  · rw [anSt_fired hpf]; exact ho.setMem b off _
  · rw [hpf.nil_eq]; exact ho

/-- **At most one store pending, fired in two parts** (`reach_orG`, then the `if`): the
memory at the end is the one firing it. -/
theorem fired_split {ps psf ps' : List PendStore} {st : PendStore} {M M₁ M₂ : Mem}
    (hps : ps = [] ∨ ps = [st]) (hperm : ps.Perm (psf ++ ps')) (h₁ : PendsFired psf M M₁)
    (h₂ : PendsFired ps' M₁ M₂) : PendsFired ps M M₂ := by
  rcases hps with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := perm_nil_append hperm
    rw [h₁.nil_eq] at h₂; rw [h₂.nil_eq]; exact .nil _
  · have he : psf ++ ps' = [st] := List.perm_singleton.mp hperm.symm
    rcases psf with _ | ⟨a, _ | ⟨b, psf⟩⟩
    · simp at he; subst he; rw [h₁.nil_eq] at h₂; exact h₂
    · simp at he; obtain ⟨rfl, rfl⟩ := he; rw [h₂.nil_eq]; exact h₁
    · simp at he

/-- The stores left after firing part of at most one store are none, or that one, its memory
unchanged. -/
theorem fired_rest {ps psf ps' : List PendStore} {st : PendStore} {M M₁ : Mem}
    (hps : ps = [] ∨ ps = [st]) (hperm : ps.Perm (psf ++ ps')) (h₁ : PendsFired psf M M₁) :
    ps' = [] ∨ (ps' = ps ∧ M₁ = M) := by
  rcases hps with rfl | rfl
  · exact .inl (perm_nil_append hperm).2
  · have he : psf ++ ps' = [st] := List.perm_singleton.mp hperm.symm
    rcases psf with _ | ⟨a, _ | ⟨b, psf⟩⟩
    · simp at he; exact .inr ⟨he, h₁.nil_eq⟩
    · simp at he; exact .inl he.2
    · simp at he

/-- The stores `ANOut` leaves pending, part of them fired: the rest live and unprotected. -/
theorem ANOut.live_rest {L : Linked} {E : EnvSpec} {K : BlockId → Prop} {a : Act} {S : ANS} {m₀ : Mem}
    {log₀ : List Event} {Es : List HCell} {n : BitVec 64} {vs : List Val} {bx off : Nat} {z : Int}
    {ps psf ps' : List PendStore} {M M₁ : Mem} {log' : List Event} (hkx : ¬ K bx)
    (h : ANOut L E K a S m₀ log₀ Es n vs bx off z ps M log') (hperm : ps.Perm (psf ++ ps'))
    (h₁ : PendsFired psf M M₁) : PendsLive ps' M₁ ∧ PendsOut K ps' := by
  have hl := h.live hkx
  obtain ⟨_, _, _, _, q, _, _, _, _, _, _, _, _, _, _, _, _, _, hps⟩ := h
  have hps' : ps = [] ∨ ps = [anSt bx off q] := by
    rcases hps with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact .inr rfl
    · exact .inl rfl
  rcases fired_rest hps' hperm h₁ with rfl | ⟨rfl, rfl⟩
  · exact ⟨by simp [PendsLive], by simp [PendsOut]⟩
  · exact hl

/-! ### Block sizes kept -/

/-- **No block of `M'` newly empty**: each block of `M'` is non-empty or one of `M` with the
same liveness, size, object status (`isObject`), exposure and owner. -/
def NonEmptyKept (M M' : Mem) : Prop :=
  ∀ b blk', M'.blocks b = some blk' → 0 < blk'.size ∨ ∃ blk, M.blocks b = some blk ∧ blk'.alive = blk.alive ∧
    blk'.size = blk.size ∧ blk'.isObject = blk.isObject ∧ blk'.exposed = blk.exposed ∧ blk'.owner = blk.owner

namespace NonEmptyKept
variable {M M' M'' : Mem}

theorem of_blocks (h : M'.blocks = M.blocks) : NonEmptyKept M M' := fun b blk' hb =>
  .inr ⟨blk', by rw [← h]; exact hb, rfl, rfl, rfl, rfl, rfl⟩

theorem trans (h₁ : NonEmptyKept M M') (h₂ : NonEmptyKept M' M'') : NonEmptyKept M M'' := by
  intro b blk'' hb
  rcases h₂ b blk'' hb with h | ⟨blk', hb', a₁, s₁, o₁, e₁, w₁⟩
  · exact .inl h
  · rcases h₁ b blk' hb' with h | ⟨blk, hb₀, a₂, s₂, o₂, e₂, w₂⟩
    · exact .inl (s₁ ▸ h)
    · exact .inr ⟨blk, hb₀, a₁.trans a₂, s₁.trans s₂, o₁.trans o₂, e₁.trans e₂, w₁.trans w₂⟩

theorem setMem (M : Mem) (b : BlockId) (off : Nat) (bs : List AByte) :
    NonEmptyKept M (VerifiedCC.Logic.setMem M b off bs) := by
  intro x blk' hx
  obtain ⟨blk, hb, e1, e2, e3, e4, -, e6⟩ := setMem_blk hx
  exact .inr ⟨blk, hb, e1, e2, e3, e4, e6⟩

theorem mallocRet {hh : Nat} {c : ExtCall} {n p : BitVec 64} {v : Val} (hn : n ≠ 0)
    (h : MallocRet M hh c n p v M') : NonEmptyKept M M' := by
  rcases h with ⟨rfl, -⟩ | ⟨-, -, -, -, hhb, hbo, -⟩
  · exact absurd rfl hn
  intro b blk' hb
  by_cases e : b = M.next
  · subst e
    obtain ⟨blk₀, hb₀, -, hsz, -⟩ := hhb.1
    rw [hb₀] at hb; cases hb; rw [hsz]
    exact .inl (Nat.pos_of_ne_zero fun h0 => hn (BitVec.eq_of_toNat_eq (by simpa using h0)))
  · exact .inr ⟨blk', by rw [← hbo b e]; exact hb, rfl, rfl, rfl, rfl, rfl⟩

theorem noEmpty (h : NonEmptyKept M M') (hz : NoEmptyExposed M) : NoEmptyExposed M' := by
  intro b blk' hb hal ho he
  rcases h b blk' hb with h' | ⟨blk, hb₀, a, s, o, e, -⟩
  · exact h'
  · rw [s]; exact hz b blk hb₀ (a ▸ hal) (o ▸ ho) (e ▸ he)

theorem heapNonEmpty (h : NonEmptyKept M M') (hz : HeapNonEmpty M) : HeapNonEmpty M' := by
  intro b blk' hb hal ho
  rcases h b blk' hb with h' | ⟨blk, hb₀, a, s, -, -, w⟩
  · exact h'
  · rw [s]; exact hz b blk hb₀ (a ▸ hal) (w ▸ ho)

end NonEmptyKept

/-! ### After the first test -/

/-- `FrB.observed`, naming the constraints added. -/
theorem FrB.observed' {heap : Bool} {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M M' : Mem}
    (hF : FrB heap L m₀ A S M) (ho : Observed M M') :
    ∃ cs, M' = addCons M cs ∧ FrB heap L (addCons m₀ cs) A S M' := by
  obtain ⟨cs, rfl, hcs⟩ := ho
  refine ⟨cs, rfl, ⟨⟨hF.base.ok.observed ⟨cs, rfl, hcs⟩, hF.base.chain.addCons cs, fun s hs => ?_, hF.base.live,
    hF.base.nodup⟩, hF.within⟩⟩
  have h := hF.base.slots s hs
  exact ⟨h.loc, h.vol, h.val.of_blocks rfl⟩

section
variable {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- **The memory after the first test, its store made** (`M₁`): the frame, with `x` holding the
returned `q`, its entry memory with the observation's constraints; the new block `M.next`,
`q` pointing to it; every other block but `x`'s as in `M`; the choices as in `M`. -/
theorem afterFirst (hF : FrB true L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s)
    (hlay : s.lay = .ptr) {hh : Nat} {c : ExtCall} {n p : BitVec 64} {q : Ptr} {Mr M₁ : Mem} (hn : n ≠ 0)
    (hret : MallocRet M hh c n p (.ptr q) Mr) (hokr : MemOK Mr) (hjn : AmbJoin Mr (BytesAmb (ptrFrags q)))
    (hobs : Observed (storePtrMem Mr s.b 0 q) M₁) :
    (∃ cs, M₁ = addCons (storePtrMem Mr s.b 0 q) cs ∧ FrB true L (addCons m₀ cs) A (upd S x (.ptr q)) M₁) ∧
    Mr = mallocMem M hh c n.toNat p.toNat ∧ s.b < M.next ∧
    M₁.next = M.next + 1 ∧ M₁.ambNext = M.ambNext + 1 ∧ M₁.ambRep = M.ambRep ∧
    (∀ b, b ≠ M.next → b ≠ s.b → M₁.blocks b = M.blocks b) ∧ (∀ i, M₁.choiceOf i = M.choiceOf i) ∧
    SlotAt M₁ s.b 0 8 8 ∧ ptrCellAt M₁ s.b 0 8 = some q ∧
    HeapPtr M₁ q M.next ∧ HeapBlk M₁ M.next n.toNat p.toNat ∧ M₁.blocks M.next = Mr.blocks M.next ∧
    p ≠ 0 ∧ p.toNat % 16 = 0 ∧
    (q = .blk M.next 0 .whole ∨ ∃ b₁, b₁ ≠ M.next ∧ b₁ < M.next ∧ q = .amb b₁ M.next M.ambNext .whole) ∧
    NonEmptyKept M M₁ := by
  obtain ⟨hs, hx⟩ := lookL_mem hl
  have hOK := hF.base.slots s hs
  have hsl : SlotAt M s.b 0 8 8 := by have := hOK.val; rw [hlay] at this; exact this.slotAt
  have hok := hF.base.ok
  have hsbM : s.b < M.next := by
    obtain ⟨blk, hb', -⟩ := hsl
    rcases Nat.lt_or_ge s.b M.next with h' | h'
    · exact h'
    · rw [hok.fresh s.b h'] at hb'; cases hb'
  have hF₁ := (hF.mallocRet hret hokr).storePtr hl hlay q hjn
  obtain ⟨cs, rfl, hcs⟩ := hF₁.observed' hobs
  have hret₀ := hret
  rcases hret with ⟨rfl, -⟩ | ⟨-, hp0, hp16, ⟨q', hq', hhp, hit, hqf⟩, hhb, hbo, hM⟩
  · exact absurd rfl hn
  cases hq'
  have hne : s.b ≠ M.next := Nat.ne_of_lt hsbM
  obtain ⟨hch, hrep, hamb, hnx, -⟩ := mallocMem_fields M hh c n.toNat p.toNat
  rw [← hM] at hch hrep hamb hnx
  have hsr : Mr.blocks s.b = M.blocks s.b := hbo s.b hne
  have hslr : SlotAt Mr s.b 0 8 8 := by obtain ⟨blk, hb', r⟩ := hsl; exact ⟨blk, hsr.trans hb', r⟩
  have hbn : (addCons (storePtrMem Mr s.b 0 q) cs).blocks M.next = Mr.blocks M.next :=
    setMem_blocks_ne hne.symm
  refine ⟨⟨cs, rfl, hcs⟩, hM, hsbM, by simp [hnx], by simp [addCons, hamb], by simp [addCons, hrep],
    fun b h₁ h₂ => (setMem_blocks_ne h₂).trans (hbo b h₁), fun i => ?_, ?_, ?_,
    hhp.setMem_addCons _ _ _ _, ⟨hhb.1.of_blocks hbn, fun blk hb => hhb.2 blk (hbn ▸ hb)⟩, hbn, hp0, hp16, ?_, ?_⟩
  · show (VerifiedCC.Logic.setMem Mr s.b 0 (ptrFrags q)).choiceOf i = M.choiceOf i
    rw [setMem_choiceOf]; simp [Mem.choiceOf, hch, hrep]
  · exact slotAt_storePtrMem hslr
  · exact ptrCellAt_storePtrMem hslr.readAt q
  · rcases hqf with rfl | ⟨b₁, hne₁, rfl⟩
    · exact .inl rfl
    · refine .inr ⟨b₁, hne₁, ?_, rfl⟩
      subst hM
      cases hit with
      | two _ hc₁ _ _ _ =>
        obtain ⟨hb₁, -⟩ := hc₁
        rcases Nat.lt_or_ge b₁ M.next with h' | h'
        · exact h'
        · have : M.blocks b₁ = none := hok.fresh b₁ h'
          simp [envAlloc, Mem.alloc, Mem.update, Mem.recordExt, Mem.pushView, hne₁, this] at hb₁
  · exact ((NonEmptyKept.mallocRet hn hret₀).trans
      (.setMem _ _ _ _)).trans (.of_blocks rfl)

end

/-! ### After the second test -/

/-- A store's frame: only the block written changes, keeping its liveness and size. -/
theorem HeapFrame.setMem (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) :
    HeapFrame m (VerifiedCC.Logic.setMem m b off bs) [b] := by
  unfold VerifiedCC.Logic.setMem
  split
  · rename_i blk hb; exact HeapFrame.update hb rfl rfl
  · exact (HeapFrame.refl m).mono fun _ h => by cases h

theorem HeapFrame.addCons (m : Mem) (cs : List PlaceCon) : HeapFrame m (addCons m cs) [] :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => .inl rfl⟩

/-- **A later allocation elsewhere leaves `malloc`'s record of `a`.** -/
theorem mallocLive_other (log : List Event) {n p : BitVec 64} (sp : Nat) {a : Nat} (ha : a ≠ p.toNat) :
    Libc.mallocLive (log ++ mallocEvs n p sp) a = Libc.mallocLive log a := by
  have hne : ∀ r ops t', mallocEvs n p sp ≠ .extRet r ops :: t' := by
    intro r ops t' h; simp [mallocEvs] at h
  unfold Libc.mallocLive
  rw [heapOps_append _ _ hne]
  have : Libc.heapOps (mallocEvs n p sp) = (if n = 0 then [] else [(true, EnvOp.alloc p.toNat n.toNat)]) := by
    simp only [mallocEvs, Libc.heapOps]; split <;> simp
  have h0 : List.find? (fun x => Libc.atBase a x.2)
      (if n = 0 then [] else [(true, EnvOp.alloc p.toNat n.toNat)]).reverse = none := by
    split
    · rfl
    · simp [Libc.atBase, Ne.symm ha]
  rw [this, List.reverse_append, List.find?_append, h0, Option.none_or]

/-- **`malloc`'s address is apart from each live non-empty placed block's** of the memory of
the call. -/
theorem MallocPlaced.ne {Ar : Nat → Prop} {L : Linked} {a : Act} {M : Mem} {h : Nat} {fty : FunType}
    {es : Array Ast.Expr} {vs : List Val} {n p : Nat} (hok : MemOK M)
    (hpl : MallocPlaced Ar (callMem L a M "malloc" h fty es vs) n p) (hn : 0 < n) {b : BlockId} {blk : Block}
    {x : Nat} (hb : M.blocks b = some blk) (hal : blk.alive = true) (ha : blk.addr = some x) (hs : 0 < blk.size) :
    x ≠ p := by
  obtain ⟨-, ⟨-, -, -, hdis, -⟩, -⟩ := hpl
  have hbn : b ≠ M.next := by
    intro e; subst e; rw [hok.fresh _ (Nat.le_refl _)] at hb; cases hb
  have hd : blk.died = none := hok.minv.died b blk hb hal
  have hb' : ((callMem L a M "malloc" h fty es vs).alloc n 1 .unknown (.object true) .envHeap false).1.blocks b =
      some blk := by
    simpa [Mem.alloc, Mem.update, Mem.recordExt, Mem.pushView, hbn] using hb
  have := hdis b blk x (by simpa [Mem.recordExt, Mem.pushView] using hbn) hb' ha
    (by simp [lifetimesOverlap, hd])
  simp only [envBlk] at this
  omega

section
variable {L : Linked} {A : Act} {K : BlockId → Prop}

/-- **The memory after the second test** (`M₂`), from the one after the first (`M₁`): the
second call's run from `M₁`, its return in `Mr`, the store of `q` into `bh` at `off`, the
observation. -/
theorem afterSecond {m₁ M₁ Mc Mr m M₂ : Mem} {S' : List Scope} {sb bh : BlockId} {q₁ q : Ptr} {n₁ p₁ off : Nat}
    {hh : Nat} {c : ExtCall} {n p : BitVec 64}
    (hF₁ : FrB true L m₁ A S' M₁) (hbh₁ : bh < M₁.next)
    (hqc : ∀ b₁ b₂ i s, q₁ = .amb b₁ b₂ i s → b₁ < M₁.next ∧ b₂ < M₁.next ∧ i < M₁.ambNext)
    (hhl : HeapLive M₁ bh n₁ p₁) (hsl : SlotAt M₁ bh off 8 8) (hkx : ¬ K bh)
    (hm : MStar [⟨sb, 0, q₁, bh, 0⟩] M₁ Mc) (hn : n ≠ 0) (hret : MallocRet Mc hh c n p (.ptr q) Mr)
    (hokr : MemOK Mr) (hjn : AmbJoin Mr (BytesAmb (ptrFrags q))) (hKt : Kept K Mc Mr)
    (hm' : MStar [⟨sb, 0, q₁, bh, 0⟩] Mr m) (hobs : Observed (storePtrMem m bh off q) M₂) :
    (∃ m₂, FrB true L m₂ A S' M₂ ∧ HeapFrame m₁ m₂ [bh] ∧ m₂.next = m₁.next) ∧
    M₂.next = M₁.next + 1 ∧ M₂.ambNext = M₁.ambNext + 1 ∧
    (∀ b, b ≠ bh → b ≠ M₁.next → M₂.blocks b = M₁.blocks b) ∧
    (∀ b, b ≠ M₁.next → M₂.aliveB b = M₁.aliveB b ∧ M₂.blockSize b = M₁.blockSize b) ∧
    (∃ blk, M₁.blocks bh = some blk ∧ M₂.blocks bh = some (Mem.setBytes blk off (ptrFrags q))) ∧
    (∀ i, M₂.choiceOf i = M₁.choiceOf i ∨ (M₁.choiceOf i = none ∧ M₂.choiceOf i = some true)) ∧
    (∀ i, M₁.ambNext ≤ i → M₂.choiceOf i = M₁.choiceOf i) ∧
    ptrCellAt M₂ bh off 8 = some q ∧ HeapPtr M₂ q M₁.next ∧ HeapBlk M₂ M₁.next n.toNat p.toNat ∧ p ≠ 0 ∧
    (∀ r b o, PtrTo M₁ r b o → b < M₁.next → o < M₁.blockSize b →
      (∀ b₁ b₂ i s, r = .amb b₁ b₂ i s → b₁ < M₁.next ∧ b₂ < M₁.next) → PtrTo M₂ r b o) ∧
    Kept K M₁ M₂ ∧ NonEmptyKept M₁ M₂ ∧ MemOK M₂ := by
  have hok₁ := hF₁.base.ok
  have hIc := hm.hInv
  have hIm := hm'.hInv
  have hcn : Mc.next = M₁.next := hIc.next
  have hcb : Mc.blocks = M₁.blocks := hIc.blocks
  have hca : Mc.ambNext = M₁.ambNext := by obtain ⟨f, rfl⟩ := hIc.eq; rfl
  have hcr : Mc.ambRep = M₁.ambRep := hIc.rep
  obtain ⟨ma, hFa, hfa, hna, -⟩ := hF₁.heapInv hIc
  have hFr := hFa.mallocRet hret hokr
  obtain ⟨mb, hFb, hfb, hnb, -⟩ := hFr.heapInv hIm
  have hret₀ := hret
  rcases hret with ⟨rfl, -⟩ | ⟨-, hp0, -, ⟨q', hq', hhp, -, -⟩, hhb, hbo, hM⟩
  · exact absurd rfl hn
  cases hq'
  obtain ⟨hch, hrep, hamb, hnx, -⟩ := mallocMem_fields Mc hh c n.toNat p.toNat
  rw [← hM] at hch hrep hamb hnx
  have hmb : m.blocks = Mr.blocks := hIm.blocks
  have hmn : m.next = Mr.next := hIm.next
  have hma : m.ambNext = Mr.ambNext := by obtain ⟨f, rfl⟩ := hIm.eq; rfl
  have hmr : m.ambRep = Mr.ambRep := hIm.rep
  have hblk : ∀ b, b ≠ M₁.next → m.blocks b = M₁.blocks b := fun b hb => by
    rw [hmb, hbo b (by rw [hcn]; exact hb), hcb]
  have hbhn : bh ≠ M₁.next := Nat.ne_of_lt hbh₁
  have hhlm : HeapLive m bh n₁ p₁ := hhl.of_blocks (hblk bh hbhn)
  have hjm : AmbJoin m (BytesAmb (ptrFrags q)) := by obtain ⟨f, rfl⟩ := hIm.eq; exact hjn
  have hst : StoreOK m bh (ptrFrags q) := StoreOK.ptr_of_placed fun b₀ hb₀ =>
    KeepsPlaced.hInv hIm b₀ (MallocRet.shareable hokr hret₀ b₀ hb₀)
  have hFs := hFb.setMem_heap hhlm.heapBlock hst off hjm
  obtain ⟨cs, rfl, hF₂⟩ := hFs.observed' hobs
  have hslm : SlotAt m bh off 8 8 := by obtain ⟨blk, hb', r⟩ := hsl; exact ⟨blk, (hblk bh hbhn).trans hb', r⟩
  -- the choices
  have hchc : ∀ i, Mr.choiceOf i = Mc.choiceOf i := fun i => by simp [Mem.choiceOf, hch, hrep]
  have hfresh₁ : ∀ i, M₁.ambNext ≤ i → Mc.choiceOf i = M₁.choiceOf i := fun i hi =>
    hIc.choiceOf_fresh hok₁ (fun c' hc' b₁ b₂ j s' hq' => by
      simp only [List.mem_singleton] at hc'; subst hc'; exact (hqc _ _ _ _ hq').2.2) hi
  have hfresh₂ : ∀ i, M₁.ambNext ≤ i → m.choiceOf i = Mr.choiceOf i := by
    intro i hi
    rcases hIm.choices i with e | ⟨c', hc', b₁, b₂, j, s', hq', hr⟩
    · exact e
    · simp only [List.mem_singleton] at hc'; subst hc'
      have hj := (hqc _ _ _ _ hq').2.2
      rw [hrep, hcr] at hr
      exact absurd hr.symm (hok₁.ambFresh.rep i hi j (by omega))
  have hmc : ∀ i, (addCons (storePtrMem m bh off q) cs).choiceOf i = m.choiceOf i := fun i =>
    setMem_choiceOf m bh off _ i
  have hblkM₂ : ∀ b, b ≠ bh → (addCons (storePtrMem m bh off q) cs).blocks b = m.blocks b := fun b hb =>
    setMem_blocks_ne hb
  have hsb : bh ≠ Mc.next := by rw [hcn]; exact hbhn
  have hnew : (addCons (storePtrMem m bh off q) cs).blocks Mc.next = Mr.blocks Mc.next := by
    rw [hblkM₂ _ hsb.symm, hmb]
  refine ⟨⟨_, hF₂, ?_, ?_⟩, ?_, ?_, fun b h₁ h₂ => (hblkM₂ b h₁).trans (hblk b h₂), fun b hb => ?_, ?_, ?_, ?_,
    ptrCellAt_storePtrMem hslm.readAt q, ?_, by rw [← hcn]; exact ⟨hhb.1.of_blocks hnew, fun blk hb => hhb.2 blk (hnew ▸ hb)⟩, hp0,
    ?_, ?_, ?_, hF₂.base.ok⟩
  · exact ((((hfa.trans hfb).trans (HeapFrame.setMem _ bh off _)).trans (HeapFrame.addCons _ cs))).mono
      fun b hb => by simpa using hb
  · simp [hnb, hna]
  · simp [hmn, hnx, hcn]
  · show (VerifiedCC.Logic.setMem m bh off (ptrFrags q)).ambNext = _
    rw [setMem_ambNext, hma, hamb, hca]
  · refine ⟨(setMem_aliveB m bh off _ b).trans ?_, (setMem_blockSize m bh off _ b).trans ?_⟩
    · simp only [Mem.aliveB, hblk b hb]
    · simp only [Mem.blockSize, hblk b hb]
  · obtain ⟨blk, hb', -⟩ := hhl
    exact ⟨blk, hb', setMem_blocks_self ((hblk bh hbhn).trans hb')⟩
  · intro i
    rw [hmc]
    rcases hIc.frame.choice i with e₁ | ⟨n₁', t₁⟩ <;> rcases hIm.frame.choice i with e₂ | ⟨n₂', t₂⟩
    · exact .inl (e₂.trans ((hchc i).trans e₁))
    · exact .inr ⟨by rw [← e₁, ← hchc i]; exact n₂', t₂⟩
    · exact .inr ⟨n₁', by rw [e₂, hchc i]; exact t₁⟩
    · rw [hchc i, t₁] at n₂'; cases n₂'
  · intro i hi
    rw [hmc, hfresh₂ i hi, hchc i, hfresh₁ i hi]
  · have h₁ : HeapPtr m q Mc.next := by
      refine hhp.heapFrame hIm.frame ?_
      obtain ⟨blk, hb', -, hsz, -⟩ := hhb.1
      simp only [Mem.blockSize, hb', hsz]
      exact Nat.pos_of_ne_zero fun h0 => hn (BitVec.eq_of_toNat_eq (by simpa using h0))
    rw [← hcn]; exact h₁.setMem_addCons _ _ _ _
  · intro r b o hr hb ho hrb
    have hbn : b ≠ Mc.next := by rw [hcn]; exact Nat.ne_of_lt hb
    have hsz : Mc.blockSize b = M₁.blockSize b := by simp only [Mem.blockSize, hcb]
    have h₁ : PtrTo Mc r b o := hr.heapFrame hIc.frame ho
    have h₂ : PtrTo Mr r b o := h₁.mono (fun _ _ i _ _ => hchc i)
      (fun h => by simpa [Mem.aliveB, hbo b hbn] using h) (by simp [Mem.blockSize, hbo b hbn])
      (fun b₁ b₂ i s he => by
        obtain ⟨hb₁, hb₂⟩ := hrb b₁ b₂ i s he
        have e₁ := hbo b₁ (by rw [hcn]; exact Nat.ne_of_lt hb₁)
        have e₂ := hbo b₂ (by rw [hcn]; exact Nat.ne_of_lt hb₂)
        exact ⟨fun h => by simpa [Mem.aliveB, e₁] using h, fun h => by simpa [Mem.aliveB, e₂] using h⟩)
    have h₃ : PtrTo m r b o := h₂.heapFrame hIm.frame (by
      simp only [Mem.blockSize, hbo b hbn] at hsz ⊢; rw [hsz]; exact ho)
    exact h₃.setMem_addCons _ _ _ _
  · exact ((((Kept.of_blocks hcb (Nat.le_of_eq hcn.symm)).trans hKt).trans (Kept.of_blocks hmb (Nat.le_of_eq hmn.symm))).trans
      (Kept.setMem hkx _ _)).trans (Kept.of_blocks rfl (Nat.le_refl _))
  · exact ((((NonEmptyKept.of_blocks hcb).trans (NonEmptyKept.mallocRet hn hret₀)).trans
      (NonEmptyKept.of_blocks hmb)).trans (NonEmptyKept.setMem _ _ _ _)).trans (NonEmptyKept.of_blocks rfl)

end

/-! ### The rule -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {bg : BlockId}
  {f₁ f₂ : Ast.Expr} {es₁ es₂ : Array Ast.Expr} {fty₁ fty₂ : FunType} {gen₁ gen₂ : Bool} {tyg₁ tyg₂ : QualType}
  {catg₁ catg₂ : ValueCat} {lg₁ lg₂ : SrcPos} {cst₁ cst₂ fe₁' fe₂' : Bool} {rp₁ rp₂ : List ConvKind}
  {tC₁ tC₂ : QualType} {catC₁ catC₂ : ValueCat} {lC₁ lC₂ : SrcPos} {tA₁ tA₂ : QualType} {catA₁ catA₂ : ValueCat}
  {lA₁ lA₂ : SrcPos} {N₁ N₂ : Ast.Expr} {fe₁ fe₂ : Bool} {ty₁ ty₂ : QualType} {cat₁ cat₂ : ValueCat}
  {loc₁ loc₂ : SrcPos} {n₁ n₂ : BitVec 64} {tv₁ tv₂ : QualType} {vs₁ vs₂ : List Val} {tO : QualType}
  {catO : ValueCat} {lO : SrcPos}

/-- **`if ((x = (T₁ *)malloc(n₁)) == NULL || (x->f = (T₂ *)malloc(n₂)) == NULL) t else e`**
(module documentation), over the heap mode's frame. `x` a local pointer slot; `f` member `j` of
the structure `c`, a non-volatile data pointer at an offset aligned to 8, within the structure's
`sz` bytes, at most `n₁`. The first call's premises are `reach_vcg_asgMallocStmt`'s at `M`; the
second call's (`hc₂`, `hIr₂`) are at each memory `M₂` it may be made in: after the first call's
return in `M₁`, the store of its pointer `q₁` into `x` and the first test's observation (`M₁'`),
with `q₁`'s class possibly committed by `x->f` (`HInv` over `x`'s cell). `hc₂` alone also gets
the first call made with its definition checked (`ExtCallOK`, of the home `hh₁` it recorded).
`n₂ ≠ 0`, so the `then` branch is never taken on a successful return. The continuation runs the
`else` branch in the memory `M'`. -/
theorem reach_vcg_iteAllocNullOr {t e : Stmt} (hIK : IKeep I K) (hstk : Internal stk)
    (hF : FrB true L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) (hlay : s.lay = .ptr)
    {tx : QualType} {lx lr : SrcPos} (hlo : LayOK L A tx .ptr)
    {c : CompositeId} {j : Nat} {mb : Member} {sz : Nat} {dt tm : QualType} {ld lm : SrcPos}
    (hmb : memberOf (L.comps A.unit) c j = some mb) (hcs : compSize (L.comps A.unit) c = some sz)
    (hmo : mb.offset + 8 ≤ sz) (hma : mb.offset % 8 = 0) (hsn : sz ≤ n₁.toNat)
    (hmt : LayOK L A tm .ptr) (hmv : tm.quals.volatile = false)
    (hK : ∀ b, K b → b < m₀.next)
    (hKl : ∀ b blk, K b → M.blocks b = some blk → blk.alive = true ∧ 0 < blk.size)
    (hfa : ∀ i, M.ambNext ≤ i → M.choiceOf i = none) (hz : NoEmptyExposed M)
    (hE : E.contract "malloc" = Libc.malloc)
    (hk₁ : ExtOK L E A "malloc" fty₁ bg es₁ vs₁ M) (hfs₁ : FnG ⟨L, A⟩ M bg f₁ (.src f₁))
    (hv₁ : argVals ⟨L, A⟩ M es₁.toList = some vs₁)
    (hab₁ : ∀ abis, ToAbiList L.target (L.comps A.unit) (L.enums A.unit) M ((argTys es₁).zip vs₁) M abis →
      abis = [.mk 64 n₁])
    (hrt₁ : fty₁.ret.ty.nonAtomic = .pointer tv₁) (hvd₁ : fromVoidPtr (.pointer tv₁) = true)
    (hvg₁ : fromVoidPtr tyg₁.ty = true) (htC₁ : ∃ t, tC₁.ty = .pointer t) (hN₁ : NullE N₁)
    (hc₂ : ∀ hh₁ p₁ q₁ M₁ M₁' M₂, (∃ t knr, ExtCallOK L E M A.unit "malloc" fty₁ (argTys es₁) vs₁ hh₁ t knr) →
      MallocRet M hh₁ ⟨A.unit, fty₁, argTys es₁, vs₁⟩ n₁ p₁ (.ptr q₁) M₁ →
      Observed (storePtrMem M₁ s.b 0 q₁) M₁' → HInv M₁' [⟨s.b, 0, q₁, M.next, 0⟩] M₂ →
      ExtOK L E A "malloc" fty₂ bg es₂ vs₂ M₂ ∧ FnG ⟨L, A⟩ M₂ bg f₂ (.src f₂) ∧
      argVals ⟨L, A⟩ M₂ es₂.toList = some vs₂ ∧ AllSub (ValsAgree ⟨L, A⟩ M₂ M₁') f₂ ∧
      (∀ e₀ ∈ es₂.toList, AllSub (ValsAgree ⟨L, A⟩ M₂ M₁') e₀) ∧
      ∀ abis, ToAbiList L.target (L.comps A.unit) (L.enums A.unit) M₂ ((argTys es₂).zip vs₂) M₂ abis →
        abis = [.mk 64 n₂])
    (hn₂ : n₂ ≠ 0)
    (hrt₂ : fty₂.ret.ty.nonAtomic = .pointer tv₂) (hvd₂ : fromVoidPtr (.pointer tv₂) = true)
    (hvg₂ : fromVoidPtr tyg₂.ty = true) (htC₂ : ∃ t, tC₂.ty = .pointer t) (hN₂ : NullE N₂)
    (hI : I (.stmt (.ite (.mk (.logOr
      (allocNullE (.mk (.var (.local x)) tx .lvalue lx) f₁ es₁ fty₁ gen₁ tyg₁ catg₁ lg₁ cst₁ fe₁' rp₁ tC₁ catC₁ lC₁
        tA₁ catA₁ lA₁ N₁ fe₁ ty₁ cat₁ loc₁)
      (allocNullE (arrowE x tx dt tm lr ld lm c j) f₂ es₂ fty₂ gen₂ tyg₂ catg₂ lg₂ cst₂ fe₂' rp₂ tC₂ catC₂ lC₂
        tA₂ catA₂ lA₂ N₂ fe₂ ty₂ cat₂ loc₂)) tO catO lO) t e) k A stk M, log))
    (hIc₁ : ∀ st sp, I (st, log) → I (st, log ++ [.extCall "malloc" [.mk 64 n₁] sp]))
    (hIr₁ : ∀ st sp hh p, MallocAddr n₁ p →
      (n₁ ≠ 0 → MallocPlaced (E.area (log ++ [.extCall "malloc" [.mk 64 n₁] sp]))
        (callMem L A M "malloc" hh fty₁ es₁ vs₁) n₁.toNat p.toNat) →
      I (st, log) → I (st, log ++ mallocEvs n₁ p sp))
    (hIc₂ : ∀ st sp₁ p₁ sp, I (st, log ++ mallocEvs n₁ p₁ sp₁) →
      I (st, log ++ mallocEvs n₁ p₁ sp₁ ++ [.extCall "malloc" [.mk 64 n₂] sp]))
    (hIr₂ : ∀ st sp₁ hh₁ p₁ q₁ M₁ M₁' M₂ sp hh p,
      MallocRet M hh₁ ⟨A.unit, fty₁, argTys es₁, vs₁⟩ n₁ p₁ (.ptr q₁) M₁ →
      Observed (storePtrMem M₁ s.b 0 q₁) M₁' → HInv M₁' [⟨s.b, 0, q₁, M.next, 0⟩] M₂ → MallocAddr n₂ p →
      (n₂ ≠ 0 → MallocPlaced (E.area (log ++ mallocEvs n₁ p₁ sp₁ ++ [.extCall "malloc" [.mk 64 n₂] sp]))
        (callMem L A M₂ "malloc" hh fty₂ es₂ vs₂) n₂.toNat p.toNat) →
      I (st, log ++ mallocEvs n₁ p₁ sp₁) → I (st, log ++ mallocEvs n₁ p₁ sp₁ ++ mallocEvs n₂ p sp))
    (hW : ∀ c', MallocW c' → W c')
    (h : ∀ sp₁ sp₂ p₁ p₂ q₁ q₂ m₀' M',
      HeapPtr M' q₁ M.next → HeapLive M' M.next n₁.toNat p₁.toNat → p₁ ≠ 0 →
      HeapPtr M' q₂ (M.next + 1) → HeapLive M' (M.next + 1) n₂.toNat p₂.toNat →
      HeapBlk M' (M.next + 1) n₂.toNat p₂.toNat → p₂ ≠ 0 →
      ptrCellAt M' s.b 0 8 = some q₁ → ptrCellAt M' M.next mb.offset 8 = some q₂ →
      (∀ blk, M'.blocks M.next = some blk → ∀ i, i < mb.offset ∨ mb.offset + 8 ≤ i → blk.contents i = .undef) →
      M'.next = M.next + 2 → M'.ambNext = M.ambNext + 2 →
      (∀ b, b < M.next → b ≠ s.b → M'.blocks b = M.blocks b) →
      (∀ i, M'.choiceOf i = M.choiceOf i ∨ (M.choiceOf i = none ∧ M'.choiceOf i = some true)) →
      (∀ i, M'.ambNext ≤ i → M'.choiceOf i = none) →
      MemOK M' → Kept K M M' → NoEmptyExposed M' → (HeapNonEmpty M → HeapNonEmpty M') →
      (∀ b blk a, b < M.next → M.blocks b = some blk → blk.alive = true → blk.owner = .envHeap →
        blk.addr = some a → 0 < blk.size → a ≠ p₁.toNat ∧ a ≠ p₂.toNat) → p₁ ≠ p₂ →
      FrB true L m₀' A (upd S x (.ptr q₁)) M' → HeapFrame m₀ m₀' [M.next] → m₀'.next = m₀.next →
      Libc.mallocLive (log ++ mallocEvs n₁ p₁ sp₁ ++ mallocEvs n₂ p₂ sp₂) p₁.toNat = true →
      Libc.mallocLive (log ++ mallocEvs n₁ p₁ sp₁ ++ mallocEvs n₂ p₂ sp₂) p₂.toNat = true →
      I (.stmt e k A stk M', log ++ mallocEvs n₁ p₁ sp₁ ++ mallocEvs n₂ p₂ sp₂) →
      Reach (openLTS L E) I W Q (.stmt e k A stk M', log ++ mallocEvs n₁ p₁ sp₁ ++ mallocEvs n₂ p₂ sp₂)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (.mk (.logOr
      (allocNullE (.mk (.var (.local x)) tx .lvalue lx) f₁ es₁ fty₁ gen₁ tyg₁ catg₁ lg₁ cst₁ fe₁' rp₁ tC₁ catC₁ lC₁
        tA₁ catA₁ lA₁ N₁ fe₁ ty₁ cat₁ loc₁)
      (allocNullE (arrowE x tx dt tm lr ld lm c j) f₂ es₂ fty₂ gen₂ tyg₂ catg₂ lg₂ cst₂ fe₂' rp₂ tC₂ catC₂ lC₂
        tA₂ catA₂ lA₂ N₂ fe₂ ty₂ cat₂ loc₂)) tO catO lO) t e) k A stk M, log) := by
  have hle := hF.base.chain.next_le
  have hnk : ¬ K s.b := hF.notK hK hl
  obtain ⟨hs, hx⟩ := lookL_mem hl
  have hOK := hF.base.slots s hs
  have hsl : SlotAt M s.b 0 8 8 := by have := hOK.val; rw [hlay] at this; exact this.slotAt
  have hlv : AsgPVar ⟨L, A⟩ M (.mk (.var (.local x)) tx .lvalue lx) s.b 8 :=
    ⟨⟨_, _, _, rfl, hx ▸ hOK.loc, hlo.1, hx ▸ hOK.vol, hlo.2⟩, hsl⟩
  have hn₁ : n₁ ≠ 0 := by rintro rfl; simp at hsn; omega
  have hKM : ∀ b, K b → b < M.next := fun b hb => Nat.lt_of_lt_of_le (hK b hb) hle
  have hxM : ¬ K M.next := fun h => Nat.lt_irrefl _ (hKM _ h)
  have hokM := hF.base.ok
  have hsbM : s.b < M.next := by
    obtain ⟨blk, hb', -⟩ := hsl
    rcases Nat.lt_or_ge s.b M.next with h' | h'
    · exact h'
    · rw [hokM.fresh s.b h'] at hb'; cases hb'
  let S₁ : ANS := ⟨.mk (.var (.local x)) tx .lvalue lx, f₁, es₁, fty₁, gen₁, tyg₁, catg₁, lg₁, cst₁, fe₁', rp₁, tC₁,
    catC₁, lC₁, tA₁, catA₁, lA₁, N₁, fe₁, ty₁, cat₁, loc₁⟩
  let S₂ : ANS := ⟨arrowE x tx dt tm lr ld lm c j, f₂, es₂, fty₂, gen₂, tyg₂, catg₂, lg₂, cst₂, fe₂', rp₂, tC₂,
    catC₂, lC₂, tA₂, catA₂, lA₂, N₂, fe₂, ty₂, cat₂, loc₂⟩
  have hA : OpReach L E I W Q A S₁.E (fun M' log' => M' = M ∧ log' = log)
      (ANOut L E K A S₁ M log [] n₁ vs₁ s.b 0) :=
    OpReach.allocNull (al := 8) hIK hE (fun M' hm => by rw [hm.nil]; exact hk₁) hrt₁ hvd₁ hvg₁ htC₁
      (fun M' hm => by rw [hm.nil]; exact hab₁) hn₁ (fun M' hm => by rw [hm.nil]; exact hokM)
      (fun M' hm => by rw [hm.nil]; exact hfa _ (Nat.le_refl _)) (fun M' hm => by rw [hm.nil]; exact hz) hKM
      (fun M' hm => by rw [hm.nil]; exact hKl) hIc₁ (fun M' st sp hh p hm => by rw [hm.nil]; exact hIr₁ st sp hh p)
      hW (fun M' hm => by rw [hm.nil]; exact hfs₁) (fun M' hm => by rw [hm.nil]; exact hv₁)
      (fun M' hm e₀ _ => by rw [hm.nil]; exact valsAgree_refl _)
      (fun M' hm e _ e₀ _ => by rw [hm.nil]; exact valsAgree_refl _) hlv.asgHL hlv.ty hnk hN₁
      fun sp hh p q M' Mr hm hret hpl hokr hjn hKt => by
        obtain rfl := hm.nil
        exact PostH.var hlv hN₁ hvg₁ htC₁ hn₁ hokM hret hokr ((hF.mallocRet hret hokr).storePtr hl hlay q hjn).base.ok
  let PB : Mem → List Event → Int → List PendStore → Mem → List Event → Prop := fun M₁ log₁ y psB MB log' =>
    ∃ sp₁ hh₁ p₁ q₁ Mr₁, MallocRet M hh₁ ⟨A.unit, fty₁, argTys es₁, vs₁⟩ n₁ p₁ (.ptr q₁) Mr₁ ∧
      MallocPlaced (E.area (log ++ [.extCall "malloc" [.mk 64 n₁] sp₁])) (callMem L A M "malloc" hh₁ fty₁ es₁ vs₁)
        n₁.toNat p₁.toNat ∧ MemOK Mr₁ ∧ AmbJoin Mr₁ (BytesAmb (ptrFrags q₁)) ∧ Kept K M Mr₁ ∧
      Observed (storePtrMem Mr₁ s.b 0 q₁) M₁ ∧ log₁ = log ++ mallocEvs n₁ p₁ sp₁ ∧
      ANOut L E K A S₂ M₁ log₁ [⟨s.b, 0, q₁, M.next, 0⟩] n₂ vs₂ M.next mb.offset y psB MB log'
  have hB : ∀ ps M' log' M₁, ANOut L E K A S₁ M log [] n₁ vs₁ s.b 0 0 ps M' log' → PendsFired ps M' M₁ →
      OpReach L E I W Q A S₂.E (fun M'' log'' => M'' = M₁ ∧ log'' = log') (PB M₁ log') := by
    rintro ps M' log' M₁ ⟨-, sp, hh, p, q, Mc, Mr, m, hm, hxc, hret, hpl, hokr, hjn, hKt, hm', -, rfl, hps⟩ hpf
    rw [hm.nil] at hxc hret hpl hKt
    rw [hm'.nil] at hps
    have hobs : Observed (storePtrMem Mr s.b 0 q) M₁ := obs_fired hps hpf
    obtain ⟨⟨cs, -, hF₁⟩, -, -, hnx, hamb, -, hbo, hch, hsl₁, hrd₁, hq₁, hhb₁, -, -, hp16, hqf, hz₁⟩ :=
      afterFirst hF hl hlay hn₁ hret hokr hjn hobs
    refine (OpReach.allocNullArrow (S₂ := S₂) (bh := M.next) hIK hE rfl hF₁
      (fun b hb => by rw [hnx]; exact Nat.lt_succ_of_lt (hKM b hb))
      (fun b blk hb hb' => hKl b blk hb (by
        rw [← hbo b (fun e => hxM (e ▸ hb)) (fun e => hnk (e ▸ hb))]; exact hb'))
      (fun i hi => by rw [hch]; exact hfa i (by rw [hamb] at hi; omega)) (hz₁.noEmpty hz)
      (hx ▸ hOK.loc) (hx ▸ hOK.vol) hlo hsl₁ hrd₁ hq₁ ?_ hhb₁.1
      (Nat.dvd_trans (by decide : 8 ∣ 16) (Nat.dvd_of_mod_eq_zero hp16)) hmb hcs hmo hma hsn hmt hmv hxM
      (fun M₂ hM₂ => hc₂ hh p q Mr M₁ M₂ hxc hret hobs hM₂) hn₂ hrt₂ hvd₂ hvg₂ htC₂ hN₂
      (fun st sp' => hIc₂ st sp p sp')
      (fun M₂ st sp' hh' p' hM₂ hma' hpl' => hIr₂ st sp hh p q Mr M₁ M₂ sp' hh' p' hret hobs hM₂ hma' hpl') hW).mono
      fun y psB MB log'' hP => ⟨sp, hh, p, q, Mr, hret, hpl, hokr, hjn, hKt, hobs, rfl, hP⟩
    rintro b₁ b₂ i s' rfl
    rcases hqf with h' | ⟨b₁', -, hlt, h'⟩
    · cases h'
    · cases h'; rw [hnx, hamb]; exact ⟨Nat.lt_succ_of_lt hlt, Nat.lt_succ_self _, Nat.lt_succ_self _⟩
  refine reach_iteOp hIK hstk (reach_orG hIK hA (fun z ps M' log' h => h.live hnk) (PB := PB) hB
    (fun M₁ log₁ y psB MB log' ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩ => h.live hxM)) ⟨rfl, rfl⟩ ?_ hI ?_ ?_
  · rintro r ps' M' log' (⟨z, ps, M₀, -, -, -, rfl, -⟩ | ⟨ps, M₀, M₁, log₁, y, psB, MB, psf, -, -,
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, hB'⟩, hperm, hpf, -⟩)
    · exact ⟨by simp [PendsLive], by simp [PendsOut]⟩
    · exact hB'.live_rest hxM hperm hpf
  · rintro r ps' M' log' M₂ (⟨z, ps, M₀, hPA, -, hz0, -, -⟩ | ⟨ps, M₀, M₁, log₁, y, psB, MB, psf, -, -,
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, hB'⟩, -, -, rfl⟩) - hr
    · exact absurd hPA.1 hz0
    · rw [hB'.1] at hr; exact absurd rfl hr
  · rintro r ps' M' log' M₂ (⟨z, ps, M₀, hPA, -, hz0, -, -⟩ | ⟨ps, M₀, M₁, log₁, y, psB, MB, psf, hPA, hpf₁,
      ⟨sp₁, hh₁, p₁, q₁, Mr₁, hret₁, hpl₁, hokr₁, hjn₁, hKt₁, hobs₁, rfl, hB'⟩, hperm, hpf, -⟩) hpf₂ - hI'
    · exact absurd hPA.1 hz0
    obtain ⟨-, sp, hh, p, q, Mc, Mr, m, hm, -, hret, hpl, hokr, hjn, hKt, hm', -, rfl, hps⟩ := hB'
    have hps' : psB = [] ∨ psB = [anSt M.next mb.offset q] := by
      rcases hps with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact .inr rfl
      · exact .inl rfl
    have hobs : Observed (storePtrMem m M.next mb.offset q) M₂ := obs_fired hps (fired_split hps' hperm hpf hpf₂)
    have hret₁' := hret₁
    obtain ⟨⟨cs, hM₁e, hF₁⟩, -, -, hnx₁, hamb₁, -, hbo₁, hch₁, -, hrd₁, hq₁, hhb₁, hbn₁, hp0₁, hp16₁, hqf₁, hnk₁⟩ :=
      afterFirst hF hl hlay hn₁ hret₁ hokr₁ hjn₁ hobs₁
    have hqc : ∀ b₁ b₂ i s', q₁ = .amb b₁ b₂ i s' → b₁ < M₁.next ∧ b₂ < M₁.next ∧ i < M₁.ambNext := by
      rintro b₁ b₂ i s' rfl
      rcases hqf₁ with h' | ⟨b₁', -, hlt, h'⟩
      · cases h'
      · cases h'; rw [hnx₁, hamb₁]; exact ⟨Nat.lt_succ_of_lt hlt, Nat.lt_succ_self _, Nat.lt_succ_self _⟩
    have hbh₁ : M.next < M₁.next := by rw [hnx₁]; exact Nat.lt_succ_self _
    have hn₁p : 0 < n₁.toNat := Nat.pos_of_ne_zero fun h0 => hn₁ (BitVec.eq_of_toNat_eq (by simpa using h0))
    have hslh : SlotAt M₁ M.next mb.offset 8 8 :=
      hhb₁.1.slotAt (by omega) (Nat.dvd_of_mod_eq_zero hma)
        (Nat.dvd_trans (by decide : 8 ∣ 16) (Nat.dvd_of_mod_eq_zero hp16₁))
    obtain ⟨⟨m₂, hF₂, hfr₂, hn₂'⟩, hnx₂, hamb₂, hbo₂, -, ⟨blk, hb₁, hb₂⟩, hch₂, hfs₂, hrd₂, hq₂, hhb₂, hp0₂, hpt,
      hK₂, hnk₂, hok₂⟩ := afterSecond (K := K) hF₁ hbh₁ hqc hhb₁.1 hslh hxM hm hn₂ hret hokr hjn hKt hm' hobs
    rw [hnx₁] at hq₂ hhb₂
    -- the blocks of `M` in `M₁`
    have hMr₁ : ∀ b, b ≠ M.next → Mr₁.blocks b = M.blocks b := by
      rcases hret₁' with ⟨rfl, -⟩ | ⟨-, -, -, -, -, hbo, -⟩
      · exact absurd rfl hn₁
      · exact hbo
    have hM₁b : ∀ b blk, b < M.next → M.blocks b = some blk →
        ∃ blk', M₁.blocks b = some blk' ∧ blk'.alive = blk.alive ∧ blk'.addr = blk.addr ∧ blk'.size = blk.size := by
      intro b blk hb hbk
      have e := hMr₁ b (Nat.ne_of_lt hb)
      rw [hM₁e]
      show ∃ blk', (VerifiedCC.Logic.setMem Mr₁ s.b 0 (ptrFrags q₁)).blocks b = some blk' ∧ _
      by_cases es : b = s.b
      · subst es; exact ⟨_, setMem_blocks_self (e.trans hbk), rfl, rfl, rfl⟩
      · exact ⟨blk, (setMem_blocks_ne es).trans (e.trans hbk), rfl, rfl, rfl⟩
    have hIc := hm.hInv
    have hokc : MemOK Mc := by obtain ⟨m', hF', -⟩ := hF₁.heapInv hIc; exact hF'.base.ok
    have hn₂p : 0 < n₂.toNat := Nat.pos_of_ne_zero fun h0 => hn₂ (BitVec.eq_of_toNat_eq (by simpa using h0))
    have hpp : p₁.toNat ≠ p.toNat := by
      obtain ⟨blk₀, hb₀, hal₀, hsz₀, -, -, ha₀, -⟩ := hhb₁.1
      exact MallocPlaced.ne hokc hpl hn₂p (b := M.next) (by rw [hIc.blocks]; exact hb₀) hal₀ ha₀ (by omega)
    have hsbM : s.b < M.next := by
      obtain ⟨blk', hb', -⟩ := hsl
      rcases Nat.lt_or_ge s.b M.next with h' | h'
      · exact h'
      · rw [hokM.fresh s.b h'] at hb'; cases hb'
    have hsbn : s.b ≠ M.next := Nat.ne_of_lt hsbM
    refine h sp₁ sp p₁ p q₁ q m₂ M₂ ?_ ?_ hp0₁ hq₂ hhb₂.1 hhb₂ hp0₂ ?_ hrd₂ ?_ ?_ ?_ ?_ ?_ ?_ hok₂
      ((((Observed.kept hobs₁).trans hK₂) |> (hKt₁.trans (Kept.setMem hnk _ _)).trans))
      ((hnk₁.trans hnk₂).noEmpty hz) (fun h' => (hnk₁.trans hnk₂).heapNonEmpty h') ?_
      (fun e => hpp (by rw [e])) hF₂ ?_ (by rw [hn₂']; rfl) ?_ (mallocLive_mallocEvs _ sp hn₂) hI'
    · refine hpt q₁ M.next 0 hq₁ hbh₁ ?_ fun b₁ b₂ i s' he => ⟨(hqc b₁ b₂ i s' he).1, (hqc b₁ b₂ i s' he).2.1⟩
      obtain ⟨blk₀, hb₀, -, hsz₀, -⟩ := hhb₁.1
      simp only [Mem.blockSize, hb₀, hsz₀]; exact hn₁p
    · obtain ⟨blk', hb', rest⟩ := hhb₁.1
      rw [hb₁] at hb'; cases hb'
      exact ⟨_, hb₂, rest⟩
    · rw [ptrCellAt_eqB (hbo₂ s.b hsbn (Nat.ne_of_lt (Nat.lt_of_lt_of_le hsbM (by rw [hnx₁]; exact Nat.le_succ _))))]
      exact hrd₁
    · intro blk' hb' i hi
      rw [hb₂] at hb'; cases hb'
      have hout : ¬ (mb.offset ≤ i ∧ i < mb.offset + (ptrFrags q).length) := by
        rw [ptrFrags_length]; omega
      simp only [Mem.setBytes, hout, ite_false]
      exact hhb₁.2 blk hb₁ i
    · rw [hnx₂, hnx₁]
    · rw [hamb₂, hamb₁]
    · intro b hb hbs
      rw [hbo₂ b (Nat.ne_of_lt hb) (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb (by rw [hnx₁]; exact Nat.le_succ _))),
        hbo₁ b (Nat.ne_of_lt hb) hbs]
    · intro i; rw [← hch₁ i]; exact hch₂ i
    · intro i hi
      rw [hfs₂ i (by omega), hch₁ i]; exact hfa i (by omega)
    · intro b blk' a hb hbk hal _ ha hs
      refine ⟨MallocPlaced.ne hokM hpl₁ hn₁p hbk hal ha hs, ?_⟩
      obtain ⟨blk₁, hb₁', e1, e2, e3⟩ := hM₁b b blk' hb hbk
      exact MallocPlaced.ne hokc hpl hn₂p (by rw [hIc.blocks]; exact hb₁') (e1 ▸ hal) (e2 ▸ ha) (e3 ▸ hs)
    · exact ((HeapFrame.addCons m₀ cs).trans hfr₂).mono fun b hb => by simpa using hb
    · rw [mallocLive_other _ _ hpp]; exact mallocLive_mallocEvs _ sp₁ hn₁

end

end VerifiedCC.Logic.VCG
