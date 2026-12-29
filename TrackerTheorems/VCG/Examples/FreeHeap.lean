/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.FreeHeap
import TrackerTheorems.VCG.ReachMember
import TrackerTheorems.VCG.Examples.CallArgHeap

/-!
# `free((*tcp).tcellptr);` and `free(tcp);`, `tcp` an ambiguous heap pointer

Shaped on nauty.c:1240, `FREES(tcp->tcellptr);`, in the loop that frees
nauty's `tcnode` list (each node a 16-byte `malloc` block, member 1,
`tcellptr`, at offset 8), and on the `FREES(tcp);` after it (:1241).
The argument's conversion to `void *` is the implicit one of an
argument (C17 6.5.2.2p7). The local
`tcp` holds the ambiguous pointer `.amb b₁ bn j` to the node `bn`, its
class uncommitted (a `malloc` result whose address is also one past the
end of `b₁`), the one cell of the heap view (`cellsT`). The argument is
converted to `void *` (`toVoid`: C17 6.5.2.2p7, as `free`'s parameter
asks; the frozen tree's `pointerToPointer` of `cst = false`), a
conversion of the fragment (`HConv`'s `void *` case, `hfrag_toVoid`).

* `free((*tcp).tcellptr)`: the pure layer cannot give the member read
  a value in the real memory (`locVal` of the member passes the `.amb`
  base to `memberPtr`, which takes only a block pointer); the view reads `tcp`
  as `bn`'s start, and the argument as the node's member, the block
  pointer `.blk t 0` to the cell array `t` (`argVals_tcell`). Every real
  pointer related to it is that pointer (`leaf_tcell`, `t ≠ bn`), so the
  ABI premise is discharged (`abi_blk`). `tcp`'s cell survives the free
  (`cells_free_other`), and the continuation gets it.
* `free(tcp)`: the view reads the argument as `bn`'s start. The real
  run loads the stored `.amb` itself, committed or not; once its class
  is committed `Mem.norm` reads it as `bn`'s start. `LeafRel` also
  admits the literal `bn`'s start itself. Either pointer is `bn`'s start
  in the memory of the call (`PtrTo`, `leafRel_ptrTo`). The call's ABI premise stays a premise for the
  ambiguity (witness argued: as for the main-side free fixtures, which
  take `ExtOK` and `ToAbiList` the same way). `tcp`'s cell, pointing
  into the freed block, is dropped (`cells_free_self`).
-/

namespace VerifiedCC.Logic.VCG.Examples.FreeHeapEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run
open VerifiedCC.Logic.VCG.Examples.CallArgHeapEx

/-- `x` read. -/
abbrev rd (x : String) (t : QualType) (l : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l) false false []) t .rvalue l

/-- `(*tcp).f`, member `i` of composite `c`, read. -/
abbrev cellE (c : CompositeId) (i : Nat) (tT dt mt : QualType) (l : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.member (.mk (.deref (rd "tcp" tT l) false) dt .lvalue l) c i) mt .lvalue l)
    false false []) mt .rvalue l

/-- `e` converted to `void *` (`vt`), implicitly. -/
abbrev toVoid (e : Ast.Expr) (vt : QualType) (l : SrcPos) : Ast.Expr :=
  .mk (.conv .pointerToPointer e false false []) vt .rvalue l

/-- `free(a)`, `free` the function designator `r`. -/
abbrev freeCall (r : VarRef) (tF tFP : QualType) (fty : FunType) (tR : QualType) (l : SrcPos) (a : Ast.Expr) :
    Ast.Expr :=
  callGE (gD r tF tFP l) #[a] fty false tR .rvalue l

/-- `tcp`'s cell: offset 0 of its slot `st` holds `q`, to the node `bn`'s start. -/
abbrev cellsT (st bn : BlockId) (q : Ptr) : List HCell := [⟨st, 0, q, bn, 0⟩]

theorem hfrag_toVoid {e : Ast.Expr} {vt vq : QualType} {l : SrcPos} (hvt : vt.ty = .pointer vq)
    (hv : vq.ty = .void) (ha : vq.quals.align ≤ 1) (he : HFrag e) : HFrag (toVoid e vt l) :=
  .conv (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, vq, hvt, hv, ha⟩)))))) he

theorem hfrag_cellE {c : CompositeId} {i : Nat} {tT dt mt : QualType} {l : SrcPos} : HFrag (cellE c i tT dt mt l) :=
  .conv (.inl rfl) (.member (.deref (.conv (.inl rfl) .var)))

theorem hfrag_rd {x : String} {t : QualType} {l : SrcPos} : HFrag (rd x t l) := .conv (.inl rfl) .var

/-- **A conversion to `void *` asking alignment 1 keeps a live block
pointer** (`castPtr`). -/
theorem castPtr_void {X : Ctx} {m : Mem} {src : CType} {sq vq : QualType} (hs : src = .pointer sq)
    (hv : vq.ty = .void) (ha : vq.quals.align ≤ 1) {b : BlockId} {blk : Block} {off : Nat} {s : PtrSub}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) :
    castPtr X m src (.pointer vq) (.blk b off s) = some (.blk b off s) := by
  subst hs
  have h1 := ptrAlign_void_le (T := X.L.target) (P := X.L.prog X.act.unit) hv ha
  unfold castPtr
  by_cases h : addsQuals (.pointer sq) vq = true ∨ fromVoidPtr (.pointer sq) = true
  · simp only [h, ite_true]
  · simp only [h, ite_false, hb, hal, h1, Nat.one_dvd, BlkAligned, true_or, and_self, ite_true]

theorem ptrVal_toVoid {X : Ctx} {m : Mem} {e : Ast.Expr} {vt : QualType} {l : SrcPos} {p p' : Ptr}
    (hp : VerifiedCC.Logic.ptrVal X m e = some p) (hc : castPtr X m e.ty.ty vt.ty p = some p') :
    VerifiedCC.Logic.ptrVal X m (toVoid e vt l) = some p' := by
  simp [VerifiedCC.Logic.ptrVal, hp, hc]

/-- The view's block `x`, holding no cell, is the memory's. -/
theorem hview_blocks_of_ne {m : Mem} {E : List HCell} {x : BlockId} (h : ∀ c ∈ E, c.sb ≠ x) :
    (hview m E).blocks x = m.blocks x := by
  rw [hview_blocks]
  cases m.blocks x with
  | none => rfl
  | some blk =>
    simp only [Option.map_some, Option.some.injEq, wblk]
    congr 1
    funext j
    rcases wb_cases E x j (blk.contents j) with ⟨-, he⟩ | ⟨c, hc, ⟨hx, -⟩, -⟩
    · exact he
    · exact absurd hx.symm (h c hc)

theorem hcells_T {M : Mem} {st b₁ bn : BlockId} {j : Nat} {xn : Nat}
    (hc : ptrCellAt M st 0 8 = some (.amb b₁ bn j .whole)) (hne₁ : b₁ ≠ bn) (hch : M.choiceOf j = none)
    (hln : HeapLive M bn 16 xn) : HCells M (cellsT st bn (.amb b₁ bn j .whole)) := by
  obtain ⟨blk, hb, hal, hsz, -⟩ := hln
  intro c hc'
  simp only [cellsT, List.mem_singleton] at hc'
  subst hc'
  exact ⟨hc, .inr ⟨rfl, b₁, j, hne₁, rfl, hch⟩, by simp [Mem.aliveB, hb, hal],
    by simp [Mem.blockSize, hb, hsz]⟩

theorem hdisj_T {st bn : BlockId} {q : Ptr} : HDisj (cellsT st bn q) := by
  intro c hc d hd _ _ _
  simp only [cellsT, List.mem_singleton] at hc hd
  subst hc hd
  exact ⟨rfl, rfl⟩

/-- **`tcp`'s cell survives freeing a block** that is neither the
block holding it (`st`) nor the node it points into (`bn`). -/
theorem cells_free_other {st bn t : BlockId} {q : Ptr} (hst : st ≠ t) (hnt : bn ≠ t) :
    (cellsT st bn q).filter (fun c => c.sb ≠ t ∧ c.b ≠ t) = cellsT st bn q := by
  simp [cellsT, hst, hnt]

/-- **`tcp`'s cell is dropped when its node is freed.** -/
theorem cells_free_self {st bn : BlockId} {q : Ptr} :
    (cellsT st bn q).filter (fun c => c.sb ≠ bn ∧ c.b ≠ bn) = [] := by
  simp [cellsT]

theorem reveal_addr {m m' : Mem} {b : BlockId} {a : Nat} (h : Mem.Reveal m b m' a) :
    ∃ blk : Block, m'.blocks b = some blk ∧ blk.addr = some a := by
  cases h with
  | known hb _ ha => exact ⟨_, hb, ha⟩
  | @fresh blk _ hb _ _ _ => exact ⟨{ blk with addr := some a }, by simp [Mem.update], rfl⟩

theorem expose_addr {m m' : Mem} {b : BlockId} {a : Nat} (h : Mem.Expose m b m' a) :
    ∃ blk : Block, m'.blocks b = some blk ∧ blk.addr = some a := by
  cases h with
  | mk hr hb =>
    rename_i _ blk
    obtain ⟨blk', hb', ha⟩ := reveal_addr hr
    rw [hb] at hb'; cases hb'
    exact ⟨{ blk with exposed := true }, by simp [Mem.update], ha⟩

/-- **The ABI value of a block pointer to the start of a live heap block
of address `x`**, passed leaving the memory as it is: `x`. -/
theorem abi_blk {T : Target} {cs : Array Composite} {es : Array EnumInfo} {M : Mem} {bq : BlockId} {nq : Nat}
    {x : BitVec 64} (hl : HeapLive M bq nq x.toNat) {tq : QualType} :
    ∀ abis, ToAbiList T cs es M [(.pointer tq, .ptr (.blk bq 0 .whole))] M abis → abis = [.mk 64 x] := by
  obtain ⟨blk, hb, -, -, -, -, ha, -, -, -⟩ := hl
  intro abis h
  rcases h with _ | ⟨ha', hr⟩
  rcases hr with _ | ⟨_, _⟩
  cases ha' with
  | ptr _ hp =>
  simp only [Mem.norm] at hp
  cases hp with
  | blk hb' _ hex' =>
    obtain ⟨blk', hb'', ha''⟩ := expose_addr hex'
    rw [hb] at hb''; cases hb''
    rw [ha] at ha''; cases ha''
    simp

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {bg : BlockId}
  {r : VarRef} {tF tFP tR : QualType} {fty : FunType} {l : SrcPos}
  {st : Slot} {tT : QualType} {b₁ bn : BlockId} {j : Nat} {xn : BitVec 64}

/-- The real pointers related to the view's `.blk t 0`, `t` not the node:
that pointer. -/
theorem leaf_tcell {st bn t : BlockId} {q q' : Ptr} (htn : t ≠ bn) (h : LeafRel (cellsT st bn q) q' (.blk t 0 .whole)) :
    q' = .blk t 0 .whole := by
  rcases h with rfl | ⟨c, hc, -, he⟩
  · rfl
  · simp only [cellsT, List.mem_singleton] at hc
    subst hc
    simp only [HCell.lit, Ptr.blk.injEq] at he
    exact absurd he.1 htn

/-- **The view's value of `(void *)(*tcp).tcellptr`**: `tcp` reads as the
node's start, and its member 1, at offset 8 of the 16-byte node, holds
the block pointer `.blk t 0`. -/
theorem argVals_tcell (hF : FrB true L m₀ A S M) (hlt : look S "tcp" = some st) (hlo : LayOK L A tT .ptr)
    (hc : ptrCellAt M st.b 0 8 = some (.amb b₁ bn j .whole)) (hsn : st.b ≠ bn) {t : BlockId} (hst : st.b ≠ t)
    (hln : HeapLive M bn 16 xn.toNat) {nt xt : Nat} (hlt' : HeapLive M t nt xt)
    {c : CompositeId} {mb : Member} (hmb : memberOf (L.comps A.unit) c 1 = some mb) (hoff : mb.offset = 8)
    (hsz : compSize (L.comps A.unit) c = some 16) {dt mt vt mq vq : QualType} (hpt : ptrTy mt = true) {al : Nat}
    (hacc : accessOf L.target (L.enums A.unit) mt = some (.ptr, al))
    (hvol : volFree ⟨L, A⟩ (.mk (.member (.mk (.deref (rd "tcp" tT l) false) dt .lvalue l) c 1) mt .lvalue l) = true)
    (hmt : mt.ty = .pointer mq) (hvt : vt.ty = .pointer vq) (hvq : vq.ty = .void) (hva : vq.quals.align ≤ 1)
    (hcell : ptrCellAt M bn 8 al = some (.blk t 0 .whole)) :
    argVals ⟨L, A⟩ (hview M (cellsT st.b bn (.amb b₁ bn j .whole))) #[toVoid (cellE c 1 tT dt mt l) vt l].toList =
      some [.ptr (.blk t 0 .whole)] := by
  have hne : ∀ x, st.b ≠ x → ∀ c ∈ cellsT st.b bn (.amb b₁ bn j .whole), c.sb ≠ x := by
    intro x hx c hc; simp only [cellsT, List.mem_singleton] at hc; subst hc; exact hx
  have hp0 : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M (cellsT st.b bn (.amb b₁ bn j .whole))) (rd "tcp" tT l) =
      some (.blk bn 0 .whole) :=
    hF.ptrVal_at hlt hlo (ptrCellAt_hview_lit hdisj_T (c := ⟨st.b, 0, .amb b₁ bn j .whole, bn, 0⟩) (by simp) hc)
  obtain ⟨blkn, hbn, haln, hszn, hkn, -⟩ := hln
  have hbv : (hview M (cellsT st.b bn (.amb b₁ bn j .whole))).blocks bn = some blkn := by
    rw [hview_blocks_of_ne (hne _ hsn)]; exact hbn
  have hloc : locVal ⟨L, A⟩ (hview M (cellsT st.b bn (.amb b₁ bn j .whole)))
      (.mk (.member (.mk (.deref (rd "tcp" tT l) false) dt .lvalue l) c 1) mt .lvalue l) = some (.blk bn 8 .whole) := by
    have h := locVal_memberDeref (X := ⟨L, A⟩) (dt := dt) (t := mt) (l₀ := l) (l := l) (sb := false) hp0 hmb hsz
      (by omega) (by rw [addPtr_of_le hbv haln (by simp [Block.isObject, hkn]) (by omega)]; rfl)
    simpa [hoff] using h
  have hmv : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M (cellsT st.b bn (.amb b₁ bn j .whole))) (cellE c 1 tT dt mt l) =
      some (.blk t 0 .whole) := by
    rw [ptrVal_memberPtr hpt hvol hloc hacc, ptrCellAt_eqB (hview_blocks_of_ne (hne _ hsn))]; exact hcell
  obtain ⟨blkt, hbt, halt, -⟩ := hlt'
  have hvv : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M (cellsT st.b bn (.amb b₁ bn j .whole)))
      (toVoid (cellE c 1 tT dt mt l) vt l) = some (.blk t 0 .whole) := by
    refine ptrVal_toVoid hmv ?_
    show castPtr _ _ mt.ty vt.ty _ = _
    rw [hvt]
    exact castPtr_void hmt hvq hva (by rw [hview_blocks_of_ne (hne _ hst)]; exact hbt) halt
  simp only [argVals, argVal_of_ptrVal hvv]

/-- **`free((*tcp).tcellptr);`** (nauty.c:1240, module documentation):
`tcp` holds the ambiguous pointer to the node `bn`, whose member 1
holds the block pointer to the start of `t`, a live heap block of
address `x`, a live block of a `malloc` response in the trace
(`mallocLive`). On a successful return the contract allows, the
continuation runs after the free in
a memory `M'` that `FreeRet` gives from a real memory `M₁` of the run,
with the frame, and with `tcp`'s cell still a heap cell. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) (hEf : E.contract "free" = Libc.free)
    (hlt : look S "tcp" = some st) (hlo : LayOK L A tT .ptr)
    (hc : ptrCellAt M st.b 0 8 = some (.amb b₁ bn j .whole)) (hne₁ : b₁ ≠ bn) (hch : M.choiceOf j = none)
    (hsn : st.b ≠ bn) {t : BlockId} (hst : st.b ≠ t) (htn : t ≠ bn) (hln : HeapLive M bn 16 xn.toNat)
    {c : CompositeId} {mb : Member} (hmb : memberOf (L.comps A.unit) c 1 = some mb) (hoff : mb.offset = 8)
    (hsz : compSize (L.comps A.unit) c = some 16) {dt mt vt mq vq : QualType} (hpt : ptrTy mt = true) {al : Nat}
    (hacc : accessOf L.target (L.enums A.unit) mt = some (.ptr, al))
    (hvol : volFree ⟨L, A⟩ (.mk (.member (.mk (.deref (rd "tcp" tT l) false) dt .lvalue l) c 1) mt .lvalue l) = true)
    (hmt : mt.ty = .pointer mq) (hvt : vt.ty = .pointer vq) (hvq : vq.ty = .void) (hva : vq.quals.align ≤ 1)
    (hcell : ptrCellAt M bn 8 al = some (.blk t 0 .whole)) {x : BitVec 64} {nt : Nat}
    (hl : HeapLive M t nt x.toNat) (hml : Libc.mallocLive log x.toNat = true) (hx : x ≠ 0) (hb : t < m₀.next)
    (hne : HeapNonEmpty M) (hrb : refBlock ⟨L, A⟩ r = some bg) (hrt : fty.ret.ty.nonAtomic = .void)
    (hk : ∀ M₁, HInv M (cellsT st.b bn (.amb b₁ bn j .whole)) M₁ →
      ExtOK L E A "free" fty bg #[toVoid (cellE c 1 tT dt mt l) vt l] [.ptr (.blk t 0 .whole)] M₁)
    (hI : I (.stmt (.expr (freeCall r tF tFP fty tR l (toVoid (cellE c 1 tT dt mt l) vt l))) k A stk M, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "free" [.mk 64 x] sp]))
    (hIr : ∀ s sp, I (s, log) → I (s, log ++ freeEvs x sp))
    (hW : ∀ c', FreeW c' → W c')
    (h : ∀ sp hh m₀' M₁ M', FrB true L m₀' A S M₁ → HInv M (cellsT st.b bn (.amb b₁ bn j .whole)) M₁ →
      FreeRet M₁ hh ⟨A.unit, fty, argTys #[toVoid (cellE c 1 tT dt mt l) vt l], [.ptr (.blk t 0 .whole)]⟩ x t M' →
      MemOK M' → FrB true L (freeEntry m₀' M₁ t) A S M' → HCells M' (cellsT st.b bn (.amb b₁ bn j .whole)) →
      I (.stmt .null k A stk M', log ++ freeEvs x sp) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log ++ freeEvs x sp)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (freeCall r tF tFP fty tR l (toVoid (cellE c 1 tT dt mt l) vt l))) k A stk M, log) := by
  have hE := hcells_T hc hne₁ hch hln
  have hv := argVals_tcell (l := l) hF hlt hlo hc hsn hst hln hl hmb hoff hsz (dt := dt) hpt hacc hvol hmt hvt hvq
    hva hcell
  refine reach_vcg_freeHStmt hF hEf hE ⟨_, _, _, _, _, _, _, _, _, rfl⟩ (FnG.src_var hrb)
    (fun e he => by
      simp only [List.mem_singleton] at he; subst he
      exact hfrag_toVoid hvt hvq hva hfrag_cellE) hv hrt
    (fun M₁ q hI₁ hq => by obtain rfl := leaf_tcell htn hq; exact hk M₁ hI₁)
    (fun M₁ q abis hI₁ hq hta => by
      obtain rfl := leaf_tcell htn hq
      obtain ⟨g, rfl⟩ := hI₁.eq
      simp only [argTys, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
        Ast.Expr.ty, hvt] at hta
      exact abi_blk (M := { M with ambChoice := g }) hl abis hta)
    (fun M₁ q hI₁ hq => by obtain rfl := leaf_tcell htn hq; exact PtrTo.blk _ _)
    hl hml hx hb hne hIK hI hIc hIr hW ?_
  intro sp hh m₀' M₁ q M' hF₁ _ _ hI₁ hq hret hok hF' hE' hI'
  obtain rfl := leaf_tcell htn hq
  rw [cells_free_other hst (Ne.symm htn)] at hE'
  exact h sp hh m₀' M₁ M' hF₁ hI₁ hret hok hF' hE' hI'

/-- **`free(tcp);`** (module documentation): the node `bn` itself freed,
`tcp`'s ambiguous pointer or, once committed, `bn`'s start, given to
`free`. The ABI premise stays a premise (witness argued). On a
successful return the contract allows, the continuation runs with the
frame and with no cell left: `tcp`'s points
into the freed block (`cells_free_self`). -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) (hEf : E.contract "free" = Libc.free)
    (hlt : look S "tcp" = some st) (hlo : LayOK L A tT .ptr)
    (hc : ptrCellAt M st.b 0 8 = some (.amb b₁ bn j .whole)) (hne₁ : b₁ ≠ bn) (hch : M.choiceOf j = none)
    (hsn : st.b ≠ bn) (hln : HeapLive M bn 16 xn.toNat)
    {vt tq vq : QualType} (htT : tT.ty = .pointer tq) (hvt : vt.ty = .pointer vq) (hvq : vq.ty = .void)
    (hva : vq.quals.align ≤ 1)
    (hml : Libc.mallocLive log xn.toNat = true) (hx : xn ≠ 0) (hb : bn < m₀.next)
    (hne : HeapNonEmpty M) (hrb : refBlock ⟨L, A⟩ r = some bg) (hrt : fty.ret.ty.nonAtomic = .void)
    (hk : ∀ M₁ q, HInv M (cellsT st.b bn (.amb b₁ bn j .whole)) M₁ →
      LeafRel (cellsT st.b bn (.amb b₁ bn j .whole)) q (.blk bn 0 .whole) →
      ExtOK L E A "free" fty bg #[toVoid (rd "tcp" tT l) vt l] [.ptr q] M₁)
    (hab : ∀ M₁ q abis, HInv M (cellsT st.b bn (.amb b₁ bn j .whole)) M₁ →
      LeafRel (cellsT st.b bn (.amb b₁ bn j .whole)) q (.blk bn 0 .whole) →
      ToAbiList L.target (L.comps A.unit) (L.enums A.unit) M₁ ((argTys #[toVoid (rd "tcp" tT l) vt l]).zip [.ptr q])
        M₁ abis → abis = [.mk 64 xn])
    (hI : I (.stmt (.expr (freeCall r tF tFP fty tR l (toVoid (rd "tcp" tT l) vt l))) k A stk M, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "free" [.mk 64 xn] sp]))
    (hIr : ∀ s sp, I (s, log) → I (s, log ++ freeEvs xn sp))
    (hW : ∀ c', FreeW c' → W c')
    (h : ∀ sp hh m₀' M₁ q M', FrB true L m₀' A S M₁ → HInv M (cellsT st.b bn (.amb b₁ bn j .whole)) M₁ →
      LeafRel (cellsT st.b bn (.amb b₁ bn j .whole)) q (.blk bn 0 .whole) →
      FreeRet M₁ hh ⟨A.unit, fty, argTys #[toVoid (rd "tcp" tT l) vt l], [.ptr q]⟩ xn bn M' →
      MemOK M' → FrB true L (freeEntry m₀' M₁ bn) A S M' → HCells M' [] →
      I (.stmt .null k A stk M', log ++ freeEvs xn sp) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log ++ freeEvs xn sp)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (freeCall r tF tFP fty tR l (toVoid (rd "tcp" tT l) vt l))) k A stk M, log) := by
  have hE := hcells_T hc hne₁ hch hln
  have hp0 : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M (cellsT st.b bn (.amb b₁ bn j .whole))) (rd "tcp" tT l) =
      some (.blk bn 0 .whole) :=
    hF.ptrVal_at hlt hlo (ptrCellAt_hview_lit hdisj_T (c := ⟨st.b, 0, .amb b₁ bn j .whole, bn, 0⟩) (by simp) hc)
  have ⟨blkn, hbn, haln, _⟩ := hln
  have hvv : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M (cellsT st.b bn (.amb b₁ bn j .whole)))
      (toVoid (rd "tcp" tT l) vt l) = some (.blk bn 0 .whole) := by
    refine ptrVal_toVoid hp0 ?_
    show castPtr _ _ tT.ty vt.ty _ = _
    rw [hvt]
    refine castPtr_void htT hvq hva ?_ haln
    rw [hview_blocks_of_ne (fun c hc => by simp only [cellsT, List.mem_singleton] at hc; subst hc; exact hsn)]
    exact hbn
  have hv : argVals ⟨L, A⟩ (hview M (cellsT st.b bn (.amb b₁ bn j .whole))) #[toVoid (rd "tcp" tT l) vt l].toList =
      some [.ptr (.blk bn 0 .whole)] := by
    simp only [argVals, argVal_of_ptrVal hvv]
  refine reach_vcg_freeHStmt hF hEf hE ⟨_, _, _, _, _, _, _, _, _, rfl⟩ (FnG.src_var hrb)
    (fun e he => by
      simp only [List.mem_singleton] at he; subst he
      exact hfrag_toVoid hvt hvq hva hfrag_rd) hv hrt hk hab
    (fun M₁ q hI₁ hq => (leafRel_ptrTo hE hI₁ hq (by simp [litC])).1)
    hln hml hx hb hne hIK hI hIc hIr hW ?_
  intro sp hh m₀' M₁ q M' hF₁ _ _ hI₁ hq hret hok hF' hE' hI'
  rw [cells_free_self] at hE'
  exact h sp hh m₀' M₁ q M' hF₁ hI₁ hq hret hok hF' hE' hI'

end

end VerifiedCC.Logic.VCG.Examples.FreeHeapEx
