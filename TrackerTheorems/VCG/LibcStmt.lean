/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AllocStatic
import TrackerTheorems.VCG.ReachPtrCompound
import TrackerTheorems.VCG.CallStmt

/-!
# Statement rules for `malloc`, `getchar` and `putchar` over the heap frame

The statements of nauty's `canonio.c` that call the C library, at the
heap mode's frame (`FrB true`), in the open semantics.

* `reach_asgMallocS`: `x = (T *)malloc(n)` for a pointer variable `x`
  in a context `c` not in an `asm`: every execution makes the call and
  stores the pointer `q` it returns into `x`'s slot. Its forms before
  the call are `AllocNull.lean`'s `APre`, after the return `APost`
  (`APD` adds the stored value).
* `reach_vcg_asgMallocStmt`: the statement `x = (T *)malloc(n);` for a
  local pointer slot `x`. The continuation gets the call's `MallocRet`
  as it is; for a non-empty allocation, the placement (`MallocPlaced`)
  and the facts of the new block (`HeapBlock`, as `FrT.mallocRet` gives
  it, the pointer's two forms, the block live in the trace,
  `mallocLive`); the null pointer for an empty one; the summary of the memory after the
  call, the frame before the store (`FrB.mallocRet`) and after it
  (`FrB.storePtr`), and the store's `KeptOut`.
* `reach_vcg_initGetchar`: `int c = getchar();` for an integer slot.
* `reach_vcg_retPutcharCmp`: `return putchar(a) ∘ -1;`, `∘` an integer
  comparison of kind `int` (canonio's instance is `!=`), where the units
  read `stdout` (`Libc.putcharS`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- **A pointer store keeps every other block.** -/
theorem keptOut_storePtrMem (M : Mem) (b : BlockId) (off : Nat) (q : Ptr) : KeptOut [b] M (storePtrMem M b off q) :=
  keptOut_setMem M b off (ptrFrags q)

/-- **A call of the environment that changes no memory** (`extMem`)
keeps its memory in the heap mode: only the record of the calls moves. -/
theorem KeepsH.extMem {M : Mem} (hf : Mem.Fresh M) (sym : String) (hh : Nat) (c : ExtCall) :
    KeepsH M (extMem M sym hh c) where
  next_le := Nat.le_refl _
  old _ _ := rfl
  dead b blk hb h' := by change M.blocks b = some blk at h'; rw [hf b hb] at h'; cases h'
  priv b blk hb h' := by change M.blocks b = some blk at h'; rw [hf b hb] at h'; cases h'
  fresh b hb := hf b hb
  clock_le := Nat.le_refl _
  ambNext_le := Nat.le_refl _
  rest := rfl

/-- **`malloc`'s block is live in the trace** after the call's events
(`mallocEvs`), for a non-empty allocation. -/
theorem mallocLive_mallocEvs (log : List Event) {n p : BitVec 64} (sp : Nat) (hn : n ≠ 0) :
    Libc.mallocLive (log ++ mallocEvs n p sp) p.toNat = true := by
  simp only [mallocEvs, hn, ↓reduceIte]
  exact mallocLive_malloc log _ sp _ p.toNat n.toNat

/-! ### `x = (T *)malloc(n)`: after the return -/

section
variable (X : Ctx) (M : Mem) (S : ANS) (bx : BlockId) (q : Ptr)

/-- **The assignment after the return of `q`**, in the memory `M` of the
return (`APost`), or its value after the store. -/
inductive APD : Mem → RExpr → Prop
  | a {k} : APost X M S bx q k → APD M k
  | done {fp} : WAt bx fp → APD (storePtrMem M bx 0 q) (.val (.ptr q) fp)

end

section
variable {L : Linked} {a : Act} {M : Mem} {S : ANS} {bx al : Nat} {q : Ptr} {K : BlockId → Prop}

theorem APD.kept {M' : Mem} {r : RExpr} (hkx : ¬ K bx) (h : APD ⟨L, a⟩ M S bx q M' r) : Kept K M M' := by
  cases h with
  | a => exact Kept.refl _
  | done => exact Kept.setMem hkx _ _

end

/-- **After the return of `q`**: every execution stores `q` into `x`'s
slot `bx` and ends with the value `q`. -/
theorem reach_asgPost {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
    {L : Linked} {a : Act} {c : ExprCont} {kk : Cont} {stk : List Frame} {M : Mem} {S : ANS} {bx al : Nat}
    {q : Ptr} (hc : NotAsm c) (hlv : AsgPVar ⟨L, a⟩ M S.lhs bx al)
    (hvd : fromVoidPtr S.tyg.ty = true) (htC : ∃ t, S.tC.ty = .pointer t) (hIK : IKeep I K) (hkx : ¬ K bx)
    {r : RExpr} (hP : APost ⟨L, a⟩ M S bx q r) (hI : I (.expr r c kk a stk M, log))
    (h : ∀ fp, I (.expr (.val (.ptr q) fp) c kk a stk (storePtrMem M bx 0 q), log) →
      Reach (openLTS L E) I W Q (.expr (.val (.ptr q) fp) c kk a stk (storePtrMem M bx 0 q), log)) :
    Reach (openLTS L E) I W Q (.expr r c kk a stk M, log) := by
  have hI' : ∀ M' r', APD ⟨L, a⟩ M S bx q M' r' → I (.expr r' c kk a stk M', log) :=
    fun M' r' hP' => hIK _ _ log M M' rfl rfl (hP'.kept hkx) hI
  refine reach_calls (L := L) (E := E) (log := log) (c := c) (k := kk) (a := a) (stk := stk)
    (fun M' r' => APD ⟨L, a⟩ M S bx q M' r') νA hc hI' ?_ ?_ ?_ ?_ ?_ M r (.a hP)
  · rintro M' r' hP' hd
    cases hP' with
    | a hA => simp [hA.not_done] at hd
    | done hw => exact h _ (hI' _ _ (.done hw))
  · rintro M' r' hP' hd
    cases hP' with
    | a hA =>
      have hai := hA.allInert hlv hvd htC
      exact ⟨preOK_none fun _ _ _ _ _ _ _ _ hp => hai.noCall hp, fun _ _ _ hp => .inl (hai.plug _ _ _ hp),
        fun _ _ _ hp => .inl (hai.plugRet _ _ _ hp), hA.nc, fun _ _ _ _ _ _ _ _ hp => (hai.noCall hp).elim⟩
    | done => simp [RExpr.done] at hd
  · rintro M' r' hP' hd
    cases hP' with
    | a hA =>
      obtain ⟨r₀, x, r'', m', hp, hb, hred⟩ := hA.progress hlv hvd htC
      exact step_of_red hA.nc hb hp hred
    | done => simp [RExpr.done] at hd
  · rintro M' r' hP' hd r₀ x r'' m' hp _ hred
    cases hP' with
    | a hA =>
      have hpos := hA.νA_pos
      rcases hA.step hlv hp hred with ⟨rfl, hA', hlt⟩ | ⟨rfl, fp, rfl, hw⟩
      · exact ⟨.a hA', hlt⟩
      · exact ⟨.done hw, by rw [show νA (RExpr.val (.ptr q) fp) = 0 from rfl]; omega⟩
    | done => simp [RExpr.done] at hd
  · rintro M' r' hP' hd l s hcs
    exfalso
    obtain ⟨fn, args, fty', gen', ty', kids, y, e', hp, -⟩ := callStep_call hcs
    cases hP' with
    | a hA => exact (hA.allInert hlv hvd htC).noCall hp
    | done => simp [RExpr.done] at hd

/-! ### `x = (T *)malloc(n)`: the expression -/

/-- The expression the return of `v` plugs, from the waiting one. -/
theorem plugRet_asgCHole {L : Linked} {a : Act} {S : ANS} {m : Mem} {kx : RExpr} {fp₀ fp : Footprint} {v : Val}
    {e : RExpr} (hpe : PE ⟨L, a⟩ m S.lhs kx)
    (hpr : PlugRet (.op S.nA S.tA [kx, .op S.nC S.tC [.hole fp₀]]) (.hole fp) (.val v fp.settleCall) e) :
    e = .op S.nA S.tA [kx, .op S.nC S.tC [.val v fp₀.settleCall]] := by
  rcases plugRet_pair_eq hpr with ⟨he, -⟩ | ⟨k₃, hpr₃, -⟩ | ⟨k₃, hpr₃, rfl⟩
  · cases he
  · obtain ⟨e₀, he₀⟩ := plugRet_PE hpr₃ hpe; cases he₀
  · rcases plugRet_single_eq hpr₃ with ⟨he, -⟩ | ⟨k₄, hpr₄, rfl⟩
    · cases he
    · obtain ⟨he, rfl⟩ := plugRet_hole hpr₄
      cases he; rfl

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {c : ExprCont} {kk : Cont} {stk : List Frame} {bg : BlockId} {vs : List Val}

/-- **`x = (T *)malloc(n)`**, the syntax bundled (`ANS`, its comparison
fields unused): `x` a pointer variable whose slot `bx` is not protected
(`AsgPVar`, `¬ K bx`), the call of `malloc` as `reach_mallocCtx` asks,
its result converted from `void *` (`fromVoidPtr`). Every execution
makes the call and stores the pointer `q` returned into `x`'s slot,
ending with the value `q`. Both of `MallocRet`'s branches are covered:
the null pointer of an empty allocation too. -/
theorem reach_asgMallocS {S : ANS} {m₀ : Mem} {n : BitVec 64} {bx al : Nat} {tv : QualType}
    (hc : NotAsm c) (hE : E.contract "malloc" = Libc.malloc) (hk : ExtOK L E a "malloc" S.fty bg S.es vs m₀)
    (hrt : S.fty.ret.ty.nonAtomic = .pointer tv) (hvd : fromVoidPtr (.pointer tv) = true)
    (hvg : fromVoidPtr S.tyg.ty = true) (htC : ∃ t, S.tC.ty = .pointer t)
    (hab : ∀ abis, ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m₀ ((argTys S.es).zip vs) m₀ abis →
      abis = [.mk 64 n])
    (hok : MemOK m₀) (hfa : m₀.choiceOf m₀.ambNext = none) (hz : NoEmptyExposed m₀)
    (hK : ∀ b, K b → b < m₀.next) (hKb : ∀ b blk, K b → m₀.blocks b = some blk → blk.alive = true ∧ 0 < blk.size)
    (hIK : IKeep I K) (hI : I (.expr (.src S.A) c kk a stk m₀, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "malloc" [.mk 64 n] sp]))
    (hIr : ∀ s sp hh p, MallocAddr n p →
      (n ≠ 0 → MallocPlaced (E.area (log ++ [.extCall "malloc" [.mk 64 n] sp]))
        (callMem L a m₀ "malloc" hh S.fty S.es vs) n.toNat p.toNat) →
      I (s, log) → I (s, log ++ mallocEvs n p sp))
    (hW : ∀ c', MallocW c' → W c')
    (hfs : FnG ⟨L, a⟩ m₀ bg S.f (.src S.f)) (hv : argVals ⟨L, a⟩ m₀ S.es.toList = some vs)
    (hlv : AsgPVar ⟨L, a⟩ m₀ S.lhs bx al) (hkx : ¬ K bx)
    (h : ∀ sp hh p q M fp, MallocRet m₀ hh ⟨a.unit, S.fty, argTys S.es, vs⟩ n p (.ptr q) M →
      (n ≠ 0 → MallocPlaced (E.area (log ++ [.extCall "malloc" [.mk 64 n] sp]))
        (callMem L a m₀ "malloc" hh S.fty S.es vs) n.toNat p.toNat) →
      MemOK M → AmbJoin M (BytesAmb (ptrFrags q)) → Kept K m₀ M →
      I (.expr (.val (.ptr q) fp) c kk a stk (storePtrMem M bx 0 q), log ++ mallocEvs n p sp) →
      Reach (openLTS L E) I W Q (.expr (.val (.ptr q) fp) c kk a stk (storePtrMem M bx 0 q), log ++ mallocEvs n p sp)) :
    Reach (openLTS L E) I W Q (.expr (.src S.A) c kk a stk m₀, log) := by
  have hrf : ∀ g, tv.ty ≠ .function g := by
    rcases tv with ⟨t, qs, x⟩
    cases t <;> simp [fromVoidPtr] at hvd
    intro g h; cases h
  obtain ⟨blk₀, hb₀, -, hkd₀⟩ := hk.blk
  have hpre : ∀ r, APre ⟨L, a⟩ m₀ S bg r → PreOK L E log r a m₀ := fun r h' =>
    preOK_ext hb₀ hkd₀ (by rw [hE]; exact malloc_preAlways) fun fn args fty' gen' ty' kids y e' hp hkd => by
      obtain ⟨fpf, kas, hrf', hav, he⟩ := h'.pos hv _ _ _ _ _ _ _ _ hp hkd
      exact ⟨_, _, _, fpf, kas, hrf', hav, he⟩
  have hbx : bx < m₀.next := by
    obtain ⟨blk, hb, -⟩ := hlv.slot
    refine Nat.lt_of_not_le fun hle => ?_
    rw [hok.fresh _ hle] at hb; cases hb
  refine reach_mallocCtx (P := APre ⟨L, a⟩ m₀ S bg) μa hc hE hk hrt hrf hab hok hv hfa hz hK hKb
    (fun r h' => h'.not_done)
    (fun r h' => ⟨hpre r h', (h'.redexes hlv hvg htC).plug, (h'.redexes hlv hvg htC).plugRet,
      not_exprConflict_of_reads h'.reads, h'.rmwOpen⟩)
    (fun r h' => h'.pos hv) (fun r h' => h'.progress hv)
    (fun r h' r₀ x r' m' hp hin hred => h'.step hlv hfs hv hp hin hred)
    ?_ hIK .src hI hIc hIr hW ?_
  · intro r fpf kas fp e' h' hp v
    obtain ⟨kx, -, rfl⟩ := h'.plug_call hp
    exact ⟨_, .kid (i := 1) rfl (.kid (i := 0) rfl .here)⟩
  · rintro r e' e'' sp hh p v M fp h' ⟨fpf, kas, fp₀, hp, hfp₀⟩ hpr - hret hpl hokM hjn hKt hI'
    obtain ⟨kx, hpe, rfl⟩ := h'.plug_call hp
    obtain rfl := plugRet_asgCHole hpe hpr
    have hq : ∃ q, v = .ptr q := by
      rcases hret with ⟨-, -, rfl, -⟩ | ⟨-, -, -, ⟨q, rfl, -⟩, -⟩ <;> exact ⟨_, rfl⟩
    obtain ⟨q, rfl⟩ := hq
    have hMbx : M.blocks bx = m₀.blocks bx := (KeepsH.mallocRet hok.fresh hret).old bx hbx
    have hlvM := hlv.of_blocks hMbx
    have hpeM : PE ⟨L, a⟩ M S.lhs kx := by
      obtain ⟨r, t, l, he, -⟩ := hlv.var
      rw [he] at hpe ⊢; exact hpe.var_mem
    exact reach_asgPost hc hlvM hvg htC hIK hkx (.conv hpeM (reads_settleCall hfp₀)) hI' fun fp' hI'' =>
      h sp hh p q M fp' hret hpl hokM (hjn q rfl) hKt hI''

end

/-! ### `x = (T *)malloc(n);` over the frame -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {bg : BlockId} {vs : List Val}
  {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool} {tyg : QualType} {catg : ValueCat}
  {lg : SrcPos} {cst fe' : Bool} {rp : List ConvKind} {tC : QualType} {catC : ValueCat} {lC : SrcPos}
  {tA : QualType} {catA : ValueCat} {lA : SrcPos} {n : BitVec 64} {tv : QualType}

/-- **`x = (T *)malloc(n);` for a local pointer slot `x`** (module
documentation), at the heap mode's frame. The call's premises are
`reach_mallocCtx`'s at the frame's memory `M`, the protected blocks below
the entry memory's `next`. For each return of `q` in the memory `Mr`
(`MallocRet`, as it is), the continuation runs from the store of `q`
into `x`'s slot, the trace extended by the call's events (`mallocEvs`).
It gets: for `n ≠ 0`, the placement, the new block at `M.next` in the
environment's heap (`HeapBlock`, the form `FrT.mallocRet` gives) and
its `HeapBlk`, `p ≠ 0`, the pointer's two forms (`HeapPtr`; the block
pointer, or the ambiguity with an object ending at `p`) and the block
live in the trace; for `n = 0`, `p = 0` and the null pointer; the
summary of the memory after the call (sound, `next` not lower, every
older block as it was, `Kept`); the frame after the call and after the
store; and the store's `KeptOut`. -/
theorem reach_vcg_asgMallocStmt (hF : FrB true L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s)
    (hlay : s.lay = .ptr) {tx : QualType} (hlo : LayOK L A tx .ptr) {lx : SrcPos}
    (hK : ∀ b, K b → b < m₀.next)
    (hKl : ∀ b blk, K b → M.blocks b = some blk → blk.alive = true ∧ 0 < blk.size)
    (hE : E.contract "malloc" = Libc.malloc) (hk : ExtOK L E A "malloc" fty bg es vs M)
    (hrt : fty.ret.ty.nonAtomic = .pointer tv) (hvd : fromVoidPtr (.pointer tv) = true)
    (hvg : fromVoidPtr tyg.ty = true) (htC : ∃ t, tC.ty = .pointer t)
    (hab : ∀ abis, ToAbiList L.target (L.comps A.unit) (L.enums A.unit) M ((argTys es).zip vs) M abis →
      abis = [.mk 64 n])
    (hfa : M.choiceOf M.ambNext = none) (hz : NoEmptyExposed M) (hIK : IKeep I K)
    (hI : I (.stmt (.expr (asgCE (.mk (.var (.local x)) tx .lvalue lx) f es fty gen tyg catg lg cst fe' rp tC catC lC
      tA catA lA)) k A stk M, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "malloc" [.mk 64 n] sp]))
    (hIr : ∀ s sp hh p, MallocAddr n p →
      (n ≠ 0 → MallocPlaced (E.area (log ++ [.extCall "malloc" [.mk 64 n] sp]))
        (callMem L A M "malloc" hh fty es vs) n.toNat p.toNat) →
      I (s, log) → I (s, log ++ mallocEvs n p sp))
    (hW : ∀ c', MallocW c' → W c')
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    (h : ∀ sp hh p q Mr, MallocRet M hh ⟨A.unit, fty, argTys es, vs⟩ n p (.ptr q) Mr →
      (n ≠ 0 → MallocPlaced (E.area (log ++ [.extCall "malloc" [.mk 64 n] sp]))
        (callMem L A M "malloc" hh fty es vs) n.toNat p.toNat) →
      (n ≠ 0 → HeapBlock Mr M.next ∧ HeapBlk Mr M.next n.toNat p.toNat ∧ p ≠ 0 ∧ HeapPtr Mr q M.next ∧
        (q = .blk M.next 0 .whole ∨ ∃ b₁, b₁ ≠ M.next ∧ q = .amb b₁ M.next M.ambNext .whole) ∧
        Libc.mallocLive (log ++ mallocEvs n p sp) p.toNat = true) →
      (n = 0 → p = 0 ∧ q = .addr 0) →
      MemOK Mr → M.next ≤ Mr.next → (∀ b, b < M.next → Mr.blocks b = M.blocks b) → Kept K M Mr →
      FrB true L m₀ A S Mr →
      FrB true L m₀ A (upd S x (.ptr q)) (storePtrMem Mr s.b 0 q) →
      KeptOut [s.b] Mr (storePtrMem Mr s.b 0 q) →
      I (.stmt .null k A stk (storePtrMem Mr s.b 0 q), log ++ mallocEvs n p sp) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (storePtrMem Mr s.b 0 q), log ++ mallocEvs n p sp)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (asgCE (.mk (.var (.local x)) tx .lvalue lx) f es fty gen tyg catg lg cst fe' rp tC catC lC
        tA catA lA)) k A stk M, log) := by
  have hle := hF.base.chain.next_le
  have hnk := hF.notK hK hl
  obtain ⟨hs, hx⟩ := lookL_mem hl
  have hOK := hF.base.slots s hs
  have hsl : SlotAt M s.b 0 8 8 := by have := hOK.val; rw [hlay] at this; exact this.slotAt
  have hlv : AsgPVar ⟨L, A⟩ M (.mk (.var (.local x)) tx .lvalue lx) s.b 8 :=
    ⟨⟨_, _, _, rfl, hx ▸ hOK.loc, hlo.1, hx ▸ hOK.vol, hlo.2⟩, hsl⟩
  refine Only.reachK only_exprS hI <|
    reach_asgMallocS (S := ⟨.mk (.var (.local x)) tx .lvalue lx, f, es, fty, gen, tyg, catg, lg, cst, fe', rp, tC,
      catC, lC, tA, catA, lA, .mk (.var (.local x)) tx .lvalue lx, false, tA, catA, lA⟩) notAsm_discard hE hk hrt hvd
      hvg htC hab hF.base.ok hfa hz (fun b hb => Nat.lt_of_lt_of_le (hK b hb) hle) hKl hIK (hIK.same rfl rfl hI) hIc
      hIr hW hfs hv hlv hnk ?_
  intro sp hh p q Mr fp hret hpl hokM hjn hKt hI'
  have hk₁ : KeepsH M Mr := KeepsH.mallocRet hF.base.ok.fresh hret
  have hF₁ := hF.mallocRet hret hokM
  refine Only.reachK only_discardV hI' (h sp hh p q Mr hret hpl ?_ ?_ hokM hk₁.next_le hk₁.old hKt hF₁
    (hF₁.storePtr hl hlay q hjn) (keptOut_storePtrMem _ _ _ _) (hIK.same rfl rfl hI'))
  · intro hn
    rcases hret with ⟨hn0, -⟩ | ⟨-, hp0, -, ⟨q', hqq, hhp, -, hq'⟩, hhb, -, -⟩
    · exact absurd hn0 hn
    cases hqq
    refine ⟨?_, hhb, hp0, hhp, hq', mallocLive_mallocEvs log sp hn⟩
    obtain ⟨⟨blk, hb, -, -, -, ho, -, he, hsh, -⟩, -⟩ := hhb
    exact ⟨blk, hb, ho, hsh, he⟩
  · intro hn
    rcases hret with ⟨-, hp, hqv, -, -⟩ | ⟨hn', -⟩
    · cases hqv; exact ⟨hp, rfl⟩
    · exact absurd hn hn'

/-! ### `int c = getchar();` over the frame -/

variable {ty : QualType} {cat : ValueCat} {l : SrcPos}

/-- **`T x = getchar();` for an integer slot `x`**, the initialiser the
bare call (`callGE`, no conversion around it) (`reach_getcharG` under
`reach_initEnter`), at the heap mode's frame. The continuation
gets the response's operations, the value returned (`GetcharRes`, the
next byte of the input or `EOF`), the memory after the call `Mr`
(`extMem`: its blocks and `next` as they were, sound, `Kept`), the
frame after the store of the value into `x`'s slot, and the store's
`KeptOut`. -/
theorem reach_vcg_initGetchar (hF : FrB true L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s)
    {nb : Nat} {sg : Bool} {al : Nat} (hlay : s.lay = .int nb sg al) (hd : IntDecl L A x nb sg al)
    {inp : List (BitVec 8)} (hE : E.contract "getchar" = Libc.getcharFrom inp)
    (hk : ExtOK L E A "getchar" fty bg es vs M)
    (hrt : fty.ret.ty.nonAtomic = .int .int) (hsg : L.target.isSigned .int = true)
    (hab : ∀ abis, ToAbiList L.target (L.comps A.unit) (L.enums A.unit) M ((argTys es).zip vs) M abis → abis = [])
    (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.init x #[.store #[] (callGE f es fty gen ty cat l)]) k A stk M, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "getchar" [] sp]))
    (hIr : ∀ s sp hh r ops, (callMem L A M "getchar" hh fty es vs).EnvOps
        (E.area (log ++ [.extCall "getchar" [] sp])) ops (callMem L A M "getchar" hh fty es vs) →
      GetcharRes inp (Libc.doneCalls "getchar" log) r ops →
      I (s, log) → I (s, log ++ [.extCall "getchar" [] sp, .extRet (some (.mk 32 r)) ops]))
    (hW : ∀ c', GetWx c' → W c')
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    (h : ∀ sp hh r ops Mr, (callMem L A M "getchar" hh fty es vs).EnvOps
        (E.area (log ++ [.extCall "getchar" [] sp])) ops (callMem L A M "getchar" hh fty es vs) →
      GetcharRes inp (Libc.doneCalls "getchar" log) r ops →
      Mr = extMem M "getchar" hh ⟨A.unit, fty, argTys es, vs⟩ → Mr.blocks = M.blocks → Mr.next = M.next →
      MemOK Mr → Kept K M Mr →
      FrB true L m₀ A (upd S x (.int (wrapInt sg nb r.toInt))) (storeMem Mr s.b nb r.toInt) →
      KeptOut [s.b] Mr (storeMem Mr s.b nb r.toInt) →
      I (.stmt .null k A stk (storeMem Mr s.b nb r.toInt),
        log ++ [.extCall "getchar" [] sp, .extRet (some (.mk 32 r)) ops]) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (storeMem Mr s.b nb r.toInt),
        log ++ [.extCall "getchar" [] sp, .extRet (some (.mk 32 r)) ops])) :
    Reach (openLTS L E) I W Q (.stmt (.init x #[.store #[] (callGE f es fty gen ty cat l)]) k A stk M, log) := by
  have hnk := hF.notK hK hl
  obtain ⟨hs, hx⟩ := lookL_mem hl
  have hOK := hF.base.slots s hs
  obtain ⟨lv, hlv, hc, hbf, hacc, hvol, -⟩ := hd.lv
  have hcl : CellAt M s.b nb al := by have := hOK.val; rw [hlay] at this; exact this.cellAt
  refine reach_initEnter hIK (hx ▸ hOK.loc) hlv hc hbf hI <|
    reach_getcharG notAsm_init hE hk hrt hsg hab hF.base.ok hIK (hIK.same rfl rfl hI) hIc hIr hW hfs hv ?_
  intro sp hh r ops Mr fp _ _ hops hres hMr hbl hokM hKt hI'
  have hnx : Mr.next = M.next := by subst hMr; rfl
  have hF₁ : FrB true L m₀ A S Mr := by subst hMr; exact hF.keepsH (KeepsH.extMem hF.base.ok.fresh _ _ _) hokM
  have hcr : ReadAt Mr s.b 0 nb al := (cellAt_eqB (congrFun hbl s.b) hcl).readAt
  exact reach_initValInt hIK hnk hc hacc hvol hcr hI'
    (h sp hh r ops Mr hops hres hMr hbl hnx hokM hKt (hF₁.store hl hlay r.toInt) (keptOut_storeMem _ _ _ _)
      (hIK _ _ _ Mr _ rfl rfl (Kept.storeMem hnk _ _) hI'))

end

/-! ### `putchar(cv)` inside an expression -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType}
  {bg : BlockId} {vs : List Val} {c : ExprCont} {kk : Cont} {stk : List Frame}

/-- **`putchar(cv)` inside an expression, where the units read
`stdout`** (`reach_putcharSG` over `reach_extCtx`): `P` is the family of
the expression's forms before the call. Every execution makes the call;
after each return the contract allows, `EOF` included, it goes on with the expression `e''` the
return of the value (`PutcharSRes`, as a signed `int`) plugs, the
memory changed only by the record of the call (`extMem`). -/
theorem reach_putcharSCtx {m₀ : Mem} {so : Nat} {cv : BitVec 32} (P : RExpr → Prop) (μ' : RExpr → Nat)
    (hc : NotAsm c) (hE : E.contract "putchar" = Libc.putcharS so) (hk : ExtOK L E a "putchar" fty bg es vs m₀)
    (hrt : fty.ret.ty.nonAtomic = .int .int) (hsg : L.target.isSigned .int = true)
    (hab : ∀ abis, ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m₀ ((argTys es).zip vs) m₀ abis →
      abis = [.mk 32 cv])
    (hok : MemOK m₀) (hset : ReadsSettled m₀ (Libc.StdoutRange so)) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (hnd : ∀ r, P r → r.done = none)
    (hsh : ∀ r, P r → PreOK L E log r a m₀ ∧ (∀ r₀ x r', Plug r r₀ x r' → InertOrCall L a m₀ r₀) ∧
      (∀ r₀ x r', PlugRet r r₀ x r' → InertOrCall L a m₀ r₀) ∧ ¬ ExprConflict r ∧ r.rmwOpen = false)
    (hpos : ∀ r, P r → ReadyAt f es fty gen ty bg vs r)
    (hprog : ∀ r, P r → (∃ r₀ x r', Plug r r₀ x r' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ m₀ x m₀) ∨
      ∃ fpf kas y e', Reads fpf ∧ ArgVals kas vs ∧ Plug r (readyG f es fty gen ty bg fpf kas) y e')
    (hred : ∀ r, P r → ∀ r₀ x r' m', Plug r r₀ x r' → Inert L a m₀ r₀ → Red ⟨L, a⟩ r₀ m₀ x m' →
      m' = m₀ ∧ P r' ∧ μ' r' < μ' r)
    (hret : ∀ r fpf kas fp e', P r → Plug r (readyG f es fty gen ty bg fpf kas) (.hole fp) e' →
      ∀ v, ∃ e'', PlugRet e' (.hole fp) (.val v fp.settleCall) e'')
    (hIK : IKeep I K) {r₀ : RExpr} (hP₀ : P r₀) (hI : I (.expr r₀ c kk a stk m₀, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "putchar" [.mk 32 cv] sp]))
    (hIr : ∀ s sp hh r ops, (callMem L a m₀ "putchar" hh fty es vs).EnvOps
        (E.area (log ++ [.extCall "putchar" [.mk 32 cv] sp])) ops (callMem L a m₀ "putchar" hh fty es vs) →
      PutcharSRes so cv r ops →
      I (s, log) → I (s, log ++ [.extCall "putchar" [.mk 32 cv] sp, .extRet (some (.mk 32 r)) ops]))
    (hW : ∀ c', PutWx c' → W c')
    (h : ∀ r e' e'' sp hh rv ops M fp, P r →
      (∃ fpf kas fp₀, Plug r (readyG f es fty gen ty bg fpf kas) (.hole fp₀) e' ∧ Reads fp₀) →
      PlugRet e' (.hole fp) (.val (.int rv.toInt) fp.settleCall) e'' →
      (callMem L a m₀ "putchar" hh fty es vs).EnvOps (E.area (log ++ [.extCall "putchar" [.mk 32 cv] sp])) ops
        (callMem L a m₀ "putchar" hh fty es vs) →
      PutcharSRes so cv rv ops → M = extMem m₀ "putchar" hh ⟨a.unit, fty, argTys es, vs⟩ →
      M.blocks = m₀.blocks → MemOK M → Kept K m₀ M →
      I (.expr e'' c kk a stk M, log ++ [.extCall "putchar" [.mk 32 cv] sp, .extRet (some (.mk 32 rv)) ops]) →
      Reach (openLTS L E) I W Q
        (.expr e'' c kk a stk M, log ++ [.extCall "putchar" [.mk 32 cv] sp, .extRet (some (.mk 32 rv)) ops])) :
    Reach (openLTS L E) I W Q (.expr r₀ c kk a stk m₀, log) := by
  refine reach_extCtx (C := Libc.putcharS so) P μ' hc hE (putcharS_retOnly so)
    (fun _ => putcharS_retPlacesAt hok.envClosed hset) hk trivial hnd hsh hpos hprog hred hret hIK hP₀ hI ?_
    (fun _ abis hta => ⟨⟨cv, hab abis hta⟩, hrt⟩) hW ?_
  · intro r e' hh abis sp hr hI' hta
    obtain rfl := hab abis hta
    exact hIc _ sp (hIK _ _ log m₀ _ rfl rfl (Kept.of_blocks rfl (Nat.le_refl _)) hI')
  · intro r e' e'' hh abis sp rr ops m₁ m₂ v fp hr hpl hta hx hal hops hof hpr hIw
    obtain rfl := hab abis hta
    obtain ⟨cv', hcv, r', ops', he, hoo, hres⟩ := hal
    simp only [List.cons.injEq, AbiVal.mk.injEq, and_true, true_and] at hcv
    subst hcv
    cases he
    have hm₁ := envOps_outOps (m := callMem L a m₀ "putchar" hh fty es vs) hok.envClosed hset hoo hops
    subst hm₁
    rw [hrt] at hof
    obtain ⟨rfl, rfl⟩ := ofAbiRet_int hsg hof
    have hKt : Kept K m₀ (callMem L a m₀ "putchar" hh fty es vs).popView := Kept.of_blocks rfl (Nat.le_refl _)
    exact h r e' e'' sp hh r' ops _ fp hr hpl hpr hops ⟨hoo, hres⟩ rfl rfl
      (memOK_popView (memOK_callMem hok (argVals_ambJoin hok hv))) hKt
      (hIr _ sp hh r' ops hops ⟨hoo, hres⟩ (hIK _ _ log m₀ _ rfl rfl hKt hI))

end

/-! ### `putchar(a) != -1`: the syntax -/

/-- `-1` as the frontend gives it: the `signed 32` negation of the
constant 1 of an integer type (`intTy`); the frontend's `int` literal
`-1` (canonio's `EOF`) is one. -/
def NegOneE (N : Ast.Expr) : Prop :=
  ∃ (t₁ : QualType) (c₁ : ValueCat) (l₁ : SrcPos) (tn : QualType) (cn : ValueCat) (ln : SrcPos),
    N = .mk (.unary .neg (.signed 32) (.mk (.intConst 1) t₁ c₁ l₁)) tn cn ln ∧ intTy t₁ = true

section
variable {X : Ctx} {N : Ast.Expr}

theorem NegOneE.val (h : NegOneE N) (m : Mem) : pureVal X m N = some (-1) := by
  obtain ⟨t₁, c₁, l₁, tn, cn, ln, rfl, ht⟩ := h
  simp [pureVal, arithIntOf, intUnary]
  exact ⟨ht, rfl⟩

theorem NegOneE.agree (h : NegOneE N) (m m' : Mem) : ∀ e₀, Sub e₀ N → ValsAgree X m' m e₀ := by
  obtain ⟨t₁, c₁, l₁, tn, cn, ln, rfl, -⟩ := h
  intro e₀ hs
  rcases hs with _ | ⟨hs, hk⟩
  · simp [ValsAgree, Logic.ptrVal, pureVal, locVal]
  · cases hk
    rcases hs with _ | ⟨hs, hk⟩
    · simp [ValsAgree, Logic.ptrVal, pureVal, locVal]
    · cases hk

/-- **`-1`'s forms do not depend on the memory.** -/
theorem NegOneE.pe (h : NegOneE N) {m m' : Mem} {k : RExpr} (hk : PE X m N k) : PE X m' N k :=
  hk.agree (h.agree m m')

/-- `-1` done is `-1`. -/
theorem NegOneE.done (h : NegOneE N) {m : Mem} {k : RExpr} (hk : PE X m N k) {fp : Footprint}
    (hd : k.done = some fp) : k = .val (.int (-1)) fp ∧ Reads fp := by
  obtain ⟨v, fp', hv, hf, rfl⟩ := hk.done_val (by simp [hd]) (by simp [h.val m])
  rw [h.val m] at hv; cases hv
  simp [RExpr.done] at hd; subst hd
  exact ⟨rfl, hf⟩

theorem NegOneE.src (h : NegOneE N) (m : Mem) : PE X m N (.src N) := .src (.inl (by simp [h.val m]))

end

/-- **`G ∘ N`**, the comparison of the call `G` with `N`, of kind
`signed 32` (`int`). -/
structure CNS where
  f : Ast.Expr
  es : Array Ast.Expr
  fty : FunType
  gen : Bool
  tyg : QualType
  catg : ValueCat
  lg : SrcPos
  o : CmpOp
  N : Ast.Expr
  fe : Bool
  ty : QualType
  cat : ValueCat
  loc : SrcPos

namespace CNS
variable (S : CNS)

/-- The call. -/
abbrev G : Ast.Expr := callGE S.f S.es S.fty S.gen S.tyg S.catg S.lg
/-- The comparison's node. -/
abbrev nE : ExprNode := .cmp S.o (.signed 32) S.G S.N S.fe
/-- The comparison. -/
abbrev E : Ast.Expr := .mk S.nE S.ty S.cat S.loc
/-- The call's fields as `AllocNull.lean`'s bundle has them (the others
unused), for its `CallG.plug_call`. -/
abbrev toANS : ANS := ⟨S.f, S.f, S.es, S.fty, S.gen, S.tyg, S.catg, S.lg, false, false, [], S.ty, S.cat, S.loc,
  S.ty, S.cat, S.loc, S.N, S.fe, S.ty, S.cat, S.loc⟩

end CNS

section
variable (X : Ctx) (m : Mem) (S : CNS) (bg : BlockId)

/-- **The comparison before the call.** -/
inductive PCPre : RExpr → Prop
  | src : PCPre (.src S.E)
  | node {kG kN} : CallG X m S.f S.es S.fty S.gen S.tyg S.catg S.lg bg kG → PE X m S.N kN →
      PCPre (.op S.nE S.ty [kG, kN])

end

section
variable (X : Ctx) (M : Mem) (S : CNS) (z : Int)

/-- **The comparison after the return of `z`**, or its value. -/
inductive PCPost : RExpr → Prop
  | node {fp kN} : Reads fp → PE X M S.N kN → PCPost (.op S.nE S.ty [.val (.int z) fp, kN])
  | done {fp} : PCPost (.val (.int (if cmpNum S.o z (-1) then 1 else 0)) fp)

end

/-- The work left before the call. -/
def μc : RExpr → Nat
  | .src (.mk (.cmp _ _ a b _) _ _ _) => μ (.src a) + μ (.src b) + 3
  | .op _ _ [kG, kN] => μ kG + μ kN + 2
  | _ => 0

/-- The work left after the return. -/
def νc : RExpr → Nat
  | .op _ _ [_, kN] => μ kN + 1
  | _ => 0

/-! ### `putchar(a) != -1`: before the call -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : CNS} {bg : BlockId} {vs : List Val}

theorem PCPre.not_done {k : RExpr} (h : PCPre ⟨L, a⟩ m S bg k) : k.done = none := by cases h <;> rfl

theorem PCPre.reads {k : RExpr} (h : PCPre ⟨L, a⟩ m S bg k) : Reads k.touched := by
  cases h with
  | src => exact reads_nil
  | node hG hN => simpa [RExpr.touched, touchedList] using reads_append hG.reads hN.reads

theorem PCPre.rmwOpen {k : RExpr} (h : PCPre ⟨L, a⟩ m S bg k) : k.rmwOpen = false := by
  cases h with
  | src => rfl
  | node hG hN => simp [RExpr.rmwOpen, heldRead, rmwOpenList, hG.rmwOpen, hN.rmwOpen]

theorem PCPre.redexes {k : RExpr} (h : PCPre ⟨L, a⟩ m S bg k) : Redexes L a m k := by
  cases h with
  | src => exact .src (by intros; simp)
  | node hG hN =>
    refine .op (.inl (inert_cmp_pre hG.done)) fun k hk => ?_
    simp at hk; rcases hk with rfl | rfl
    · exact hG.redexes
    · exact .pe hN

theorem PCPre.plug_call {k y k' : RExpr} {fn args fty' gen' ty' kids} (h : PCPre ⟨L, a⟩ m S bg k)
    (hp : Plug k (.op (.call fn args fty' gen') ty' kids) y k') :
    ∃ kN, PE ⟨L, a⟩ m S.N kN ∧ k' = .op S.nE S.ty [y, kN] := by
  cases h with
  | src => cases (plug_src hp).1
  | @node kG kN hG hN =>
    rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, rfl⟩ | ⟨k₁, hp₁, -⟩
    · cases he
    · exact ⟨kN, hN, by rw [CallG.plug_call (S := S.toANS) hG hp₁]⟩
    · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hN; cases he₀

theorem PCPre.pos {k : RExpr} (h : PCPre ⟨L, a⟩ m S bg k) (hv : argVals ⟨L, a⟩ m S.es.toList = some vs) :
    ReadyAt S.f S.es S.fty S.gen S.tyg bg vs k := by
  intro fn args fty' gen' ty' kids y e' hp hkd
  cases h with
  | src => cases (plug_src hp).1
  | node hG hN =>
    rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
    · cases he
    · obtain ⟨-, fpf, kas, hrf, hav, rfl⟩ := hG.call_pos hv hp₁ hkd
      rcases readyG_plug hav hp₁ with ⟨he, -⟩ | ⟨_, _, he⟩
      · exact ⟨fpf, kas, hrf, hav, he⟩
      · cases he
    · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hN; cases he₀

theorem PCPre.progress {k : RExpr} (h : PCPre ⟨L, a⟩ m S bg k) (hv : argVals ⟨L, a⟩ m S.es.toList = some vs) :
    (∃ r₀ x k', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ m x m) ∨
      ∃ fpf kas y k', Reads fpf ∧ ArgVals kas vs ∧ Plug k (readyG S.f S.es S.fty S.gen S.tyg bg fpf kas) y k' := by
  cases h with
  | src => exact .inl ⟨_, _, _, .here, rfl, .unfold rfl⟩
  | node hG hN =>
    rcases hG.progress hv with ⟨r₀, y, k', hp, hb, hr⟩ | ⟨fpf, kas, hrf, hav, rfl⟩
    · exact .inl ⟨_, _, _, .kid (i := 0) rfl hp, hb, hr⟩
    · exact .inr ⟨fpf, kas, .hole [], _, hrf, hav, .kid (i := 0) rfl .here⟩

theorem PCPre.step {k r₀ x k' : RExpr} {m' : Mem} (h : PCPre ⟨L, a⟩ m S bg k) (hnN : NegOneE S.N)
    (hfs : FnG ⟨L, a⟩ m bg S.f (.src S.f)) (hv : argVals ⟨L, a⟩ m S.es.toList = some vs)
    (hp : Plug k r₀ x k') (hin : Inert L a m r₀) (hred : Red ⟨L, a⟩ r₀ m x m') :
    m' = m ∧ PCPre ⟨L, a⟩ m S bg k' ∧ μc k' < μc k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨rfl, .node .src (hnN.src m), by simp [μc]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | node hG hN =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kG', hp', rfl⟩ | ⟨kN', hp', rfl⟩
    · exact (not_red_cmp (.inl hG.done) (fun st e he => by cases hG <;> cases he)
        (fun _ _ h => PE.not_pend (h ▸ hN)) hred).elim
    · obtain ⟨rfl, hG', hlt⟩ := hG.step hfs hv hp' hin hred
      exact ⟨rfl, .node hG' hN, by simp only [μc]; omega⟩
    · obtain ⟨rfl, hN', hlt⟩ := pe_plug_red hN hp' hred
      exact ⟨rfl, .node hG hN', by simp only [μc]; omega⟩

end

/-! ### `putchar(a) != -1`: after the return -/

section
variable {X : Ctx} {m m' : Mem} {o : CmpOp} {A B : Ast.Expr} {fe : Bool} {ty : QualType} {r' : RExpr}

/-- **The integer comparison of two values**: `Red.cmpInt`'s step. -/
theorem red_cmp_int {x y : Int} {f₁ f₂ : Footprint}
    (h : Red X (.op (.cmp o (.signed 32) A B fe) ty [.val (.int x) f₁, .val (.int y) f₂]) m r' m') :
    r' = .val (.int (if cmpNum o x y then 1 else 0)) (f₁ ++ f₂) ∧ m' = m := by
  cases h with
  | cmpInt => exact ⟨rfl, rfl⟩
  | cmpFlt hf => simp [cmpFltOf] at hf
  | cmpCplx => simp_all [cmpCplxOf]
  | @pendLift _ _ _ i _ _ _ _ hi =>
    match i, hi with
    | 0, hi => simp at hi
    | 1, hi => simp at hi
  | _ => simp_all [vmStride]

end

section
variable {L : Linked} {a : Act} {M : Mem} {S : CNS} {z : Int}

theorem PCPost.nc {r : RExpr} (h : PCPost ⟨L, a⟩ M S z r) : ¬ ExprConflict r := by
  cases h with
  | node hf hN =>
    exact not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hf hN.reads)
  | done => rintro ⟨_, _, _, _, _, hp, -⟩; cases (plug_val hp).1

variable (hnN : NegOneE S.N)
include hnN

theorem PCPost.allInert {r : RExpr} (h : PCPost ⟨L, a⟩ M S z r) : AllInert L a M r := by
  cases h with
  | @node fp kN hf hN =>
    refine .op (inert_cmp fun m₁ _ hd => ?_) fun k hk => ?_
    · obtain ⟨f₂, hf₂⟩ := Option.isSome_iff_exists.mp (hd kN (by simp))
      obtain ⟨rfl, hr₂⟩ := hnN.done hN hf₂
      exact ⟨_, _, .cmpInt (by simp [cmpIsInt]) (noConflict_reads (by simp [hf, hr₂]))⟩
    · simp at hk; rcases hk with rfl | rfl
      · exact .val
      · exact .pe hN
  | done => exact .val

theorem PCPost.progress {r : RExpr} (h : PCPost ⟨L, a⟩ M S z r) (hd : r.done = none) :
    ∃ r₀ x r' m', Plug r r₀ x r' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ M x m' := by
  cases h with
  | @node fp kN hf hN =>
    cases hdn : kN.done with
    | none =>
      obtain ⟨r₀, y, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hN hdn
      exact ⟨_, _, _, _, .kid (i := 1) rfl hp, he₀.not_builtin, hred⟩
    | some f₂ =>
      obtain ⟨rfl, hr₂⟩ := hnN.done hN hdn
      exact ⟨_, _, _, _, .here, rfl, .cmpInt (by simp [cmpIsInt]) (noConflict_reads (by simp [hf, hr₂]))⟩
  | done => simp [RExpr.done] at hd

theorem PCPost.step {r r₀ x r' : RExpr} {m' : Mem} (h : PCPost ⟨L, a⟩ M S z r) (hd : r.done = none)
    (hp : Plug r r₀ x r') (hred : Red ⟨L, a⟩ r₀ M x m') : m' = M ∧ PCPost ⟨L, a⟩ M S z r' ∧ νc r' < νc r := by
  cases h with
  | @node fp kN hf hN =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₁, hp', rfl⟩ | ⟨kN', hp', rfl⟩
    · cases hdn : kN.done with
      | none =>
        exact (not_red_cmp (.inr hdn) (fun _ _ h => by cases h) (fun _ _ h => PE.not_pend (h ▸ hN)) hred).elim
      | some f₂ =>
        obtain ⟨rfl, -⟩ := hnN.done hN hdn
        obtain ⟨rfl, rfl⟩ := red_cmp_int hred
        exact ⟨rfl, .done, by simp [νc]⟩
    · obtain ⟨rfl, -⟩ := plug_val hp'; exact (not_red_val hred).elim
    · obtain ⟨rfl, hN', hlt⟩ := pe_plug_red hN hp' hred
      exact ⟨rfl, .node hf hN', by simp only [νc]; omega⟩
  | done => simp [RExpr.done] at hd

end

/-- **After the return of `z`**: every execution compares `z` with `-1`
and ends with the comparison's value, the memory as it was. -/
theorem reach_cmpPost {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
    {L : Linked} {a : Act} {c : ExprCont} {kk : Cont} {stk : List Frame} {M : Mem} {S : CNS} {z : Int}
    (hc : NotAsm c) (hnN : NegOneE S.N) (hIK : IKeep I K) {r : RExpr}
    (hP : PCPost ⟨L, a⟩ M S z r) (hI : I (.expr r c kk a stk M, log))
    (h : ∀ fp, I (.expr (.val (.int (if cmpNum S.o z (-1) then 1 else 0)) fp) c kk a stk M, log) →
      Reach (openLTS L E) I W Q (.expr (.val (.int (if cmpNum S.o z (-1) then 1 else 0)) fp) c kk a stk M, log)) :
    Reach (openLTS L E) I W Q (.expr r c kk a stk M, log) := by
  have hI' : ∀ M' r', M' = M → I (.expr r' c kk a stk M', log) := by
    rintro M' r' rfl; exact hIK.same rfl rfl hI
  refine reach_calls (L := L) (E := E) (log := log) (c := c) (k := kk) (a := a) (stk := stk)
    (fun M' r' => M' = M ∧ PCPost ⟨L, a⟩ M S z r') νc hc (fun M' r' hP' => hI' M' r' hP'.1) ?_ ?_ ?_ ?_ ?_ M r
    ⟨rfl, hP⟩
  · rintro M' r' ⟨rfl, hP'⟩ hd
    cases hP' with
    | done => exact h _ (hI' _ _ rfl)
    | node => simp [RExpr.done] at hd
  · rintro M' r' ⟨rfl, hP'⟩ hd
    have hai := hP'.allInert hnN
    exact ⟨preOK_none fun _ _ _ _ _ _ _ _ hp => hai.noCall hp, fun _ _ _ hp => .inl (hai.plug _ _ _ hp),
      fun _ _ _ hp => .inl (hai.plugRet _ _ _ hp), hP'.nc, fun _ _ _ _ _ _ _ _ hp => (hai.noCall hp).elim⟩
  · rintro M' r' ⟨rfl, hP'⟩ hd
    obtain ⟨r₀, x, r'', m', hp, hb, hred⟩ := hP'.progress hnN hd
    exact step_of_red hP'.nc hb hp hred
  · rintro M' r' ⟨rfl, hP'⟩ hd r₀ x r'' m' hp _ hred
    obtain ⟨rfl, hP'', hlt⟩ := hP'.step hnN hd hp hred
    exact ⟨⟨rfl, hP''⟩, hlt⟩
  · rintro M' r' ⟨rfl, hP'⟩ hd l s hcs
    exfalso
    obtain ⟨fn, args, fty', gen', ty', kids, y, e', hp, -⟩ := callStep_call hcs
    exact (hP'.allInert hnN).noCall hp

/-! ### `putchar(a) != -1`: the expression and the statement -/

/-- The expression the return of `v` plugs, from the waiting one. -/
theorem plugRet_cmpHole {L : Linked} {a : Act} {S : CNS} {m : Mem} {kN : RExpr} {fp₀ fp : Footprint} {v : Val}
    {e : RExpr} (hN : PE ⟨L, a⟩ m S.N kN)
    (hpr : PlugRet (.op S.nE S.ty [.hole fp₀, kN]) (.hole fp) (.val v fp.settleCall) e) :
    e = .op S.nE S.ty [.val v fp₀.settleCall, kN] := by
  rcases plugRet_pair_eq hpr with ⟨he, -⟩ | ⟨k₁, hpr₁, rfl⟩ | ⟨k₂, hpr₂, -⟩
  · cases he
  · obtain ⟨he, rfl⟩ := plugRet_hole hpr₁
    cases he; rfl
  · obtain ⟨e₀, he₀⟩ := plugRet_PE hpr₂ hN; cases he₀

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {c : ExprCont} {kk : Cont} {stk : List Frame} {bg : BlockId} {vs : List Val}

/-- **`putchar(cv) ∘ -1`** (`∘` an integer comparison of kind `int`),
where the units read `stdout`: every execution makes the call, and
after each return of `rv` that `PutcharSRes` allows, `EOF` included,
compares it with `-1`, the memory
changed only by the record of the call. -/
theorem reach_putcharCmpS {S : CNS} {m₀ : Mem} {so : Nat} {cv : BitVec 32}
    (hc : NotAsm c) (hE : E.contract "putchar" = Libc.putcharS so) (hk : ExtOK L E a "putchar" S.fty bg S.es vs m₀)
    (hrt : S.fty.ret.ty.nonAtomic = .int .int) (hsg : L.target.isSigned .int = true)
    (hab : ∀ abis, ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m₀ ((argTys S.es).zip vs) m₀ abis →
      abis = [.mk 32 cv])
    (hok : MemOK m₀) (hset : ReadsSettled m₀ (Libc.StdoutRange so)) (hnN : NegOneE S.N)
    (hIK : IKeep I K) (hI : I (.expr (.src S.E) c kk a stk m₀, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "putchar" [.mk 32 cv] sp]))
    (hIr : ∀ s sp hh r ops, (callMem L a m₀ "putchar" hh S.fty S.es vs).EnvOps
        (E.area (log ++ [.extCall "putchar" [.mk 32 cv] sp])) ops (callMem L a m₀ "putchar" hh S.fty S.es vs) →
      PutcharSRes so cv r ops →
      I (s, log) → I (s, log ++ [.extCall "putchar" [.mk 32 cv] sp, .extRet (some (.mk 32 r)) ops]))
    (hW : ∀ c', PutWx c' → W c')
    (hfs : FnG ⟨L, a⟩ m₀ bg S.f (.src S.f)) (hv : argVals ⟨L, a⟩ m₀ S.es.toList = some vs)
    (h : ∀ sp hh rv ops M fp, (callMem L a m₀ "putchar" hh S.fty S.es vs).EnvOps
        (E.area (log ++ [.extCall "putchar" [.mk 32 cv] sp])) ops (callMem L a m₀ "putchar" hh S.fty S.es vs) →
      PutcharSRes so cv rv ops → M = extMem m₀ "putchar" hh ⟨a.unit, S.fty, argTys S.es, vs⟩ →
      M.blocks = m₀.blocks → MemOK M → Kept K m₀ M →
      I (.expr (.val (.int (if cmpNum S.o rv.toInt (-1) then 1 else 0)) fp) c kk a stk M,
        log ++ [.extCall "putchar" [.mk 32 cv] sp, .extRet (some (.mk 32 rv)) ops]) →
      Reach (openLTS L E) I W Q (.expr (.val (.int (if cmpNum S.o rv.toInt (-1) then 1 else 0)) fp) c kk a stk M,
        log ++ [.extCall "putchar" [.mk 32 cv] sp, .extRet (some (.mk 32 rv)) ops])) :
    Reach (openLTS L E) I W Q (.expr (.src S.E) c kk a stk m₀, log) := by
  obtain ⟨blk₀, hb₀, -, hkd₀⟩ := hk.blk
  have hpre : ∀ r, PCPre ⟨L, a⟩ m₀ S bg r → PreOK L E log r a m₀ := fun r h' =>
    preOK_ext hb₀ hkd₀ (by rw [hE]; exact fun _ _ _ _ => trivial) fun fn args fty' gen' ty' kids y e' hp hkd => by
      obtain ⟨fpf, kas, hrf', hav, he⟩ := h'.pos hv _ _ _ _ _ _ _ _ hp hkd
      exact ⟨_, _, _, fpf, kas, hrf', hav, he⟩
  refine reach_putcharSCtx (P := PCPre ⟨L, a⟩ m₀ S bg) μc hc hE hk hrt hsg hab hok hset hv
    (fun r h' => h'.not_done)
    (fun r h' => ⟨hpre r h', h'.redexes.plug, h'.redexes.plugRet, not_exprConflict_of_reads h'.reads, h'.rmwOpen⟩)
    (fun r h' => h'.pos hv) (fun r h' => h'.progress hv)
    (fun r h' r₀ x r' m' hp hin hred => h'.step hnN hfs hv hp hin hred)
    ?_ hIK .src hI hIc hIr hW ?_
  · intro r fpf kas fp e' h' hp v
    obtain ⟨kN, -, rfl⟩ := h'.plug_call hp
    exact ⟨_, .kid (i := 0) rfl .here⟩
  · rintro r e' e'' sp hh rv ops M fp h' ⟨fpf, kas, fp₀, hp, hfp₀⟩ hpr hops hres hM hbl hokM hKt hI'
    obtain ⟨kN, hN, rfl⟩ := h'.plug_call hp
    obtain rfl := plugRet_cmpHole hN hpr
    exact reach_cmpPost hc hnN hIK (.node (reads_settleCall hfp₀) (hnN.pe hN)) hI' fun fp' hI'' =>
      h sp hh rv ops M fp' hops hres hM hbl hokM hKt hI''

end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {bg : BlockId} {vs : List Val}
  {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool} {tyg : QualType} {catg : ValueCat}
  {lg : SrcPos} {o : CmpOp} {N : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}

/-- **`return putchar(a) ∘ -1;`** (`∘` an integer comparison of kind
`int`; putbyte's `!=`), at the heap mode's frame, where the units read
`stdout` (`Libc.putcharS`, its bytes settled, `ReadsSettled`). The
continuation gets the response's operations, the value returned
(`PutcharSRes`), the memory after the call `Mr` (`extMem`: its blocks
and `next` as they were, sound, `Kept`) and the frame in it, and starts
at `.ret` with the comparison's value (the return from the activation
is the semantics' next step). -/
theorem reach_vcg_retPutcharCmp (hF : FrB true L m₀ A S M) {so : Nat} {cv : BitVec 32}
    (hE : E.contract "putchar" = Libc.putcharS so) (hk : ExtOK L E A "putchar" fty bg es vs M)
    (hrt : fty.ret.ty.nonAtomic = .int .int) (hsg : L.target.isSigned .int = true)
    (hab : ∀ abis, ToAbiList L.target (L.comps A.unit) (L.enums A.unit) M ((argTys es).zip vs) M abis →
      abis = [.mk 32 cv])
    (hset : ReadsSettled M (Libc.StdoutRange so)) (hnN : NegOneE N) (hIK : IKeep I K)
    (hI : I (.stmt (.ret (some (.mk (.cmp o (.signed 32) (callGE f es fty gen tyg catg lg) N fe) ty cat loc))) k A
      stk M, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "putchar" [.mk 32 cv] sp]))
    (hIr : ∀ s sp hh r ops, (callMem L A M "putchar" hh fty es vs).EnvOps
        (E.area (log ++ [.extCall "putchar" [.mk 32 cv] sp])) ops (callMem L A M "putchar" hh fty es vs) →
      PutcharSRes so cv r ops →
      I (s, log) → I (s, log ++ [.extCall "putchar" [.mk 32 cv] sp, .extRet (some (.mk 32 r)) ops]))
    (hW : ∀ c', PutWx c' → W c')
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    (h : ∀ sp hh rv ops Mr, (callMem L A M "putchar" hh fty es vs).EnvOps
        (E.area (log ++ [.extCall "putchar" [.mk 32 cv] sp])) ops (callMem L A M "putchar" hh fty es vs) →
      PutcharSRes so cv rv ops → Mr = extMem M "putchar" hh ⟨A.unit, fty, argTys es, vs⟩ →
      Mr.blocks = M.blocks → Mr.next = M.next → MemOK Mr → Kept K M Mr → FrB true L m₀ A S Mr →
      I (.ret (.int (if cmpNum o rv.toInt (-1) then 1 else 0)) k A stk Mr,
        log ++ [.extCall "putchar" [.mk 32 cv] sp, .extRet (some (.mk 32 rv)) ops]) →
      Reach (openLTS L E) I W Q (.ret (.int (if cmpNum o rv.toInt (-1) then 1 else 0)) k A stk Mr,
        log ++ [.extCall "putchar" [.mk 32 cv] sp, .extRet (some (.mk 32 rv)) ops])) :
    Reach (openLTS L E) I W Q
      (.stmt (.ret (some (.mk (.cmp o (.signed 32) (callGE f es fty gen tyg catg lg) N fe) ty cat loc))) k A stk M,
        log) :=
  Only.reachK only_retSome hI <|
    reach_putcharCmpS (S := ⟨f, es, fty, gen, tyg, catg, lg, o, N, fe, ty, cat, loc⟩) notAsm_ret hE hk hrt hsg hab
      hF.base.ok hset hnN hIK (hIK.same rfl rfl hI) hIc hIr hW hfs hv
      fun sp hh rv ops Mr fp hops hres hMr hbl hokM hKt hI' => by
        have hnx : Mr.next = M.next := by subst hMr; rfl
        have hF₁ : FrB true L m₀ A S Mr := by
          subst hMr; exact hF.keepsH (KeepsH.extMem hF.base.ok.fresh _ _ _) hokM
        exact Only.reachK only_retV hI' (h sp hh rv ops Mr hops hres hMr hbl hnx hokM hKt hF₁ (hIK.same rfl rfl hI'))

end

end VerifiedCC.Logic.VCG
