/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachStore
import TrackerTheorems.VCG.CompoundLt
import TrackerTheorems.VCG.ReachIncAsg
import TrackerTheorems.VCG.ReachPtrCompound
import TrackerTheorems.VCG.ReachIncIdx
import TrackerTheorems.VCG.HeapDest
import VerifiedCCLogic.AssignPreInc

/-!
# Stores into the environment's heap through an index or a pointer step

nauty's `DYNALLOC1` keeps a static pointing to a block of the
environment's heap (`HeapBlock`). A call whose request exceeds the saved
capacity frees the old block, if any, and on a successful `malloc`
points the static to a new block, at or past the entry memory's `next`
of the frame it runs in; a call whose request fits keeps the old block,
which is below the `next` of the entry memory of any frame entered after
its allocation. The rules here start from an established frame. A
heap block may lie on either side of the entry memory's `next` (`next`
bounds only the protected blocks, `hK`), so they cover both cases; a
destination that is not a heap block must be below `next` (`HeapDest`).
The `Lt` rules (`reach_vcg_compoundLt`) need the block below `next`.

For `*(O ± I) = R` the element's block is a destination (`HeapDest`: a
heap block, or a block below the entry memory's `next`), and `O`'s value
may be an ambiguous pointer (`IAS.AsgH`): the pointer addition commits
its class, a class of a pointer the list `E` names (or the commit is a
no-op), and the rule goes on with `M`'s choices so changed (`HInv M E`).
`O` and `R` must be blind to the choices (`ChoiceBlind`) unless the
commit is a no-op. `IAS.OK.asgH` is the literal case.
For `lhs op= rhs` and `*I = R` the destination is a heap block reached
through a literal block pointer (`.blk`); where a rule asks only the
destination (`lhs op= rhs`, as `p[1] += 1`), a base holding an ambiguity
committed to its upper block reaches it by `addPtr`. For a plain
assignment through a cell holding an ambiguous `malloc` result (`.amb`),
the view-lift twin is `reach_vcg_assignHHeapInt` (`HeapAssign.lean`);
these two forms have no view-lift twin through an ambiguous pointer.

* `reach_vcg_asgIncHeap`: `*(O ± I) = R;` for `I` a prefix or postfix
  `++`/`--` on an integer variable, the element `O` plus or minus the
  value of `I`, scaled by the element size (`workperm[nnt++] = i;` is
  the postfix case, `bucket[--bmin] = 0;` a prefix one through an
  ambiguous `bucket`). This is `reach_asgIncStmtH` with the variable an
  integer slot of the frame, the element in a destination block.
* `reach_vcg_compoundHeap`: `lhs op= rhs;` into a heap block (nauty's
  `ADDELEMENT`, `s[SETWD(p)] |= BITT[SETBT(p)]`).
* `reach_asgPInc`, `reach_asgPIncStmtH`: the `Reach` twins of
  `exec_asgPInc` and `exec_asgPIncStmt` (`*--es_ = 0;`, nauty's
  `EMPTYSET0`). `reach_vcg_asgPIncHeap`: the statement with `es_` a
  pointer slot of the frame, the element in a heap block.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- A heap block stays one when another block is written. -/
theorem HeapBlock.setMem_ne {M : Mem} {b b' : BlockId} (hh : HeapBlock M b) (hne : b ≠ b') (off : Nat)
    (bs : List AByte) : HeapBlock (VerifiedCC.Logic.setMem M b' off bs) b := by
  rwa [HeapBlock, setMem_blocks_ne hne]

/-- A heap block stays one when another block's integer cell is stored. -/
theorem HeapBlock.storeMem_ne {M : Mem} {b b' : BlockId} (hh : HeapBlock M b) (hne : b ≠ b') (n : Nat) (v : Int) :
    HeapBlock (VerifiedCC.Logic.storeMem M b' n v) b := by
  rwa [HeapBlock, storeMem_blocks_ne hne]

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-! ### The stored bytes join the memory -/

/-- **An assignment's bytes join the memory after `I`'s store and the
commit of `q`'s class**: an integer's hold no fragment; a pointer `R`
evaluates to agrees there (`IAS.AsgH.agRH`), so it is held there
(`ptrVal_held`). -/
theorem _root_.VerifiedCC.Logic.IAS.AsgH.ambJoin {a : Act} {S : IAS} {q : Ptr} (hS : S.AsgH L a M q)
    (hok : MemOK (S.mS L.target (M.commit q true))) :
    AmbJoin (S.mS L.target (M.commit q true)) (BytesAmb S.bs) := by
  have he := hS.enc
  rcases hS.val with ⟨n, sg, v, hc, hw, -, -⟩ | ⟨p, hc, hw, -, hp⟩
  · rw [hc, hw] at he; simp only [Mem.encode, Option.some.injEq] at he; rw [← he]
    exact AmbJoin.noFrag (by simp)
  · have hp' : ptrVal ⟨L, a⟩ (S.mS L.target (M.commit q true)) S.R = some p := by
      rw [(hS.agRH (M₀ := S.mS L.target M) (.inr rfl) (.inr (storeMem_commit _ _ _ _ _ _)) _ .refl).2.1, hp]
    rcases hc with hc | hc <;> rw [hc, hw] at he <;> simp only [Mem.encode, Option.some.injEq] at he <;> rw [← he] <;>
      exact hok.ambJoin_ptr (ptrVal_held _ hp')

/-- **The same for `*I = R`**, after `I`'s store (`PAS.OK.agR`). -/
theorem _root_.VerifiedCC.Logic.PAS.OK.ambJoin {a : Act} {S : PAS} (hS : S.OK L a M) (hok : MemOK (S.mS M)) :
    AmbJoin (S.mS M) (BytesAmb S.bs) := by
  have he := hS.enc
  rcases hS.val with ⟨n, sg, v, hc, hw, -, -⟩ | ⟨q, hc, hw, -, hq⟩
  · rw [hc, hw] at he; simp only [Mem.encode, Option.some.injEq] at he; rw [← he]
    exact AmbJoin.noFrag (by simp)
  · have hq' : ptrVal ⟨L, a⟩ (S.mS M) S.R = some q := by rw [(hS.agR _ .refl).2.1, hq]
    rcases hc with hc | hc <;> rw [hc, hw] at he <;> simp only [Mem.encode, Option.some.injEq] at he <;> rw [← he] <;>
      exact hok.ambJoin_ptr (ptrVal_held _ hq')

/-- **`I`'s new pointer is a block pointer** (`addPtr_blk`), so its
fragments join any memory. -/
theorem _root_.VerifiedCC.Logic.PAS.OK.ambJoin_q' {a : Act} {S : PAS} (hS : S.OK L a M) {M' : Mem} :
    AmbJoin M' (BytesAmb (ptrFrags S.q')) := by
  obtain ⟨b, o, sb, e⟩ := VerifiedCC.Logic.addPtr_blk hS.inc.add
  rw [e]; amb_none

/-! ### `*(O ± I) = R;`, `I` an integer increment -/

/-- **`IAS.OK`'s premises are `IAS.AsgH`'s**, through `O`'s block
pointer, whose commit changes nothing. -/
theorem _root_.VerifiedCC.Logic.IAS.OK.asgH {a : Act} {S : IAS} (hS : S.OK L a M) :
    S.AsgH L a M (.blk S.bo S.o0 .whole) := by
  have hadd := hS.add
  have hkk : S.kk L.target = (if S.sub then -S.vI L.target else S.vI L.target) * S.sz := rfl
  generalize (if S.sub then -S.vI L.target else S.vI L.target) * S.sz = kk at hadd hkk
  simp only [addPtr] at hadd
  split at hadd
  · rename_i blk hb
    split at hadd
    · rename_i hc
      obtain ⟨hal, hobj, ho0, hpos, hle⟩ := hc
      simp only [Option.some.injEq, IAS.q, Ptr.blk.injEq] at hadd
      obtain ⟨-, hoff, -⟩ := hadd
      exact
        { ptr :=
            { inc := hS.inc, ptr := hS.ptr, pto := .blk _ _, blk := ⟨blk, hb, hal, hobj, ho0, by omega⟩
              add := by omega, fix := .inr ⟨rfl, rfl⟩, ne := hS.ne, vol := hS.vol, agO := hS.agO, avO := hS.avO
              blO := .inl rfl }
          acc := hS.acc, slot := hS.slot, enc := hS.enc, val := hS.val, agR := hS.agR, avR := hS.avR
          blR := .inl rfl }
    · cases hadd
  · cases hadd

/-- A write's soundness asks only the memory's blocks. -/
theorem StoreOK.of_blocks {M M' : Mem} {b : BlockId} {bs : List AByte} (h : StoreOK M b bs)
    (e : M'.blocks = M.blocks) : StoreOK M' b bs := by
  simpa only [StoreOK, ShareableBytes, e] using h

/-- **`*(O ± I) = R;` into a destination block** (`workperm[nnt++] = i;`,
and `bucket[--bmin] = 0;` through a static holding an ambiguous `malloc`
result). `I` is a `++`/`--` on the variable `x`, an integer slot of the
frame (`S.bx` its block, `S.n` its width), and `O`'s value `q` points into
the element's block `S.bo` (`IAS.AsgH`), a destination (`HeapDest`): a
heap block, or a block below the entry memory's `next`. The pointer
addition commits `q`'s class, a no-op when it has a choice (`q` a block
pointer included), else the class of a pointer the list `E` names
(`hqE`; `E` only accounts for the choices changed). `M₁` is `M` with that
commit applied, so `HInv M E M₁`, equal to `M` but for its choices, as the
entry memory `m₀'` is to `m₀` with the same choices; the final memory is
`M₁` with `I`'s store and the element's bytes written (the run need not
pass through `M₁` itself). Pointer bytes need a heap block
the write keeps sound (`StoreOK`); integer bytes may go to any
destination. The frame holds after both stores: `x`'s slot takes the
stored value wrapped to its cell, and the element's bytes are written
into both the memory and the entry memory (a no-op on the entry memory
when the block is not there, as when it was allocated after the frame's
entry). `O` and `R` must be blind to the choices unless the commit is a
no-op (`IAS.PtrH.blO`, `IAS.AsgH.blR`). -/
theorem reach_vcg_asgIncHeap (hIK : IKeep I K) (hF : FrB heap L m₀ A Sc M) {S : IAS} {q : Ptr}
    (hS : S.AsgH L A M q) {E : List HCell} (hqE : (∃ c ∈ E, c.q = q) ∨ M.commit q true = M) {E' : EnvSpec}
    {x : String} {s : Slot} (hl : look Sc x = some s) (hlay : s.lay = .int S.n S.s S.al) (hbx : S.bx = s.b)
    (hd : HeapDest m₀ M S.bo)
    (hst : (HeapBlock M S.bo ∧ StoreOK (S.mS L.target M) S.bo S.bs) ∨ ∃ xs : List (BitVec 8), S.bs = xs.map AByte.int)
    (hKo : ¬ K S.bo) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr S.A) k A stk M, log))
    (h : ∀ m₀' M₁, M₁ = M.commit q true → HInv M E M₁ → m₀' = { m₀ with ambChoice := M₁.ambChoice } →
      FrB heap L (VerifiedCC.Logic.setMem m₀' S.bo S.off S.bs) A (upd Sc x (.int (wrapInt S.s S.n (S.wI L.target))))
        (VerifiedCC.Logic.setMem (S.mS L.target M₁) S.bo S.off S.bs) →
      (∀ b', K b' → b' < (VerifiedCC.Logic.setMem m₀' S.bo S.off S.bs).next) →
      HeapDest (VerifiedCC.Logic.setMem m₀' S.bo S.off S.bs)
        (VerifiedCC.Logic.setMem (S.mS L.target M₁) S.bo S.off S.bs) S.bo →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem (S.mS L.target M₁) S.bo S.off S.bs), log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk (VerifiedCC.Logic.setMem (S.mS L.target M₁) S.bo S.off S.bs), log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr S.A) k A stk M, log) := by
  have hHI : HInv M E (M.commit q true) := by
    rcases hqE with ⟨c, hc, rfl⟩ | e
    · exact (HInv.refl M E).commit hc
    · rw [e]; exact HInv.refl M E
  obtain ⟨m₀', hF', -, hn, f, hM₁, hm₀'⟩ := hF.heapInv hHI
  have hF₁ : FrB heap L m₀' A (upd Sc x (.int (wrapInt S.s S.n (S.wI L.target))))
      (S.mS L.target (M.commit q true)) := by
    simpa [IAS.mS, hbx] using hF'.store hl hlay (S.wI L.target)
  have hcb : (S.mS L.target (M.commit q true)).blocks = (S.mS L.target M).blocks := by
    simp only [IAS.mS, storeMem_commit]; rw [commit_eq]
  have hbl : (S.mS L.target (M.commit q true)).blocks S.bo = M.blocks S.bo := by
    rw [hcb]; exact storeMem_blocks_ne hS.ptr.ne
  have hd₁ : HeapDest m₀' (S.mS L.target (M.commit q true)) S.bo := by
    rcases hd with ⟨blk, hb, hk⟩ | hb
    · exact .inl ⟨blk, by rw [hbl]; exact hb, hk⟩
    · exact .inr (by rw [hn]; exact hb)
  have hF₂ : FrB heap L (VerifiedCC.Logic.setMem m₀' S.bo S.off S.bs) A
      (upd Sc x (.int (wrapInt S.s S.n (S.wI L.target))))
      (VerifiedCC.Logic.setMem (S.mS L.target (M.commit q true)) S.bo S.off S.bs) := by
    rcases hst with ⟨⟨blk, hb, hk⟩, hso⟩ | ⟨xs, hxs⟩
    · have hh₁ : HeapBlock (S.mS L.target (M.commit q true)) S.bo := ⟨blk, by rw [hbl]; exact hb, hk⟩
      exact hF₁.setMemAt (StoreOK.of_blocks hso hcb)
        (hF₁.heap_notSlot hh₁) S.off (hS.ambJoin hF₁.base.ok)
    · rw [hxs]; exact hF₁.setMemDest hd₁ xs S.off
  exact reach_asgIncStmtH hIK hS (hbx ▸ hF.notK hK hl) hKo hI fun hI' =>
    h m₀' _ rfl hHI (by rw [hM₁]; exact hm₀') hF₂ (by simpa [hn] using hK) (hd₁.setMem _ _ _) hI'

/-! ### `lhs op= rhs;` -/

variable {lhs rhs : Ast.Expr} {o : ArithOp} {kd : ArithKind} {ct : QualType} {tc fc : ConvKind} {b off n : Nat}
  {s : Bool} {al : Nat} {x y z : Int} {kl : IntKind} {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}

/-- **`lhs op= rhs;` into a block of the environment's heap** (nauty's
`ADDELEMENT`). Its bytes are integers (`StoreOK.ints`). The frame holds
after the store, written into both the memory and the entry memory (a
no-op on the entry memory when the block is not there), whether the
block is below the entry memory's `next` or at or past it
(`FrB.setMemAt`). -/
theorem reach_vcg_compoundHeap (hIK : IKeep I K) (hF : FrB heap L m₀ A Sc M)
    (ha : CpdL ⟨L, A⟩ M lhs rhs o kd ct tc fc b off n s al x y z kl) (hh : HeapBlock M b)
    (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) k A stk M, log))
    (h : FrB heap L (VerifiedCC.Logic.setMem m₀ b off (cpdLBytes n (convInt L.target kl z))) A Sc
        (VerifiedCC.Logic.setMem M b off (cpdLBytes n (convInt L.target kl z))) →
      (∀ b', K b' → b' < (VerifiedCC.Logic.setMem m₀ b off (cpdLBytes n (convInt L.target kl z))).next) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem M b off (cpdLBytes n (convInt L.target kl z))), log) →
      Reach (openLTS L E) I W Q
        (.stmt .null k A stk (VerifiedCC.Logic.setMem M b off (cpdLBytes n (convInt L.target kl z))), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) k A stk M, log) :=
  reach_compoundLStmt hIK ha hKb hI (h (hF.setMemAt StoreOK.ints (hF.heap_notSlot hh) off) (by simpa using hK))

end

/-! ### `*I = R`, `I` a pointer increment -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {m : Mem} {S : PAS}

/-- Every memory of the evaluation keeps `K` of the start's. -/
theorem PAF.kept (hx : ¬ K S.bx) (ho : ¬ K S.bo) {r : RExpr} {M : Mem} (h : PAF L a m S r M) : Kept K m M := by
  cases h with
  | node h =>
    cases h with
    | vd => exact Kept.setMem hx _ _
    | _ => exact Kept.refl _
  | done => exact (Kept.setMem hx _ _).trans (Kept.setMem ho _ _)
  | pA => exact Kept.setMem hx _ _
  | pI => exact Kept.setMem ho _ _
  | _ => exact Kept.refl _

/-- **`*I = R` evaluates silently** to `R`'s value, `I`'s store made and
the bytes written, neither block protected (`exec_asgPInc`). -/
theorem reach_asgPInc (hIK : IKeep I K) (hS : S.OK L a m) {ec : ExprCont} {k : Cont} {stk : List Frame}
    (hc : NotAsm ec) (hx : ¬ K S.bx) (ho : ¬ K S.bo) (hI : I (.expr (.src S.A) ec k a stk m, log))
    (hk : ∀ fp, I (.expr (.val S.w fp) ec k a stk (setMem (S.mS m) S.bo S.off S.bs), log) →
      Reach (openLTS L E) I W Q (.expr (.val S.w fp) ec k a stk (setMem (S.mS m) S.bo S.off S.bs), log)) :
    Reach (openLTS L E) I W Q (.expr (.src S.A) ec k a stk m, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src S.A) ec k a stk m) rfl (PAF L a m S) (paW S.lv S.R) ?_ ?_ ?_ hI ?_
    _ _ .src
  · intro r M h; exact PAF.kept hx ho h
  · intro r M h hd
    obtain ⟨r₀, x, k', M', hp, hred, hb⟩ := h.exists hS hd
    exact step_of_red h.nc hb hp hred
  · intro r M h hd l st hs
    obtain ⟨rfl, r₀, x, r', M', hp, hred, rfl⟩ := step_inert (fun _ _ _ hp => h.inert hS hp)
      (fun _ _ _ hp => h.inertRet hS hp) h.nc hd hc hs
    obtain ⟨h', hw'⟩ := h.step hS hp hred
    exact ⟨rfl, r', M', rfl, h', hw'⟩
  · intro r M h hd hI'
    cases h with
    | done => exact hk _ hI'
    | _ => simp [RExpr.done] at hd

/-- **The statement `*I = R;`** (`exec_asgPIncStmt`; `*--es_ = 0;`). -/
theorem reach_asgPIncStmtH (hIK : IKeep I K) (hS : S.OK L a m) {k : Cont} {stk : List Frame} (hx : ¬ K S.bx)
    (ho : ¬ K S.bo) (hI : I (.stmt (.expr S.A) k a stk m, log))
    (h : I (.stmt .null k a stk (setMem (S.mS m) S.bo S.off S.bs), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (setMem (S.mS m) S.bo S.off S.bs), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr S.A) k a stk m, log) :=
  Only.reachSame hIK only_exprS rfl rfl hI fun hI₀ =>
    reach_asgPInc hIK hS notAsm_discard hx ho hI₀ fun _ hI₁ => Only.reachSame hIK only_discardV rfl rfl hI₁ h

end

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`*I = R;` into a block of the environment's heap**, `I` a `++`/`--`
on a pointer slot `p` of the frame (`*--es_ = 0;`, nauty's
`EMPTYSET0`). The frame holds after both stores: `p`'s slot takes the
moved pointer, and the element's bytes are written into both the memory
and the entry memory (a no-op on the entry memory when the block is not
there). -/
theorem reach_vcg_asgPIncHeap (hIK : IKeep I K) (hF : FrB heap L m₀ A Sc M) {S : PAS} (hS : S.OK L A M)
    {x : String} {s : Slot} (hl : look Sc x = some s) (hlay : s.lay = .ptr) (hbx : S.bx = s.b)
    (hh : HeapBlock M S.bo) (hst : StoreOK (S.mS M) S.bo S.bs) (hKo : ¬ K S.bo) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr S.A) k A stk M, log))
    (h : FrB heap L (VerifiedCC.Logic.setMem m₀ S.bo S.off S.bs) A (upd Sc x (.ptr S.q'))
        (VerifiedCC.Logic.setMem (S.mS M) S.bo S.off S.bs) →
      (∀ b', K b' → b' < (VerifiedCC.Logic.setMem m₀ S.bo S.off S.bs).next) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem (S.mS M) S.bo S.off S.bs), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (VerifiedCC.Logic.setMem (S.mS M) S.bo S.off S.bs), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr S.A) k A stk M, log) := by
  have hF₁ : FrB heap L m₀ A (upd Sc x (.ptr S.q')) (S.mS M) := by
    simpa [PAS.mS, hbx] using hF.storePtr hl hlay S.q' hS.ambJoin_q'
  have hh₁ : HeapBlock (S.mS M) S.bo := hh.setMem_ne hS.ne 0 _
  exact reach_asgPIncStmtH hIK hS (hbx ▸ hF.notK hK hl) hKo hI
    (h (hF₁.setMemAt hst (hF₁.heap_notSlot hh₁) S.off (hS.ambJoin hF₁.base.ok)) (by simpa using hK))

end

end VerifiedCC.Logic.VCG
