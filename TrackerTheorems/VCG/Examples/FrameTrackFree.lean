/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.FrameTrackFree

/-!
# A tracked block across `free(e);`

A caller's frame tracks a block `t` (`FrT`, `t ∈ T`; an earlier call that
created `t` is one way to get there), and the caller frees a heap block `b`
that was there at its entry (`b < m₀.next`). After `free(e);`
(`reach_vcgT_freeStmt`), a signed 4-byte read of `t` with alignment 4 at any
offset gives the same optional result as the ghost's. If the rule dropped
the tracked blocks, the ghost, or the entry memory with `b` dead, this
example would fail to check.

The second part runs a block's whole life at or above the entry memory's
`next`. The first example does it in the tracked frame, with `free`'s heap
invariant derived from the program's entry (`heapOK_entry`) rather than
assumed; its execution starts at `free(e);`, `malloc`'s return and the
write given as premises. `malloc` makes
the block (`FrT.mallocRet`), a nonempty write inside it (`FrB.setMem_heap`,
`FrT.setMem`) whose first byte lands at its offset, and `free(e);` of it
(`reach_vcgT_freeTrackedStmt`). The blocks tracked before it stay the old
ghost's throughout. The second example does it in the plain heap frame,
with no tracking: `FrB.mallocRet`, then `FrB.freeRet_ge` of the address
`malloc` returned, the entry memory as it was.
-/

namespace VerifiedCC.Logic.VCG.Examples

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- After `free(e);` of a block below the entry memory's `next`, the
continuation gets the equality of a tracked block's read result with the
ghost's. -/
example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
    {m₀ : Mem} {A : Act} {S : List Scope} {M G : Mem} {T : List BlockId} {k : Cont} {stk : List Frame}
    {bg : BlockId} {vs : List Val} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool}
    {ty : QualType} {cat : ValueCat} {l : SrcPos}
    (hF : FrT true L m₀ A S M G T) (hE : E.contract "free" = Libc.free)
    (hk : ExtOK L E A "free" fty bg es vs M) (hrt : fty.ret.ty.nonAtomic = .void) {q : Ptr} (hvs : vs = [.ptr q])
    {x : BitVec 64}
    (hab : ∀ abis, ToAbiList L.target (L.comps A.unit) (L.enums A.unit) M ((argTys es).zip vs) M abis →
      abis = [.mk 64 x])
    {b : BlockId} {nb : Nat} (hq : HeapPtr M q b) (hl : HeapLive M b nb x.toNat) (hb : b < m₀.next)
    (hH : HeapOK M log)
    (hIK : IKeep I K) (hI : I (.stmt (.expr (callGE f es fty gen ty cat l)) k A stk M, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "free" [.mk 64 x] sp]))
    (hIr : ∀ s sp M', memOf s = some M' → NoHeapAt M' x.toNat → I (s, log) → I (s, log ++ freeEvs x sp))
    (hW : ∀ c', FreeW c' → W c')
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    {t : BlockId} (ht : t ∈ T) (off : Nat)
    (h : ∀ sp M', cellValAt M' t off 4 true 4 = cellValAt G t off 4 true 4 →
      I (.stmt .null k A stk M', log ++ freeEvs x sp) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log ++ freeEvs x sp)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (callGE f es fty gen ty cat l)) k A stk M, log) :=
  reach_vcgT_freeStmt hF hE hk hrt hvs hab hq hl hb hH hIK hI hIc hIr hW hfs hv
    fun sp _ M' _ _ hT hI' =>
      have hT' : FrT true L (freeEntry m₀ M b) A S M' G T := hT
      h sp M' (hT'.cellValAt ht off 4 true 4) hI'

/-- **A tracked block's life, its heap invariant from the program's entry**
(the execution checked starts at `free(e);`; the startup, `malloc`'s
return and the write are premises): the frame's
memory `M` is the startup memory `ms` after a call in that allocates
nothing (`Libc.NoAllocs`, as `Libc.noEntryAlloc` asks), `malloc` makes
`t = M.next` of `n` bytes, a nonempty write of `bs` at `off` inside it
(`off + bs.length ≤ n`) puts `bs`'s first byte at `off`, and `free(e);`
frees it. `free`'s heap invariant (`HeapOK`) is not a premise: it holds
at the entry (`heapOK_entry`), `malloc`'s return keeps it at the trace
with its events (`heapOK_malloc`), and so does the write. The
continuation gets the written byte in the object, the frame over the
entry memory after the write, with `t` no longer tracked, and every block
tracked before the `malloc` still the old ghost's. -/
example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
    {m₀ : Mem} {A : Act} {S : List Scope} {M G : Mem} {T : List BlockId} {k : Cont} {stk : List Frame}
    {bg : BlockId} {vs : List Val} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool}
    {ty : QualType} {cat : ValueCat} {l : SrcPos}
    (hF : FrT true L m₀ A S M G T)
    -- the `malloc` call's return
    {hm : Nat} {cm : ExtCall} {n p : BitVec 64} {v : Val} {M₁ : Mem} (hmr : MallocRet M hm cm n p v M₁)
    (hn : n ≠ 0) (hok₁ : MemOK M₁)
    -- a nonempty write inside the new block
    {off : Nat} {bs : List AByte} (hst : StoreOK M₁ M.next bs) (hbs : AmbJoin M₁ (BytesAmb bs))
    (hbs0 : bs ≠ []) (hin : off + bs.length ≤ n.toNat)
    -- `free(e);` of it, at the memory after the store
    (hE : E.contract "free" = Libc.free)
    (hk : ExtOK L E A "free" fty bg es vs (VerifiedCC.Logic.setMem M₁ M.next off bs))
    (hrt : fty.ret.ty.nonAtomic = .void) {q : Ptr} (hvs : vs = [.ptr q]) {x : BitVec 64}
    (hab : ∀ abis, ToAbiList L.target (L.comps A.unit) (L.enums A.unit) (VerifiedCC.Logic.setMem M₁ M.next off bs)
      ((argTys es).zip vs) (VerifiedCC.Logic.setMem M₁ M.next off bs) abis → abis = [.mk 64 x])
    {nb : Nat} (hq : HeapPtr (VerifiedCC.Logic.setMem M₁ M.next off bs) q M.next)
    (hl : HeapLive (VerifiedCC.Logic.setMem M₁ M.next off bs) M.next nb x.toNat)
    -- the program's entry, and the trace after `malloc`'s events
    {ms : Mem} {Ae : Nat → Prop} {ops : List EnvOp} (hms : InitMem L ms) (hops : ms.EnvOps Ae ops M)
    (hna : Libc.NoAllocs ops) {log₀ : List Event} {sp₀ : Nat} (hlog : log = log₀ ++ mallocEvs n p sp₀)
    (hIK : IKeep I K)
    (hI : I (.stmt (.expr (callGE f es fty gen ty cat l)) k A stk (VerifiedCC.Logic.setMem M₁ M.next off bs), log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "free" [.mk 64 x] sp]))
    (hIr : ∀ s sp M', memOf s = some M' → NoHeapAt M' x.toNat → I (s, log) → I (s, log ++ freeEvs x sp))
    (hW : ∀ c', FreeW c' → W c')
    (hfs : FnG ⟨L, A⟩ (VerifiedCC.Logic.setMem M₁ M.next off bs) bg f (.src f))
    (hv : argVals ⟨L, A⟩ (VerifiedCC.Logic.setMem M₁ M.next off bs) es.toList = some vs)
    (h : (∃ blk, (VerifiedCC.Logic.setMem M₁ M.next off bs).blocks M.next = some blk ∧ off < blk.size ∧
        blk.contents off = bs.headD .undef) →
      ∀ sp M', FrB true L (VerifiedCC.Logic.setMem m₀ M.next off bs) A S M' →
      (∀ u ∈ T, M'.blocks u = G.blocks u) →
      I (.stmt .null k A stk M', log ++ freeEvs x sp) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log ++ freeEvs x sp)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (callGE f es fty gen ty cat l)) k A stk (VerifiedCC.Logic.setMem M₁ M.next off bs), log) := by
  have hw : ∃ blk, (VerifiedCC.Logic.setMem M₁ M.next off bs).blocks M.next = some blk ∧ off < blk.size ∧
      blk.contents off = bs.headD .undef := by
    rcases hmr with ⟨hn0, -⟩ | ⟨-, -, -, -, ⟨⟨blk, hb, -, hsz, -⟩, -⟩, -, -⟩
    · exact absurd hn0 hn
    obtain ⟨b₀, bs', rfl⟩ := List.exists_cons_of_ne_nil hbs0
    refine ⟨Mem.setBytes blk off (b₀ :: bs'), by simp [setMem_blocks, hb], ?_, ?_⟩
    · simp only [Mem.setBytes, List.length_cons] at hin ⊢; bomega
    · simp [Mem.setBytes]
  have hH : HeapOK (VerifiedCC.Logic.setMem M₁ M.next off bs) log := by
    subst hlog
    exact (HeapSame.setMem _ _ _ _).ok
      (heapOK_malloc hmr (fun _ => mallocLive_mallocEvs log₀ sp₀ hn) (heapOK_entry hms hops hna _))
  obtain ⟨hT₁, hold, hhb⟩ := hF.mallocRet hmr hn hok₁
  have hT₂ := hT₁.setMem (hT₁.fr.setMem_heap hhb hst off hbs)
  refine reach_vcgT_freeTrackedStmt hT₂ hE hk hrt hvs hab hq hl (List.mem_cons_self ..) hH hIK hI hIc hIr hW
    hfs hv fun sp _ M' _ _ hT₃ hI' => h hw sp M' hT₃.fr (fun u hu => ?_) hI'
  have hu' : u ≠ M.next := Nat.ne_of_lt (hF.lt hu)
  have hmem : u ∈ (M.next :: T).filter (· ≠ M.next) := List.mem_filter.mpr ⟨List.mem_cons_of_mem _ hu, by simpa using hu'⟩
  rw [hT₃.trk u hmem, setMem_blocks]
  split
  · next e => exact absurd e hu'
  · exact hold u hu

/-- **An untracked block's life in the heap frame**: `malloc` makes
`M.next` at address `p` (`FrB.mallocRet`), and `free` of that address
(`FreeRet … p M.next …`, `FrB.freeRet_ge`) keeps the frame over the same
entry memory. The block is at or above that memory's `next`, so
`FrB.freeRet` cannot free it. -/
example {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} (hF : FrB true L m₀ A S M)
    {hm : Nat} {cm : ExtCall} {n p : BitVec 64} {v : Val} {M₁ : Mem} (hmr : MallocRet M hm cm n p v M₁)
    (hn : n ≠ 0) (hok₁ : MemOK M₁)
    {hh : Nat} {c : ExtCall} {M₂ : Mem} (hfr : FreeRet M₁ hh c p M.next M₂)
    (hok₂ : MemOK M₂) : FrB true L m₀ A S M₂ := by
  have hF₁ := hF.mallocRet hmr hok₁
  have ⟨hp, hhb⟩ : p ≠ 0 ∧ HeapBlock M₁ M.next := by
    rcases hmr with ⟨hn0, -⟩ | ⟨-, hp, -, -, ⟨⟨blk, hb, -, -, -, ho, -, he, hsh, -⟩, -⟩, -, -⟩
    · exact absurd hn0 hn
    · exact ⟨hp, blk, hb, ho, hsh, he⟩
  exact hF₁.freeRet_ge hfr hp hF.base.chain.next_le hhb hok₂

end VerifiedCC.Logic.VCG.Examples
