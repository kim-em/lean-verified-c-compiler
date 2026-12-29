/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ZeroFnAsg
import TrackerTheorems.VCG.Examples.ZeroPtrAsg

/-!
# A null function pointer held as zero bytes, assigned

Regressions for `VCG/ZeroFnAsg.lean`, on a hand-built version of the
nauty.c:394 expression of the frozen AST (`NautyCanon/Program.lean`):
`usernodeproc = options->usernodeproc;`, the global `usernodeproc`
assigned member 11 (offset 64) of `*options` (composite `optionblk`), both
of the same function pointer type, with no cast. The function type is a
parameter and the source positions are default; the correspondence to the
frozen record is not checked. nauty.c:395-397 and 399 have the same shape,
each with its own member, global and function pointer type (frozen type
entries 82, 86, 90 and 92; this one's is 88).

* the statement over a frame of either mode: `usernodeproc` takes
  `.addr 0`, which its cell then holds.
* the premise `ZeroCell` of `options->usernodeproc`, discharged from the
  block of `DEFAULTOPTIONS_GRAPH`'s bytes (`defaultOptBlk`, nauty.h:1224),
  whose `usernodeproc` is `NULL`.
* the read leaves the memory as it is: the evaluation the rule runs
  (`ZFn.rv`) ends in the memory it starts from.
-/

namespace VerifiedCC.Logic.VCG.Examples.ZeroFnAsgEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run VerifiedCC.Logic.VCG.Examples.ZeroPtrEx VerifiedCC.Logic.VCG.Examples.ZeroPtrAsgEx

/-- `options->usernodeproc`: member 11 of `*options` (composite `oc`,
`optionblk`), a pointer to a function of type `f`. -/
abbrev nodeLv (oT : QualType) (oc : CompositeId) (f : FunType) : Ast.Expr :=
  .mk (.member (.mk (.deref (.mk (.conv .lvalue (.mk (.var (.local "options")) (opT oT) .lvalue default) false false [])
    (opT oT) .rvalue default) false) oT .lvalue default) oc 11) (fpT f) .lvalue default

/-- `usernodeproc = options->usernodeproc`. -/
abbrev asg394 (oT : QualType) (oc : CompositeId) (f : FunType) : Ast.Expr :=
  .mk (.assign (.mk (.var (.global "usernodeproc" none)) (fpT f) .lvalue default)
    (.mk (.conv .lvalue (nodeLv oT oc f) false false []) (fpT f) .rvalue default)) (fpT f) .rvalue default

theorem good_node {X : Ctx} {m : Mem} {oT : QualType} {oc : CompositeId} {f : FunType} {p : Ptr}
    (h : locVal X m (nodeLv oT oc f) = some p) : Good X m (nodeLv oT oc f) :=
  .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl, by simp [h]⟩))))

/-- **The rule's `ZeroCell`, discharged**: in a memory holding
`DEFAULTOPTIONS_GRAPH`'s bytes in block `bo`, `options->usernodeproc`'s 8
bytes (offset 64, alignment 8) are integer zero bytes. -/
theorem defaultOpt_zeroCell64 {M : Mem} {bo bdg : BlockId} (hb : M.blocks bo = some (defaultOptBlk bdg)) :
    ZeroCell M bo 64 8 :=
  ⟨_, hb, by simp [ReadOK, defaultOptBlk, Block.isObject, BlkAligned, blockVolFree, tyVolFree], rfl⟩

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
  {oT : QualType} {oc : CompositeId} {f : FunType} {ob bo bdg : BlockId} {ps : PtrSub}

/-- **`usernodeproc = options->usernodeproc;`** with `options` pointing at
a block holding `DEFAULTOPTIONS_GRAPH`'s bytes: `usernodeproc` takes the
null pointer, and its cell holds it. -/
example (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    (hgr : refBlock ⟨L, A⟩ (.global "usernodeproc" none) = some ob)
    (hgvf : volFree ⟨L, A⟩ (.mk (.var (.global "usernodeproc" none)) (fpT f) .lvalue default) = true)
    (hsl : SlotAt M ob 0 8 8) (hobj : ∀ s ∈ flat S, s.b = ob → ∃ n al, s.lay = .obj n al) (hKob : ¬ K ob)
    (hvf : volFree ⟨L, A⟩ (nodeLv oT oc f) = true)
    (hloc : locVal ⟨L, A⟩ M (nodeLv oT oc f) = some (.blk bo 64 ps))
    (hbo : M.blocks bo = some (defaultOptBlk bdg))
    (hI : I (.stmt (.expr (asg394 oT oc f)) k A stk M, log))
    (h : FrB heap L (VerifiedCC.Logic.setMem m₀ ob 0 (ptrFrags (.addr 0))) A S (storePtrMem M ob 0 (.addr 0)) →
      HeapFrame M (storePtrMem M ob 0 (.addr 0)) [ob] →
      ptrCellAt (storePtrMem M ob 0 (.addr 0)) ob 0 8 = some (.addr 0) →
      I (.stmt .null k A stk (storePtrMem M ob 0 (.addr 0)), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (storePtrMem M ob 0 (.addr 0)), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (asg394 oT oc f)) k A stk M, log) :=
  reach_vcg_asgZeroFn hIK hF hgr rfl hgvf (access_fp hT _ f) hsl hobj hKob rfl (access_fp hT _ f) hvf
    (good_node hloc) hloc (defaultOpt_zeroCell64 hbo) hI h

end

/-! ### The read leaves the memory as it is -/

/-- The evaluation of `options->usernodeproc`'s value ends in the memory it
starts from, with the null pointer. -/
example {L : Linked} {A : Act} {K : BlockId → Prop} {M : Mem} {oT : QualType} {oc : CompositeId} {f : FunType}
    {bo : BlockId} (hz : ZFn ⟨L, A⟩ M (nodeLv oT oc f) bo 64 8) {r : RExpr} {M' : Mem}
    (hr : M' = M ∧ ZL ⟨L, A⟩ M (nodeLv oT oc f) false false [] (fpT f) .rvalue default r)
    (hd : r.done.isSome) :
    M' = M ∧ ∃ fp, r = .val (.ptr (.addr 0)) fp ∧ Reads fp := by
  obtain ⟨_, fp, rfl, hf, rfl, rfl⟩ := (hz.rv (K := K)).done r M' hr hd
  exact ⟨rfl, fp, rfl, hf⟩

end VerifiedCC.Logic.VCG.Examples.ZeroFnAsgEx
