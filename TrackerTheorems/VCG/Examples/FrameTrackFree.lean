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
    {b : BlockId} {nb : Nat} (hq : HeapPtr M q b) (hl : HeapLive M b nb x.toNat)
    (hml : Libc.mallocLive log x.toNat = true) (hx : x ≠ 0) (hb : b < m₀.next) (hne : HeapNonEmpty M)
    (hIK : IKeep I K) (hI : I (.stmt (.expr (callGE f es fty gen ty cat l)) k A stk M, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "free" [.mk 64 x] sp]))
    (hIr : ∀ s sp, I (s, log) → I (s, log ++ freeEvs x sp))
    (hW : ∀ c', FreeW c' → W c')
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    {t : BlockId} (ht : t ∈ T) (off : Nat)
    (h : ∀ sp M', cellValAt M' t off 4 true 4 = cellValAt G t off 4 true 4 →
      I (.stmt .null k A stk M', log ++ freeEvs x sp) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log ++ freeEvs x sp)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (callGE f es fty gen ty cat l)) k A stk M, log) :=
  reach_vcgT_freeStmt hF hE hk hrt hvs hab hq hl hml hx hb hne hIK hI hIc hIr hW hfs hv
    fun sp _ M' _ _ hT hI' =>
      have hT' : FrT true L (freeEntry m₀ M b) A S M' G T := hT
      h sp M' (hT'.cellValAt ht off 4 true 4) hI'

end VerifiedCC.Logic.VCG.Examples
