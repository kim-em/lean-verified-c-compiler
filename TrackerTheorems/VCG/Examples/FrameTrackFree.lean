/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.FrameTrackFree

/-!
# A tracked block across `free(e);`

A caller tracks a block `t` that an earlier call created (`FrT`), then
frees a heap block `b` that was there at its entry (`b < m₀.next`). After
`free(e);` (`reach_vcgT_freeStmt`), `t`'s integer cells read as the ghost's,
as they did before the free. If the rule dropped the tracked blocks, or
the ghost, this example would fail to check.
-/

namespace VerifiedCC.Logic.VCG.Examples

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- After `free(e);` of a block below the entry memory's `next`, a tracked
block's cell is the ghost's, and the continuation is given that fact. -/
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
    fun sp _ M' _ _ hT hI' => h sp M' (hT.cellValAt ht off 4 true 4) hI'

end VerifiedCC.Logic.VCG.Examples
