/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AssignLCS

/-!
# `p->f = e;` with `e` a conditional, into the caller's object

nauty.c:514's shape, `stats->invarsuclevel = (… ? 0 : invarsuclevel);`:
the member `f` of `*p`, `p` pointing into a block below the frame's
entry memory's `next` (the caller's `stats`), and a right operand of
`CS` of value `v` (`reach_vcg_assignLCSLt`). The continuation reads `v`
back from the member's cell (`cellValAt_setMem_self`).
-/

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

namespace VerifiedCC.Logic.VCG.Examples

example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
    {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} (hIK : IKeep I K)
    (hF : FrB heap L m₀ A S M) {b : BlockId} (hb : b < m₀.next)
    {p rhs : Ast.Expr} {sb : Bool} {dt t ty : QualType} {cat : ValueCat} {l₀ l loc : SrcPos}
    {c : CompositeId} {i : Nat} {mb : Member} {sz : Nat}
    (hp : VerifiedCC.Logic.ptrVal ⟨L, A⟩ M p = some (.blk b 0 .whole))
    (hmb : memberOf (L.comps A.unit) c i = some mb) (hsz : compSize (L.comps A.unit) c = some sz)
    (hle : mb.offset ≤ sz) (hadd : (addPtr M (.blk b 0 .whole) sz).isSome)
    (hv : volFree ⟨L, A⟩ (.mk (.member (.mk (.deref p sb) dt .lvalue l₀) c i) t .lvalue l) = true)
    (ht : intTy t = true) (hacc : accessOf L.target (L.enums A.unit) t = some (.int 4 true, 4))
    (hs : SlotAt M b (0 + mb.offset) 4 4) {v : Int} (hcs : CS ⟨L, A⟩ M v (.src rhs)) (hv4 : wrapInt true 4 v = v)
    (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.member (.mk (.deref p sb) dt .lvalue l₀) c i) t .lvalue l) rhs)
      ty cat loc)) k A stk M, log))
    (hk : ∀ M', FrB heap L (VerifiedCC.Logic.setMem m₀ b (0 + mb.offset) (intBytes 4 v)) A S M' →
      cellValAt M' b (0 + mb.offset) 4 true 4 = some v → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign (.mk (.member (.mk (.deref p sb) dt .lvalue l₀) c i)
      t .lvalue l) rhs) ty cat loc)) k A stk M, log) :=
  reach_vcg_assignLCSLt hIK hF
    ⟨locVal_memberDeref hp hmb hsz hle hadd, hv, ht, hacc, hs, hcs⟩ hb hKb hK hI
    fun hF' _ hI' => hk _ hF' (by rw [cellValAt_setMem_self hs.readAt, hv4]) hI'

end VerifiedCC.Logic.VCG.Examples
