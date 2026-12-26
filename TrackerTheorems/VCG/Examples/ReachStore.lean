/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachStore

/-!
# A store through a pointer into the environment's heap, read back

`*p = rhs;` with `p` a literal block pointer (`.blk b 0`) to the start
of a block of the environment's heap (`HeapBlock`), on the heap mode's
frame (`reach_vcg_assignHeap`): an integer's bytes may go into a
shared block (`StoreOK.ints`), the frame holds after the store with its
entry memory written too, and the continuation, at the written memory,
reads the value back (`cellValAt_setMem_self`). This is a store into a
heap block named by a literal block pointer (`.blk b off`). A store
through an ambiguous malloc result (`.amb`) is proved in the literal view
and lifted by the simulation (`reach_ofView`), where its location is
literal and this rule applies.
-/

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

namespace VerifiedCC.Logic.VCG.Examples

example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
    {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} (hIK : IKeep I K)
    (hF : FrB true L m₀ A S M) {b : BlockId} (hh : HeapBlock M b)
    {p rhs : Ast.Expr} {sb : Bool} {t ty : QualType} {cat : ValueCat} {l loc : SrcPos}
    (hp : VerifiedCC.Logic.ptrVal ⟨L, A⟩ M p = some (.blk b 0 .whole))
    (hv : volFree ⟨L, A⟩ (.mk (.deref p sb) t .lvalue l) = true) (ht : intTy t = true)
    (hacc : accessOf L.target (L.enums A.unit) t = some (.int 4 true, 4)) (hs : SlotAt M b 0 4 4)
    (hr : pureVal ⟨L, A⟩ M rhs = some 7) (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.deref p sb) t .lvalue l) rhs) ty cat loc)) k A stk M, log))
    (hk : ∀ M', FrB true L (VerifiedCC.Logic.setMem m₀ b 0 ((bytesOfInt 4 7).map AByte.int)) A S M' →
      cellValAt M' b 0 4 true 4 = some 7 → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign (.mk (.deref p sb) t .lvalue l) rhs) ty cat loc)) k A stk M, log) :=
  reach_vcg_assignHeap hIK hF (asgL_int (locVal_derefV hp) hv ht hacc hs hr) hh StoreOK.ints hKb hK hI
    fun hF' _ hI' => hk _ hF' (by rw [cellValAt_setMem_self hs.readAt]; rfl) hI'

/-- `struct S s;` with no initialiser, `s` an object slot (`reach_vcg_initNoneObj`):
the frame holds after the declaration, `s` of no value known. -/
example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
    {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} (hIK : IKeep I K)
    (hF : FrB false L m₀ A S M) {s : Slot} (hl : look S "s" = some s) {n al : Nat} (hlay : s.lay = .obj n al)
    {lv : LocalVar} (hlv : A.localVar "s" = some lv) (hcomp : holdsComp lv.type.ty = true)
    (hn : objSize L.target (L.comps A.unit) (L.enums A.unit) lv.type.ty = some n)
    (hK : ∀ b, K b → b < m₀.next) (hI : I (.stmt (.init "s" #[]) k A stk M, log))
    (hk : ∀ M', Fr L m₀ A (upd S "s" .undef) M' → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.init "s" #[]) k A stk M, log) :=
  reach_vcg_initNoneObj hIK hF hl hlay hlv hcomp hn hK hI hk

end VerifiedCC.Logic.VCG.Examples
