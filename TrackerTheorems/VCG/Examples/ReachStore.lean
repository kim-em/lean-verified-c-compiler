/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachStore
import TrackerTheorems.VCG.PtrEq
import TrackerTheorems.VCG.Examples.PtrEq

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
  reach_vcg_initNoneObj hIK hF hl hlay hlv hcomp hn hK hI fun _ _ hF' hI' => hk _ hF' hI'

/-! ### Untracked bytes survive the frame's statement rules

A fact about a heap block's bytes (`*p == 7`, after the store above)
survives each statement that writes only the frame's slots, through the
continuations' `KeptOut`, `ResetOf` or `Observed`: `i = 1;`, `int j;`, a
block's entry and end, and a pointer test (`if (p != NULL) ..`). -/

section survive
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {b : BlockId}

/-- `i = 1;` keeps `*p == 7`. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) (hh : HeapBlock M b) (h7 : cellValAt M b 0 4 true 4 = some 7)
    {s : Slot} (hl : look S "i" = some s) {n : Nat} {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al)
    {t : QualType} {l : SrcPos} (hlo : LayOK L A t (.int n sg al)) {rhs : Ast.Expr}
    (hv : VerifiedCC.Logic.pureVal ⟨L, A⟩ M rhs = some 1) {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.var (.local "i")) t .lvalue l) rhs) ty cat loc)) k A stk M, log))
    (hk : ∀ M', FrB true L m₀ A (upd S "i" (.int (wrapInt sg n 1))) M' → cellValAt M' b 0 4 true 4 = some 7 →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign (.mk (.var (.local "i")) t .lvalue l) rhs) ty cat loc)) k A stk M, log) :=
  reach_vcg_assign hIK hF hl hlay hlo hv rfl hK hI fun M' hF' hko hI' => hk M' hF'
    (by rw [hko.cellValAt (hF.heap_lt hh) (fun hm => hF.heap_ne hh s (lookL_mem hl).1 (List.mem_singleton.mp hm).symm)]
        exact h7) hI'

/-- `int j;` keeps `*p == 7`. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) (hh : HeapBlock M b) (h7 : cellValAt M b 0 4 true 4 = some 7)
    {s : Slot} (hl : look S "j" = some s) {lv : LocalVar} {n : Nat} (hlv : A.localVar "j" = some lv)
    (hc : holdsComp lv.type.ty = false) (hn : objSize L.target (L.comps A.unit) (L.enums A.unit) lv.type.ty = some n)
    (hK : ∀ b, K b → b < m₀.next) (hI : I (.stmt (.init "j" #[]) k A stk M, log))
    (hk : ∀ M', FrB true L m₀ A (upd S "j" .undef) M' → cellValAt M' b 0 4 true 4 = some 7 →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.init "j" #[]) k A stk M, log) :=
  reach_vcg_initNone hIK hF hl hlv hc hn hK hI fun M' hF' hr hI' => hk M' hF'
    (by rw [(ResetOf.keptOut hr).cellValAt (hF.heap_lt hh)
          (fun hm => hF.heap_ne hh s (lookL_mem hl).1 (List.mem_singleton.mp hm).symm)]
        exact h7) hI'

/-- A block's end keeps `*p == 7`. -/
example (hIK : IKeep I K) {c n : Nat} {τ : List Slot} (hF : FrB true L m₀ A (⟨c, n, τ⟩ :: S) M) (hh : HeapBlock M b)
    (h7 : cellValAt M b 0 4 true 4 = some 7) (hI : I (.stmt .null (.endBlock (List.range' c n) k) A stk M, log))
    (hk : ∀ M', FrB true L m₀ A S M' → cellValAt M' b 0 4 true 4 = some 7 →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt .null (.endBlock (List.range' c n) k) A stk M, log) :=
  reach_vcg_end hIK hF hI fun M' hF' hko hI' => hk M' hF'
    (by rw [hko.cellValAt (hF.heap_lt hh) (hF.heap_notScope hh (by simp [bounds_cons]))]; exact h7) hI'

/-- The pointer test `if (p != NULL) ..`, `p` a live block's pointer,
keeps `*p == 7`: both branches know it. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) (h7 : cellValAt M b 0 4 true 4 = some 7)
    {s : Slot} (hl : look S "p" = some s) (hlay : s.lay = .ptr) {o : Nat} {sb : PtrSub}
    (hv : s.v = .ptr (.blk b o sb)) (hlo : LayOK L A PtrEqEx.ipT .ptr) (hb : M.isAlive b)
    {t e : Stmt} (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.ite (PtrEqEx.cmpE .ne (PtrEqEx.rd "p") (PtrEqEx.nullE PtrEqEx.ipT)) t e) k A stk M, log))
    (ht : ∀ M', cellValAt M' b 0 4 true 4 = some 7 → I (.stmt t k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt t k A stk M', log))
    (he : ∀ M', cellValAt M' b 0 4 true 4 = some 7 → I (.stmt e k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt e k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.ite (PtrEqEx.cmpE .ne (PtrEqEx.rd "p") (PtrEqEx.nullE PtrEqEx.ipT)) t e) k A stk M, log) := by
  have hc : condVal ⟨L, A⟩ M (PtrEqEx.cmpE .ne (PtrEqEx.rd "p") (PtrEqEx.nullE PtrEqEx.ipT)) = some 1 := by
    rw [show condVal ⟨L, A⟩ M (PtrEqEx.cmpE .ne (PtrEqEx.rd "p") (PtrEqEx.nullE PtrEqEx.ipT)) = some _ by c_val]
    rfl
  exact reach_vcg_iteC hIK hF hc hK hI
    (fun _ M' _ ho _ _ hI' => by obtain ⟨cs, rfl, -⟩ := ho; exact ht _ (by rw [cellValAt_eqB rfl]; exact h7) hI')
    (fun _ M' _ ho _ _ hI' => by obtain ⟨cs, rfl, -⟩ := ho; exact he _ (by rw [cellValAt_eqB rfl]; exact h7) hI')

/-- A block's entry keeps `*p == 7`. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) (hh : HeapBlock M b) (h7 : cellValAt M b 0 4 true 4 = some 7)
    {xs : Array String} {body : Array Stmt} {ds : List Lay} (hd : DeclsOK L A xs.toList ds) (hnd : xs.toList.Nodup)
    (hnew : ∀ s ∈ flat S, s.x ∉ xs.toList) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.block xs body) k A stk M, log))
    (hk : ∀ M', cellValAt M' b 0 4 true 4 = some 7 →
      I (.stmt .null (.seq body.toList (.endBlock (List.range' M.next xs.toList.length) k))
        (bindFrom A xs.toList M.next) stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null (.seq body.toList (.endBlock (List.range' M.next xs.toList.length) k))
        (bindFrom A xs.toList M.next) stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.block xs body) k A stk M, log) :=
  reach_vcg_block hIK hF hd hnd hnew hK hI fun M' _ hko hI' =>
    hk M' (by rw [hko.cellValAt (hF.heap_lt hh) (List.not_mem_nil)]; exact h7) hI'

end survive

end VerifiedCC.Logic.VCG.Examples
